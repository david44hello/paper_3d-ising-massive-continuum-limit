-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.BondReflection
public import IsingMag.Lattice.MirrorDecay
public import IsingMag.Lattice.PositiveShift

/-!
# The shift bound

For a reflection `θ` of the lattice, a translation `v` and functions `F`, `G` of the spins in a half
space `A` let `(F, G)_n = E_h[F(θ σ) G(τ_{n v} σ)]` (`shiftForm`).  Suppose that `θ` and
`z ↦ θ z + v` are both reflections with reflection positivity.  Then `(F, F)_n` is nonnegative, log
convex, convex and nonincreasing in `n`, and

`|(F, G)_n - (F, G)_{n + m}| ≤ m / (n + 1) * √(F, F)_0 * √(G, G)_0`.

* `IsShiftReflection`: the properties of `θ`, `v` and `A` that are used.
* `IsShiftReflection.abs_sub_le`: the shift bound.
* `isShiftReflection_coord`: the direction `e_i`.  The second reflection `z_i ↦ 1 - z_i` has its
  plane between sites.
* `isShiftReflection_add`: the direction `e_i + e_j`.  All planes contain sites.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

/-! ### Reflections of the lattice and positivity in infinite volume -/

/-- A reflection of the lattice through the sites with `height z = c`. -/
structure IsSiteMirror (θ : Site → Site) (height : Site → ℤ) (c : ℤ) : Prop where
  involutive : Function.Involutive θ
  adjacent : ∀ u v, Adjacent (θ u) (θ v) ↔ Adjacent u v
  height_reflect : ∀ z, height (θ z) = 2 * c - height z
  height_adjacent : ∀ u v, Adjacent u v → |height u - height v| ≤ 1
  fixed : ∀ z, height z = c → θ z = z

/-- A reflection of the lattice through the plane between the sites with `height z = c` and those
with `height z = c - 1`. -/
structure IsBondMirror (θ : Site → Site) (height : Site → ℤ) (c : ℤ) : Prop where
  involutive : Function.Involutive θ
  adjacent : ∀ u v, Adjacent (θ u) (θ v) ↔ Adjacent u v
  height_reflect : ∀ z, height (θ z) = 2 * c - 1 - height z
  crossing : ∀ u v, c ≤ height u → height v < c → Adjacent u v → v = θ u

/-- The centred cube together with its mirror image. -/
def mirrorBox (θ : Site → Site) (n : ℕ) : Finset Site := cube n ∪ (cube n).image θ

theorem mem_mirrorBox {θ : Site → Site} (hθ : Function.Involutive θ) {n : ℕ} {z : Site} :
    θ z ∈ mirrorBox θ n ↔ z ∈ mirrorBox θ n := by
  have h : ∀ w, θ w ∈ (cube n).image θ ↔ w ∈ cube n := fun w => by
    rw [mem_image]
    exact ⟨fun ⟨a, ha, haw⟩ => hθ.injective haw ▸ ha, fun hw => ⟨w, hw, rfl⟩⟩
  have h' : z ∈ (cube n).image θ ↔ θ z ∈ cube n := by rw [← h (θ z), hθ z]
  rw [mirrorBox, mem_union, mem_union, h, h', or_comm]

/-- The reflection of the box `mirrorBox θ n`. -/
def mirrorBoxReflect {θ : Site → Site} (hθ : Function.Involutive θ) (n : ℕ) (v : mirrorBox θ n) :
    mirrorBox θ n := ⟨θ v, (mem_mirrorBox hθ).mpr v.2⟩

theorem extend_mirrorBoxReflect {θ : Site → Site} (hθ : Function.Involutive θ) (n : ℕ)
    (σ : mirrorBox θ n → Bool) :
    extend (mirrorBox θ n) (fun v => σ (mirrorBoxReflect hθ n v))
      = fun z => extend (mirrorBox θ n) σ (θ z) := by
  funext z
  by_cases hz : z ∈ mirrorBox θ n
  · have hz' : θ z ∈ mirrorBox θ n := (mem_mirrorBox hθ).mpr hz
    simp only [extend, hz, hz', dite_true, mirrorBoxReflect]
  · have hz' : θ z ∉ mirrorBox θ n := fun h => hz ((mem_mirrorBox hθ).mp h)
    simp only [extend, hz, hz', dite_false]

theorem dependsOn_mirrorBox {θ : Site → Site} {A : Set Site} {F : (Site → Bool) → ℝ}
    (hF : DependsOn F A) (n : ℕ) :
    DependsOn (fun σ : mirrorBox θ n → Bool => F (extend (mirrorBox θ n) σ)) (Subtype.val ⁻¹' A) :=
  fun σ τ h => hF fun z hz => by
    by_cases hm : z ∈ mirrorBox θ n
    · simp only [extend, hm, dite_true]
      exact h ⟨z, hm⟩ hz
    · simp only [extend, hm, dite_false]

theorem continuous_relabel (φ : Site → Site) : Continuous fun (σ : Site → Bool) z => σ (φ z) :=
  continuous_pi fun z => continuous_apply (φ z)

theorem continuous_reflect_mul (φ : Site → Site) {F G : (Site → Bool) → ℝ} (hF : Continuous F)
    (hG : Continuous G) : Continuous fun σ : Site → Bool => F (fun z => σ (φ z)) * G σ :=
  (hF.comp (continuous_relabel φ)).mul hG

/-- The expectation of a reflected product in the box `mirrorBox θ n`. -/
theorem boxExpect_mirrorBox (β h : ℝ) {θ : Site → Site} (hθ : Function.Involutive θ) (n : ℕ)
    (F G : (Site → Bool) → ℝ) :
    boxExpect β (mirrorBox θ n) (constField h) (fun σ => F (fun z => σ (θ z)) * G σ)
      = gibbsMean (fun u v : mirrorBox θ n => coupling β u v) (fun _ => h) fun σ =>
        (fun τ => F (extend (mirrorBox θ n) τ)) (fun v => σ (mirrorBoxReflect hθ n v))
          * (fun τ => G (extend (mirrorBox θ n) τ)) σ := by
  simp only [boxExpect, extend_mirrorBoxReflect]

section Positivity

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) {θ : Site → Site}
  {height : Site → ℤ} {c : ℤ}

include hβ hplus

/-- Expectations of reflected products are limits over boxes that are symmetric under `θ`. -/
theorem tendsto_mirrorBox (h : ℝ) {F G : (Site → Bool) → ℝ} (hF : Continuous F)
    (hG : Continuous G) :
    Tendsto (fun n => boxExpect β (mirrorBox θ n) (constField h) fun σ =>
        F (fun z => σ (θ z)) * G σ) atTop
      (𝓝 (stateExpect β (constField h) fun σ => F (fun z => σ (θ z)) * G σ)) := by
  have hcube : ∀ m, ∀ᶠ n in atTop, cube m ⊆ mirrorBox θ n := fun m =>
    (eventually_cube_subset m).mono fun n hn => hn.trans subset_union_left
  have hfield : ∀ m, ∀ᶠ _n : ℕ in atTop, ∀ y ∈ cube m, constField h y = constField h y := fun _ =>
    Eventually.of_forall fun _ _ _ => rfl
  exact tendsto_boxExpect hβ hplus (constField h) (Λ := mirrorBox θ) (G := fun _ => constField h)
    hcube hfield (continuous_reflect_mul θ hF hG)

omit hplus in
theorem IsSiteMirror.isReflection (hθ : IsSiteMirror θ height c) (h : ℝ) (n : ℕ) :
    IsReflection (fun u v : mirrorBox θ n => coupling β u v) (fun _ => h)
      (mirrorBoxReflect hθ.involutive n) (Subtype.val ⁻¹' {z | height z = c})
      (Subtype.val ⁻¹' {z | c < height z}) where
  nonneg u v := coupling_nonneg hβ _ _
  symm u v := coupling_comm β _ _
  involutive v := Subtype.ext (hθ.involutive v)
  coupling u v := by simp only [IsingMag.coupling, mirrorBoxReflect, hθ.adjacent]
  field _ := rfl
  fixed v hv := Subtype.ext (hθ.fixed v hv)
  mirror v hv := by
    have h1 : c < height v := hv
    have h2 := hθ.height_reflect v
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · have h4 : c < height (θ v) := h3
      omega
    · have h4 : height (θ v) = c := h3
      omega
  cover v := by
    have h2 := hθ.height_reflect v
    change c < height v ∨ height v = c ∨ c < height (θ v)
    omega
  separated u hu v hv hv' := by
    refine ite_eq_right fun hadj => ?_
    have h1 : c < height u := hu
    have h2 : ¬c < height v := hv
    have h3 : ¬height v = c := hv'
    have h4 := (abs_le.mp (hθ.height_adjacent u v hadj)).2
    omega

omit hplus in
theorem IsBondMirror.isBondReflection (hθ : IsBondMirror θ height c) (h : ℝ) (n : ℕ) :
    IsBondReflection (fun u v : mirrorBox θ n => coupling β u v) (fun _ => h)
      (mirrorBoxReflect hθ.involutive n) (Subtype.val ⁻¹' {z | c ≤ height z}) where
  involutive v := Subtype.ext (hθ.involutive v)
  coupling u v := by simp only [IsingMag.coupling, mirrorBoxReflect, hθ.adjacent]
  field _ := rfl
  side v := by
    have h2 := hθ.height_reflect v
    change c ≤ height (θ v) ↔ ¬c ≤ height v
    omega
  bond_nonneg u _ := coupling_nonneg hβ _ _
  separated u hu v hv hne := by
    refine ite_eq_right fun hadj => hne (Subtype.ext ?_)
    exact hθ.crossing u v hu (not_le.mp hv) hadj

/-- Reflection positivity in infinite volume, for a plane that contains sites. -/
theorem IsSiteMirror.stateExpect_nonneg (hθ : IsSiteMirror θ height c) (h : ℝ)
    {F : (Site → Bool) → ℝ} (hF : DependsOn F {z | c ≤ height z}) (hc : Continuous F) :
    0 ≤ stateExpect β (constField h) fun σ => F (fun z => σ (θ z)) * F σ :=
  ge_of_tendsto' (tendsto_mirrorBox hβ hplus h hc hc) fun n => by
    rw [boxExpect_mirrorBox β h hθ.involutive n F F]
    refine gibbsMean_reflect_nonneg (hθ.isReflection hβ h n)
      (F := fun τ => F (extend (mirrorBox θ n) τ)) fun σ τ hστ => ?_
    refine dependsOn_mirrorBox hF n fun v hv => hστ v ?_
    have h1 : c ≤ height v := hv
    exact h1.lt_or_eq.imp id fun h' => h'.symm

/-- Reflection positivity in infinite volume, for a plane between sites. -/
theorem IsBondMirror.stateExpect_nonneg (hθ : IsBondMirror θ height c) (h : ℝ)
    {F : (Site → Bool) → ℝ} (hF : DependsOn F {z | c ≤ height z}) (hc : Continuous F) :
    0 ≤ stateExpect β (constField h) fun σ => F (fun z => σ (θ z)) * F σ :=
  ge_of_tendsto' (tendsto_mirrorBox hβ hplus h hc hc) fun n => by
    rw [boxExpect_mirrorBox β h hθ.involutive n F F]
    exact gibbsMean_bondReflect_nonneg (hθ.isBondReflection hβ h n)
      (F := fun τ => F (extend (mirrorBox θ n) τ)) (dependsOn_mirrorBox hF n)

end Positivity

/-! ### The reflected form and its shifts -/

/-- The mean of the mirror image of `F` times the translate of `G` by `n v`. -/
noncomputable def shiftForm (β h : ℝ) (θ : Site → Site) (v : Site) (F G : (Site → Bool) → ℝ)
    (n : ℕ) : ℝ :=
  stateExpect β (constField h) fun σ => F (fun z => σ (θ z)) * G fun z => σ (z + n • v)

/-- The properties of a reflection `θ`, a translation `v` and a set `A` of sites that give the shift
bound in the state with coupling `β` and constant field `h`.  The last one is the positivity of the
reflection `z ↦ θ z + v`. -/
structure IsShiftReflection (β h : ℝ) (θ : Site → Site) (v : Site) (A : Set Site) : Prop where
  involutive : Function.Involutive θ
  adjacent : ∀ u w, Adjacent (θ u) (θ w) ↔ Adjacent u w
  reflect_add : ∀ z, θ (z + v) = θ z - v
  add_mem : ∀ z ∈ A, z + v ∈ A
  nonneg : ∀ F : (Site → Bool) → ℝ, DependsOn F A → Continuous F →
    0 ≤ stateExpect β (constField h) fun σ => F (fun z => σ (θ z)) * F σ
  nonneg_shift : ∀ F : (Site → Bool) → ℝ, DependsOn F A → Continuous F →
    0 ≤ stateExpect β (constField h) fun σ => F (fun z => σ (θ z)) * F fun z => σ (z + v)

/-- The continuous functions of the spins in `A`. -/
def spinFunctions (A : Set Site) : Submodule ℝ C(Site → Bool, ℝ) where
  carrier := {F | DependsOn F A}
  add_mem' hF hG _ _ h := congrArg₂ (· + ·) (hF h) (hG h)
  zero_mem' _ _ _ := rfl
  smul_mem' a _ hF _ _ h := congrArg (a * ·) (hF h)

/-- The translation by `v` as a linear map of the functions of the spins in `A`. -/
def shiftMap {A : Set Site} {v : Site} (hv : ∀ z ∈ A, z + v ∈ A) :
    spinFunctions A →ₗ[ℝ] spinFunctions A where
  toFun F := ⟨⟨fun σ => F.1 fun z => σ (z + v), F.1.continuous.comp (continuous_relabel (· + v))⟩,
    fun _ _ h => F.2 fun z hz => h (z + v) (hv z hz)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shiftMap_pow {A : Set Site} {v : Site} (hv : ∀ z ∈ A, z + v ∈ A) (n : ℕ)
    (F : spinFunctions A) (σ : Site → Bool) :
    ((shiftMap hv ^ n) F).1 σ = F.1 fun z => σ (z + n • v) := by
  induction n generalizing σ with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ((shiftMap hv ^ n) F).1 (fun z => σ (z + v)) = _
    rw [ih]
    refine congrArg F.1 (funext fun z => congrArg σ ?_)
    rw [succ_nsmul, add_assoc]

/-- The reflected product as a bilinear form on the functions of the spins in `A`. -/
noncomputable def reflectForm (β h : ℝ) (θ : Site → Site) (A : Set Site) :
    LinearMap.BilinForm ℝ (spinFunctions A) :=
  LinearMap.mk₂ ℝ (fun F G => stateExpect β (constField h) fun σ => F.1 (fun z => σ (θ z)) * G.1 σ)
    (fun F F' G => by
      rw [← stateExpect_add β _ (continuous_reflect_mul θ F.1.continuous G.1.continuous)
        (continuous_reflect_mul θ F'.1.continuous G.1.continuous)]
      exact congrArg _ (funext fun σ => add_mul _ _ _))
    (fun a F G => by
      rw [smul_eq_mul, stateExpect, stateExpect, ← integral_const_mul]
      exact congrArg _ (funext fun σ => mul_assoc _ _ _))
    (fun F G G' => by
      rw [← stateExpect_add β _ (continuous_reflect_mul θ F.1.continuous G.1.continuous)
        (continuous_reflect_mul θ F.1.continuous G'.1.continuous)]
      exact congrArg _ (funext fun σ => mul_add _ _ _))
    (fun a F G => by
      rw [smul_eq_mul, stateExpect, stateExpect, ← integral_const_mul]
      exact congrArg _ (funext fun σ => mul_left_comm _ _ _))

theorem reflectForm_apply (β h : ℝ) (θ : Site → Site) (A : Set Site) (F G : spinFunctions A) :
    reflectForm β h θ A F G
      = stateExpect β (constField h) fun σ => F.1 (fun z => σ (θ z)) * G.1 σ := rfl

namespace IsShiftReflection

variable {β h : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) {θ : Site → Site}
  {v : Site} {A : Set Site} (hθ : IsShiftReflection β h θ v A)

include hβ hplus hθ

/-- The shift is symmetric, positive and bounded for the reflected form. -/
theorem isPositiveShift : IsPositiveShift (reflectForm β h θ A) (shiftMap hθ.add_mem) where
  symm F G := by
    have h1 := stateExpect_map hβ hplus hθ.involutive.toPerm hθ.adjacent (constField h)
      (continuous_reflect_mul θ F.1.continuous G.1.continuous)
    rw [reflectForm_apply, reflectForm_apply]
    refine h1.symm.trans (congrArg _ (funext fun σ => ?_))
    change F.1 (fun z => σ (θ (θ z))) * G.1 (fun z => σ (θ z)) = _
    simp only [hθ.involutive _]
    exact mul_comm _ _
  nonneg F := hθ.nonneg F.1 F.2 F.1.continuous
  shift F G := by
    rw [reflectForm_apply, reflectForm_apply]
    have h1 := stateExpect_translate hβ hplus h v
      (continuous_reflect_mul θ F.1.continuous (G.1.continuous.comp (continuous_relabel (· + v))))
    refine Eq.trans (congrArg _ (funext fun σ => ?_)) h1.symm
    change F.1 (fun z => σ (θ (z + v))) * G.1 σ
      = F.1 (fun z => σ (θ z - v)) * G.1 fun z => σ (z + v - v)
    simp only [hθ.reflect_add, add_sub_cancel_right]
  nonneg_shift F := hθ.nonneg_shift F.1 F.2 F.1.continuous
  bounded F := by
    refine ⟨‖F.1‖ * ‖F.1‖, fun n => (le_abs_self _).trans ?_⟩
    rw [reflectForm_apply]
    have h1 : ∀ σ : Site → Bool,
        ‖F.1 (fun z => σ (θ z)) * ((shiftMap hθ.add_mem ^ n) F).1 σ‖ ≤ ‖F.1‖ * ‖F.1‖ := fun σ => by
      rw [shiftMap_pow, norm_mul]
      exact mul_le_mul (F.1.norm_coe_le_norm _) (F.1.norm_coe_le_norm _) (norm_nonneg _)
        (norm_nonneg _)
    simpa [stateExpect] using norm_integral_le_of_norm_le_const
      (μ := (fieldState β (constField h) : Measure (Site → Bool))) (Eventually.of_forall h1)

omit hβ hplus in
theorem reflectForm_pow {F G : (Site → Bool) → ℝ} (hF : DependsOn F A) (hFc : Continuous F)
    (hG : DependsOn G A) (hGc : Continuous G) (n : ℕ) :
    reflectForm β h θ A ⟨⟨F, hFc⟩, hF⟩ ((shiftMap hθ.add_mem ^ n) ⟨⟨G, hGc⟩, hG⟩)
      = shiftForm β h θ v F G n := by
  rw [reflectForm_apply, shiftForm]
  simp only [shiftMap_pow]
  rfl

omit hβ hplus hθ in
theorem shiftForm_zero (F G : (Site → Bool) → ℝ) :
    shiftForm β h θ v F G 0
      = stateExpect β (constField h) fun σ => F (fun z => σ (θ z)) * G σ := by
  simp only [shiftForm, zero_nsmul, add_zero]

/-- `(F, F)_n` does not increase in `n`. -/
theorem shiftForm_antitone {F : (Site → Bool) → ℝ} (hF : DependsOn F A) (hFc : Continuous F) :
    Antitone (shiftForm β h θ v F F) := by
  have key := (hθ.isPositiveShift hβ hplus).antitone ⟨⟨F, hFc⟩, hF⟩
  simp only [hθ.reflectForm_pow] at key
  exact key

/-- **The shift bound.**  A shift of `G` by `m` steps at the distance `n` changes the reflected form
by at most `m / (n + 1)` times the norms of `F` and `G`. -/
theorem abs_sub_le {F G : (Site → Bool) → ℝ} (hF : DependsOn F A) (hFc : Continuous F)
    (hG : DependsOn G A) (hGc : Continuous G) (n m : ℕ) :
    |shiftForm β h θ v F G n - shiftForm β h θ v F G (n + m)|
      ≤ m / (n + 1) * √(shiftForm β h θ v F F 0) * √(shiftForm β h θ v G G 0) := by
  have key := (hθ.isPositiveShift hβ hplus).abs_sub_le n m ⟨⟨F, hFc⟩, hF⟩ ⟨⟨G, hGc⟩, hG⟩
  rw [hθ.reflectForm_pow, hθ.reflectForm_pow, reflectForm_apply, reflectForm_apply] at key
  rwa [shiftForm_zero, shiftForm_zero]

end IsShiftReflection

/-! ### The directions -/

/-- The positivity of the second reflection `z ↦ θ z + v`, moved to the function `F`. -/
theorem stateExpect_shift_eq (β h : ℝ) {θ : Site → Site} {v : Site}
    (hθv : ∀ z, θ (z + v) = θ z - v) (F : (Site → Bool) → ℝ) :
    (stateExpect β (constField h) fun σ => F (fun z => σ (θ z)) * F fun z => σ (z + v))
      = stateExpect β (constField h) fun σ => (fun τ : Site → Bool => F fun z => τ (z + v))
          (fun z => σ (θ z + v)) * (fun τ : Site → Bool => F fun z => τ (z + v)) σ := by
  simp only [hθv, sub_add_cancel]

theorem DependsOn.shift {F : (Site → Bool) → ℝ} {A A' : Set Site} (hF : DependsOn F A) (v : Site)
    (hA : ∀ z ∈ A, z + v ∈ A') : DependsOn (fun σ : Site → Bool => F fun z => σ (z + v)) A' :=
  fun _ _ h => hF fun z hz => h (z + v) (hA z hz)

/-- The absolute difference of one coordinate of two neighbours is at most one. -/
theorem Adjacent.coord_le {u v : Site} (h : Adjacent u v) (i : Fin 3) : |u i - v i| ≤ 1 := by
  have h' : ∑ k, |u k - v k| = 1 := h
  rw [← h']
  exact single_le_sum (f := fun k => |u k - v k|) (fun _ _ => abs_nonneg _) (mem_univ i)

/-- Two neighbours that differ in the coordinate `i` agree in all other coordinates. -/
theorem Adjacent.eq_of_ne {u v : Site} (h : Adjacent u v) {i k : Fin 3} (hik : i ≠ k)
    (hi : u i ≠ v i) : u k = v k := by
  have h1 := h.pair_le hik
  have h2 := Int.one_le_abs (sub_ne_zero.mpr hi)
  have h3 : |u k - v k| ≤ 0 := by linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h3)

theorem adjacent_congr {φ : Site → Site} (e : Equiv.Perm (Fin 3))
    (hφ : ∀ u v k, |φ u k - φ v k| = |u (e k) - v (e k)|) (u v : Site) :
    Adjacent (φ u) (φ v) ↔ Adjacent u v := by
  simp only [Adjacent, hφ]
  rw [Equiv.sum_comp e fun k => |u k - v k|]

/-- The reflection of the coordinate `i`. -/
def coordReflect (i : Fin 3) (z : Site) : Site := fun k => if k = i then -z k else z k

/-- The exchange of two coordinates with a change of both signs. -/
def swapNegReflect (i j : Fin 3) (z : Site) : Site :=
  fun k => if k = i then -z j else if k = j then -z i else z k

theorem isSiteMirror_coord (i : Fin 3) : IsSiteMirror (coordReflect i) (fun z => z i) 0 where
  involutive z := by
    funext k
    simp only [coordReflect]
    split_ifs <;> simp
  adjacent := adjacent_congr (Equiv.refl _) fun u v k => by
    simp only [coordReflect, Equiv.refl_apply]
    split_ifs
    · rw [neg_sub_neg, abs_sub_comm]
    · rfl
  height_reflect z := by simp [coordReflect]
  height_adjacent u v h := h.coord_le i
  fixed z hz := by
    funext k
    simp only [coordReflect]
    split_ifs with hk
    · rw [hk, hz, neg_zero]
    · rfl

theorem isBondMirror_coord (i : Fin 3) :
    IsBondMirror (fun z => coordReflect i z + Pi.single i 1) (fun z => z i) 1 where
  involutive z := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [coordReflect]
    · simp [coordReflect, hk]
  adjacent := adjacent_congr (Equiv.refl _) fun u v k => by
    simp only [coordReflect, Equiv.refl_apply, Pi.add_apply, add_sub_add_right_eq_sub]
    split_ifs
    · rw [neg_sub_neg, abs_sub_comm]
    · rfl
  height_reflect z := by
    simp only [coordReflect, Pi.add_apply, Pi.single_eq_same, ite_true]
    ring
  crossing u v hu hv h := by
    have h1 := (abs_le.mp (h.coord_le i)).2
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [coordReflect, Pi.add_apply, Pi.single_eq_same, ite_true]
      omega
    · simp only [coordReflect, Pi.add_apply, Pi.single_eq_of_ne hk, hk, ite_false, add_zero]
      exact (h.eq_of_ne (Ne.symm hk) (by omega)).symm

theorem abs_swapNegReflect_sub {i j : Fin 3} (hij : i ≠ j) (u v : Site) (k : Fin 3) :
    |swapNegReflect i j u k - swapNegReflect i j v k|
      = |u (Equiv.swap i j k) - v (Equiv.swap i j k)| := by
  by_cases hk : k = i
  · subst hk
    simp only [swapNegReflect, ite_true, Equiv.swap_apply_left]
    rw [neg_sub_neg, abs_sub_comm]
  · by_cases hk' : k = j
    · subst hk'
      simp only [swapNegReflect, hij.symm, ite_true, ite_false, Equiv.swap_apply_right]
      rw [neg_sub_neg, abs_sub_comm]
    · simp only [swapNegReflect, hk, hk', ite_false, Equiv.swap_apply_of_ne_of_ne hk hk']

theorem isSiteMirror_swapNeg {i j : Fin 3} (hij : i ≠ j) :
    IsSiteMirror (swapNegReflect i j) (fun z => z i + z j) 0 where
  involutive z := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [swapNegReflect, hij.symm]
    · by_cases hk' : k = j
      · subst hk'; simp [swapNegReflect, hij.symm]
      · simp [swapNegReflect, hk, hk']
  adjacent := adjacent_congr (Equiv.swap i j) (abs_swapNegReflect_sub hij)
  height_reflect z := by
    simp only [swapNegReflect, hij.symm, ite_true, ite_false]
    ring
  height_adjacent u v h := by
    have h1 := h.pair_le hij
    have h2 := abs_add_le (u i - v i) (u j - v j)
    rw [show u i + u j - (v i + v j) = u i - v i + (u j - v j) by ring]
    exact h2.trans h1
  fixed z hz := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [swapNegReflect, ite_true]
      omega
    · by_cases hk' : k = j
      · subst hk'
        simp only [swapNegReflect, hij.symm, ite_true, ite_false]
        omega
      · simp only [swapNegReflect, hk, hk', ite_false]

theorem isSiteMirror_swapNeg_add {i j : Fin 3} (hij : i ≠ j) :
    IsSiteMirror (fun z => swapNegReflect i j z + (Pi.single i 1 + Pi.single j 1))
      (fun z => z i + z j) 1 where
  involutive z := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [swapNegReflect, hij, hij.symm]
    · by_cases hk' : k = j
      · subst hk'; simp [swapNegReflect, hij, hij.symm]
      · simp [swapNegReflect, hk, hk']
  adjacent := adjacent_congr (Equiv.swap i j) fun u v k => by
    simp only [Pi.add_apply, add_sub_add_right_eq_sub]
    exact abs_swapNegReflect_sub hij u v k
  height_reflect z := by
    simp only [swapNegReflect, Pi.add_apply, hij.symm, ite_true, ite_false, Pi.single_eq_same,
      Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm]
    ring
  height_adjacent := (isSiteMirror_swapNeg hij).height_adjacent
  fixed z hz := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [swapNegReflect, Pi.add_apply, ite_true, Pi.single_eq_same, Pi.single_eq_of_ne hij]
      omega
    · by_cases hk' : k = j
      · subst hk'
        simp only [swapNegReflect, Pi.add_apply, hij.symm, ite_true, ite_false, Pi.single_eq_same,
          Pi.single_eq_of_ne hij.symm]
        omega
      · simp [swapNegReflect, hk, hk']

section Directions

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- The direction `e_i`. -/
theorem isShiftReflection_coord (h : ℝ) (i : Fin 3) :
    IsShiftReflection β h (coordReflect i) (Pi.single i 1) {z | 0 ≤ z i} := by
  have hadd : ∀ z, coordReflect i (z + Pi.single i 1) = coordReflect i z - Pi.single i 1 :=
    fun z => by
      funext k
      by_cases hk : k = i
      · subst hk
        simp only [coordReflect, Pi.add_apply, Pi.sub_apply, ite_true, Pi.single_eq_same]
        ring
      · simp [coordReflect, hk]
  have hmem : ∀ z ∈ {z : Site | 0 ≤ z i}, z + Pi.single i 1 ∈ {z : Site | 1 ≤ z i} := fun z hz => by
    have h1 : 0 ≤ z i := hz
    change 1 ≤ (z + Pi.single i 1 : Site) i
    rw [Pi.add_apply, Pi.single_eq_same]
    omega
  refine ⟨(isSiteMirror_coord i).involutive, (isSiteMirror_coord i).adjacent, hadd,
    fun z hz => ?_,
    fun F hF hc => (isSiteMirror_coord i).stateExpect_nonneg hβ hplus h hF hc, fun F hF hc => ?_⟩
  · have h1 := hmem z hz
    simp only [Set.mem_ofPred_eq] at h1 ⊢
    omega
  rw [stateExpect_shift_eq β h hadd]
  exact (isBondMirror_coord i).stateExpect_nonneg hβ hplus h (DependsOn.shift hF _ hmem)
    (hc.comp (continuous_relabel (· + Pi.single i 1)))

/-- The direction `e_i + e_j`. -/
theorem isShiftReflection_add (h : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    IsShiftReflection β h (swapNegReflect i j) (Pi.single i 1 + Pi.single j 1)
      {z | 0 ≤ z i + z j} := by
  have hadd : ∀ z, swapNegReflect i j (z + (Pi.single i 1 + Pi.single j 1))
      = swapNegReflect i j z - (Pi.single i 1 + Pi.single j 1) := fun z => by
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [swapNegReflect, Pi.add_apply, Pi.sub_apply, ite_true, Pi.single_eq_same,
        Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm]
      ring
    · by_cases hk' : k = j
      · subst hk'
        simp only [swapNegReflect, Pi.add_apply, Pi.sub_apply, hij.symm, ite_true, ite_false,
          Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm]
        ring
      · simp [swapNegReflect, hk, hk']
  have hmem : ∀ z ∈ {z : Site | 0 ≤ z i + z j},
      z + (Pi.single i 1 + Pi.single j 1) ∈ {z : Site | 1 ≤ z i + z j} := fun z hz => by
    have h1 : 0 ≤ z i + z j := hz
    change 1 ≤ (z + (Pi.single i 1 + Pi.single j 1) : Site) i
      + (z + (Pi.single i 1 + Pi.single j 1) : Site) j
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij,
      Pi.single_eq_of_ne hij.symm]
    omega
  refine ⟨(isSiteMirror_swapNeg hij).involutive, (isSiteMirror_swapNeg hij).adjacent, hadd,
    fun z hz => ?_,
    fun F hF hc => (isSiteMirror_swapNeg hij).stateExpect_nonneg hβ hplus h hF hc,
    fun F hF hc => ?_⟩
  · have h1 := hmem z hz
    simp only [Set.mem_ofPred_eq] at h1 ⊢
    omega
  rw [stateExpect_shift_eq β h hadd]
  exact (isSiteMirror_swapNeg_add hij).stateExpect_nonneg hβ hplus h (DependsOn.shift hF _ hmem)
    (hc.comp (continuous_relabel (· + (Pi.single i 1 + Pi.single j 1))))

/-! ### The first coordinate in the notation of the transfer direction -/

omit hβ hplus in
theorem OnRight.dependsOn {K : (Site → Bool) → ℝ} (hK : OnRight K) : DependsOn K {z | 0 ≤ z 0} :=
  fun σ τ h => hK σ τ fun z hz => h z (show 0 ≤ z 0 from hz.le)

omit hβ hplus in
theorem shiftForm_mirror (h : ℝ) (F G : (Site → Bool) → ℝ) (n : ℕ) :
    shiftForm β h mirror (Pi.single 0 1) F G n
      = stateExpect β (constField h) fun σ => F (fun z => σ (mirror z)) * G (timeStep n σ) := by
  have h1 : n • (Pi.single 0 1 : Site) = axisPoint n := by
    funext k
    by_cases hk : k = 0
    · subst hk; simp [axisPoint]
    · simp [axisPoint, hk]
  simp only [shiftForm, h1]
  rfl

omit hβ hplus in
theorem shiftForm_mirror_self (h : ℝ) (F : (Site → Bool) → ℝ) :
    shiftForm β h mirror (Pi.single 0 1) F F = mirrorForm β h F :=
  funext fun n => shiftForm_mirror h F F n

/-- `(F, F)_n` does not increase in `n`. -/
theorem mirrorForm_antitone (h : ℝ) {F : (Site → Bool) → ℝ} (hF : OnRight F) (hFc : Continuous F) :
    Antitone (mirrorForm β h F) := by
  rw [← shiftForm_mirror_self]
  exact (isShiftReflection_coord hβ hplus h 0).shiftForm_antitone hβ hplus hF.dependsOn hFc

end Directions

end IsingMag
