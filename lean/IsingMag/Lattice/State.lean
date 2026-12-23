-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Exterior
public import IsingMag.Lattice.Griffiths

/-!
# The infinite-volume state

At zero field the correlations of growing free cubes increase, so they converge, and the limit is
invariant under translations.  When the mean of a central spin with plus boundary tends to zero, the
magnetization exists at every constant field, does not depend on the boundary condition, and is a
continuous monotone function of the field.
-/

@[expose] public section

open Filter Topology Finset

namespace IsingMag

/-! ### Correlations of free boxes -/

/-- The correlation of the spins at the sites `z i` in the free box `Λ` at zero field. -/
noncomputable def boxCorr (β : ℝ) (Λ : Finset Site) {k : ℕ} (z : Fin k → Site) : ℝ :=
  boxExpect β Λ 0 fun σ => ∏ i, spin (σ (z i))

theorem mem_cube {y : Site} {n : ℕ} : y ∈ cube n ↔ ∀ i, |y i| ≤ n := by
  simp [cube, abs_le]

theorem cube_mono {m n : ℕ} (h : m ≤ n) : cube m ⊆ cube n := fun y hy =>
  mem_cube.mpr fun i => (mem_cube.mp hy i).trans (by exact_mod_cast h)

theorem boxCorr_of_mem (β : ℝ) (Λ : Finset Site) {k : ℕ} (z : Fin k → Site) (hz : ∀ i, z i ∈ Λ) :
    boxCorr β Λ z = gibbsMean (fun u v : Λ => coupling β u v) (fun _ => 0)
      (spinProd (∑ i, Pi.single (⟨z i, hz i⟩ : Λ) 1)) := by
  rw [boxCorr, boxExpect]
  congr 1
  funext σ
  rw [← prod_spin_eq_spinProd fun i => (⟨z i, hz i⟩ : Λ)]
  exact Finset.prod_congr rfl fun i _ => by rw [extend, dif_pos (hz i)]

theorem boxCorr_nonneg {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) {k : ℕ} (z : Fin k → Site)
    (hz : ∀ i, z i ∈ Λ) : 0 ≤ boxCorr β Λ z := by
  rw [boxCorr_of_mem β Λ z hz]
  exact gibbsMean_spinProd_nonneg _ (fun u v => coupling_nonneg hβ _ _) _ (fun _ => le_rfl) _

theorem abs_boxCorr_le_one (β : ℝ) (Λ : Finset Site) {k : ℕ} (z : Fin k → Site) :
    |boxCorr β Λ z| ≤ 1 := by
  refine abs_gibbsMean_le _ _ _ 1 fun σ => ?_
  simp [Finset.abs_prod, abs_spin]

/-- Free correlations do not decrease when the box grows. -/
theorem boxCorr_mono {β : ℝ} (hβ : 0 ≤ β) {Λ Λ' : Finset Site} (hΛ : Λ ⊆ Λ') {k : ℕ}
    (z : Fin k → Site) (hz : ∀ i, z i ∈ Λ) : boxCorr β Λ z ≤ boxCorr β Λ' z := by
  let p : Λ' → Prop := fun v => (v : Site) ∈ Λ
  let cut : Λ' → Λ' → ℝ := fun u v => if p u ∧ p v then coupling β u v else 0
  have hcut0 : ∀ u v, 0 ≤ cut u v := fun u v => by
    simp only [cut]; split_ifs
    · exact coupling_nonneg hβ _ _
    · exact le_rfl
  have hcutle : ∀ u v, cut u v ≤ coupling β u v := fun u v => by
    simp only [cut]; split_ifs
    · exact le_rfl
    · exact coupling_nonneg hβ _ _
  have hcutsymm : ∀ u v, cut u v = cut v u := fun u v => by
    simp only [cut, and_comm (a := p u), coupling_comm β u v]
  let F : ({v // p v} → Bool) → ℝ := fun ξ => ∏ i, spin (ξ ⟨⟨z i, hΛ (hz i)⟩, hz i⟩)
  let e : {v : Λ' // p v} ≃ Λ :=
    { toFun := fun v => ⟨v.1.1, v.2⟩
      invFun := fun w => ⟨⟨w.1, hΛ w.2⟩, w.2⟩
      left_inv := fun v => rfl
      right_inv := fun w => rfl }
  have hinside : ∀ η, inducedField p cut (fun _ => 0) η = fun _ => 0 := by
    intro η
    funext u
    rw [inducedField, zero_add]
    exact Finset.sum_eq_zero fun v _ => by simp only [cut, v.2, and_false, if_false, zero_mul]
  have hsmall : gibbsMean (fun u v : {v // p v} => cut u v) (fun _ => 0) F = boxCorr β Λ z := by
    rw [boxCorr_of_mem β Λ z hz, ← gibbsMean_relabel e _ _ (fun _ => 0) _
      (fun u v => ?_) (fun _ => rfl)]
    · congr 1
      funext σ
      rw [← prod_spin_eq_spinProd]
      rfl
    · simp only [cut, u.2, v.2, and_self, if_true]
      rfl
  calc boxCorr β Λ z ≤ gibbsMean cut (fun _ => 0) (fun σ => F fun v => σ v) :=
        le_gibbsMean_of_conditional p cut hcutsymm (fun _ => 0) F _ fun η => by
          rw [hinside, hsmall]
    _ = gibbsMean cut (fun _ => 0) (spinProd (∑ i, Pi.single (⟨z i, hΛ (hz i)⟩ : Λ') 1)) := by
        congr 1
        funext σ
        exact prod_spin_eq_spinProd (fun i => (⟨z i, hΛ (hz i)⟩ : Λ')) σ
    _ ≤ boxCorr β Λ' z := by
        rw [boxCorr_of_mem β Λ' z fun i => hΛ (hz i)]
        exact gibbsMean_spinProd_mono _ _ hcut0 hcutle _ _ (fun _ => le_rfl) (fun _ => le_rfl) _

/-- Every finite list of sites lies in all large cubes. -/
theorem exists_cube {k : ℕ} (z : Fin k → Site) : ∃ N : ℕ, ∀ n, N ≤ n → ∀ i, z i ∈ cube n := by
  refine ⟨∑ i, ∑ j, (z i j).natAbs, fun n hn i => mem_cube.mpr fun j => ?_⟩
  have h1 : (z i j).natAbs ≤ ∑ j, (z i j).natAbs :=
    Finset.single_le_sum (f := fun j => (z i j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have h2 : ∑ j, (z i j).natAbs ≤ ∑ i, ∑ j, (z i j).natAbs :=
    Finset.single_le_sum (f := fun i => ∑ j, (z i j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (h1.trans h2).trans hn

/-- The correlations of the free cubes converge to `stateCorr`. -/
theorem tendsto_boxCorr {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (z : Fin k → Site) :
    Tendsto (fun n => boxCorr β (cube n) z) atTop (𝓝 (stateCorr β k z)) := by
  obtain ⟨N, hN⟩ := exists_cube z
  have hmono : Monotone fun n => boxCorr β (cube (n + N)) z := fun m n hmn =>
    boxCorr_mono hβ (cube_mono (by omega)) z (hN _ (by omega))
  have hbdd : BddAbove (Set.range fun n => boxCorr β (cube (n + N)) z) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (abs_le.mp (abs_boxCorr_le_one β _ z)).2⟩
  have hlim := (tendsto_add_atTop_iff_nat (f := fun n => boxCorr β (cube n) z) N).mp
    (tendsto_atTop_ciSup hmono hbdd)
  have : stateCorr β k z = ⨆ n, boxCorr β (cube (n + N)) z := hlim.limUnder_eq
  rwa [this]

theorem stateCorr_nonneg {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (z : Fin k → Site) :
    0 ≤ stateCorr β k z := by
  obtain ⟨N, hN⟩ := exists_cube z
  exact ge_of_tendsto (tendsto_boxCorr hβ z)
    ((eventually_ge_atTop N).mono fun n hn => boxCorr_nonneg hβ _ z (hN n hn))

theorem abs_stateCorr_le_one {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (z : Fin k → Site) :
    |stateCorr β k z| ≤ 1 :=
  le_of_tendsto (tendsto_boxCorr hβ z).abs (Eventually.of_forall fun _ => abs_boxCorr_le_one β _ z)

theorem boxCorr_le_stateCorr {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (z : Fin k → Site) {n : ℕ}
    (hz : ∀ i, z i ∈ cube n) : boxCorr β (cube n) z ≤ stateCorr β k z :=
  ge_of_tendsto (tendsto_boxCorr hβ z)
    ((eventually_ge_atTop n).mono fun _ hm => boxCorr_mono hβ (cube_mono hm) z hz)

/-- Translating the box and the sites does not change a correlation. -/
theorem boxCorr_translate (β : ℝ) {Λ Λ' : Finset Site} (a : Site)
    (h : ∀ y, y ∈ Λ' ↔ y - a ∈ Λ) {k : ℕ} (z : Fin k → Site) (hz : ∀ i, z i ∈ Λ) :
    boxCorr β Λ' (fun i => z i + a) = boxCorr β Λ z := by
  have hz' : ∀ i, z i + a ∈ Λ' := fun i => (h _).mpr (by rw [add_sub_cancel_right]; exact hz i)
  let e : Λ' ≃ Λ :=
    { toFun := fun v => ⟨v.1 - a, (h _).mp v.2⟩
      invFun := fun w => ⟨w.1 + a, (h _).mpr (by rw [add_sub_cancel_right]; exact w.2)⟩
      left_inv := fun v => by apply Subtype.ext; simp
      right_inv := fun w => by apply Subtype.ext; simp }
  rw [boxCorr_of_mem β Λ' _ hz', boxCorr_of_mem β Λ z hz,
    ← gibbsMean_relabel e _ _ (fun _ => 0) _ (fun u v => ?_) (fun _ => rfl)]
  · congr 1
    funext σ
    rw [← prod_spin_eq_spinProd, ← prod_spin_eq_spinProd]
    rfl
  · change coupling β _ _ = coupling β ((u : Site) - a) ((v : Site) - a)
    simp only [coupling, adjacent_sub]

theorem stateCorr_le_translate {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (z : Fin k → Site) (a : Site) :
    stateCorr β k z ≤ stateCorr β k fun i => z i + a := by
  obtain ⟨N, hN⟩ := exists_cube z
  obtain ⟨m, hm⟩ := exists_cube fun _ : Fin 1 => a
  have ha : ∀ i, |a i| ≤ m := mem_cube.mp (hm m le_rfl 0)
  refine le_of_tendsto (tendsto_boxCorr hβ z) ((eventually_ge_atTop N).mono fun n hn => ?_)
  let moved : Finset Site := (cube n).image (· + a)
  have hmoved : ∀ y, y ∈ moved ↔ y - a ∈ cube n := fun y => by
    simp only [moved, mem_image]
    exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun h => ⟨y - a, h, by simp⟩⟩
  have hsub : moved ⊆ cube (n + m) := fun y hy => mem_cube.mpr fun i => by
    have h1 := mem_cube.mp ((hmoved y).mp hy) i
    rw [Pi.sub_apply] at h1
    have h2 := abs_add_le (y i - a i) (a i)
    rw [sub_add_cancel] at h2
    push_cast
    linarith [ha i]
  have hmem : ∀ i, z i + a ∈ moved := fun i => (hmoved _).mpr (by simpa using hN n hn i)
  rw [← boxCorr_translate β a hmoved z (hN n hn)]
  exact (boxCorr_mono hβ hsub _ hmem).trans (boxCorr_le_stateCorr hβ _ fun i => hsub (hmem i))

/-- The zero-field correlations are invariant under translations. -/
theorem stateCorr_translate {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (z : Fin k → Site) (a : Site) :
    stateCorr β k (fun i => z i + a) = stateCorr β k z := by
  refine le_antisymm ?_ (stateCorr_le_translate hβ z a)
  have h := stateCorr_le_translate hβ (fun i => z i + a) (-a)
  simpa only [add_neg_cancel_right] using h

/-! ### The magnetization -/

/-- The mean of a spin in infinite volume at the constant field `h`. -/
noncomputable def magnetization (β h : ℝ) : ℝ :=
  limUnder atTop fun n => boxMean β (cube n) (fun _ => h) 0

theorem openCube_subset_cube {r n : ℕ} (h : r ≤ n) : openCube 0 r ⊆ cube n := fun y hy =>
  mem_cube.mpr fun i => by
    have h1 := mem_openCube.mp hy i
    have h2 : (r : ℤ) ≤ n := by exact_mod_cast h
    rw [Pi.zero_apply] at h1
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]

/-- Spins outside a cube exert no field on the sites in its interior. -/
theorem boundaryField_interior (β : ℝ) {r n : ℕ} (h : r ≤ n) (τ : Site → ℝ) {y : Site}
    (hy : y ∈ openCube 0 r) : boundaryField β (cube n) τ y = 0 := by
  have hempty : neighbours y \ cube n = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    intro u hu
    refine mem_cube.mpr fun i => ?_
    have h1 := mem_openCube.mp hy i
    have h2 : (r : ℤ) ≤ n := by exact_mod_cast h
    have h3 : |y i - u i| ≤ 1 := by
      have hadj : ∑ j, |y j - u j| = 1 := mem_neighbours.mp hu
      rw [← hadj]
      exact Finset.single_le_sum (f := fun j => |y j - u j|) (fun j _ => abs_nonneg _) (mem_univ i)
    rw [Pi.zero_apply] at h1
    rw [abs_le] at h3 ⊢
    constructor <;> omega
  rw [boundaryField, hempty, Finset.sum_empty, mul_zero]

variable {β : ℝ}

theorem tendsto_free_magnetization (hDSS : DingSongSunComparison) (hβ : 0 ≤ β)
    (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (h : ℝ) :
    Tendsto (fun n => boxMean β (cube n) (fun _ => h) 0) atTop (𝓝 (magnetization β h)) := by
  have hcauchy : CauchySeq fun n => boxMean β (cube n) (fun _ => h) 0 := by
    refine cauchySeq_of_le_tendsto_0 (fun r => 2 * plusMean β r) (fun n m r hn hm => ?_)
      (by simpa using hplus.const_mul 2)
    exact abs_boxMean_sub_boxMean_le hDSS hβ r (openCube_subset_cube hn) (openCube_subset_cube hm)
      _ _ fun _ _ => rfl
  exact hcauchy.tendsto_limUnder

/-- The mean of a spin whose field is `h` within distance `r` is within `2 p_r` of the
magnetization at `h`. -/
theorem abs_boxMean_sub_magnetization_le (hDSS : DingSongSunComparison) (hβ : 0 ≤ β)
    (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (h : ℝ) {Λ : Finset Site} {x : Site} (r : ℕ)
    (hΛ : openCube x r ⊆ Λ) (g : Site → ℝ) (hg : ∀ y ∈ openCube 0 r, g (x + y) = h) :
    |boxMean β Λ g x - magnetization β h| ≤ 2 * plusMean β r := by
  have hlim := ((tendsto_free_magnetization hDSS hβ hplus h).const_sub (boxMean β Λ g x)).abs
  refine le_of_tendsto hlim ((eventually_ge_atTop r).mono fun n hn => ?_)
  exact abs_boxMean_sub_boxMean_le hDSS hβ r hΛ (openCube_subset_cube hn) g _ hg

/-- The magnetization does not depend on the boundary condition. -/
theorem tendsto_magnetization (hDSS : DingSongSunComparison) (hβ : 0 ≤ β)
    (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (h : ℝ) (τ : ℕ → Site → ℝ) :
    Tendsto (fun n => boxMean β (cube n) (fun x => h + boundaryField β (cube n) (τ n) x) 0) atTop
      (𝓝 (magnetization β h)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (by simpa using hplus.const_mul 2)
  refine abs_boxMean_sub_magnetization_le hDSS hβ hplus h n (openCube_subset_cube le_rfl) _
    fun y hy => ?_
  rw [zero_add, boundaryField_interior β le_rfl (τ n) hy, add_zero]

theorem boxMean_mono (hβ : 0 ≤ β) (Λ : Finset Site) {g k : Site → ℝ} (hgk : ∀ y ∈ Λ, g y ≤ k y)
    {x : Site} (hx : x ∈ Λ) : boxMean β Λ g x ≤ boxMean β Λ k x := by
  rw [boxMean_of_mem β g hx, boxMean_of_mem β k hx]
  exact spinMean_mono (V := Λ) _ (fun u v => coupling_nonneg hβ _ _) (fun v => hgk v v.2) _

theorem zero_mem_cube (n : ℕ) : (0 : Site) ∈ cube n := mem_cube.mpr fun i => by simp

theorem magnetization_mono (hDSS : DingSongSunComparison) (hβ : 0 ≤ β)
    (hplus : Tendsto (plusMean β) atTop (𝓝 0)) : Monotone (magnetization β) := fun h h' hh =>
  le_of_tendsto_of_tendsto' (tendsto_free_magnetization hDSS hβ hplus h)
    (tendsto_free_magnetization hDSS hβ hplus h') fun n =>
      boxMean_mono hβ _ (fun _ _ => hh) (zero_mem_cube n)

theorem continuous_boxMean (β : ℝ) (Λ : Finset Site) (x : Site) :
    Continuous fun h : ℝ => boxMean β Λ (fun _ => h) x := by
  unfold boxMean boxExpect gibbsMean
  refine Continuous.div ?_ ?_ fun h => (partitionFn_pos _ _).ne'
  · unfold weight interaction; fun_prop
  · unfold partitionFn weight interaction; fun_prop

theorem continuous_magnetization (hDSS : DingSongSunComparison) (hβ : 0 ≤ β)
    (hplus : Tendsto (plusMean β) atTop (𝓝 0)) : Continuous (magnetization β) := by
  have hunif : TendstoUniformly (fun n h => boxMean β (cube n) (fun _ => h) 0) (magnetization β)
      atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hsmall : ∀ᶠ n in atTop, 2 * plusMean β n < ε :=
      (show Tendsto (fun n => 2 * plusMean β n) atTop (𝓝 0) by
        simpa using hplus.const_mul 2).eventually_lt_const hε
    filter_upwards [hsmall] with n hn h
    rw [dist_comm]
    exact (abs_boxMean_sub_magnetization_le hDSS hβ hplus h n (openCube_subset_cube le_rfl) _
      fun _ _ => rfl).trans_lt hn
  exact hunif.continuous (Frequently.of_forall fun n => continuous_boxMean β _ 0)

end IsingMag
