-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.DilationLimit
public import IsingMag.Units.OverlapCold
public import IsingMag.Units.ReadingPoly

/-!
# The vectors of a bounded far function

`ReturnFamily` collects what a failure of the return to a bond gives: functions `g i` of far spins, bounded by
`C₁`, that do not see a bond near the origin.  The means of `U · g i`, for a polynomial `U` in smears near the
point `a` in the unit `4 ρ i`, tend to the inner products of the vector of `U` with one vector `w a` of the
radial space.  If `w 0 = 0`, the family cannot exist.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

variable {Δ E : ℝ} {ι : Type}

/-- Functions of far spins, bounded and even, with mean zero, that are nonnegative on overlaps of a bond, small
on every bond near the origin, and not small on the unit ball of `L¹` of the cube of radius `ρ i`. -/
structure ReturnFamily (l : Filter ι) (β : ι → ℝ) (ρ : ι → ℕ) (C₁ : ℝ) (g : ι → (Site → Bool) → ℝ) : Prop where
  cold : ColdFamily l β fun i => (ρ i : ℝ)
  const_pos : 0 < C₁
  bound : ∀ᶠ i in l, ∀ σ, |g i σ| ≤ C₁
  loc : ∀ᶠ i in l, IsLocal (g i)
  far : ∀ᶠ i in l, DependsOn (g i) {y : Site | 40 * (ρ i : ℝ) ≤ ‖y‖}
  even : ∀ᶠ i in l, ∀ σ, g i (fun x => !σ x) = g i σ
  mean : ∀ᶠ i in l, couplingMean (coupling (β i)) (g i) = 0
  bond : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x x' : Site, Adjacent x x' → ‖x‖ ≤ 4 * (ρ i : ℝ) →
    (couplingMean (coupling (β i)) fun σ => bondSpin x x' σ * g i σ) ≤ ε * critNorm (ρ i)
  overlap : ∀ᶠ i in l, ∀ x x' : Site, Adjacent x x' → ‖x‖ ≤ 4 * (ρ i : ℝ) → ∀ f : (Site → Bool) → ℝ, (∀ ω, 0 ≤ f ω) →
    DependsOn f {y : Site | ‖y‖ ≤ 12 * (ρ i : ℝ)} →
      0 ≤ ∫ σ, f (fun v => σ 0 v == σ 1 v) * ((bondSpin x x' (σ 0) - bondSpin x x' (σ 1)) * (g i (σ 0) - g i (σ 1)))
        ∂pairLaw (β i)
  witness : ∀ᶠ i in l, ∃ F : (Site → Bool) → ℝ, DependsOn F (closedCube 0 (ρ i) : Set Site) ∧
    (couplingMean (coupling (β i)) fun σ => |F σ|) ≤ 1 ∧ 1 / 2 ≤ couplingMean (coupling (β i)) fun σ => F σ * g i σ

/-! ### Limits along an ultrafilter, and a representation of functionals -/

theorem exists_ultra_limit (𝒰 : Ultrafilter ι) {f : ι → ℝ} {M : ℝ} (hf : ∀ᶠ i in (𝒰 : Filter ι), |f i| ≤ M) :
    ∃ L : ℝ, |L| ≤ M ∧ Tendsto f 𝒰 (𝓝 L) := by
  have h1 : Icc (-M) M ∈ Ultrafilter.map f 𝒰 := by
    rw [Ultrafilter.mem_map]
    exact hf.mono fun i hi => abs_le.mp hi
  obtain ⟨L, hL, hle⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h1
  exact ⟨L, abs_le.mpr hL, hle⟩

/-- A functional bounded by the norm of a linear map is an inner product with this map. -/
theorem exists_riesz_of_bound {M H : Type*} [AddCommGroup M] [Module ℝ M] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : M →ₗ[ℝ] H) (Λ : M →ₗ[ℝ] ℝ) {K : ℝ}
    (hK : ∀ m, |Λ m| ≤ K * ‖T m‖) : ∃ w : H, ∀ m, Λ m = ⟪w, T m⟫_ℝ := by
  have hker : LinearMap.ker T ≤ LinearMap.ker Λ := fun m hm => by
    have h1 := hK m
    rw [LinearMap.mem_ker.mp hm, norm_zero, mul_zero] at h1
    exact LinearMap.mem_ker.mpr (abs_nonpos_iff.mp h1)
  let f₀ : LinearMap.range T →ₗ[ℝ] ℝ := ((LinearMap.ker T).liftQ Λ hker) ∘ₗ T.quotKerEquivRange.symm.toLinearMap
  have hf₀ : ∀ m, f₀ ⟨T m, LinearMap.mem_range_self T m⟩ = Λ m := fun m => by
    simp only [f₀, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearMap.quotKerEquivRange_symm_apply_image T m (LinearMap.mem_range_self T m)]
    exact (LinearMap.ker T).liftQ_apply Λ m
  let f : LinearMap.range T →L[ℝ] ℝ := f₀.mkContinuous K (by
    rintro ⟨y, m, rfl⟩
    rw [hf₀, Real.norm_eq_abs]
    exact hK m)
  obtain ⟨F, hF, -⟩ := exists_extension_norm_eq (LinearMap.range T) f
  refine ⟨(InnerProductSpace.toDual ℝ H).symm F, fun m => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply, ← hf₀ m]
  exact (hF ⟨T m, LinearMap.mem_range_self T m⟩).symm

/-! ### Shifts and norms -/

theorem couplingNorm_polyAt_shift {β : ℝ} (h0 : 0 ≤ β) {r : ℝ} (hr : 0 < r) (x : Site) (P : TestPoly) :
    couplingNorm (coupling β) (polyAt r x P) = couplingNorm (coupling β) (polyAt r 0 P) := by
  refine (sq_eq_sq₀ (couplingNorm_nonneg _ _) (couplingNorm_nonneg _ _)).mp ?_
  rw [couplingNorm_sq, couplingNorm_sq, couplingMean_shift h0 x (isLocal_sq (isLocal_polyAt hr x P))]
  simp only [polyAt_shift]

theorem couplingMean_polyAt_shift {β : ℝ} (h0 : 0 ≤ β) {r : ℝ} (hr : 0 < r) (x : Site) (P : TestPoly) :
    couplingMean (coupling β) (polyAt r x P) = couplingMean (coupling β) (polyAt r 0 P) := by
  rw [couplingMean_shift h0 x (isLocal_polyAt hr x P)]
  simp only [polyAt_shift]

theorem mem_closedCube_iff {x y : Site} {r : ℕ} : y ∈ closedCube x r ↔ dist y x ≤ r := by
  rw [closedCube, Fintype.mem_piFinset, dist_pi_le_iff (Nat.cast_nonneg r)]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc, Int.dist_eq, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ((x i - r : ℤ) : ℝ) ≤ y i := by exact_mod_cast h1
    have h4 : (y i : ℝ) ≤ ((x i + r : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at h3 h4
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor
    · have : ((x i - r : ℤ) : ℝ) ≤ y i := by push_cast; linarith
      exact_mod_cast this
    · have : (y i : ℝ) ≤ ((x i + r : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this

/-- A polynomial with tests in the unit ball is a function of the spins in a cube. -/
theorem dependsOn_toTest {r : ℕ} (hr : 1 ≤ r) (x : Site) {U : FieldPoly (Fin 1)} (hU : InRegion unitBall U) :
    DependsOn (polyAt r x (toTest U)) (closedCube x r : Set Site) := by
  classical
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : toTest U ∈ MvPolynomial.supported ℝ {f : CTest | ∀ y, (1 : ℝ) < ‖y‖ → f.1 y = 0} := by
    refine MvPolynomial.mem_supported.mpr fun f hf => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ (Finset.mem_coe.mp hf))
    intro y hy
    have h2 := MvPolynomial.mem_supported.mp hU hw
    refine image_eq_zero_of_notMem_tsupport (f := (w.2.1 : Space → ℝ)) fun h3 => ?_
    have h4 : ‖y‖ < 1 := h2 h3
    linarith
  refine (dependsOn_polyAt hr0 x h1).mono fun y hy => ?_
  rw [Finset.mem_coe, mem_closedCube_iff]
  have h2 : ‖scaled 1 (y - x)‖ ≤ 1 * r := hy
  linarith [dist_le_norm_scaled x y]

namespace ReturnFamily

variable {l : Filter ι} {β : ι → ℝ} {ρ : ι → ℕ} {C₁ : ℝ} {g : ι → (Site → Bool) → ℝ}

theorem cold_four (h : ReturnFamily l β ρ C₁ g) (hin : ThermalInputs Δ E) :
    ColdFamily l β fun i => ((4 * ρ i : ℕ) : ℝ) := by
  have h1 := h.cold.rescale hin (a := 4) (by norm_num)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h1

theorem radius_ge (h : ReturnFamily l β ρ C₁ g) (n : ℕ) : ∀ᶠ i in l, n ≤ ρ i :=
  (tendsto_natCast_atTop_iff.mp h.cold.scale).eventually_ge_atTop n

/-- The site next to the point `a` in the unit `4 ρ`. -/
noncomputable def siteAt (ρ : ℕ) (a : Space) : Site := latticePoint ((4 * ρ : ℕ) : ℝ) a

theorem norm_siteAt_le {ρ : ℕ} (hρ : 1 ≤ ρ) {a : Space} (ha : ‖a‖ ≤ 1 / 2) : ‖siteAt ρ a‖ ≤ 4 * (ρ : ℝ) := by
  have hr : (0 : ℝ) < ((4 * ρ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 4 * ρ)
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h1 := latticePoint_near hr a
  have h2 : ‖scaled ((4 * ρ : ℕ) : ℝ) (siteAt ρ a)‖ ≤ 1 / 2 + 2 / ((4 * ρ : ℕ) : ℝ) := by
    calc ‖scaled ((4 * ρ : ℕ) : ℝ) (siteAt ρ a)‖
        = ‖(scaled ((4 * ρ : ℕ) : ℝ) (siteAt ρ a) - a) + a‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by unfold siteAt; linarith)
  have h3 : ‖scaled 1 (siteAt ρ a)‖ = ((4 * ρ : ℕ) : ℝ) * ‖scaled ((4 * ρ : ℕ) : ℝ) (siteAt ρ a)‖ := by
    have h4 : scaled 1 (siteAt ρ a) = ((4 * ρ : ℕ) : ℝ) • scaled ((4 * ρ : ℕ) : ℝ) (siteAt ρ a) := by
      ext i
      simp only [scaled, div_one, PiLp.smul_apply, smul_eq_mul]
      field_simp
    rw [h4, norm_smul, Real.norm_of_nonneg hr.le]
  have h5 : ‖siteAt ρ a‖ ≤ ‖scaled 1 (siteAt ρ a)‖ := by
    have h6 := dist_le_norm_scaled 0 (siteAt ρ a)
    rwa [dist_zero_right, sub_zero] at h6
  have h6 : ((4 * ρ : ℕ) : ℝ) * (1 / 2 + 2 / ((4 * ρ : ℕ) : ℝ)) = 2 * ρ + 2 := by
    push_cast
    field_simp
    ring
  calc ‖siteAt ρ a‖ ≤ ((4 * ρ : ℕ) : ℝ) * (1 / 2 + 2 / ((4 * ρ : ℕ) : ℝ)) := by
        rw [h3] at h5
        exact h5.trans (mul_le_mul_of_nonneg_left h2 hr.le)
    _ = 2 * ρ + 2 := h6
    _ ≤ 4 * ρ := by linarith

/-- The mean of `U · g i`, for `U` near the point `a` in the unit `4 ρ i`. -/
noncomputable def value (β : ι → ℝ) (ρ : ι → ℕ) (g : ι → (Site → Bool) → ℝ) (a : Space) (U : FieldPoly (Fin 1))
    (i : ι) : ℝ :=
  couplingMean (coupling (β i)) fun σ => polyAt ((4 * ρ i : ℕ) : ℝ) (siteAt (ρ i) a) (toTest U) σ * g i σ

/-- What holds for all large `i`. -/
structure Good (β : ℝ) (ρ : ℕ) (C₁ : ℝ) (g : (Site → Bool) → ℝ) : Prop where
  nonneg : 0 ≤ β
  le : β ≤ criticalCoupling
  one_le : 1 ≤ ρ
  bound : ∀ σ, |g σ| ≤ C₁
  loc : IsLocal g
  far : DependsOn g {y : Site | 40 * (ρ : ℝ) ≤ ‖y‖}

theorem eventually_goodAt (h : ReturnFamily l β ρ C₁ g) : ∀ᶠ i in l, Good (β i) (ρ i) C₁ (g i) := by
  filter_upwards [h.cold.nonneg, h.cold.le, h.radius_ge 1, h.bound, h.loc, h.far] with i h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem Good.coupled {b : ℝ} {n : ℕ} {G : (Site → Bool) → ℝ} (h : Good b n C₁ G) :
    IsCoupling 0 criticalCoupling (coupling b) := isCoupling_coupling h.nonneg h.le

theorem Good.radius_pos {b : ℝ} {n : ℕ} {G : (Site → Bool) → ℝ} (h : Good b n C₁ G) :
    (0 : ℝ) < ((4 * n : ℕ) : ℝ) := by
  have := h.one_le
  exact_mod_cast (by omega : 0 < 4 * n)

theorem Good.norm_le {b : ℝ} {n : ℕ} {G : (Site → Bool) → ℝ} (h : Good b n C₁ G) (hC : 0 ≤ C₁) :
    couplingNorm (coupling b) G ≤ C₁ := couplingNorm_le_const h.loc hC h.bound

theorem Good.abs_mean_le {b : ℝ} {n : ℕ} {G : (Site → Bool) → ℝ} (h : Good b n C₁ G) (hC : 0 ≤ C₁)
    {f : (Site → Bool) → ℝ} (hf : IsLocal f) :
    |couplingMean (coupling b) fun σ => f σ * G σ| ≤ couplingNorm (coupling b) f * C₁ :=
  (abs_couplingMean_mul_le _ hf h.loc).trans (mul_le_mul_of_nonneg_left (h.norm_le hC) (couplingNorm_nonneg _ _))

theorem Good.abs_mean_le_one {b : ℝ} {n : ℕ} {G : (Site → Bool) → ℝ} (h : Good b n C₁ G)
    {f : (Site → Bool) → ℝ} (hf : IsLocal f) :
    |couplingMean (coupling b) fun σ => f σ * G σ| ≤ C₁ * couplingMean (coupling b) fun σ => |f σ| := by
  refine (abs_couplingMean_le _ _).trans ?_
  rw [← couplingMean_const_mul]
  refine couplingMean_mono _ ((hf.mul' h.loc).comp_real fun z => |z|) ((hf.comp_real fun z => |z|).const_mul' _)
    fun σ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h.bound σ) (abs_nonneg _)

/-- The norms of a polynomial about all sites are bounded along the family. -/
theorem exists_norm_bound (h : ReturnFamily l β ρ C₁ g) (hin : ThermalInputs Δ E) (P : TestPoly) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in l, ∀ x : Site, couplingNorm (coupling (β i)) (polyAt ((4 * ρ i : ℕ) : ℝ) x P) ≤ M := by
  obtain ⟨M, hM, hb⟩ := (((h.cold_four hin).near hin).limit.toScaledFamily.tame_polyAt hin.critical P).exists_norm_le
  refine ⟨M, hM, ?_⟩
  filter_upwards [hb, h.eventually_goodAt] with i hi hg x
  rw [couplingNorm_polyAt_shift hg.nonneg hg.radius_pos]
  exact hi

theorem exists_value_limit {𝒰 : Ultrafilter ι} (h : ReturnFamily (𝒰 : Filter ι) β ρ C₁ g) (hin : ThermalInputs Δ E)
    (a : Space) (U : FieldPoly (Fin 1)) : ∃ L : ℝ, Tendsto (value β ρ g a U) 𝒰 (𝓝 L) := by
  obtain ⟨M, hM, hb⟩ := h.exists_norm_bound hin (toTest U)
  obtain ⟨L, -, hL⟩ := exists_ultra_limit 𝒰 (f := value β ρ g a U) (M := M * C₁) (by
    filter_upwards [hb, h.eventually_goodAt] with i hi hg
    exact (hg.abs_mean_le h.const_pos.le (isLocal_polyAt hg.radius_pos _ _)).trans
      (mul_le_mul_of_nonneg_right (hi _) h.const_pos.le))
  exact ⟨L, hL⟩

/-- The mean of `f · g` through finitely many readings. -/
theorem Good.reading {b : ℝ} {n : ℕ} {G : (Site → Bool) → ℝ} (h : Good b n C₁ G) (hC : 0 ≤ C₁) {ε : ℝ}
    (hε : 0 ≤ ε) {m I : ℕ} {a c : Fin m → Fin 3 → ℝ} {p : Fin I → (Fin m → ℝ) → ℝ} {r : ℕ} {x : Site}
    (hr : r ≤ 4 * n) (hx : ‖x‖ ≤ 4 * (n : ℝ))
    (hread : ∀ (z : Site) (f g : (Site → Bool) → ℝ), DependsOn f (closedCube z r : Set Site) → IsLocal g →
      DependsOn g ((openCube z (2 * r) : Set Site)ᶜ) →
        |(couplingMean (coupling b) fun σ => f σ * g σ)
          - ∑ k, (couplingMean (coupling b) fun σ => f σ * readingAt a c p r z k σ)
            * (couplingMean (coupling b) fun σ => readingAt a c p r z k σ * g σ)
              / couplingMean (coupling b) (readingAt a c p r z k)|
          ≤ ε * (couplingMean (coupling b) fun σ => |f σ|) * couplingMean (coupling b) fun σ => |g σ|)
    {f : (Site → Bool) → ℝ} (hf : DependsOn f (closedCube x r : Set Site)) :
    |(couplingMean (coupling b) fun σ => f σ * G σ)
      - ∑ k, (couplingMean (coupling b) fun σ => f σ * readingAt a c p r x k σ)
        * ((couplingMean (coupling b) fun σ => readingAt a c p r x k σ * G σ)
          / couplingMean (coupling b) (readingAt a c p r x k))|
      ≤ ε * C₁ * couplingMean (coupling b) fun σ => |f σ| := by
  have h1 := hread x f G hf h.loc (h.far.mono fun y hy => by
    rw [Set.mem_compl_iff, Finset.mem_coe]
    intro h2
    have h3 : dist y x < 2 * r := by
      have h4 : y ∈ closedCube x (2 * r) := by
        rw [openCube, Fintype.mem_piFinset] at h2
        rw [closedCube, Fintype.mem_piFinset]
        intro i
        have h5 := Finset.mem_Ioo.mp (h2 i)
        exact Finset.mem_Icc.mpr ⟨h5.1.le, h5.2.le⟩
      have h5 := mem_closedCube_iff.mp h4
      refine lt_of_le_of_ne (by exact_mod_cast h5) fun h6 => ?_
      rw [openCube, Fintype.mem_piFinset] at h2
      have hr0 : (0 : ℝ) < 2 * r := by
        by_contra hno
        have h7 := Finset.mem_Ioo.mp (h2 0)
        have h8 : r = 0 := by
          have : (r : ℝ) ≤ 0 := by linarith
          exact_mod_cast le_antisymm this (Nat.cast_nonneg r)
        rw [h8] at h7
        simp only [mul_zero, Nat.cast_zero, sub_zero, add_zero] at h7
        omega
      refine absurd h6 (ne_of_lt ((dist_pi_lt_iff hr0).mpr fun i => ?_))
      have h7 := Finset.mem_Ioo.mp (h2 i)
      rw [Int.dist_eq, abs_lt]
      have h8 : ((x i - (2 * r : ℕ) : ℤ) : ℝ) < y i := by exact_mod_cast h7.1
      have h9 : (y i : ℝ) < ((x i + (2 * r : ℕ) : ℤ) : ℝ) := by exact_mod_cast h7.2
      push_cast at h8 h9
      constructor <;> linarith
    have h4 : 40 * (n : ℝ) ≤ ‖y‖ := hy
    have h5 : ‖y‖ ≤ dist y x + ‖x‖ := by
      rw [← dist_zero_right y, ← dist_zero_right x]
      exact dist_triangle _ _ _
    have h6 : (r : ℝ) ≤ 4 * n := by exact_mod_cast hr
    have h7 : (1 : ℝ) ≤ n := by exact_mod_cast h.one_le
    linarith)
  have h2 : (couplingMean (coupling b) fun σ => |G σ|) ≤ C₁ := by
    refine (couplingMean_mono _ (h.loc.comp_real fun z => |z|) (isLocal_const C₁) h.bound).trans ?_
    rw [couplingMean_const]
  simp only [mul_div_assoc] at h1
  refine h1.trans ?_
  have h3 : 0 ≤ couplingMean (coupling b) fun σ => |f σ| := couplingMean_nonneg _ fun _ => abs_nonneg _
  calc ε * (couplingMean (coupling b) fun σ => |f σ|) * (couplingMean (coupling b) fun σ => |G σ|)
      ≤ ε * (couplingMean (coupling b) fun σ => |f σ|) * C₁ := mul_le_mul_of_nonneg_left h2 (mul_nonneg hε h3)
    _ = _ := by ring

/-- The conditional means of `G` given the readings are bounded by `C₁`. -/
theorem Good.reading_value {b : ℝ} {n : ℕ} {G : (Site → Bool) → ℝ} (h : Good b n C₁ G) {m I : ℕ}
    {a c : Fin m → Fin 3 → ℝ} {p : Fin I → (Fin m → ℝ) → ℝ} (hp : IsReading a c p) {r : ℕ} {x : Site} {k : Fin I}
    (hloc : IsLocal (readingAt a c p r x k)) (hpos : 0 < couplingMean (coupling b) (readingAt a c p r x k)) :
    |(couplingMean (coupling b) fun σ => readingAt a c p r x k σ * G σ)
      / couplingMean (coupling b) (readingAt a c p r x k)| ≤ C₁ := by
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  refine (h.abs_mean_le_one hloc).trans (le_of_eq ?_)
  congr 2
  funext σ
  exact abs_of_pos (hp.pos k _)

end ReturnFamily

end IsingMag
