-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.OverlapPair
public import IsingMag.Lattice.CellIntegral

/-!
# Second moments of the lattice overlap

`radial_latticeOverlap R φ` is the overlap sum `R³ s_R⁻² ∑ φ(z / R) σ_z τ_z` of two independent critical
states `σ`, `τ`.  Its second moment converges to `c² ∬ φ(x) φ(y) |x - y| ^ (-4 Δ)`, and its mean with a
smeared spin of each copy converges to `c²` times the integral of `φ` against the product of the two
potentials.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ : ℝ}

/-! ### Step functions -/

/-- A continuous function with compact support that bounds all step functions of `f`. -/
theorem exists_cell_majorant {f : Space → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ χ : Space → ℝ, Continuous χ ∧ HasCompactSupport χ ∧ (∀ x, 0 ≤ χ x) ∧
      ∀ R : ℝ, 1 ≤ R → ∀ x, |f (rounded R x)| ≤ χ x := by
  obtain ⟨ρ, hρ⟩ := hs.isCompact.isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hf
  let b : ContDiffBump (0 : Space) := ⟨|ρ| + 2, |ρ| + 3, by positivity, by linarith⟩
  refine ⟨fun x => |M| * b x, continuous_const.mul b.continuous, b.hasCompactSupport.mul_left,
    fun x => mul_nonneg (abs_nonneg _) b.nonneg, fun R hR x => ?_⟩
  rcases eq_or_ne (f (rounded R x)) 0 with h | h
  · rw [h, abs_zero]
    exact mul_nonneg (abs_nonneg _) b.nonneg
  · have h1 : ‖rounded R x‖ ≤ ρ := hρ _ (subset_tsupport f h)
    have h2 := norm_rounded_sub_le (by linarith : 0 < R) x
    have h3 : 2 / R ≤ 2 := div_le_self zero_le_two hR
    have h4 : ‖x‖ ≤ |ρ| + 2 := by
      have h5 := norm_le_norm_add_norm_sub' x (rounded R x)
      rw [norm_sub_rev] at h5
      linarith [le_abs_self ρ]
    have h6 : b x = 1 := b.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff])
    change |f (rounded R x)| ≤ |M| * b x
    rw [h6, mul_one, ← Real.norm_eq_abs]
    exact (hM _).trans (le_abs_self M)

theorem measurable_scaledPair (R : ℝ) (x : Space) : Measurable (scaledPair R x) :=
  (Measurable.of_discrete (f := fun z : Site => bScale criticalScale R ^ 2
    * criticalCorr 2 ![latticePoint R x, z])).comp (measurable_latticePoint R)

/-- The integral of a step function against a power of the scaled pair function. -/
noncomputable def cellPot (R : ℝ) (j : ℕ) (f : Space → ℝ) (x : Space) : ℝ :=
  ∫ y, f (rounded R y) * scaledPair R x y ^ j

theorem measurable_cellPot (R : ℝ) (j : ℕ) (f : Space → ℝ) : Measurable (cellPot R j f) :=
  (Measurable.of_discrete (f := fun z : Site => ∫ y, f (rounded R y) * (bScale criticalScale R ^ 2
    * criticalCorr 2 ![z, latticePoint R y]) ^ j)).comp (measurable_latticePoint R)

theorem kernel_pow (x y : Space) (q : ℝ) (j : ℕ) :
    (‖x - y‖ ^ (-q)) ^ j = ‖x - y‖ ^ (-((j : ℝ) * q)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

/-- The potentials of step functions converge, and they are bounded by a continuous function. -/
theorem cellPot_limit (hin : CriticalInputs Δ) {c : ℝ}
    (hc : ∀ f g : 𝓢(Space, ℝ), Tendsto (fun R => latticeMoment criticalCorr R ![⇑f, ⇑g]) atTop
      (𝓝 (c * ∫ x : Space × Space, f x.1 * g x.2 * ‖x.1 - x.2‖ ^ (-(2 * Δ)))))
    {f : Space → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) {j : ℕ} (hj : j ≤ 2) :
    (∀ x, Tendsto (fun R => cellPot R j f x) atTop
      (𝓝 (c ^ j * powerPot ((j : ℝ) * (2 * Δ)) f x))) ∧
    ∃ B : Space → ℝ, Continuous B ∧ ∀ R : ℝ, 1 ≤ R → ∀ x, |cellPot R j f x| ≤ B x := by
  obtain ⟨q, C, hq0, hq1, hC, hle⟩ := exists_scaledPair_le hin
  obtain ⟨χ, hχ, hχs, hχ0, hχle⟩ := exists_cell_majorant hf hs
  have hjq : (j : ℝ) * q < 3 := by
    have h1 : (j : ℝ) ≤ 2 := by exact_mod_cast hj
    nlinarith
  set A : ℝ := C ^ j * 2 ^ (j - 1) with hA
  have hA0 : 0 < A := by positivity
  -- the integrable majorant
  have hmaj : ∀ x, Integrable fun y => A * (χ y + χ y * ‖x - y‖ ^ (-((j : ℝ) * q))) := fun x =>
    ((hχ.integrable_of_hasCompactSupport hχs).add (integrable_mul_kernel hjq hχ hχs x)).const_mul A
  have hbound : ∀ x, ∀ R : ℝ, 1 ≤ R → ∀ᵐ y, ‖f (rounded R y) * scaledPair R x y ^ j‖
      ≤ A * (χ y + χ y * ‖x - y‖ ^ (-((j : ℝ) * q))) := by
    intro x R hR
    filter_upwards [ae_ne_point x] with y hy
    have h1 := hle R hR x y hy.symm
    have h2 := scaledPair_nonneg R x y
    have h3 : scaledPair R x y ^ j ≤ A * (1 + ‖x - y‖ ^ (-((j : ℝ) * q))) := by
      refine (pow_le_pow_left₀ h2 h1 j).trans ?_
      rw [mul_pow, hA, mul_assoc, ← kernel_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h4 := add_pow_le zero_le_one (kernel_nonneg x y q) j
      rwa [one_pow] at h4
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg h2 j)]
    calc |f (rounded R y)| * scaledPair R x y ^ j
        ≤ χ y * (A * (1 + ‖x - y‖ ^ (-((j : ℝ) * q)))) :=
          mul_le_mul (hχle R hR y) h3 (pow_nonneg h2 j) (hχ0 y)
      _ = _ := by ring
  refine ⟨fun x => ?_, fun x => A * ((∫ y, χ y) + powerPot ((j : ℝ) * q) χ x),
    continuous_const.mul (continuous_const.add (continuous_powerPot hjq hχ hχs)), fun R hR x => ?_⟩
  · have hval : c ^ j * powerPot ((j : ℝ) * (2 * Δ)) f x
        = ∫ y, f y * (c * ‖x - y‖ ^ (-(2 * Δ))) ^ j := by
      rw [powerPot, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      change c ^ j * (f y * ‖x - y‖ ^ (-((j : ℝ) * (2 * Δ))))
        = f y * (c * ‖x - y‖ ^ (-(2 * Δ))) ^ j
      rw [mul_pow, kernel_pow]
      ring
    rw [hval]
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun R => ?_) ((eventually_ge_atTop 1).mono fun R hR => hbound x R hR)
      (hmaj x) ((ae_ne_point x).mono fun y hy => ?_)
    · exact ((hf.measurable.comp (rounded_measurable R)).mul
        ((measurable_scaledPair R x).pow_const j)).aestronglyMeasurable
    · exact ((hf.tendsto y).comp (tendsto_rounded y)).mul
        ((tendsto_scaledPair hin hc hy.symm).pow j)
  · refine (norm_integral_le_of_norm_le (hmaj x) (hbound x R hR)).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add (hχ.integrable_of_hasCompactSupport hχs)
      (integrable_mul_kernel hjq hχ hχs x)]
    rfl

/-- Integrals of step functions against convergent functions converge. -/
theorem tendsto_cell_integral {φ : Space → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    {H : ℝ → Space → ℝ} {H₀ B : Space → ℝ} (hmeas : ∀ R, Measurable (H R)) (hB : Continuous B)
    (hle : ∀ R : ℝ, 1 ≤ R → ∀ x, |H R x| ≤ B x)
    (hlim : ∀ x, Tendsto (fun R => H R x) atTop (𝓝 (H₀ x))) :
    Tendsto (fun R => ∫ x, φ (rounded R x) * H R x) atTop (𝓝 (∫ x, φ x * H₀ x)) := by
  obtain ⟨χ, hχ, hχs, hχ0, hχle⟩ := exists_cell_majorant hφ hs
  refine tendsto_integral_filter_of_dominated_convergence (fun x => χ x * B x)
    (Eventually.of_forall fun R => ?_) ((eventually_ge_atTop 1).mono fun R hR =>
      Eventually.of_forall fun x => ?_)
    ((hχ.mul hB).integrable_of_hasCompactSupport hχs.mul_right) (Eventually.of_forall fun x => ?_)
  · exact ((hφ.measurable.comp (rounded_measurable R)).mul (hmeas R)).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hχle R hR x) (hle R hR x) (abs_nonneg _) (hχ0 x)
  · exact ((hφ.tendsto x).comp (tendsto_rounded x)).mul (hlim x)

/-- A lattice sum of a function with compact support as an integral of a step function. -/
theorem sum_testSites {φ : Space → ℝ} (hφ : HasCompactSupport φ) {R : ℝ} (hR : 0 < R) (G : Site → ℝ) :
    ∑ z ∈ testSites φ R, φ (scaled R z) * G z
      = R ^ 3 * ∫ x, φ (rounded R x) * G (latticePoint R x) := by
  have hzero : ∀ z ∉ testSites φ R, φ (scaled R z) * G z = 0 := fun z hz => by
    have h : φ (scaled R z) = 0 := by
      by_contra h
      exact hz ((mem_testSites hφ hR).mpr h)
    rw [h, zero_mul]
  have h := integral_comp_of_fibers (measurable_latticePoint R) (by positivity)
    (volume_latticePoint hR) (summable_of_ne_finset_zero hzero)
  rw [tsum_eq_sum hzero] at h
  simp only [rounded_eq]
  rw [h, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-! ### Two independent critical states -/

/-- The law of two independent critical spin configurations. -/
noncomputable def pairState : Measure (Fin 2 → Site → Bool) :=
  Measure.pi fun _ => (criticalState 0 : Measure (Site → Bool))

instance : IsProbabilityMeasure pairState := by unfold pairState; infer_instance

/-- The overlap sum `R³ s_R⁻² ∑ φ(z / R) σ_z τ_z`. -/
noncomputable def radial_latticeOverlap (R : ℝ) (φ : Space → ℝ) (σ : Fin 2 → Site → Bool) : ℝ :=
  ∑ z ∈ testSites φ R, R ^ 3 / criticalScale R ^ 2 * φ (scaled R z) * (spin (σ 0 z) * spin (σ 1 z))

theorem continuous_pair_spin (i : Fin 2) (z : Site) :
    Continuous fun σ : Fin 2 → Site → Bool => spin (σ i z) :=
  (continuous_spin_apply z).comp (continuous_apply i)

theorem continuous_latticeOverlap (R : ℝ) (φ : Space → ℝ) : Continuous (radial_latticeOverlap R φ) :=
  continuous_finsetSum _ fun z _ => continuous_const.mul
    ((continuous_pair_spin 0 z).mul (continuous_pair_spin 1 z))

theorem integrable_pairState {F : (Fin 2 → Site → Bool) → ℝ} (hF : Continuous F) :
    Integrable F pairState :=
  integrableOn_univ.mp (hF.continuousOn.integrableOn_compact isCompact_univ)

/-- The mean of a product of functions of the two copies factorizes. -/
theorem integral_two_copies {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (A B : X → ℝ) : ∫ ω : Fin 2 → X, A (ω 0) * B (ω 1) ∂(Measure.pi fun _ => μ)
      = (∫ x, A x ∂μ) * ∫ x, B x ∂μ := by
  have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : Fin 2 => μ)
    (![A, B] : Fin 2 → X → ℝ)
  rw [Fin.prod_univ_two] at h
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_)) h
  rw [Fin.prod_univ_two]
  rfl

theorem integral_spin_pair (hin : CriticalInputs Δ) (z w : Site) :
    ∫ σ, spin (σ z) * spin (σ w) ∂(criticalState 0 : Measure (Site → Bool))
      = criticalCorr 2 ![z, w] := by
  have h := integral_prod_spin criticalCoupling_nonneg hin.basic.1 ![z, w]
  simp only [Fin.prod_univ_two] at h
  exact h

theorem scale_identity {R : ℝ} (hR : 1 ≤ R) :
    (R ^ 3 / criticalScale R ^ 2) ^ 2 * (R ^ 3 * R ^ 3) = (bScale criticalScale R ^ 2) ^ 2 := by
  have hs : 0 < criticalScale R := blockScale_pos criticalCoupling_nonneg hR
  rw [bScale]
  field_simp

/-- The second moment of the overlap sum. -/
theorem integral_latticeOverlap_sq (hin : CriticalInputs Δ) {R : ℝ} (hR : 1 ≤ R) {φ : Space → ℝ}
    (hφ : HasCompactSupport φ) : ∫ σ, radial_latticeOverlap R φ σ ^ 2 ∂pairState
      = ∫ x, φ (rounded R x) * cellPot R 2 φ x := by
  have hR0 : 0 < R := by linarith
  set κ : ℝ := R ^ 3 / criticalScale R ^ 2 with hκ
  set S := testSites φ R
  have hexp : ∀ σ, radial_latticeOverlap R φ σ ^ 2 = ∑ z ∈ S, ∑ w ∈ S,
      κ * φ (scaled R z) * (κ * φ (scaled R w))
        * ((spin (σ 0 z) * spin (σ 0 w)) * (spin (σ 1 z) * spin (σ 1 w))) := fun σ => by
    rw [sq, radial_latticeOverlap, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by ring
  have hterm : ∀ z w : Site, ∫ σ, κ * φ (scaled R z) * (κ * φ (scaled R w))
      * ((spin (σ 0 z) * spin (σ 0 w)) * (spin (σ 1 z) * spin (σ 1 w))) ∂pairState
        = κ * φ (scaled R z) * (κ * φ (scaled R w)) * criticalCorr 2 ![z, w] ^ 2 := fun z w => by
    rw [integral_const_mul, pairState, integral_two_copies _ (fun τ : Site → Bool =>
      spin (τ z) * spin (τ w)) fun τ : Site → Bool => spin (τ z) * spin (τ w),
      integral_spin_pair hin, sq]
  have hcont : ∀ z w : Site, Continuous fun σ : Fin 2 → Site → Bool =>
      κ * φ (scaled R z) * (κ * φ (scaled R w))
        * ((spin (σ 0 z) * spin (σ 0 w)) * (spin (σ 1 z) * spin (σ 1 w))) := fun z w =>
    continuous_const.mul (((continuous_pair_spin 0 z).mul (continuous_pair_spin 0 w)).mul
      ((continuous_pair_spin 1 z).mul (continuous_pair_spin 1 w)))
  simp only [hexp]
  rw [integral_finsetSum _ fun z _ => integrable_pairState
    (continuous_finsetSum _ fun w _ => hcont z w)]
  have hinner : ∀ z ∈ S, ∫ σ, ∑ w ∈ S, κ * φ (scaled R z) * (κ * φ (scaled R w))
      * ((spin (σ 0 z) * spin (σ 0 w)) * (spin (σ 1 z) * spin (σ 1 w))) ∂pairState
        = κ ^ 2 * (φ (scaled R z)
          * ∑ w ∈ S, φ (scaled R w) * criticalCorr 2 ![z, w] ^ 2) := fun z _ => by
    rw [integral_finsetSum _ fun w _ => integrable_pairState (hcont z w), Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hterm]
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
    sum_testSites hφ hR0 fun z => ∑ w ∈ S, φ (scaled R w) * criticalCorr 2 ![z, w] ^ 2]
  simp only [S, sum_testSites hφ hR0]
  rw [← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change κ ^ 2 * R ^ 3 * (φ (rounded R x) * (R ^ 3 * ∫ y, φ (rounded R y)
    * criticalCorr 2 ![latticePoint R x, latticePoint R y] ^ 2)) = φ (rounded R x) * cellPot R 2 φ x
  have h1 : cellPot R 2 φ x = (bScale criticalScale R ^ 2) ^ 2 * ∫ y, φ (rounded R y)
      * criticalCorr 2 ![latticePoint R x, latticePoint R y] ^ 2 := by
    rw [cellPot, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change φ (rounded R y) * scaledPair R x y ^ 2 = _
    rw [scaledPair]
    ring
  rw [h1, ← scale_identity hR]
  ring

/-- The mean of the product of a spin and a smeared spin. -/
theorem integral_spin_mul_smear (hin : CriticalInputs Δ) {R : ℝ} (hR : 1 ≤ R) {f : 𝓢(Space, ℝ)}
    (hf : HasCompactSupport f) (z : Site) :
    ∫ σ, spin (σ z) * blockField (criticalScale R) R σ f ∂(criticalState 0 : Measure (Site → Bool))
      = (criticalScale R)⁻¹
        * (R ^ 3 * ∫ y, f (rounded R y) * criticalCorr 2 ![z, latticePoint R y]) := by
  have hR0 : 0 < R := by linarith
  have hint : ∀ w : Site, Integrable (fun σ : Site → Bool => spin (σ z)
      * ((criticalScale R)⁻¹ * f (scaled R w) * spin (σ w)))
        (criticalState 0 : Measure (Site → Bool)) := fun w =>
    integrable_of_continuous ((continuous_spin_apply z).mul
      (continuous_const.mul (continuous_spin_apply w))) _
  simp only [blockField_eq_sum (criticalScale R) hR _ hf subset_rfl, Finset.mul_sum]
  rw [integral_finsetSum _ fun w _ => hint w, ← sum_testSites hf hR0
      fun w => criticalCorr 2 ![z, w], Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← integral_spin_pair hin, ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  change spin (σ z) * ((criticalScale R)⁻¹ * f (scaled R w) * spin (σ w)) = _
  ring

/-- The mean of the overlap sum times a smeared spin of each copy. -/
theorem integral_latticeOverlap_mul (hin : CriticalInputs Δ) {R : ℝ} (hR : 1 ≤ R) {φ : Space → ℝ}
    (hφ : HasCompactSupport φ) {f g : 𝓢(Space, ℝ)} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) :
    ∫ σ, radial_latticeOverlap R φ σ * (blockField (criticalScale R) R (σ 0) f
        * blockField (criticalScale R) R (σ 1) g) ∂pairState
      = ∫ x, φ (rounded R x) * (cellPot R 1 f x * cellPot R 1 g x) := by
  have hR0 : 0 < R := by linarith
  set κ : ℝ := R ^ 3 / criticalScale R ^ 2 with hκ
  have hX : ∀ h : 𝓢(Space, ℝ), Continuous fun τ : Site → Bool => blockField (criticalScale R) R τ h :=
    fun h => (continuous_field_apply h).comp (continuous_blockField hR)
  have hterm : ∀ z : Site, ∫ σ, κ * φ (scaled R z) * (spin (σ 0 z) * spin (σ 1 z))
      * (blockField (criticalScale R) R (σ 0) f * blockField (criticalScale R) R (σ 1) g) ∂pairState
        = φ (scaled R z) * (κ * (((criticalScale R)⁻¹ * (R ^ 3 * ∫ y, f (rounded R y)
            * criticalCorr 2 ![z, latticePoint R y])) * ((criticalScale R)⁻¹ * (R ^ 3 *
              ∫ y, g (rounded R y) * criticalCorr 2 ![z, latticePoint R y])))) := fun z => by
    rw [← integral_spin_mul_smear hin hR hf, ← integral_spin_mul_smear hin hR hg,
      ← integral_two_copies, ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    change κ * φ (scaled R z) * (spin (σ 0 z) * spin (σ 1 z)) * (_ * _)
      = φ (scaled R z) * κ * ((spin (σ 0 z) * _) * (spin (σ 1 z) * _))
    ring
  have hint : ∀ z : Site, Integrable (fun σ : Fin 2 → Site → Bool =>
      R ^ 3 / criticalScale R ^ 2 * φ (scaled R z) * (spin (σ 0 z) * spin (σ 1 z))
        * (blockField (criticalScale R) R (σ 0) f * blockField (criticalScale R) R (σ 1) g))
          pairState := fun z =>
    integrable_pairState ((continuous_const.mul
      ((continuous_pair_spin 0 z).mul (continuous_pair_spin 1 z))).mul
        (((hX f).comp (continuous_apply 0)).mul ((hX g).comp (continuous_apply 1))))
  simp only [radial_latticeOverlap, Finset.sum_mul]
  rw [integral_finsetSum _ fun z _ => hint z,
    Finset.sum_congr rfl fun z _ => hterm z, sum_testSites hφ hR0 fun z => κ *
      (((criticalScale R)⁻¹ * (R ^ 3 * ∫ y, f (rounded R y) * criticalCorr 2 ![z, latticePoint R y]))
        * ((criticalScale R)⁻¹ * (R ^ 3 * ∫ y, g (rounded R y)
          * criticalCorr 2 ![z, latticePoint R y]))), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h1 : ∀ h : 𝓢(Space, ℝ), cellPot R 1 h x = bScale criticalScale R ^ 2 * ∫ y, h (rounded R y)
      * criticalCorr 2 ![latticePoint R x, latticePoint R y] := fun h => by
    rw [cellPot, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change h (rounded R y) * scaledPair R x y ^ 1 = _
    rw [scaledPair]
    ring
  change R ^ 3 * (φ (rounded R x) * (κ * (((criticalScale R)⁻¹ * (R ^ 3 * ∫ y, f (rounded R y)
    * criticalCorr 2 ![latticePoint R x, latticePoint R y])) * ((criticalScale R)⁻¹ * (R ^ 3 *
      ∫ y, g (rounded R y) * criticalCorr 2 ![latticePoint R x, latticePoint R y])))))
        = φ (rounded R x) * (cellPot R 1 f x * cellPot R 1 g x)
  have hs : 0 < criticalScale R := blockScale_pos criticalCoupling_nonneg hR
  rw [h1, h1, hκ, bScale]
  field_simp

/-! ### The limits -/

section Limits

variable (hin : CriticalInputs Δ) {c : ℝ}
  (hc : ∀ f g : 𝓢(Space, ℝ), Tendsto (fun R => latticeMoment criticalCorr R ![⇑f, ⇑g]) atTop
    (𝓝 (c * ∫ x : Space × Space, f x.1 * g x.2 * ‖x.1 - x.2‖ ^ (-(2 * Δ)))))

include hin hc

theorem tendsto_overlap_sq {φ : Space → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Tendsto (fun R => ∫ σ, radial_latticeOverlap R φ σ ^ 2 ∂pairState) atTop
      (𝓝 (c ^ 2 * ∫ x, φ x * powerPot (2 * (2 * Δ)) φ x)) := by
  obtain ⟨hlim, B, hB, hle⟩ := cellPot_limit hin hc hφ hs le_rfl
  have h := tendsto_cell_integral hφ hs (fun R => measurable_cellPot R 2 φ) hB hle hlim
  have hval : ∫ x, φ x * (c ^ 2 * powerPot ((2 : ℕ) * (2 * Δ)) φ x)
      = c ^ 2 * ∫ x, φ x * powerPot (2 * (2 * Δ)) φ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change φ x * (c ^ 2 * powerPot ((2 : ℕ) * (2 * Δ)) φ x) = _
    push_cast
    ring
  rw [← hval]
  exact h.congr' ((eventually_ge_atTop 1).mono fun R hR => (integral_latticeOverlap_sq hin hR hs).symm)

theorem tendsto_overlap_mul {φ : Space → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    {f g : 𝓢(Space, ℝ)} (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    Tendsto (fun R => ∫ σ, radial_latticeOverlap R φ σ * (blockField (criticalScale R) R (σ 0) f
        * blockField (criticalScale R) R (σ 1) g) ∂pairState) atTop
      (𝓝 (c ^ 2 * ∫ x, φ x * (powerPot (2 * Δ) f x * powerPot (2 * Δ) g x))) := by
  obtain ⟨hlimf, Bf, hBf, hlef⟩ := cellPot_limit hin hc f.continuous hf one_le_two
  obtain ⟨hlimg, Bg, hBg, hleg⟩ := cellPot_limit hin hc g.continuous hg one_le_two
  have h := tendsto_cell_integral hφ hs
    (fun R => (measurable_cellPot R 1 f).mul (measurable_cellPot R 1 g)) (hBf.mul hBg)
    (fun R hR x => by
      change |cellPot R 1 f x * cellPot R 1 g x| ≤ Bf x * Bg x
      rw [abs_mul]
      exact mul_le_mul (hlef R hR x) (hleg R hR x) (abs_nonneg _)
        ((abs_nonneg _).trans (hlef R hR x))) fun x => (hlimf x).mul (hlimg x)
  have hval : ∫ x, φ x * (c ^ 1 * powerPot ((1 : ℕ) * (2 * Δ)) f x
        * (c ^ 1 * powerPot ((1 : ℕ) * (2 * Δ)) g x))
      = c ^ 2 * ∫ x, φ x * (powerPot (2 * Δ) f x * powerPot (2 * Δ) g x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Nat.cast_one, one_mul, pow_one]
    ring
  rw [← hval]
  exact h.congr' ((eventually_ge_atTop 1).mono fun R hR =>
    (integral_latticeOverlap_mul hin hR hs hf hg).symm)

end Limits

end IsingMag
