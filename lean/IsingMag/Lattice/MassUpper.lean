-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.LimitLaw
public import IsingMag.Lattice.MassGap
public import IsingMag.Lattice.MirrorDecay
public import IsingMag.Lattice.PairBounds
public import IsingMag.Lattice.UniformMixing

/-!
# The upper bound for the lattice mass in magnetic units

* `fieldCov_two_le`: if `R` times the lattice mass exceeds `ν` for arbitrarily large `R`, then the
  covariances in the limit law decay with the rate `ν`.
* `mass_le_gap`: `R` times the lattice mass is eventually at most `ν`, for every `ν` above the gap
  of the limit law.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate InnerProductSpace NNReal

namespace IsingMag

variable {Δ : ℝ}

/-! ### The covariances on the lattice and in the limit -/

/-- The covariance of `φ` of the reflected tests and `φ` of the tests moved by the time `u`. -/
noncomputable def fieldCov (μ : Measure TemperedField) {n : ℕ} (f : Fin n → 𝓢(Space, ℝ))
    (φ : (Fin n → ℝ) → ℝ) (u : ℝ) : ℝ :=
  (∫ T, φ (fun i => T (pullTest timeReflection (f i)))
      * φ (fun i => T (pullTest (timeShift u) (f i))) ∂μ)
    - (∫ T, φ (fun i => T (pullTest timeReflection (f i))) ∂μ)
      * ∫ T, φ (fun i => T (pullTest (timeShift u) (f i))) ∂μ

/-! ### The decay on the lattice -/

theorem shift_scaled {R : ℝ} (n : ℕ) (z : Site) :
    timeShift (n / R) (scaled R (z + axisPoint n)) = scaled R z := by
  ext i
  rw [timeShift_coord]
  by_cases hi : i = 0
  · subst hi
    simp only [scaled, Pi.add_apply, axisPoint_apply_zero, ite_true]
    push_cast
    ring
  · simp [scaled, axisPoint, hi]

/-- The block field of the configuration seen from `n e₁` is the block field moved by the time
`n / R`. -/
theorem blockField_timeStep (s : ℝ) {R : ℝ} (hR : 1 ≤ R) (n : ℕ) (σ : Site → Bool) :
    blockField s R (timeStep n σ) = pullField (timeShift (n / R)) (blockField s R σ) := by
  refine field_ext fun f => ?_
  rw [pullField_apply, blockField_eq_tsum s hR, blockField_eq_tsum s hR,
    ← (Equiv.addRight (axisPoint n)).tsum_eq fun z =>
      pullTest (timeShift (n / R)) f (scaled R z) * spin (σ z)]
  congr 1
  refine tsum_congr fun z => ?_
  rw [Equiv.coe_addRight, pullTest_apply, shift_scaled]
  rfl

/-! ### Rounding of the time -/

theorem abs_stateExpect_mul_le (β : ℝ) (g : Site → ℝ) {X Z : (Site → Bool) → ℝ} (hX : Continuous X)
    (hZ : Continuous Z) {B : ℝ} (hB : ∀ σ, |X σ| ≤ B) :
    |stateExpect β g fun σ => X σ * Z σ| ≤ B * stateExpect β g fun σ => |Z σ| := by
  have h1 : stateExpect β g (fun σ => B * |Z σ|) = B * stateExpect β g fun σ => |Z σ| :=
    integral_const_mul _ _
  rw [← h1]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (integrable_of_continuous (hX.mul hZ).abs _)
    (integrable_of_continuous (continuous_const.mul hZ.abs) _) fun σ => ?_)
  change |X σ * Z σ| ≤ B * |Z σ|
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hB σ) (abs_nonneg _)

/-! ### The limit -/

/-! ### The Hilbert space -/

theorem shiftCylinder_zero (F : halfSpaceCylinders) : shiftCylinder 0 F = F :=
  Subtype.ext (funext fun T => by rw [shiftCylinder_apply le_rfl, pullField_shift_zero])

/-- The real part of the diagonal form of a centred cylinder is the sum of the covariances of its
real and imaginary part. -/
theorem re_fieldForm_shift {μ : Measure TemperedField} (h : IsReflectionLaw μ)
    {F : halfSpaceCylinders} {n : ℕ} {f : Fin n → 𝓢(Space, ℝ)} {φ : (Fin n → ℝ) → ℂ}
    (hφ : Continuous φ) {B : ℝ} (hB : ∀ y, ‖φ y‖ ≤ B) (hF : F.1 = fun T => φ fun i => T (f i))
    (hmean : ∫ T, F.1 T ∂μ = 0) {u : ℝ} (hu : 0 ≤ u) :
    (fieldForm μ F (shiftCylinder u F)).re
      = fieldCov μ f (fun y => (φ y).re) u + fieldCov μ f (fun y => (φ y).im) u := by
  have := h.prob
  set X : TemperedField → Fin n → ℝ := fun T i => T (pullTest timeReflection (f i)) with hX
  set Y : TemperedField → Fin n → ℝ := fun T i => T (pullTest (timeShift u) (f i)) with hY
  have hXc : Continuous X := continuous_smears _
  have hYc : Continuous Y := continuous_smears _
  have hmeanY : ∫ T, φ (Y T) ∂μ = 0 := by
    rw [← hmean, ← integral_map_field (continuous_pullField (timeShift u)) (h.shift u)
      (cylinder_mem F).continuous, hF]
    rfl
  have hYint : Integrable (fun T => φ (Y T)) μ :=
    integrable_field (hφ.comp hYc) (fun T => hB _) μ
  have hmeanRe : ∫ T, (φ (Y T)).re ∂μ = 0 := by
    have h1 := Complex.reCLM.integral_comp_comm hYint
    rw [hmeanY] at h1
    simpa using h1
  have hmeanIm : ∫ T, (φ (Y T)).im ∂μ = 0 := by
    have h1 := Complex.imCLM.integral_comp_comm hYint
    rw [hmeanY] at h1
    simpa using h1
  have hprod : ∀ p : ℂ → ℝ, Continuous p → (∀ z, |p z| ≤ ‖z‖) →
      Integrable (fun T => p (φ (X T)) * p (φ (Y T))) μ :=
    fun p hp hp' => integrable_field
      ((hp.comp (hφ.comp hXc)).mul (hp.comp (hφ.comp hYc))) (C := B * B) (fun T => by
        change ‖p (φ (X T)) * p (φ (Y T))‖ ≤ B * B
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hp' _).trans (hB _)) ((hp' _).trans (hB _)) (abs_nonneg _)
          ((norm_nonneg _).trans (hB fun _ => 0))) μ
  have hform : fieldForm μ F (shiftCylinder u F) = ∫ T, conj (φ (X T)) * φ (Y T) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun T => ?_)
    simp only [shiftCylinder_apply hu, hF]
    rfl
  have hint : Integrable (fun T => conj (φ (X T)) * φ (Y T)) μ :=
    integrable_field ((Complex.continuous_conj.comp (hφ.comp hXc)).mul (hφ.comp hYc)) (C := B * B)
      (fun T => by
        change ‖conj (φ (X T)) * φ (Y T)‖ ≤ B * B
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (hB _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hB fun _ => 0))) μ
  have hre : fieldCov μ f (fun y => (φ y).re) u = ∫ T, (φ (X T)).re * (φ (Y T)).re ∂μ := by
    change _ - _ * ∫ T, (φ (Y T)).re ∂μ = _
    rw [hmeanRe, mul_zero, sub_zero]
  have him : fieldCov μ f (fun y => (φ y).im) u = ∫ T, (φ (X T)).im * (φ (Y T)).im ∂μ := by
    change _ - _ * ∫ T, (φ (Y T)).im ∂μ = _
    rw [hmeanIm, mul_zero, sub_zero]
  rw [hform, hre, him, ← integral_add (hprod _ Complex.continuous_re Complex.abs_re_le_norm)
    (hprod _ Complex.continuous_im Complex.abs_im_le_norm)]
  refine (Complex.reCLM.integral_comp_comm hint).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun T => ?_)
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

end IsingMag
