-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Objects

/-!
# Integrals under the inversion

The inversion `x ↦ x / |x|²` changes the volume of the three-dimensional space by the factor `|x|⁻⁶`.
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace IsingMag

namespace OverlapFilter

/-- The inversion in the unit sphere. -/
noncomputable def invPoint (x : Space) : Space := (‖x‖ ^ 2)⁻¹ • x

theorem invPoint_zero : invPoint 0 = 0 := by simp [invPoint]

theorem norm_invPoint (x : Space) : ‖invPoint x‖ = ‖x‖⁻¹ := by
  by_cases hx : x = 0
  · rw [hx, invPoint_zero, norm_zero, inv_zero]
  · have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [invPoint, norm_smul, norm_inv, norm_pow, norm_norm]
    field_simp

theorem invPoint_ne_zero {x : Space} (hx : x ≠ 0) : invPoint x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_invPoint]
  exact inv_ne_zero (norm_ne_zero_iff.mpr hx)

theorem invPoint_invPoint (x : Space) : invPoint (invPoint x) = x := by
  by_cases hx : x = 0
  · rw [hx, invPoint_zero, invPoint_zero]
  · have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have h1 : invPoint (invPoint x) = (‖invPoint x‖ ^ 2)⁻¹ • ((‖x‖ ^ 2)⁻¹ • x) := rfl
    rw [h1, norm_invPoint, smul_smul]
    have h2 : ((‖x‖⁻¹) ^ 2)⁻¹ * (‖x‖ ^ 2)⁻¹ = 1 := by field_simp
    rw [h2, one_smul]

theorem continuousAt_invPoint {x : Space} (hx : x ≠ 0) : ContinuousAt invPoint x :=
  ((continuous_norm.pow 2).continuousAt.inv₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).smul
    continuousAt_id

theorem invPoint_eq_inversion (x : Space) : invPoint x = EuclideanGeometry.inversion 0 1 x := by
  simp [invPoint, EuclideanGeometry.inversion, dist_zero_right]

/-- The change of variables. -/
theorem integral_invPoint (G : Space → ℝ) :
    ∫ x, G x = ∫ x : Space, (‖x‖⁻¹) ^ 6 * G (invPoint x) := by
  have hs : MeasurableSet ({0}ᶜ : Set Space) := (measurableSet_singleton 0).compl
  have himage : invPoint '' ({0}ᶜ : Set Space) = {0}ᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact invPoint_ne_zero hx
    · exact fun hy => ⟨invPoint y, invPoint_ne_zero hy, invPoint_invPoint y⟩
  have hinj : InjOn invPoint ({0}ᶜ : Set Space) := fun x _ y _ h => by
    rw [← invPoint_invPoint x, h, invPoint_invPoint]
  have hderiv (x : Space) (hx : x ∈ ({0}ᶜ : Set Space)) : HasFDerivWithinAt invPoint
      (((1 : ℝ) / dist x 0) ^ 2 • ((Submodule.span ℝ {x - 0})ᗮ.reflection : Space →L[ℝ] Space))
      {0}ᶜ x := by
    have h := EuclideanGeometry.hasFDerivAt_inversion (R := 1) (c := (0 : Space)) hx
    have h2 : invPoint = EuclideanGeometry.inversion 0 1 := funext invPoint_eq_inversion
    rw [h2]
    exact h.hasFDerivWithinAt
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume hs hderiv hinj G
  have h0 (f : Space → ℝ) : ∫ x in ({0}ᶜ : Set Space), f x = ∫ x, f x := by
    rw [restrict_compl_singleton]
  rw [himage, h0, h0] at h1
  rw [h1]
  have hae : ∀ᵐ x : Space, x ≠ 0 := by
    have h3 : (volume : Measure Space) {0} = 0 := measure_singleton 0
    exact compl_mem_ae_iff.mpr h3
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  rw [smul_eq_mul]
  congr 1
  have hdet : (((1 : ℝ) / dist x 0) ^ 2 •
      ((Submodule.span ℝ {x - 0})ᗮ.reflection : Space →L[ℝ] Space)).det
        = (((1 : ℝ) / dist x 0) ^ 2) ^ 3 *
          LinearMap.det (Submodule.span ℝ {x - 0})ᗮ.reflection.toLinearMap := by
    change LinearMap.det (((1 : ℝ) / dist x 0) ^ 2 •
      (Submodule.span ℝ {x - 0})ᗮ.reflection.toLinearMap) = _
    rw [LinearMap.det_smul, finrank_euclideanSpace_fin]
  rw [hdet, Submodule.det_reflection, abs_mul, abs_pow (-1 : ℝ), abs_neg, abs_one, one_pow, mul_one,
    abs_of_nonneg (by positivity), dist_zero_right, one_div]
  ring

end OverlapFilter

end IsingMag
