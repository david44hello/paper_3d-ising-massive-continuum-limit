-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.SpinExpansion

/-!
# Rotations in a coordinate plane

The rotation by the angle `t` in the plane of the coordinates `i ≠ j`, its derivative in `t`, and the
derivative of a test along these rotations.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace

namespace IsingMag

/-- The velocity `x_j e_i - x_i e_j` of the rotation. -/
noncomputable def planeVelocity (i j : Fin 3) (x : Space) : Space := x j • axis i - x i • axis j

/-- The rotated point. -/
noncomputable def planePoint (i j : Fin 3) (t : ℝ) (x : Space) : Space :=
  x + ((Real.cos t - 1) * x i + Real.sin t * x j) • axis i
    + ((Real.cos t - 1) * x j - Real.sin t * x i) • axis j

variable {i j : Fin 3} (hij : i ≠ j)

theorem planePoint_apply (t : ℝ) (x : Space) (k : Fin 3) : planePoint i j t x k
    = x k + ((Real.cos t - 1) * x i + Real.sin t * x j) * (if k = i then 1 else 0)
      + ((Real.cos t - 1) * x j - Real.sin t * x i) * (if k = j then 1 else 0) := by
  simp only [planePoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, axis_apply]

include hij

theorem planePoint_left (t : ℝ) (x : Space) :
    planePoint i j t x i = Real.cos t * x i + Real.sin t * x j := by
  rw [planePoint_apply, if_pos rfl, if_neg hij]
  ring

theorem planePoint_right (t : ℝ) (x : Space) :
    planePoint i j t x j = Real.cos t * x j - Real.sin t * x i := by
  rw [planePoint_apply, if_neg hij.symm, if_pos rfl]
  ring

theorem planePoint_other (t : ℝ) (x : Space) {k : Fin 3} (hki : k ≠ i) (hkj : k ≠ j) :
    planePoint i j t x k = x k := by
  rw [planePoint_apply, if_neg hki, if_neg hkj]
  ring

theorem planePoint_planePoint (s t : ℝ) (x : Space) :
    planePoint i j s (planePoint i j t x) = planePoint i j (s + t) x := by
  ext k
  by_cases hki : k = i
  · subst hki
    rw [planePoint_left hij, planePoint_left hij, planePoint_left hij, planePoint_right hij,
      Real.cos_add, Real.sin_add]
    ring
  · by_cases hkj : k = j
    · subst hkj
      rw [planePoint_right hij, planePoint_left hij, planePoint_right hij, planePoint_right hij,
        Real.cos_add, Real.sin_add]
      ring
    · rw [planePoint_other hij _ _ hki hkj, planePoint_other hij _ _ hki hkj,
        planePoint_other hij _ _ hki hkj]

omit hij in
theorem planePoint_zero (x : Space) : planePoint i j 0 x = x := by
  ext k
  rw [planePoint_apply, Real.cos_zero, Real.sin_zero]
  ring

theorem norm_planePoint (t : ℝ) (x : Space) : ‖planePoint i j t x‖ = ‖x‖ := by
  have h : ‖planePoint i j t x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hcs := Real.sin_sq_add_cos_sq t
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp only [Fin.sum_univ_three, planePoint_apply]
         simp
         linear_combination (x 0 ^ 2 + x 1 ^ 2) * hcs)
      | (simp only [Fin.sum_univ_three, planePoint_apply]
         simp
         linear_combination (x 0 ^ 2 + x 2 ^ 2) * hcs)
      | (simp only [Fin.sum_univ_three, planePoint_apply]
         simp
         linear_combination (x 1 ^ 2 + x 2 ^ 2) * hcs)
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- The rotation by the angle `t` in the plane of the coordinates `i` and `j`. -/
noncomputable def planeRotation (t : ℝ) : Space ≃ₗᵢ[ℝ] Space where
  toFun := planePoint i j t
  invFun := planePoint i j (-t)
  left_inv x := by rw [planePoint_planePoint hij, neg_add_cancel, planePoint_zero]
  right_inv x := by rw [planePoint_planePoint hij, add_neg_cancel, planePoint_zero]
  map_add' x y := by
    simp only [planePoint, PiLp.add_apply]
    module
  map_smul' c x := by
    simp only [planePoint, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    module
  norm_map' x := norm_planePoint hij t x

theorem planeRotation_symm (t : ℝ) : (planeRotation hij t).symm = planeRotation hij (-t) := by
  ext x : 1
  rfl

theorem det_planeRotation (t : ℝ) :
    LinearMap.det ((planeRotation hij t).toLinearEquiv : Space →ₗ[ℝ] Space) = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  have hentry : ∀ k l : Fin 3, LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      ((planeRotation hij t).toLinearEquiv : Space →ₗ[ℝ] Space) k l
        = planePoint i j t (axis l) k := fun k l => by
    rw [LinearMap.toMatrix_apply]
    simp [axis]
    rfl
  simp only [hentry, planePoint_apply, axis_apply]
  have hcs := Real.sin_sq_add_cos_sq t
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (simp
       linear_combination hcs)

omit hij in
/-- The derivative of the rotated point in the angle. -/
theorem hasDerivAt_planePoint_zero (x : Space) :
    HasDerivAt (fun t => planePoint i j t x) (planeVelocity i j x) 0 := by
  have hc := Real.hasDerivAt_cos 0
  have hs := Real.hasDerivAt_sin 0
  have h1 := (((hc.sub_const 1).mul_const (x i)).add (hs.mul_const (x j))).smul_const (axis i)
  have h2 := (((hc.sub_const 1).mul_const (x j)).sub (hs.mul_const (x i))).smul_const (axis j)
  have h3 := (h1.const_add x).add h2
  refine h3.congr_deriv ?_
  rw [Real.sin_zero, Real.cos_zero, planeVelocity]
  module

theorem hasDerivAt_planePoint (t : ℝ) (x : Space) :
    HasDerivAt (fun t => planePoint i j t x) (planeVelocity i j (planePoint i j t x)) t := by
  have h1 := hasDerivAt_planePoint_zero (i := i) (j := j) (planePoint i j t x)
  have h2 : HasDerivAt (fun s => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have h3 : HasDerivAt (fun s => planePoint i j s (planePoint i j t x))
      (planeVelocity i j (planePoint i j t x)) (t - t) := by
    rw [sub_self]
    exact h1
  have h4 := HasDerivAt.scomp (h := fun s => s - t) t h3 h2
  rw [one_smul] at h4
  refine h4.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  change planePoint i j s x = planePoint i j (s - t) (planePoint i j t x)
  rw [planePoint_planePoint hij, sub_add_cancel]

/-- The derivative of a test along the rotation. -/
theorem hasDerivAt_test_planePoint {f f' : OffTest} (hf' : IsRotationDerivative i j f.1 f'.1) (t : ℝ)
    (x : Space) : HasDerivAt (fun t => f.1 (planePoint i j t x)) (f'.1 (planePoint i j t x)) t := by
  have h1 : HasFDerivAt (f.1 : Space → ℝ) (fderiv ℝ f.1 (planePoint i j t x)) (planePoint i j t x) :=
    ((contDiff_offTest f).differentiable (by simp) _).hasFDerivAt
  have h2 := h1.comp_hasDerivAt t (hasDerivAt_planePoint hij t x)
  refine h2.congr_deriv ?_
  rw [hf', planeVelocity, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rfl

theorem norm_planePoint_sub_le (t : ℝ) (x : Space) : ‖planePoint i j t x - x‖ ≤ |t| * (2 * ‖x‖) := by
  have h1 : ∀ s ∈ (univ : Set ℝ), HasDerivWithinAt (fun s => planePoint i j s x)
      (planeVelocity i j (planePoint i j s x)) univ s := fun s _ =>
    (hasDerivAt_planePoint hij s x).hasDerivWithinAt
  have h2 : ∀ s ∈ (univ : Set ℝ), ‖planeVelocity i j (planePoint i j s x)‖ ≤ 2 * ‖x‖ := fun s _ => by
    rw [planeVelocity]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_axis, norm_axis, mul_one, mul_one]
    have h3 := PiLp.norm_apply_le (planePoint i j s x) i
    have h4 := PiLp.norm_apply_le (planePoint i j s x) j
    rw [norm_planePoint hij] at h3 h4
    linarith
  have h3 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le h1 h2 (mem_univ 0) (mem_univ t)
  rw [planePoint_zero, sub_zero, Real.norm_eq_abs] at h3
  linarith

end IsingMag
