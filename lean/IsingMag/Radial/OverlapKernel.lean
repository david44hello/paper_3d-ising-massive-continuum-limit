-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.Algebra

/-!
# Potentials of the kernel `|x - y| ^ (-q)`

* `powerPot q f x = ∫ f(y) |x - y| ^ (-q) dy` and its behaviour under conformal maps: the inversion,
  scalings and linear isometries change it by a power of the local scale.
* `moll n x`: smooth bumps of integral one in the ball of radius `1 / (n + 1)` about `x`.  Averages of
  the kernel against two bumps are at most a constant times the kernel, and they converge to it.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

/-- The potential `∫ f(y) |x - y| ^ (-q) dy`. -/
noncomputable def powerPot (q : ℝ) (f : Space → ℝ) (x : Space) : ℝ := ∫ y, f y * ‖x - y‖ ^ (-q)

theorem ae_ne_point (a : Space) : ∀ᵐ x : Space, x ≠ a := by
  rw [ae_iff]
  simp

/-! ### Conformal maps -/

/-- `T` is conformal off the origin with the local scale `l`. -/
structure IsConformal (T : Space → Space) (l : Space → ℝ) : Prop where
  integral_eq : ∀ g : Space → ℝ, ∫ x, l x ^ 3 * g (T x) = ∫ x, g x
  pos : ∀ x, x ≠ 0 → 0 < l x
  dist_sq : ∀ x y, x ≠ 0 → y ≠ 0 → ‖T x - T y‖ ^ 2 = l x * l y * ‖x - y‖ ^ 2

section Conformal

variable {T : Space → Space} {l : Space → ℝ} (h : IsConformal T l)

include h

theorem IsConformal.kernel {x y : Space} (hx : x ≠ 0) (hy : y ≠ 0) (q : ℝ) :
    ‖T x - T y‖ ^ (-q) = l x ^ (-(q / 2)) * l y ^ (-(q / 2)) * ‖x - y‖ ^ (-q) := by
  have h1 : ∀ z : Space, ‖z‖ ^ (-q) = (‖z‖ ^ 2) ^ (-(q / 2)) := fun z => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  have hx' := (h.pos x hx).le
  have hy' := (h.pos y hy).le
  rw [h1, h1, h.dist_sq x y hx hy, Real.mul_rpow (mul_nonneg hx' hy') (by positivity),
    Real.mul_rpow hx' hy']

theorem IsConformal.powerPot_eq (q : ℝ) {f f' : Space → ℝ}
    (hf : ∀ y, y ≠ 0 → f' y = l y ^ (3 - q / 2) * f (T y)) {x : Space} (hx : x ≠ 0) :
    powerPot q f' x = l x ^ (q / 2) * powerPot q f (T x) := by
  rw [powerPot, powerPot, ← h.integral_eq fun y => f y * ‖T x - y‖ ^ (-q), ← integral_const_mul]
  refine integral_congr_ae ((ae_ne_point 0).mono fun y hy => ?_)
  have hx' := h.pos x hx
  have hy' := h.pos y hy
  change f' y * ‖x - y‖ ^ (-q) = l x ^ (q / 2) * (l y ^ 3 * (f (T y) * ‖T x - T y‖ ^ (-q)))
  rw [hf y hy, h.kernel hx hy]
  have e1 : l x ^ (q / 2) * l x ^ (-(q / 2)) = 1 := by
    rw [← Real.rpow_add hx', add_neg_cancel, Real.rpow_zero]
  have e2 : l y ^ (3 - q / 2) = l y ^ 3 * l y ^ (-(q / 2)) := by
    rw [← Real.rpow_natCast (l y) 3, ← Real.rpow_add hy']
    congr 1
  rw [e2]
  linear_combination (-(l y ^ 3 * l y ^ (-(q / 2)) * f (T y) * ‖x - y‖ ^ (-q))) * e1

/-- The energy of `φ` for the kernel `|x - y| ^ (-2 q)` is conformally invariant. -/
theorem IsConformal.energy_eq (q : ℝ) {φ φ' : Space → ℝ}
    (hφ : ∀ y, y ≠ 0 → φ' y = l y ^ (3 - q) * φ (T y)) :
    ∫ x, φ' x * powerPot (2 * q) φ' x = ∫ x, φ x * powerPot (2 * q) φ x := by
  rw [← h.integral_eq fun x => φ x * powerPot (2 * q) φ x]
  refine integral_congr_ae ((ae_ne_point 0).mono fun x hx => ?_)
  have hx' := h.pos x hx
  change φ' x * powerPot (2 * q) φ' x = l x ^ 3 * (φ (T x) * powerPot (2 * q) φ (T x))
  have e0 : 2 * q / 2 = q := by ring
  rw [h.powerPot_eq (2 * q) (f := φ) (f' := φ') (by rw [e0]; exact hφ) hx, hφ x hx, e0]
  have e1 : l x ^ (3 - q) * l x ^ q = l x ^ 3 := by
    rw [← Real.rpow_natCast (l x) 3, ← Real.rpow_add hx']
    congr 1
    push_cast
    ring
  rw [← e1]
  ring

/-- The integral of `φ` times two potentials is conformally invariant. -/
theorem IsConformal.insertion_eq (q : ℝ) {φ φ' f f' g g' : Space → ℝ}
    (hφ : ∀ y, y ≠ 0 → φ' y = l y ^ (3 - q) * φ (T y))
    (hf : ∀ y, y ≠ 0 → f' y = l y ^ (3 - q / 2) * f (T y))
    (hg : ∀ y, y ≠ 0 → g' y = l y ^ (3 - q / 2) * g (T y)) :
    ∫ x, φ' x * (powerPot q f' x * powerPot q g' x)
      = ∫ x, φ x * (powerPot q f x * powerPot q g x) := by
  rw [← h.integral_eq fun x => φ x * (powerPot q f x * powerPot q g x)]
  refine integral_congr_ae ((ae_ne_point 0).mono fun x hx => ?_)
  have hx' := h.pos x hx
  change φ' x * (powerPot q f' x * powerPot q g' x)
    = l x ^ 3 * (φ (T x) * (powerPot q f (T x) * powerPot q g (T x)))
  rw [h.powerPot_eq q hf hx, h.powerPot_eq q hg hx, hφ x hx]
  have e1 : l x ^ (3 - q) * (l x ^ (q / 2) * l x ^ (q / 2)) = l x ^ 3 := by
    rw [← Real.rpow_natCast (l x) 3, ← Real.rpow_add hx', ← Real.rpow_add hx']
    congr 1
    push_cast
    ring
  rw [← e1]
  ring

end Conformal

theorem isConformal_isometry (g : Space ≃ₗᵢ[ℝ] Space) : IsConformal g fun _ => 1 where
  integral_eq f := by
    simp only [one_pow, one_mul]
    exact g.measurePreserving.integral_comp g.toHomeomorph.measurableEmbedding f
  pos _ _ := one_pos
  dist_sq x y _ _ := by rw [← map_sub, g.norm_map]; ring

theorem isConformal_scaling {s : ℝ} (hs : 0 < s) :
    IsConformal (fun x => s⁻¹ • x) fun _ => s⁻¹ where
  integral_eq f := by
    rw [integral_const_mul, Measure.integral_comp_inv_smul, finrank_euclideanSpace_fin,
      abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs.ne',
      one_pow, one_mul]
  pos _ _ := inv_pos.mpr hs
  dist_sq x y _ _ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    ring

theorem inversion_zero_one (x : Space) :
    EuclideanGeometry.inversion (0 : Space) 1 x = (‖x‖ ^ 2)⁻¹ • x := by
  simp [EuclideanGeometry.inversion]

theorem isConformal_inversion :
    IsConformal (fun x => (‖x‖ ^ 2)⁻¹ • x) fun x => (‖x‖ ^ 2)⁻¹ where
  integral_eq f := by
    have hT : (fun x : Space => (‖x‖ ^ 2)⁻¹ • x) = EuclideanGeometry.inversion (0 : Space) 1 :=
      funext fun x => (inversion_zero_one x).symm
    have hinv : Function.Involutive (EuclideanGeometry.inversion (0 : Space) (1 : ℝ)) :=
      EuclideanGeometry.inversion_involutive _ one_ne_zero
    have himage : EuclideanGeometry.inversion (0 : Space) 1 '' {(0 : Space)}ᶜ = {(0 : Space)}ᶜ := by
      rw [image_compl_eq hinv.bijective, image_singleton, EuclideanGeometry.inversion_self]
    have hdet : ∀ x : Space, x ∈ ({(0 : Space)}ᶜ : Set Space) →
        |((1 / dist x 0) ^ 2 • ((Submodule.span ℝ {x - 0})ᗮ.reflection : Space →L[ℝ] Space)).det|
          = (‖x‖ ^ 2)⁻¹ ^ 3 := fun x _ => by
      have h1 : ((1 / dist x 0) ^ 2 •
          ((Submodule.span ℝ {x - 0})ᗮ.reflection : Space →L[ℝ] Space)).det
            = ((1 / dist x 0) ^ 2) ^ 3
              * LinearMap.det ((Submodule.span ℝ {x - 0})ᗮ.reflection.toLinearMap) := by
        rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
          finrank_euclideanSpace_fin]
        rfl
      rw [h1, Submodule.det_reflection, abs_mul, abs_pow (-1 : ℝ), abs_neg, abs_one, one_pow,
        mul_one, abs_of_nonneg (by positivity), dist_zero_right, one_div, inv_pow]
    have key := integral_image_eq_integral_abs_det_fderiv_smul volume
      (measurableSet_singleton (0 : Space)).compl
      (fun x hx => (EuclideanGeometry.hasFDerivAt_inversion (c := (0 : Space)) (R := 1)
        hx).hasFDerivWithinAt) hinv.injective.injOn f
    rw [himage] at key
    have hae : ({(0 : Space)}ᶜ : Set Space) =ᵐ[volume] univ :=
      eventuallyEqSet_univ.mpr (ae_ne_point 0)
    rw [setIntegral_congr_set hae, setIntegral_univ] at key
    rw [key, setIntegral_congr_fun (measurableSet_singleton (0 : Space)).compl
      fun x hx => by rw [hdet x hx], setIntegral_congr_set hae, setIntegral_univ]
    simp only [smul_eq_mul, inversion_zero_one]
  pos x hx := by positivity
  dist_sq x y hx hy := by
    have h1 := EuclideanGeometry.dist_inversion_inversion hx hy 1
    rw [inversion_zero_one, inversion_zero_one, dist_zero_right, dist_zero_right, dist_eq_norm,
      dist_eq_norm] at h1
    rw [h1, one_pow, mul_pow, div_pow, one_pow, mul_pow, one_div, mul_inv]

end IsingMag
