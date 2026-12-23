-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith

/-! Stieltjes transforms of power densities and strict second-moment comparison. -/

open Real MeasureTheory Set Filter
open scoped Real

namespace IsingMag

private theorem gamma_integrable {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * exp (-(r * x))) (Ioi 0) := by
  simpa only [Real.rpow_one, neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (s := a - 1) (by linarith) one_pos hr

private theorem laplace_one {r : ℝ} (hr : 0 < r) :
    (∫ t : ℝ in Ioi 0, exp (-(r * t))) = 1 / r := by
  simpa using integral_rpow_mul_exp_neg_mul_Ioi one_pos hr

/-- Insert the Laplace integral for the reciprocal, then integrate first in the
power variable. The two resulting gamma factors are complementary. -/
public theorem stieltjes_power {a z : ℝ} (ha : 0 < a) (hb : a < 1) (hz : 0 < z) :
    (∫ x : ℝ in Ioi 0, x ^ (a - 1) / (z + x)) = π * z ^ (a - 1) / sin (π * a) := by
  let f := fun x t : ℝ => x ^ (a - 1) * exp (-((z + x) * t))
  let g := fun t : ℝ => Gamma a * (t ^ ((1 - a) - 1) * exp (-(z * t)))
  have hinner (t : ℝ) :
      (fun x => f x t) = fun x => exp (-(z * t)) * (x ^ (a - 1) * exp (-(t * x))) := by
    funext x
    dsimp [f]
    rw [show -((z + x) * t) = -(z * t) + -(t * x) by ring, exp_add]
    ring
  have hvalue (t : ℝ) (ht : 0 < t) : (∫ x in Ioi 0, f x t) = g t := by
    rw [hinner t, integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi ha ht]
    dsimp [g]
    rw [one_div, Real.inv_rpow ht.le, show 1 - a - 1 = -a by ring, Real.rpow_neg ht.le]
    ring
  have hg : IntegrableOn g (Ioi 0) := (gamma_integrable (sub_pos.mpr hb) hz).const_mul _
  have hf : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff' ?_).mpr ⟨?_, ?_⟩
    · apply Measurable.aestronglyMeasurable
      unfold Function.uncurry f
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change Integrable (fun x => f x t) _
      rw [hinner t]
      exact (gamma_integrable ha ht).const_mul _
    · apply hg.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← hvalue t ht]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      change f x t = ‖f x t‖
      exact (Real.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (exp_pos _).le)).symm
  calc
    _ = ∫ x in Ioi 0, ∫ t in Ioi 0, f x t := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
      dsimp [f]
      rw [integral_const_mul, laplace_one (add_pos hz hx), mul_one_div]
    _ = ∫ t in Ioi 0, ∫ x in Ioi 0, f x t := integral_integral_swap hf
    _ = ∫ t in Ioi 0, g t := setIntegral_congr_fun measurableSet_Ioi hvalue
    _ = _ := by
      dsimp [g]
      rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hb) hz,
        one_div, Real.inv_rpow hz.le, ← Real.rpow_neg hz.le, neg_sub,
        mul_left_comm, Real.Gamma_mul_Gamma_one_sub]
      ring

/-- The weighted transform density, with its normalization, integrated back
against the factor that removes the Stieltjes weight. -/
public theorem power_mass {a u M : ℝ} (ha : 0 < a) (hu : 0 < u) :
    (∫ x : ℝ in Icc 0 u, M * sin (π * a) / π * x ^ (a - 1)) =
      M * sin (π * a) * u ^ a / (π * a) := by
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hu.le, integral_rpow (Or.inl (by linarith)),
    sub_add_cancel, Real.zero_rpow ha.ne']
  ring

/-- Stieltjes transform and cumulative mass of the normalized power density. -/
public theorem sec7_3_beta_integral_proof (α M : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ z, 0 < z → ∫ x in Ioi (0 : ℝ),
        M * Real.sin (Real.pi * α) / Real.pi * x ^ (α - 1) / (z + x) = M * z ^ (α - 1)) ∧
      ∀ u, 0 < u → ∫ x in Ioc (0 : ℝ) u, M * Real.sin (Real.pi * α) / Real.pi * x ^ (α - 1) =
        M * Real.sin (Real.pi * α) / (Real.pi * α) * u ^ α := by
  constructor
  · intro z hz
    have hsin : 0 < sin (π * α) := sin_pos_of_pos_of_lt_pi
      (mul_pos pi_pos hα0) (mul_lt_of_lt_one_right pi_pos hα1)
    simp_rw [mul_div_assoc, integral_const_mul, stieltjes_power hα0 hα1 hz]
    field_simp
  · intro u hu
    rw [← integral_Icc_eq_integral_Ioc, power_mass hα0 hu]
    ring


end IsingMag
