-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PointMajorant
public import IsingMag.Lattice.CellIntegral

/-!
# Convergence in `L¹` with an exponential weight

With the first point at the origin the scaled cumulants decay exponentially in the largest distance.
Together with the pairing weight this gives one integrable majorant for all `R ≥ R₀`, also after
multiplication with a small exponential.  So a limit at distinct points is a limit in `L¹` with this
weight.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Function

namespace IsingMag

theorem integrable_exp_neg_norm {a : ℝ} (ha : 0 < a) :
    Integrable fun x : Space => Real.exp (-(a * ‖x‖)) := by
  have hD : 0 < 1 + 4 / a := by positivity
  refine (decay_integrable.div_const ((1 + 4 / a) ^ (-(4 : ℝ)))).mono' ?_
    (Eventually.of_forall fun x => ?_)
  · have hc : Continuous fun x : Space => Real.exp (-(a * ‖x‖)) := by fun_prop
    exact hc.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : (1 + ‖x‖) / (1 + 4 / a) ≤ Real.exp (a * ‖x‖ / 4) := by
      rw [div_le_iff₀ hD]
      have h2 := Real.add_one_le_exp (a * ‖x‖ / 4)
      have h3 : 1 + ‖x‖ ≤ (a * ‖x‖ / 4 + 1) * (1 + 4 / a) := by
        have h4 : (a * ‖x‖ / 4 + 1) * (1 + 4 / a) = a * ‖x‖ / 4 + ‖x‖ + 1 + 4 / a := by
          field_simp
          ring
        rw [h4]
        have h5 : 0 ≤ a * ‖x‖ / 4 := by positivity
        have h6 : 0 ≤ 4 / a := by positivity
        linarith
      exact h3.trans (mul_le_mul_of_nonneg_right h2 hD.le)
    have h2 := Real.rpow_le_rpow_of_nonpos (z := -(4 : ℝ)) (by positivity) h1 (by norm_num)
    rw [← Real.exp_mul, Real.div_rpow (by positivity) hD.le] at h2
    have h3 : a * ‖x‖ / 4 * -(4 : ℝ) = -(a * ‖x‖) := by ring
    rw [h3] at h2
    exact h2

end IsingMag
