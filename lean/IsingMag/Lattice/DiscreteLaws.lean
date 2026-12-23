-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Riemann

/-!
# Laws of discrete points in space

* `exists_discrete_law`: the law with mass `p x` at the point `ξ x`, and its integrals.
* `exists_ultrafilter_limit`: laws on `ℝ³` with bounded fourth moments converge along every
  ultrafilter.
* `test_pow_mul_exp`: `|v|⁴ exp (-a |v|)` has the decay of a test function.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

/-- The law with mass `p x` at the point `ξ x`. -/
theorem exists_discrete_law {ι : Type*} [Countable ι] {p : ι → ℝ} (hp : ∀ x, 0 ≤ p x)
    (h1 : HasSum p 1) (ξ : ι → Space) :
    ∃ P : ProbabilityMeasure Space, ∀ F : Space → ℝ, Summable (fun x => p x * |F (ξ x)|) →
      Integrable F (P : Measure Space) ∧ ∫ v, F v ∂(P : Measure Space) = ∑' x, p x * F (ξ x) := by
  let μ : Measure Space := Measure.sum fun x => ENNReal.ofReal (p x) • Measure.dirac (ξ x)
  have hμ : IsProbabilityMeasure μ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hp h1.summable, h1.tsum_eq, ENNReal.ofReal_one]⟩
  have hc : ∀ x, ENNReal.ofReal (p x) ≠ ⊤ := fun x => ENNReal.ofReal_ne_top
  refine ⟨⟨μ, hμ⟩, fun F hF => ?_⟩
  have hF' : Summable fun x => (ENNReal.ofReal (p x)).toReal * ‖F (ξ x)‖ :=
    hF.congr fun x => by rw [ENNReal.toReal_ofReal (hp x), Real.norm_eq_abs]
  refine ⟨integrable_sum_dirac hc hF', (integral_sum_dirac_eq_tsum hc hF').trans ?_⟩
  exact tsum_congr fun x => by rw [ENNReal.toReal_ofReal (hp x), smul_eq_mul]

/-- Laws with bounded fourth moments are tight. -/
theorem isTight_fourth_moment (C : ℝ) :
    IsTightMeasureSet {μ : Measure Space | ∃ Q ∈ {Q : ProbabilityMeasure Space |
      Integrable (fun v : Space => ‖v‖ ^ 4) (Q : Measure Space) ∧
        ∫ v : Space, ‖v‖ ^ 4 ∂(Q : Measure Space) ≤ C}, (Q : Measure Space) = μ} := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  rcases eq_or_ne ε ⊤ with rfl | hε'
  · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
  have hε0 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε'
  set r : ℝ := max 1 (C / ε.toReal) with hr
  have hr1 : 1 ≤ r := le_max_left _ _
  refine ⟨Metric.closedBall 0 r, isCompact_closedBall _ _, ?_⟩
  rintro _ ⟨Q, ⟨hint, hC⟩, rfl⟩
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := (Q : Measure Space))
    (Eventually.of_forall fun v : Space => pow_nonneg (norm_nonneg v) 4) hint r
  have h2 : (Q : Measure Space).real {v : Space | r ≤ ‖v‖ ^ 4} ≤ ε.toReal := by
    have h3 : C ≤ r * ε.toReal := (div_le_iff₀ hε0).mp (le_max_right _ _)
    exact le_of_mul_le_mul_left ((h1.trans hC).trans h3) (by linarith)
  have h4 : (Q : Measure Space) (Metric.closedBall 0 r)ᶜ
      ≤ (Q : Measure Space) {v : Space | r ≤ ‖v‖ ^ 4} := measure_mono fun v hv => by
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hv
    change r ≤ ‖v‖ ^ 4
    exact hv.le.trans (le_self_pow₀ (hr1.trans hv.le) (by norm_num))
  refine h4.trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top (Q : Measure Space) _), ← ENNReal.ofReal_toReal hε']
  exact ENNReal.ofReal_le_ofReal h2

/-- Laws with bounded fourth moments converge along every ultrafilter. -/
theorem exists_ultrafilter_limit {ι : Type*} {P : ι → ProbabilityMeasure Space} {C : ℝ}
    (U : Ultrafilter ι) (hP : ∀ᶠ i in (U : Filter ι),
      Integrable (fun v : Space => ‖v‖ ^ 4) (P i : Measure Space) ∧
        ∫ v : Space, ‖v‖ ^ 4 ∂(P i : Measure Space) ≤ C) :
    ∃ Q : ProbabilityMeasure Space, Tendsto P U (𝓝 Q) := by
  have hcomp := isCompact_closure_of_isTightMeasureSet (isTight_fourth_moment C)
  obtain ⟨Q, -, hQ⟩ := hcomp.ultrafilter_le_nhds (U.map P)
    (le_principal_iff.mpr (hP.mono fun i hi => subset_closure hi))
  exact ⟨Q, hQ⟩

/-- The function `|v|⁴ exp (-a |v|)` has the decay of a test function. -/
theorem test_pow_mul_exp {a : ℝ} (ha : 0 < a) :
    Test fun v : Space => ‖v‖ ^ 4 * Real.exp (-(a * ‖v‖)) := by
  refine ⟨by fun_prop, (Nat.factorial 8 : ℝ) / a ^ 8 * Real.exp a, fun v => ?_⟩
  set r : ℝ := ‖v‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg v
  have hdecay : decay v = ((1 + r) ^ 4)⁻¹ := by
    rw [decay, Real.rpow_neg (by positivity)]
    norm_cast
  have h1 : (a * (1 + r)) ^ 8 / (Nat.factorial 8 : ℝ) ≤ Real.exp (a * (1 + r)) :=
    Real.pow_div_factorial_le_exp _ (by positivity) 8
  have h2 : (1 + r) ^ 8 ≤ (Nat.factorial 8 : ℝ) / a ^ 8 * Real.exp a * Real.exp (a * r) := by
    rw [div_le_iff₀ (by positivity), mul_pow] at h1
    rw [mul_assoc, ← Real.exp_add, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h3 : a * (1 + r) = a + a * r := by ring
    rw [h3] at h1
    linarith
  rw [hdecay, abs_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    Real.exp_neg, mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ h2
  calc r ^ 4 * (1 + r) ^ 4 ≤ (1 + r) ^ 4 * (1 + r) ^ 4 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 (by linarith) 4) (by positivity)
    _ = (1 + r) ^ 8 := by ring

end IsingMag
