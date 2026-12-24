-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite pressure and the real transform of the Lee–Yang zero measure. -/

open Filter Topology Set MeasureTheory

namespace IsingMag

/-- Squared distance from the field variable to a unit-circle zero. -/
private theorem pressure_norm_sq (h θ : ℝ) :
    ‖(Real.exp (-2 * h) : ℂ) - Complex.exp (-2 * (θ : ℂ) * Complex.I)‖ ^ 2 =
      4 * Real.exp (-2 * h) * (Real.sinh h ^ 2 + Real.sin θ ^ 2) := by
  have harg : -2 * (θ : ℂ) = ((-(2 * θ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, neg_mul]
  rw [harg, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.conj_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
    Real.cos_two_mul_eq_one_sub, Real.sinh_eq, neg_mul, two_mul h, Real.exp_neg,
    Real.exp_add, Real.exp_neg]
  field_simp
  ring

private theorem pressure_ratio_sq (h θ : ℝ) (hθ : Real.sin θ ≠ 0) :
    (‖(Real.exp (-2 * h) : ℂ) - Complex.exp (-2 * (θ : ℂ) * Complex.I)‖ /
      ‖1 - Complex.exp (-2 * (θ : ℂ) * Complex.I)‖) ^ 2 =
      Real.exp (-2 * h) * (1 + Real.sinh h ^ 2 / Real.sin θ ^ 2) := by
  have hzero : ‖1 - Complex.exp (-2 * (θ : ℂ) * Complex.I)‖ ^ 2 =
      4 * Real.sin θ ^ 2 := by
    simpa using pressure_norm_sq 0 θ
  rw [div_pow, pressure_norm_sq, hzero, one_add_div (pow_ne_zero 2 hθ)]
  field_simp
  ring

private theorem pressure_log_deriv (h x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => Real.log (1 + Real.sinh t ^ 2 / x))
      (2 * Real.sinh h * Real.cosh h * (1 / (Real.sinh h ^ 2 + x))) h := by
  have hpos : 0 < 1 + Real.sinh h ^ 2 / x := by positivity
  refine (((((Real.hasDerivAt_sinh h).fun_pow 2).div_const x).const_add 1).log
    hpos.ne').congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, one_add_div hx.ne',
    div_div_div_cancel_right₀ hx.ne', add_comm x]
  ring

/-- Section 7.2, the finite pressure from the unit-circle factorization.
One angle per zero with multiplicity. The ratio of partition functions
includes the extracted exponential factor. -/
public theorem sec7_2_pressure_proof (N : ℕ) (hN : 0 < N) (θ : Fin N → ℝ)
    (hθ : ∀ i, Real.sin (θ i) ≠ 0) (Z : ℝ → ℝ) (hZ : ∀ h, 0 < Z h)
    (hfactor : ∀ h, Z h / Z 0 = Real.exp (N * h) * ∏ i,
      ‖(Real.exp (-2 * h) : ℂ) - Complex.exp (-2 * (θ i : ℂ) * Complex.I)‖ /
      ‖1 - Complex.exp (-2 * (θ i : ℂ) * Complex.I)‖) :
    (∀ h, Real.log (Z h) / N - Real.log (Z 0) / N =
      (∑ i, Real.log (1 + Real.sinh h ^ 2 / Real.sin (θ i) ^ 2)) / (2 * N)) ∧
    ∀ h, HasDerivAt (fun t => Real.log (Z t) / N)
      (Real.sinh h * Real.cosh h * ((∑ i, 1 / (Real.sinh h ^ 2 + Real.sin (θ i) ^ 2)) / N)) h := by
  have hpressure (h : ℝ) : Real.log (Z h) / N - Real.log (Z 0) / N =
      (∑ i, Real.log (1 + Real.sinh h ^ 2 / Real.sin (θ i) ^ 2)) / (2 * N) := by
    have hterm (i : Fin N) : 1 + Real.sinh h ^ 2 / Real.sin (θ i) ^ 2 ≠ 0 := by
      positivity
    have hsq := congrArg (fun r : ℝ => Real.log (r ^ 2)) (hfactor h)
    rw [Real.log_pow, Real.log_div (hZ h).ne' (hZ 0).ne', mul_pow, ← Finset.prod_pow] at hsq
    simp_rw [fun i => pressure_ratio_sq h (θ i) (hθ i)] at hsq
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← mul_assoc, Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun i _ => hterm i),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_exp, Real.log_exp, Real.log_prod (fun i _ => hterm i), Nat.cast_ofNat] at hsq
    field_simp
    linarith only [hsq]
  refine ⟨hpressure, fun h => ?_⟩
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    pressure_log_deriv h _ (sq_pos_of_ne_zero (hθ i))
  refine ((hsum.div_const (2 * (N : ℝ))).add_const (Real.log (Z 0) / N)).congr_deriv
    ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun t => sub_eq_iff_eq_add.mp (hpressure t))
  rw [← Finset.mul_sum]
  ring

/-- Equation (7.1) at every weak limit of the empirical zero measures.
The finite pressure derivative converges by thermodynamic uniqueness.
The bounded test used here stays finite even at zero. -/
public theorem sec7_2_real_transform_proof (N : ℕ → ℕ) (θ : (n : ℕ) → Fin (N n) → ℝ)
    (m : ℝ → ℝ) (P : ℕ → ℝ → ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hsupp : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1)
    (hweak : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) →
      Tendsto (fun n => (∑ i, g (Real.sin (θ n i) ^ 2)) / N n) atTop (𝓝 (∫ x, g x ∂μ)))
    (hder : ∀ n h, HasDerivAt (P n)
      (Real.sinh h * Real.cosh h * ((∑ i, 1 / (Real.sinh h ^ 2 + Real.sin (θ n i) ^ 2)) / N n)) h)
    (hmag : ∀ h, 0 < h → Tendsto (fun n => deriv (P n) h) atTop (𝓝 (m h))) :
    ∀ h : ℝ, 0 < h →
      (∫ x, 1 / (Real.sinh h ^ 2 + x) ∂μ) = m h / (Real.sinh h * Real.cosh h) := by
  intro h hh
  -- Weak convergence already gives the integral over the full measure for this test.
  have _ := hsupp
  have hs := Real.sinh_pos_iff.mpr hh
  have hc : ContinuousOn (fun x => 1 / (Real.sinh h ^ 2 + x)) (Icc (0 : ℝ) 1) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id) fun x hx =>
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hs) hx.1).ne'
  rw [eq_div_iff (mul_pos hs (Real.cosh_pos h)).ne', mul_comm]
  exact tendsto_nhds_unique ((hweak _ hc).const_mul _)
    ((hmag h hh).congr fun n => (hder n h).deriv)

end IsingMag
