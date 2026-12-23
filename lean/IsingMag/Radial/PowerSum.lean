-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Uniqueness for sums of real powers

An absolutely convergent sum `∑ c_i r ^ μ_i` with `μ_i ≥ 0` that vanishes for `r` in an interval below
one vanishes for all `r` in `(0, 1)`, so the coefficients of the lowest exponent add up to zero.
-/

@[expose] public section

open Filter Topology Set

namespace IsingMag

variable {ι : Type*} {c μ : ι → ℝ}

theorem sum_rpow_eq_zero (hc : Summable fun i => |c i|) (hμ : ∀ i, 0 ≤ μ i) {r₀ : ℝ} (hr0 : 0 ≤ r₀)
    (hr1 : r₀ < 1) (h0 : ∀ r ∈ Ioo r₀ 1, ∑' i, c i * r ^ μ i = 0) :
    ∀ r ∈ Ioo (0 : ℝ) 1, ∑' i, c i * r ^ μ i = 0 := by
  let U : Set ℂ := {z | z.re < 0}
  have hU : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  let F : ℂ → ℂ := fun z => ∑' i, (c i : ℂ) * Complex.exp (z * μ i)
  have hF : DifferentiableOn ℂ F U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hc (fun i => ?_) hU fun i z hz => ?_
    · exact (((differentiable_id.mul_const _).cexp).const_mul _).differentiableOn
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      refine mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr ?_)
      rw [Complex.re_mul_ofReal]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hz) (hμ i)
  have hreal : ∀ r : ℝ, 0 < r → F (Real.log r : ℂ) = ((∑' i, c i * r ^ μ i : ℝ) : ℂ) := fun r hr => by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun i => ?_
    rw [Real.rpow_def_of_pos hr]
    push_cast
    rfl
  have hpre : IsPreconnected U := (convex_halfSpace_re_lt 0).isPreconnected
  set r₁ := (r₀ + 1) / 2 with hr₁
  have h1 : r₀ < r₁ := by rw [hr₁]; linarith
  have h2 : r₁ < 1 := by rw [hr₁]; linarith
  have h3 : 0 < r₁ := hr0.trans_lt h1
  have hz₀ : (Real.log r₁ : ℂ) ∈ U := by
    change (Real.log r₁ : ℂ).re < 0
    rw [Complex.ofReal_re]
    exact Real.log_neg h3 h2
  have hfreq : ∃ᶠ z in 𝓝[≠] (Real.log r₁ : ℂ), F z = 0 := by
    have h4 : Tendsto (fun r : ℝ => (Real.log r : ℂ)) (𝓝[>] r₁) (𝓝[≠] (Real.log r₁ : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact ((Complex.continuous_ofReal.continuousAt.comp
          (Real.continuousAt_log h3.ne')).tendsto).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        intro h5
        have h6 : Real.log r = Real.log r₁ := Complex.ofReal_injective h5
        exact (Real.log_lt_log h3 hr).ne' h6
    refine h4.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT h2] with r hr
    rw [hreal r (h3.trans hr.1), h0 r ⟨h1.trans hr.1, hr.2⟩, Complex.ofReal_zero]
  have hzero := (hF.analyticOnNhd hU).eqOn_zero_of_preconnected_of_frequently_eq_zero hpre hz₀ hfreq
  intro r hr
  have h4 : F (Real.log r : ℂ) = 0 := hzero (by
    change (Real.log r : ℂ).re < 0
    rw [Complex.ofReal_re]
    exact Real.log_neg hr.1 hr.2)
  rw [hreal r hr.1] at h4
  exact_mod_cast h4

/-- If the sum vanishes on an interval and no exponent below `M` occurs, the coefficients of the
exponent `M` add up to zero. -/
theorem tsum_exponent_eq_zero (hc : Summable fun i => |c i|) (hμ : ∀ i, 0 ≤ μ i) {r₀ M : ℝ}
    (hr0 : 0 ≤ r₀) (hr1 : r₀ < 1) (hlow : ∀ i, μ i < M → c i = 0)
    (h0 : ∀ r ∈ Ioo r₀ 1, ∑' i, c i * r ^ μ i = 0) : ∑' i, (if μ i = M then c i else 0) = 0 := by
  classical
  have h1 := sum_rpow_eq_zero hc hμ hr0 hr1 h0
  have h2 : Tendsto (fun r : ℝ => ∑' i, c i * r ^ (μ i - M)) (𝓝[>] 0)
      (𝓝 (∑' i, (if μ i = M then c i else 0))) := by
    refine tendsto_tsum_of_dominated_convergence hc (fun i => ?_) ?_
    · by_cases hi : μ i = M
      · rw [if_pos hi, hi, sub_self]
        simp only [Real.rpow_zero, mul_one]
        exact tendsto_const_nhds
      · rw [if_neg hi]
        rcases lt_or_gt_of_ne hi with h | h
        · rw [hlow i h]
          simp only [zero_mul]
          exact tendsto_const_nhds
        · have h3 : Tendsto (fun r : ℝ => r ^ (μ i - M)) (𝓝[>] 0) (𝓝 0) := by
            have h4 := (Real.continuousAt_rpow_const 0 (μ i - M) (Or.inr (by linarith))).tendsto
            rw [Real.zero_rpow (by linarith)] at h4
            exact h4.mono_left nhdsWithin_le_nhds
          simpa only [mul_zero] using h3.const_mul (c i)
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr i
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hi : μ i < M
      · rw [hlow i hi, abs_zero, zero_mul]
      · refine mul_le_of_le_one_right (abs_nonneg _) ?_
        rw [abs_of_nonneg (Real.rpow_nonneg hr.1.le _)]
        exact Real.rpow_le_one hr.1.le hr.2.le (by linarith [not_lt.mp hi])
  refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
  have h3 : ∀ i, c i * r ^ (μ i - M) = c i * r ^ μ i * (r ^ M)⁻¹ := fun i => by
    rw [Real.rpow_sub hr.1, div_eq_mul_inv, mul_assoc]
  simp only [h3]
  rw [tsum_mul_right, h1 r hr, zero_mul]

end IsingMag
