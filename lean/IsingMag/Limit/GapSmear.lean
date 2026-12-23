-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.GapLaw

/-!
# The mean of the absolute value of a smear, uniformly in the coupling

`gap_exists_abs_blockField_le`: in the zero-field state at every coupling up to the critical one, the
mean of the absolute value of `X_R(f)` is at most a constant times a continuous seminorm of `f`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

/-- The variance of a combination of spins at zero field is at most the critical one with the absolute
values of the coefficients. -/
theorem gap_covar_linearSum_le {β : ℝ} (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling)
    (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (hplusc : Tendsto (plusMean criticalCoupling) atTop (𝓝 0)) (A : Finset Site) (d : Site → ℝ) :
    covar β (constField 0) (linearSum A d) (linearSum A d)
      ≤ covar criticalCoupling (constField 0) (linearSum A fun z => |d z|)
          (linearSum A fun z => |d z|) := by
  rw [covar_linearSum_linearSum hβ hplus, covar_linearSum_linearSum criticalCoupling_nonneg hplusc]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  rw [gap_covar_spin hβ hβc, gap_covar_spin criticalCoupling_nonneg le_rfl, ← abs_mul]
  exact mul_le_mul (le_abs_self _) (gap_stateCorr_le hβ hβc _) (stateCorr_nonneg hβ _) (abs_nonneg _)

/-- The square of the mean of `|X|` is at most the mean of `X²`. -/
theorem gap_sq_mean_abs_le (β : ℝ) (g : Site → ℝ) {X : (Site → Bool) → ℝ} (hX : Continuous X) :
    stateExpect β g (fun σ => |X σ|) ^ 2 ≤ stateExpect β g fun σ => X σ * X σ := by
  have h2 : 0 ≤ covar β g (fun σ => |X σ|) fun σ => |X σ| := by
    rw [covar, ProbabilityTheory.covariance_self hX.abs.measurable.aemeasurable]
    exact ProbabilityTheory.variance_nonneg _ _
  rw [covar_eq _ _ hX.abs hX.abs] at h2
  simp only [abs_mul_abs_self] at h2
  rw [sq]
  linarith

/-- The mean of the absolute value of a smear is at most a constant times a continuous seminorm,
uniformly in the coupling. -/
theorem gap_exists_abs_blockField_le {Δ : ℝ} (hin : CriticalInputs Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 ≤ β → β ≤ criticalCoupling → ∀ R : ℝ, 1 ≤ R →
      ∀ f : 𝓢(Space, ℝ), HasCompactSupport f →
        stateExpect β (constField 0) (fun σ => |blockField (criticalScale R) R σ f|)
          ≤ C * decaySeminorm f := by
  have hβc := criticalCoupling_nonneg
  have hplusc := hin.tendsto_plus
  obtain ⟨C, hC0, hC⟩ := exists_exp_smear_le hβc hin.limit.toZeroFieldMoments hin.plus 0 1 le_rfl
    zero_le_one
  refine ⟨√(2 * C), by positivity, fun β hβ hβi R hR f hf => ?_⟩
  have hplus := gap_tendsto_plusMean hin hβ hβi
  have hs : 0 < criticalScale R := blockScale_pos hβc hR
  set s := criticalScale R with hsdef
  set N := decaySeminorm f with hN
  have hN0 : 0 ≤ N := apply_nonneg _ _
  set X : (Site → Bool) → ℝ := fun σ => blockField s R σ f with hX
  have hXc : Continuous X := (continuous_eval f).comp (blockField_continuous _ _)
  rcases hN0.eq_or_lt with h0 | hNpos
  · -- the test vanishes
    have h1 : ∀ x, f x = 0 := fun x => by
      have h2 := abs_le_decaySeminorm f x
      rw [← hN, ← h0, zero_mul] at h2
      exact abs_nonpos_iff.mp h2
    have h2 : (fun σ => |X σ|) = fun _ => (0 : ℝ) := funext fun σ => by
      simp only [hX, blockField_eq_tsum s hR, h1, zero_mul, tsum_zero, mul_zero, abs_zero]
    change stateExpect β (constField 0) (fun σ => |X σ|) ≤ _
    rw [h2, ← h0, mul_zero]
    simp [stateExpect]
  set A := testSites f R with hA
  set d : Site → ℝ := fun z => s⁻¹ * f (scaled R z) with hd
  set d' : Site → ℝ := fun z => |d z| / N with hd'
  have hXA : X = linearSum A d := funext fun σ => blockField_eq_sum s hR σ hf subset_rfl
  have hsmear : IsSmear criticalCoupling R 1 0 d' := fun z => by
    have h2 : |d z| = s⁻¹ * |f (scaled R z)| := by
      simp only [hd]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hs)]
    simp only [hd']
    rw [abs_div, abs_abs, abs_of_pos hNpos, div_le_iff₀ hNpos, sub_zero, h2]
    calc s⁻¹ * |f (scaled R z)| ≤ s⁻¹ * (N * decay (scaled R z)) :=
          mul_le_mul_of_nonneg_left (abs_le_decaySeminorm f _) (inv_pos.mpr hs).le
      _ = 1 / s * decay (scaled R z) * N := by ring
  have hsum : ∀ σ, spinSum d' σ = linearSum A d' σ := fun σ => spinSum_eq_linearSum (fun z hz => by
    have h2 : f (scaled R z) = 0 := by
      by_contra h
      exact hz ((mem_testSites hf (by linarith)).mpr h)
    simp only [hd', hd, h2, mul_zero, abs_zero, zero_div]) σ
  have hYc : Continuous (linearSum A d') := linearSum_continuous A d'
  -- the second moment in the critical model
  have h4 : stateExpect criticalCoupling (constField 0)
      (fun σ => linearSum A d' σ * linearSum A d' σ) ≤ 2 * C := by
    have h5 := hC R 0 (constField 0) d' hR (fun z => by simp) hsmear
    simp only [hsum] at h5
    calc _ ≤ stateExpect criticalCoupling (constField 0)
          fun σ => 2 * Real.exp |linearSum A d' σ| := by
          refine integral_mono (integrable_of_continuous (hYc.mul hYc) _)
            (integrable_of_continuous (continuous_const.mul (Real.continuous_exp.comp hYc.abs)) _)
            fun σ => ?_
          change linearSum A d' σ * linearSum A d' σ ≤ 2 * Real.exp |linearSum A d' σ|
          have h6 := Real.quadratic_le_exp_of_nonneg (abs_nonneg (linearSum A d' σ))
          rw [sq_abs, sq] at h6
          linarith [abs_nonneg (linearSum A d' σ)]
      _ = 2 * stateExpect criticalCoupling (constField 0)
            fun σ => Real.exp |linearSum A d' σ| := integral_const_mul _ _
      _ ≤ 2 * C := mul_le_mul_of_nonneg_left h5 zero_le_two
  -- comparison
  have h7 : covar β (constField 0) X X ≤ N ^ 2 * (2 * C) := by
    have h8 : (linearSum A fun z => |d z|) = fun σ => N * linearSum A d' σ := funext fun σ => by
      simp only [linearSum, hd', Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      field_simp
    have h9 : stateExpect criticalCoupling (constField 0)
        (fun σ => N * linearSum A d' σ * (N * linearSum A d' σ))
        = N ^ 2 * stateExpect criticalCoupling (constField 0)
          fun σ => linearSum A d' σ * linearSum A d' σ := by
      rw [stateExpect, stateExpect, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      change N * linearSum A d' σ * (N * linearSum A d' σ)
        = N ^ 2 * (linearSum A d' σ * linearSum A d' σ)
      ring
    rw [hXA]
    refine (gap_covar_linearSum_le hβ hβi hplus hplusc A d).trans ?_
    have hZc : Continuous fun σ => N * linearSum A d' σ := continuous_const.mul hYc
    rw [h8, covar_eq _ _ hZc hZc, h9]
    refine (sub_le_self _ (mul_self_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_left h4 (sq_nonneg N)
  have h3 : stateExpect β (constField 0) X = 0 :=
    gap_expect_odd hβ hplus hR (continuous_eval f) fun T => rfl
  rw [covar_eq _ _ hXc hXc, h3, zero_mul, sub_zero] at h7
  refine le_of_sq_le_sq (((gap_sq_mean_abs_le β _ hXc).trans h7).trans (le_of_eq ?_))
    (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

end IsingMag
