-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Products of limits in mean

A bound for the mean of a product passes to limits in mean of both factors.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped ENNReal

namespace IsingMag

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem point_exists_subseq_ae {f : Ω → ℝ} {f' : ℕ → Ω → ℝ} (hf' : ∀ k, Integrable (f' k) μ)
    (hf : Integrable f μ) (h : Tendsto (fun k => ∫ ω, |f ω - f' k ω| ∂μ) atTop (𝓝 0)) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      ∀ᵐ ω ∂μ, Tendsto (fun k => f' (n k) ω) atTop (𝓝 (f ω)) := by
  have h1 : Tendsto (fun k => eLpNorm (f' k - f) 1 μ) atTop (𝓝 0) := by
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h
    rw [ENNReal.ofReal_zero] at h2
    refine h2.congr fun k => ?_
    rw [eLpNorm_one_eq_lintegral_enorm ((hf' k).sub hf).aestronglyMeasurable, Function.comp_apply]
    have h3 := ofReal_integral_norm_eq_lintegral_enorm ((hf' k).sub hf)
    rw [← h3]
    refine congrArg ENNReal.ofReal (integral_congr_ae (Eventually.of_forall fun ω => ?_))
    change |f ω - f' k ω| = ‖f' k ω - f ω‖
    rw [abs_sub_comm, Real.norm_eq_abs]
  exact (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero h1).exists_seq_tendsto_ae

theorem tendsto_integral_abs {f : Ω → ℝ} {f' : ℕ → Ω → ℝ} (hf' : ∀ k, Integrable (f' k) μ)
    (hf : Integrable f μ) (h : Tendsto (fun k => ∫ ω, |f ω - f' k ω| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ ω, |f' k ω| ∂μ) atTop (𝓝 (∫ ω, |f ω| ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h
  rw [← integral_sub (hf' k).abs hf.abs]
  refine norm_integral_le_of_norm_le (hf.sub (hf' k)).abs (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_sub_comm (f ω)]
  exact abs_abs_sub_abs_le_abs_sub _ _

/-- If the means of the products `f' k * g' k` are bounded by the products of the means, the same holds
for the limits in mean `f` and `g`. -/
theorem integral_abs_mul_le_of_tendsto {f g : Ω → ℝ} {f' g' : ℕ → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf' : ∀ k, Integrable (f' k) μ) (hg' : ∀ k, Integrable (g' k) μ) (hf : Integrable f μ)
    (hg : Integrable g μ) (h1 : Tendsto (fun k => ∫ ω, |f ω - f' k ω| ∂μ) atTop (𝓝 0))
    (h2 : Tendsto (fun k => ∫ ω, |g ω - g' k ω| ∂μ) atTop (𝓝 0))
    (hi : ∀ k, Integrable (fun ω => f' k ω * g' k ω) μ)
    (hb : ∀ k, ∫ ω, |f' k ω * g' k ω| ∂μ ≤ C * (∫ ω, |f' k ω| ∂μ) * ∫ ω, |g' k ω| ∂μ) :
    Integrable (fun ω => f ω * g ω) μ ∧
      ∫ ω, |f ω * g ω| ∂μ ≤ C * (∫ ω, |f ω| ∂μ) * ∫ ω, |g ω| ∂μ := by
  obtain ⟨n, hn, hae⟩ := point_exists_subseq_ae hf' hf h1
  obtain ⟨m, hm, hae'⟩ := point_exists_subseq_ae (fun k => hg' (n k)) hg (h2.comp hn.tendsto_atTop)
  have hnm : Tendsto (fun k => n (m k)) atTop atTop := hn.tendsto_atTop.comp hm.tendsto_atTop
  set A := ∫ ω, |f ω| ∂μ
  set B := ∫ ω, |g ω| ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => abs_nonneg _
  have hlim : Tendsto (fun k => ENNReal.ofReal
      (C * (∫ ω, |f' (n (m k)) ω| ∂μ) * ∫ ω, |g' (n (m k)) ω| ∂μ)) atTop
      (𝓝 (ENNReal.ofReal (C * A * B))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((((tendsto_integral_abs hf' hf h1).comp hnm).const_mul C).mul
        ((tendsto_integral_abs hg' hg h2).comp hnm))
  have hkey : ∫⁻ ω, ‖f ω * g ω‖ₑ ∂μ ≤ ENNReal.ofReal (C * A * B) := by
    calc ∫⁻ ω, ‖f ω * g ω‖ₑ ∂μ
        ≤ ∫⁻ ω, liminf (fun k => ‖f' (n (m k)) ω * g' (n (m k)) ω‖ₑ) atTop ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae, hae'] with ω h1 h2
          have h3 : Tendsto (fun k => ‖f' (n (m k)) ω * g' (n (m k)) ω‖ₑ) atTop
              (𝓝 ‖f ω * g ω‖ₑ) :=
            (continuous_enorm.tendsto _).comp ((h1.comp hm.tendsto_atTop).mul h2)
          exact h3.liminf_eq.ge
      _ ≤ liminf (fun k => ∫⁻ ω, ‖f' (n (m k)) ω * g' (n (m k)) ω‖ₑ ∂μ) atTop :=
          lintegral_liminf_le' fun k => (hi _).aestronglyMeasurable.enorm
      _ ≤ liminf (fun k => ENNReal.ofReal
            (C * (∫ ω, |f' (n (m k)) ω| ∂μ) * ∫ ω, |g' (n (m k)) ω| ∂μ)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
          rw [← ofReal_integral_norm_eq_lintegral_enorm (hi _)]
          exact ENNReal.ofReal_le_ofReal (hb _)
      _ = ENNReal.ofReal (C * A * B) := hlim.liminf_eq
  have hint : Integrable (fun ω => f ω * g ω) μ :=
    ⟨hf.aestronglyMeasurable.mul hg.aestronglyMeasurable, hkey.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_norm_eq_lintegral_enorm hint] at hkey
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hkey

theorem tendsto_mean_sub_const {f : Ω → ℝ} {f' : ℕ → Ω → ℝ}
    (h1 : Tendsto (fun k => ∫ ω, |f ω - f' k ω| ∂μ) atTop (𝓝 0)) (c : Ω → ℝ) :
    Tendsto (fun k => ∫ ω, |f ω - c ω - (f' k ω - c ω)| ∂μ) atTop (𝓝 0) := by
  simpa only [sub_sub_sub_cancel_right] using h1

/-- If the products of differences are bounded by the products of the means, the products converge in
mean. -/
theorem tendsto_mul_in_mean {f g : Ω → ℝ} {f' g' : ℕ → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf' : ∀ k, Integrable (f' k) μ) (hg' : ∀ k, Integrable (g' k) μ) (hf : Integrable f μ)
    (hg : Integrable g μ) (h1 : Tendsto (fun k => ∫ ω, |f ω - f' k ω| ∂μ) atTop (𝓝 0))
    (h2 : Tendsto (fun k => ∫ ω, |g ω - g' k ω| ∂μ) atTop (𝓝 0))
    (hi : ∀ k l, Integrable (fun ω => f' k ω * g' l ω) μ)
    (hb1 : ∀ k l, ∫ ω, |(f' l ω - f' k ω) * g' l ω| ∂μ
      ≤ C * (∫ ω, |f' l ω - f' k ω| ∂μ) * ∫ ω, |g' l ω| ∂μ)
    (hb2 : ∀ k l, ∫ ω, |f' k ω * (g' l ω - g' k ω)| ∂μ
      ≤ C * (∫ ω, |f' k ω| ∂μ) * ∫ ω, |g' l ω - g' k ω| ∂μ) :
    Integrable (fun ω => f ω * g ω) μ ∧
      Tendsto (fun k => ∫ ω, |f ω * g ω - f' k ω * g' k ω| ∂μ) atTop (𝓝 0) := by
  have hA : ∀ k, Integrable (fun ω => (f ω - f' k ω) * g ω) μ ∧
      ∫ ω, |(f ω - f' k ω) * g ω| ∂μ ≤ C * (∫ ω, |f ω - f' k ω| ∂μ) * ∫ ω, |g ω| ∂μ := fun k =>
    integral_abs_mul_le_of_tendsto (f' := fun l ω => f' l ω - f' k ω) hC
      (fun l => (hf' l).sub (hf' k)) hg' (hf.sub (hf' k)) hg (tendsto_mean_sub_const h1 _) h2
      (fun l => (((hi l l).sub (hi k l)).congr (Eventually.of_forall fun ω => (sub_mul _ _ _).symm)))
      (hb1 k)
  have hB : ∀ k, Integrable (fun ω => f' k ω * (g ω - g' k ω)) μ ∧
      ∫ ω, |f' k ω * (g ω - g' k ω)| ∂μ ≤ C * (∫ ω, |f' k ω| ∂μ) * ∫ ω, |g ω - g' k ω| ∂μ := fun k =>
    integral_abs_mul_le_of_tendsto (f' := fun _ => f' k) (g' := fun l ω => g' l ω - g' k ω) hC
      (fun _ => hf' k) (fun l => (hg' l).sub (hg' k)) (hf' k) (hg.sub (hg' k))
      (by simp only [sub_self, abs_zero, integral_zero, tendsto_const_nhds_iff])
      (tendsto_mean_sub_const h2 _)
      (fun l => (((hi k l).sub (hi k k)).congr (Eventually.of_forall fun ω => (mul_sub _ _ _).symm)))
      (hb2 k)
  have hsplit : ∀ k ω, f ω * g ω - f' k ω * g' k ω
      = (f ω - f' k ω) * g ω + f' k ω * (g ω - g' k ω) := fun k ω => by ring
  have hint : ∀ k, Integrable (fun ω => f ω * g ω - f' k ω * g' k ω) μ := fun k =>
    ((hA k).1.add (hB k).1).congr (Eventually.of_forall fun ω => (hsplit k ω).symm)
  refine ⟨((hint 0).add (hi 0 0)).congr (Eventually.of_forall fun ω => sub_add_cancel _ _), ?_⟩
  have hlim : Tendsto (fun k => C * (∫ ω, |f ω - f' k ω| ∂μ) * (∫ ω, |g ω| ∂μ)
      + C * (∫ ω, |f' k ω| ∂μ) * ∫ ω, |g ω - g' k ω| ∂μ) atTop (𝓝 0) := by
    have h := ((h1.const_mul C).mul_const (∫ ω, |g ω| ∂μ)).add
      (((tendsto_integral_abs hf' hf h1).const_mul C).mul h2)
    simpa only [mul_zero, zero_mul, add_zero] using h
  refine squeeze_zero (fun k => integral_nonneg fun _ => abs_nonneg _) (fun k => ?_) hlim
  refine le_trans ?_ (add_le_add (hA k).2 (hB k).2)
  rw [← integral_add (hA k).1.abs (hB k).1.abs]
  refine integral_mono (hint k).abs ((hA k).1.abs.add (hB k).1.abs) fun ω => ?_
  change |f ω * g ω - f' k ω * g' k ω| ≤ |_| + |_|
  rw [hsplit]
  exact abs_add_le _ _

end IsingMag
