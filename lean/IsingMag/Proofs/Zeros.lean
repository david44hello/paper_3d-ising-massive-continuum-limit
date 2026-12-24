-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Objects
public import IsingMag.Proofs.StieltjesContinuity
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import IsingMag.Proofs.Integrals
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The scaled Stieltjes transform and the counting law for Lee–Yang zeros. -/

open Filter Topology Set MeasureTheory

namespace IsingMag

private theorem tendsto_scaled_arsinh {s : ℝ → ℝ} (hs : Tendsto s atTop atTop)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun R => s R * Real.arsinh (t / s R)) atTop (𝓝 t) := by
  have harg : Tendsto (fun R => t / s R) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hs.const_div_atTop t, ?_⟩
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with R hR
    exact div_pos ht hR
  have hder : Tendsto (fun x : ℝ => x⁻¹ * Real.arsinh x) (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.hasDerivAt_arsinh 0).tendsto_slope_zero_right
  simpa only [Function.comp_def, inv_div, ← mul_assoc, mul_div_cancel₀ _ ht.ne', mul_one]
    using (hder.comp harg).const_mul t

/-- Rewriting the kernel before integrating keeps the scale factor explicit. -/
private theorem scaled_stieltjes_eq {s m : ℝ → ℝ} {μ : Measure ℝ} {R z : ℝ}
    (hR : 0 < s R) (hz : 0 < z)
    (htransform : ∀ h : ℝ, 0 < h →
      (∫ x, 1 / (Real.sinh h ^ 2 + x) ∂μ) = m h / (Real.sinh h * Real.cosh h)) :
    let h := Real.arsinh (Real.sqrt z / s R)
    R ^ 3 * (∫ x, 1 / (z + s R ^ 2 * x) ∂μ) =
      bScale s R * m h / (Real.sqrt z * Real.cosh h) := by
  intro h
  have ht := Real.sqrt_pos.mpr hz
  have hh : 0 < h := Real.arsinh_pos_iff.mpr (div_pos ht hR)
  have hsh : Real.sinh h = Real.sqrt z / s R := Real.sinh_arsinh _
  have hkernel (x : ℝ) :
      1 / (z + s R ^ 2 * x) = 1 / s R ^ 2 * (1 / (Real.sinh h ^ 2 + x)) := by
    rw [one_div_mul_one_div, hsh, div_pow, Real.sq_sqrt hz.le, mul_add,
      mul_div_cancel₀ _ (pow_ne_zero 2 hR.ne')]
  rw [integral_congr_ae (Eventually.of_forall hkernel), integral_const_mul,
    htransform h hh, hsh, bScale]
  field_simp

/-- Theorem 1.3, the counting law for the thermodynamic measure of x = sin² θ.
We use the real transform (7.1) and the general continuity principle for Stieltjes
transforms. Both the scaled transform limit and its normalization are conclusions. -/
public theorem thm_1_3_zeros_proof (p M : ℝ) (hp : 0 < p) (hp1 : p < 1) (hM : 0 < M)
    (s m : ℝ → ℝ) (hs : Tendsto s atTop atTop) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, 0 ≤ x)
    (htransform : ∀ h : ℝ, 0 < h →
      (∫ x, 1 / (Real.sinh h ^ 2 + x) ∂μ) = m h / (Real.sinh h * Real.cosh h))
    (hmag : TendstoLocallyUniformlyOn (fun R t => bScale s R * m (t / s R))
      (fun t => M * t ^ p) atTop (Ioi 0))
    (hcont : StieltjesContinuity) :
    let α := (1 + p) / 2
    (∀ z : ℝ, 0 < z → Tendsto (fun R => R ^ 3 * ∫ x, 1 / (z + s R ^ 2 * x) ∂μ)
      atTop (𝓝 (M * z ^ (α - 1)))) ∧
    ∀ u : ℝ, 0 < u → Tendsto (fun R => R ^ 3 * μ.real (Icc 0 (u / s R ^ 2)))
      atTop (𝓝 (M * Real.sin (Real.pi * α) / (Real.pi * α) * u ^ α)) := by
  intro α
  have hlim (z : ℝ) (hz : 0 < z) :
      Tendsto (fun R => R ^ 3 * ∫ x, 1 / (z + s R ^ 2 * x) ∂μ)
        atTop (𝓝 (M * z ^ (α - 1))) := by
    have ht := Real.sqrt_pos.mpr hz
    have harg : Tendsto (fun R => s R * Real.arsinh (Real.sqrt z / s R))
        atTop (𝓝[Ioi 0] (Real.sqrt z)) := by
      rw [isOpen_Ioi.nhdsWithin_eq ht]
      exact tendsto_scaled_arsinh hs ht
    have hnum := hmag.tendsto_comp (continuousWithinAt_const.mul
      (continuousWithinAt_id.rpow_const (Or.inl ht.ne'))) ht harg
    have hcosh : Tendsto (fun R => Real.cosh (Real.arsinh (Real.sqrt z / s R)))
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.arsinh_zero, Real.cosh_zero] using
        (Real.continuous_cosh.tendsto _).comp (hs.const_div_atTop (Real.sqrt z)).arsinh
    have hvalue : M * Real.sqrt z ^ p / (Real.sqrt z * 1) = M * z ^ (α - 1) := by
      rw [mul_one, mul_div_assoc, Real.sqrt_eq_rpow, ← Real.rpow_mul hz.le,
        ← Real.rpow_sub hz, show 1 / 2 * p - 1 / 2 = α - 1 by dsimp [α]; ring]
    rw [← hvalue]
    refine (hnum.div (hcosh.const_mul _) (mul_pos ht one_pos).ne').congr' ?_
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with R hR
    simp only [Pi.div_apply, mul_div_cancel_left₀ _ hR.ne']
    exact (scaled_stieltjes_eq hR hz htransform).symm
  refine ⟨hlim, ?_⟩
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
  obtain ⟨hbeta, hmass⟩ := sec7_3_beta_integral_proof α M hα0 hα1
  let f := fun x : ℝ => M * Real.sin (Real.pi * α) / Real.pi * x ^ (α - 1)
  have hf : ContinuousOn f (Ioi 0) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx => Or.inl (ne_of_gt hx))
  have hfpos (x : ℝ) (hx : 0 < x) : 0 ≤ f x := by
    have hsin := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0)
      (mul_lt_of_lt_one_right Real.pi_pos hα1)
    exact mul_nonneg (div_pos (mul_pos hM hsin) Real.pi_pos).le (Real.rpow_nonneg hx.le _)
  have hint (z : ℝ) (hz : 0 < z) : IntegrableOn (fun x => f x / (z + x)) (Ioi 0) := by
    by_contra hn
    exact (mul_pos hM (Real.rpow_pos_of_pos hz (α - 1))).ne'
      ((hbeta z hz).symm.trans (integral_undef hn))
  intro u hu
  rw [← hmass u hu]
  refine hcont μ (fun R => R ^ 3) (fun R => s R ^ 2) f hsupp ?_ hf hfpos hint ?_ u hu
  · filter_upwards [eventually_gt_atTop 0, hs.eventually (eventually_gt_atTop 0)] with R hR hsR
    exact ⟨pow_pos hR _, pow_pos hsR _⟩
  · intro z hz
    dsimp [f]
    rw [hbeta z hz]
    exact hlim z hz

end IsingMag
