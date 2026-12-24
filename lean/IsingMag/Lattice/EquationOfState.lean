-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Pressure
public import IsingMag.Lattice.PartitionZeros
import IsingMag.Proofs.ZeroLimit
import IsingMag.Proofs.StateLimit
import IsingMag.Proofs.State
import IsingMag.Proofs.Zeros
import IsingMag.Proofs.Pressure
import IsingMag.Proofs.Extension
import IsingMag.Proofs.Inversion

/-!
# The equation of state of the critical model

All parts of Theorem 1.3 for the zero-field correlations at a coupling `β ≥ 0` at which the two
printed results of Huang hold.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace IsingMag

theorem criticalCoupling_nonneg : 0 ≤ criticalCoupling :=
  Real.sInf_nonneg fun _ h => h.1

theorem equation_of_state_at {β : ℝ} (hβ : 0 ≤ β) (Δ : ℝ)
    (hmom : ZeroFieldMoments (stateCorr β) Δ)
    (hplus : PlusBoundaryBound (stateCorr β) (plusMean β)) :
    ∃ (P m : ℝ → ℝ) (μ : Measure ℝ) (M : ℝ), 0 < M ∧
      (∀ h, Tendsto (fun n => pressureBox β n h) atTop (𝓝 (P h))) ∧
      (∀ h, ∀ τ : ℕ → Site → ℝ, (∀ n x, |τ n x| ≤ 1) →
        Tendsto (fun n => boxMean β (cube n)
          (fun x => h + boundaryField β (cube n) (τ n) x) 0) atTop (𝓝 (m h))) ∧
      (∀ h, HasDerivAt P (m h) h) ∧
      (∀ j : ℕ,
        TendstoLocallyUniformlyOn
          (fun R => iteratedDeriv j fun t => bScale (blockScale (stateCorr β)) R
            * m (t / blockScale (stateCorr β) R))
          (iteratedDeriv j fun t => M * t ^ pExp Δ) atTop (Ioi 0) ∧
        TendstoLocallyUniformlyOn
          (fun R => iteratedDeriv j fun t => R ^ 3 * (P (t / blockScale (stateCorr β) R) - P 0))
          (iteratedDeriv j fun t => M / (1 + pExp Δ) * t ^ (1 + pExp Δ)) atTop (Ioi 0)) ∧
      (∀ t, 0 < t → Tendsto (fun h => m (t * h) / m h) (𝓝[>] 0) (𝓝 (t ^ pExp Δ))) ∧
      IsProbabilityMeasure μ ∧ μ (Icc 0 1)ᶜ = 0 ∧
      (∀ F : ℝ → ℝ, Continuous F →
        Tendsto (fun n => zeroAverage β (cube n) F) atTop (𝓝 (∫ x, F x ∂μ))) ∧
      ∀ u : ℝ, 0 < u →
        Tendsto (fun R => R ^ 3 * μ.real (Icc 0 (u / blockScale (stateCorr β) R ^ 2))) atTop
          (𝓝 (M * Real.sin (Real.pi * alphaExp Δ) / (Real.pi * alphaExp Δ) * u ^ alphaExp Δ)) := by
  have hΔ1 := hmom.lower
  have hΔ2 := hmom.upper
  set s := blockScale (stateCorr β)
  set m := magnetization β
  have hs_pos : ∀ R, 1 ≤ R → 0 < s R := fun R hR => blockScale_pos hβ hR
  have hs_cont : ContinuousOn s (Ici 1) := blockScale_continuousOn hβ
  have hs_mono : StrictMonoOn s (Ici 1) := blockScale_strictMono hβ
  have hs : Tendsto s atTop atTop := tendsto_blockScale hβ
  have hs_rv : ∀ a, 0 < a → Tendsto (fun R => s (a * R) / s R) atTop (𝓝 (a ^ yh Δ)) :=
    fun a ha => tendsto_blockScale_ratio hβ hmom ha
  have hp0 := tendsto_plusMean hβ hmom hplus
  obtain ⟨P, hP⟩ := exists_pressure hβ hp0
  let N : ℕ → ℕ := fun n => (cube n).card
  have hN : ∀ n, 0 < N n := fun n => Finset.card_pos.mpr ⟨0, zero_mem_cube n⟩
  let Z : ℕ → ℝ → ℝ := fun n h => partitionFn (fun u v : cube n => coupling β u v) fun _ => h
  have hZpos : ∀ n h, 0 < Z n h := fun n h => partitionFn_pos _ _
  choose θ hθ hfactor havg using fun n => exists_angles hβ (cube n) (N n) rfl
  let Q : ℕ → ℝ → ℝ := fun n h => Real.log (Z n h) / N n
  have hQP : ∀ h, Tendsto (fun n => Q n h) atTop (𝓝 (P h)) := hP
  have hderQ : ∀ n h, HasDerivAt (Q n) (boxAverage β n h) h := fun n h => hasDerivAt_pressureBox β n h
  have hderivQ : ∀ n, deriv (Q n) = boxAverage β n := fun n => funext fun h => (hderQ n h).deriv
  have hm : ∀ h, Tendsto (fun n => deriv (Q n) h) atTop (𝓝 (m h)) := fun h => by
    simp only [hderivQ]
    exact tendsto_boxAverage hβ hp0 h
  have hmono : ∀ n, Monotone (deriv (Q n)) := fun n => by
    rw [hderivQ]
    exact boxAverage_mono hβ n
  have hmc : Continuous m := continuous_magnetization dingSongSunComparison hβ hp0
  have hder := fun n => (sec7_2_pressure_proof (N n) (hN n) (θ n) (hθ n) (Z n)
    (hZpos n) (hfactor n)).2
  obtain ⟨hmm, hPm⟩ := sec7_1_pressure_limit_proof P m Q
    (fun n h => (hder n h).differentiableAt) hmono hQP hm hmc
  have hm0 : 0 ≤ m 0 := by
    apply ge_of_tendsto (hm 0)
    exact Eventually.of_forall fun n => by rw [(hder n 0).deriv]; simp
  -- the zero measure and its transform
  obtain ⟨μ, hμ, hsupp, hweak⟩ := sec7_2_zero_limit_proof N hN θ m
    (fun h _ => (hm h).congr fun n => (hder n h).deriv)
  let _ : IsProbabilityMeasure μ := hμ
  have hμpos : ∀ᵐ x ∂μ, 0 ≤ x := hsupp.mono fun _ hx => hx.1
  have htransform := sec7_2_real_transform_proof N θ m Q μ hsupp hweak hder (fun h _ => hm h)
  -- the amplitude
  let I := ∫ x, innerTest x
  have hI : 0 < I := innerTest_integral_pos
  let riemann : ℝ → ℝ := fun R => riemannSum R / I
  have hsum : Tendsto riemann atTop (𝓝 1) := by
    have h := tendsto_riemannSum.div_const I
    rwa [div_self hI.ne'] at h
  let F := fun R => bScale s R * m (1 / s R)
  have hmean : ∃ l, Tendsto (fun R => F R * riemann R) atTop (𝓝 l) := by
    obtain ⟨l, hl⟩ := exists_amplitude hβ hmom hplus
    refine ⟨l / I, (hl.div_const I).congr fun R => ?_⟩
    simp only [F, riemann]
    ring
  have hlower := exists_amplitude_lower hβ hmom hplus
  have hunit : ∃ C : ℝ, ∀ᶠ R in atTop, F R ≤ C := by
    obtain ⟨l, hl⟩ := hmean
    obtain ⟨C, hC⟩ := exists_gt (l / 1)
    have hsmall := (hl.div hsum one_ne_zero).eventually_lt_const hC
    refine ⟨C, ?_⟩
    filter_upwards [hsmall, hsum.eventually_ne one_ne_zero] with R hR hn
    change F R * riemann R / riemann R < C at hR
    rw [mul_div_cancel_right₀ _ hn] at hR
    exact hR.le
  have hext := sec7_3_extension_proof s m hs μ hμpos htransform hunit
  obtain ⟨M, hM, _, hrv, hmag, _, hall⟩ := thm_1_3_state_proof Δ (by linarith) (by linarith)
    s hs_pos hs_cont hs_mono hs_rv m (hmm.monotoneOn _) hm0 (fun R => F R * riemann R) riemann
    (Eventually.of_forall fun _ => rfl) hmean hsum hlower P (fun h _ => hPm h)
    (hPm 0).continuousAt.continuousWithinAt hext
  have hp : 0 < pExp Δ := div_pos (by linarith) (show 0 < 3 - Δ by linarith)
  have hp1 : pExp Δ < 1 := (div_lt_one (show 0 < 3 - Δ by linarith)).mpr (by linarith)
  have hcount := (thm_1_3_zeros_proof (pExp Δ) M hp hp1 hM s m hs μ hμpos
    htransform hmag sec7_3_stieltjes_continuity_proof).2
  refine ⟨P, m, μ, M, hM, hP, fun h τ _ => tendsto_magnetization dingSongSunComparison hβ hp0 h τ,
    hPm, hall, hrv, hμ, ?_, fun F hF => ?_, hcount⟩
  · exact mem_ae_iff.mp hsupp
  · refine (hweak F hF.continuousOn).congr fun n => ?_
    exact havg n F

end IsingMag
