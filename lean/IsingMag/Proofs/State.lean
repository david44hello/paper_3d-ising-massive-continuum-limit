-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Proofs.Response

/-! # From a single unit-integral smear to the common amplitude -/

open Filter Topology Set

namespace IsingMag

/-- Theorem 1.3, a single positive amplitude for magnetization and pressure.
The mean of a unit-integral smear converges by the field limit, its normalized
Riemann sum tends to one and (2.3) gives a uniform lower bound. -/
public theorem thm_1_3_state_proof (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ3 : Δ < 3) (s : ℝ → ℝ)
    (hs_pos : ∀ R, 1 ≤ R → 0 < s R) (hs_cont : ContinuousOn s (Ici 1))
    (hs_mono : StrictMonoOn s (Ici 1))
    (hs_rv : ∀ a, 0 < a → Tendsto (fun R => s (a * R) / s R) atTop (𝓝 (a ^ yh Δ)))
    (m : ℝ → ℝ) (hm_mono : MonotoneOn m (Ici 0)) (hm0 : 0 ≤ m 0)
    (mean riemann : ℝ → ℝ) (hmean : ∀ᶠ R in atTop,
      mean R = bScale s R * m (1 / s R) * riemann R)
    (hlimit : ∃ l, Tendsto mean atTop (𝓝 l)) (hsum : Tendsto riemann atTop (𝓝 1))
    (hbound : ∃ c : ℝ, 0 < c ∧ ∀ᶠ R in atTop, c ≤ bScale s R * m (1 / s R))
    (P : ℝ → ℝ) (hP : ∀ h, 0 < h → HasDerivAt P (m h) h)
    (hP0 : ContinuousWithinAt P (Ici 0) 0)
    (hext : ∀ a b : ℝ, 0 < a → a < b →
      ∃ U : Set ℂ, IsOpen U ∧ (∀ t ∈ Icc a b, (t : ℂ) ∈ U) ∧
        ∃ B : ℝ, 0 < B ∧ ∃ F : ℝ → ℂ → ℂ, ∀ᶠ R in atTop,
          DifferentiableOn ℂ (F R) U ∧ (∀ z ∈ U, ‖F R z‖ ≤ B) ∧
          ∀ t ∈ Icc a b, F R t = ((bScale s R * m (t / s R) : ℝ) : ℂ)) :
    ∃ M : ℝ, 0 < M ∧ Tendsto (fun R => bScale s R * m (1 / s R)) atTop (𝓝 M) ∧
      (∀ t, 0 < t → Tendsto (fun h => m (t * h) / m h) (𝓝[>] 0) (𝓝 (t ^ pExp Δ))) ∧
      TendstoLocallyUniformlyOn (fun R t => bScale s R * m (t / s R))
        (fun t => M * t ^ pExp Δ) atTop (Ioi 0) ∧
      TendstoLocallyUniformlyOn (fun R t => R ^ 3 * (P (t / s R) - P 0))
        (fun t => M / (1 + pExp Δ) * t ^ (1 + pExp Δ)) atTop (Ioi 0) ∧
      ∀ j : ℕ,
        TendstoLocallyUniformlyOn (fun R => iteratedDeriv j (fun t => bScale s R * m (t / s R)))
          (iteratedDeriv j (fun t : ℝ => M * t ^ pExp Δ)) atTop (Ioi 0) ∧
        TendstoLocallyUniformlyOn (fun R => iteratedDeriv j (fun t => R ^ 3 * (P (t / s R) - P 0)))
          (iteratedDeriv j (fun t : ℝ => M / (1 + pExp Δ) * t ^ (1 + pExp Δ))) atTop (Ioi 0) := by
  obtain ⟨M, hmeanlim⟩ := hlimit
  have hMlim : Tendsto (fun R => bScale s R * m (1 / s R)) atTop (𝓝 M) := by
    have hquot := hmeanlim.div hsum one_ne_zero
    rw [div_one] at hquot
    apply hquot.congr'
    filter_upwards [hmean, hsum.eventually_ne one_ne_zero] with R he hr
    change mean R / riemann R = _
    rw [he, mul_div_cancel_right₀ _ hr]
  obtain ⟨c, hc, hlow⟩ := hbound
  have hM := hc.trans_le (ge_of_tendsto hMlim hlow)
  obtain ⟨_, hmag, hrv⟩ := thm_1_3_magnetization_proof Δ hΔ0 hΔ3 s hs_pos hs_cont
    hs_mono hs_rv m hm_mono hm0 M hM hMlim
  have hder := (thm_1_3_all_derivatives_proof Δ hΔ0 hΔ3 s hs_pos hs_cont hs_mono hs_rv
    m hm_mono hm0 M hM hMlim P hP hP0 hext).1
  refine ⟨M, hM, hMlim, hrv, hmag, ?_, hder⟩
  simpa only [iteratedDeriv_zero] using (hder 0).2

end IsingMag
