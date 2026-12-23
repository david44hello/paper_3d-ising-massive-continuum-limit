-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.MassiveScale
public import IsingMag.Limit.GapLimit

/-!
# The rescaled fields below the critical coupling as a scaling family

* `ThermalUnits.oscillation`: the oscillation bound at the scale `ξ`, from the printed bound below the
  radius of stability.
* `MassFamily.scalingFamily`: the couplings `β ↑ β_c` with the scales `ξ` and the limit law `Q s` satisfy
  all the hypotheses of the theorem on the gap.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E θ : ℝ} {V K : ℝ → ℝ} {M : (k : ℕ) → ℝ → (Fin k → CTest) → ℝ}
  {Q : ℝ → ProbabilityMeasure StrongField}

/-- For every tolerance the pair function is stable through a small multiple of `ξ`. -/
theorem ThermalUnits.exists_stable (hU : ThermalUnits) (hin : ThermalInputs Δ E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ β in 𝓝[<] criticalCoupling, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ lam * thermalLength β →
      IsStableThrough β δ n := by
  obtain ⟨δ₀, t₁, R₁, C₁, hb⟩ := exists_responseBounds hin
  obtain ⟨α, t', hα, ht', -, hst⟩ := exists_stable_of_critWeight_le hin.critical hin.odds hin.bond hb
    (lt_min hδ hb.delta_pos) (min_le_right _ _)
  obtain ⟨C₅, hC₅, hcw⟩ := exists_critWeight_le hin.bond hb
  obtain ⟨c, C, hc, hw⟩ := hU.weight
  obtain ⟨lam, hlam, hlam1, hlamα⟩ := unit_exists_small_rpow (A := C₅ * (|C| + 1)) (by positivity) hα
  refine ⟨lam, hlam, ?_⟩
  have hnear : ∀ᶠ β in 𝓝[<] criticalCoupling, criticalCoupling - t' < β :=
    (eventually_gt_nhds (by linarith)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hw, hnear, self_mem_nhdsWithin, hU.length_atTop.eventually_ge_atTop 1]
    with β hwβ hβt hβ hξ n hn hnξ
  have hβ' : β < criticalCoupling := hβ
  have hξ0 : 0 < thermalLength β := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht0 : 0 ≤ criticalCoupling - β := by linarith
  have hle : (n : ℝ) ≤ thermalLength β := hnξ.trans (mul_le_of_le_one_left hξ0.le hlam1)
  have h1 : (criticalCoupling - β) * critWeight n ≤ α := by
    have h2 : ((n : ℝ) / thermalLength β) ^ (28 / 100 : ℝ) ≤ lam ^ (28 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hξ0).mpr hnξ) (by norm_num)
    have h3 : (criticalCoupling - β) * critWeight (thermalLength β) ≤ |C| + 1 :=
      (hwβ.2.trans (le_abs_self C)).trans (by linarith)
    calc (criticalCoupling - β) * critWeight n
        ≤ (criticalCoupling - β) * (C₅ * ((n : ℝ) / thermalLength β) ^ (28 / 100 : ℝ)
            * critWeight (thermalLength β)) := mul_le_mul_of_nonneg_left (hcw _ _ hn1 hle).1 ht0
      _ = C₅ * ((n : ℝ) / thermalLength β) ^ (28 / 100 : ℝ)
            * ((criticalCoupling - β) * critWeight (thermalLength β)) := by ring
      _ ≤ C₅ * lam ^ (28 / 100 : ℝ) * (|C| + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (by linarith)) h3 (hc.le.trans hwβ.1) (by positivity)
      _ = C₅ * (|C| + 1) * lam ^ (28 / 100 : ℝ) := by ring
      _ ≤ α := hlamα
  have h2 := hst (criticalCoupling - β) ht0 (by linarith) n hn h1
  rw [sub_sub_cancel] at h2
  exact h2.mono_tolerance (min_le_left _ _)

/-- **The scaling family.**  If `(β_c - β) V(ξ)` converges to `s`, then the zero-field states below the
critical coupling with the scales `ξ` and the limit law `Q s` form a scaling family. -/
theorem MassFamily.scalingFamily (hQ : MassFamily V K Q) (hin : ThermalInputs Δ E)
    (hM : ThermalMoments θ V M) (hU : ThermalUnits) (hosc : ThermalOscillation) {s : ℝ} (hs : 0 ≤ s)
    (hw : Tendsto (fun β => (criticalCoupling - β) * V (thermalLength β)) (𝓝[<] criticalCoupling) (𝓝 s)) :
    ScalingFamily (𝓝[<] criticalCoupling) (fun β => β) thermalLength ((Q s).map toPointwise) := by
  have hβ := mass_eventually_coupling hin.critical
  have hβ' : ∀ᶠ β in 𝓝[<] criticalCoupling, β ≤ criticalCoupling := hβ.mono fun β h => h.2.le
  refine ⟨hβ.mono fun β h => ⟨h.1, h.2.le⟩, hU.length_atTop, ?_, hU.tail, ?_, ?_, fun f g _ _ => ?_,
    hQ.euclidean hM hs⟩
  · obtain ⟨H, hH, h⟩ := hosc
    refine ⟨H, hH, fun δ hδ => ?_⟩
    obtain ⟨η, D, β₁, hη, hβ₁, hD⟩ := h δ hδ
    obtain ⟨lam, hlam, hst⟩ := hU.exists_stable hin hη
    refine ⟨D, lam / 2, half_pos hlam, ?_⟩
    have hnear : ∀ᶠ β in 𝓝[<] criticalCoupling, β₁ < β :=
      (eventually_gt_nhds hβ₁).filter_mono nhdsWithin_le_nhds
    filter_upwards [hβ, hst, hnear] with β hβ1 hst1 hβ2 z d hd hHd F hF hT
    have hn : 1 ≤ 2 * (H * d) := by
      have : 1 ≤ H * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      omega
    refine hD β hβ2.le hβ1.2.le (2 * (H * d)) (hst1 _ hn ?_) z d hd le_rfl F hF hT
    push_cast
    linarith
  · obtain ⟨c, C, hc, hχ⟩ := hU.chi
    exact ⟨c, hc, hχ.mono fun β h => h.1⟩
  · have h : Tendsto (fun β : ℝ => (β, thermalLength β)) (𝓝[<] criticalCoupling) (massFilter V s) :=
      tendsto_massFilter hβ' hU.length_atTop hw
    have h1 := strong_tendsto_map ((hQ.law s hs).comp h)
    refine h1.congr fun β => ?_
    exact mass_law_toPointwise β (thermalLength β)
  · have h1 := hQ.tendsto_pair hs hβ' hU.length_atTop hw f g
    have h2 := (hQ.moment_pair hs f g).1
    have hG : Continuous fun T : TemperedField => T f * T g := (continuous_eval f).mul (continuous_eval g)
    refine ⟨?_, ?_⟩
    · rw [ProbabilityMeasure.toMeasure_map, integrable_map_measure hG.measurable.aestronglyMeasurable
        strong_measurable_toPointwise.aemeasurable]
      exact h2
    · rw [strong_integral_map]
      refine h1.congr fun β => ?_
      rw [← mass_law_toPointwise, strong_integral_map]
      rfl

end IsingMag
