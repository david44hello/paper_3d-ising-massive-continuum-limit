-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Objects
public import IsingMag.Lattice.Steps
public import IsingMag.Limit.ThermalInterfaces
public import IsingMag.Thermal.Coupling
public import IsingMag.Units.Readings
public import IsingMag.Units.ReturnProof
public import IsingMag.Units.LossScales
public import IsingMag.Limit.ThermalLimit
public import IsingMag.Limit.MassiveTheorem
public import IsingMag.Limit.MassiveLengths
public import IsingMag.Limit.ResponseInputs
public import IsingMag.Limit.Response
public import IsingMag.Scalar.LocalTemperature

/-!
# The main theorems

* `simple_first_energy` (Theorem 2.1): the first positive even energy of the radial space is simple.
* `length_scales` (Theorem 7.1): the susceptibility and the correlation lengths in units of the first loss.
* `massive_limit` (Theorem 1.1): the massive scaling limit at zero field.
* `nonlinear_response` (Theorem 1.2): the response to a field, for every limit law as in Theorem 1.1.
* `local_temperature` (Proposition 5.2): a local change of the temperature at the critical coupling.

`massive_scaling_limit` puts Theorems 1.1 and 1.2 together for one limit law.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace

namespace IsingMag

/-- **Theorem 2.1.**  The first positive even energy of the critical field is simple, given the printed results that
`SimpleFirstEnergy` lists. -/
theorem simple_first_energy : SimpleFirstEnergy := first_energy_is_simple

/-- The inputs of the thermal part and the return to a bond, by Theorem 2.1. -/
theorem PrintedResults.exists_thermal {Δ : ℝ} (h : PrintedResults Δ) : ∃ E : ℝ, ThermalInputs Δ E ∧
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → ReturnToBond δ := by
  obtain ⟨⟨H, _, _, _, vec, hvec⟩, hall⟩ := first_energy_is_simple Δ h.critical h.correlations
  have hr := h.radial H vec hvec
  obtain ⟨E, hE, v, hv, hsimple, -⟩ := hall H vec hvec hr.discrete hr.first hr.generators hr.scalar
  have hin : ThermalInputs Δ E := ⟨h.critical, h.critical.odds, hr.bond E hE, hr.transport E hE ⟨v, hv, hsimple⟩⟩
  exact ⟨E, hin, return_to_bond hin h.correlations h.subcritical h.readings hvec hr.discrete hr.first hr.generators
    hr.scalar hE⟩

theorem lossUnits_of_lossScales (h : LossScales) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → LossUnits δ := by
  obtain ⟨δ₀, hδ₀, h⟩ := h
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' => ?_⟩
  obtain ⟨t₀, c, C, ht₀, hc, hC, h⟩ := h δ hδ hδ'
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (show criticalCoupling - t₀ < criticalCoupling by linarith)] with β hβ
  obtain ⟨-, -, hU⟩ := h (criticalCoupling - β) (by linarith [hβ.2]) (by linarith [hβ.1])
  rw [sub_sub_cancel] at hU
  exact ⟨⟨hU.chi_ge, hU.chi_le⟩, ⟨hU.length_ge, hU.length_le⟩, hU.tail⟩

/-- **Theorem 7.1.** For `β < β_c` close to `β_c` the susceptibility and both correlation lengths have the orders `U_N`
and `N` of the first loss `N`. -/
theorem length_scales {Δ : ℝ} (h : PrintedResults Δ) : LengthScales := by
  obtain ⟨E, hin, hret⟩ := h.exists_thermal
  exact lengthScales_of_return hin h.subcritical hret

theorem PrintedResults.thermalUnits {Δ : ℝ} (h : PrintedResults Δ) : ThermalUnits := by
  obtain ⟨E, hin, hret⟩ := h.exists_thermal
  exact ThermalUnits.of_firstLoss hin (lossUnits_of_lossScales (units_of_return hin h.subcritical hret))

/-- **Theorem 1.1.**  The massive scaling limit at zero field, as `β` tends to the critical coupling from below. -/
theorem massive_limit {Δ : ℝ} (h : PrintedResults Δ) :
    ∃ (𝒳 : ProbabilityMeasure StrongField) (m : ℝ), IsMassiveLimit Δ 𝒳 m := by
  obtain ⟨E, hin, -⟩ := h.exists_thermal
  obtain ⟨θ, V, M, hM⟩ := exists_thermalMoments hin
  exact exists_massiveLimit hin hM h.thermalUnits h.oscillation

/-- **Theorem 1.2.**  The response to a constant field, for every limit law `𝒳` as in Theorem 1.1. -/
theorem nonlinear_response {Δ : ℝ} (h : PrintedResults Δ) {𝒳 : ProbabilityMeasure StrongField} {m : ℝ}
    (hX : IsMassiveLimit Δ 𝒳 m) : ∃ 𝓜 : ℝ → ℝ, HasNonlinearResponse 𝒳 𝓜 := by
  have hU := h.thermalUnits
  refine exists_nonlinearResponse (hX.thermalFamily h.critical hU.length_atTop ?_ hU.tail) h.critical
  obtain ⟨c, C, hc, hχ⟩ := hU.massRatio_bounds h.critical
  refine ⟨√c, Real.sqrt_pos.mpr hc, ?_⟩
  filter_upwards [hχ, hU.length_atTop.eventually_ge_atTop 1] with β hβ hξ
  have hs := criticalScale_pos hξ
  have h1 : thermalChi β * thermalLength β ^ 3 = massRatio β (thermalLength β) * criticalScale (thermalLength β) ^ 2 := by
    rw [massRatio]
    field_simp
  rw [thermalScale, h1]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt hc.le]
  exact mul_le_mul_of_nonneg_right hβ.2.1 (sq_nonneg _)

/-- **Theorems 1.1 and 1.2** for one limit law. -/
theorem massive_scaling_limit {Δ : ℝ} (h : PrintedResults Δ) :
    ∃ (𝒳 : ProbabilityMeasure StrongField) (m : ℝ) (𝓜 : ℝ → ℝ),
      IsMassiveLimit Δ 𝒳 m ∧ HasNonlinearResponse 𝒳 𝓜 := by
  obtain ⟨𝒳, m, hX⟩ := massive_limit h
  obtain ⟨𝓜, hM⟩ := nonlinear_response h hX
  exact ⟨𝒳, m, 𝓜, hX, hM⟩

/-- **Proposition 5.2.**  A local change of the temperature at the critical coupling. -/
theorem local_temperature {Δ : ℝ} (h : PrintedResults Δ) : LocalTemperature Δ := local_temperature_of h

end IsingMag
