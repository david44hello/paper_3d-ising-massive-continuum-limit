-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Objects
public import IsingMag.Lattice.Steps
public import IsingMag.Limit.GapAxis
public import IsingMag.Limit.Smears
public import IsingMag.Lattice.CumulantSummable
public import IsingMag.Thermal.CouplingChange

/-!
# What the nonlinear response needs from the scaling limit

* `ThermalFamily 𝒳`: the hypotheses on the approach to the critical coupling from below.  The length `ξ`
  tends to infinity, the field unit `√(χ ξ³)` is at least a multiple of the critical scale at `ξ`, the pair
  function decays exponentially from a multiple of `ξ` on, all moments of the rescaled smears converge to
  those of `𝒳`, and the fourth moments of `𝒳` are not those of a Gaussian field.
* `ThermalPoint c₀ C₀ β`: the resulting facts at one coupling, with constants that do not depend on it.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

/-- The rescaled smear `√(χ ξ³)⁻¹ ∑ f(z / ξ) σ_z` at the coupling `β`. -/
noncomputable def thermalSmear (β : ℝ) (f : Space → ℝ) : (Site → Bool) → ℝ :=
  spinSum fun z => (thermalScale β)⁻¹ * f (scaled (thermalLength β) z)

/-- The hypotheses of Theorem 1.2 on the approach to the critical coupling from below and on the limit law
`𝒳`. -/
structure ThermalFamily (𝒳 : ProbabilityMeasure StrongField) : Prop where
  length : Tendsto thermalLength (𝓝[<] criticalCoupling) atTop
  scale : ∃ c : ℝ, 0 < c ∧ ∀ᶠ β in 𝓝[<] criticalCoupling,
    c * criticalScale (thermalLength β) ≤ thermalScale β
  tail : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ β in 𝓝[<] criticalCoupling, ∀ x : Site,
    C * thermalLength β ≤ ‖x‖ → thermalPair β x
      ≤ C * cubeAverage criticalCorr ⌊thermalLength β⌋₊ * Real.exp (-(c * ‖x‖ / thermalLength β))
  moments : ∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
    Tendsto (fun β => ∫ σ, ∏ i, thermalSmear β (f i) σ ∂(fieldState β 0 : Measure (Site → Bool)))
      (𝓝[<] criticalCoupling) (𝓝 (∫ T : StrongField, ∏ i, T (f i) ∂(𝒳 : Measure StrongField)))
  fourth : ∃ f : Fin 4 → 𝓢(Space, ℝ), ∫ T : StrongField, ∏ i, T (f i) ∂(𝒳 : Measure StrongField)
    ≠ (∫ T : StrongField, T (f 0) * T (f 1) ∂(𝒳 : Measure StrongField))
          * ∫ T : StrongField, T (f 2) * T (f 3) ∂(𝒳 : Measure StrongField)
      + (∫ T : StrongField, T (f 0) * T (f 2) ∂(𝒳 : Measure StrongField))
          * ∫ T : StrongField, T (f 1) * T (f 3) ∂(𝒳 : Measure StrongField)
      + (∫ T : StrongField, T (f 0) * T (f 3) ∂(𝒳 : Measure StrongField))
          * ∫ T : StrongField, T (f 1) * T (f 2) ∂(𝒳 : Measure StrongField)

/-- The facts at one coupling below the critical one that the estimates use.  The constants `c₀`, `C₀` do
not depend on the coupling. -/
structure ThermalPoint (c₀ C₀ β : ℝ) : Prop where
  rate_pos : 0 < c₀
  const_pos : 0 < C₀
  pos : 0 < β
  le : β ≤ criticalCoupling
  plus : Tendsto (plusMean β) atTop (𝓝 0)
  one_le : 1 ≤ thermalLength β
  scale : criticalScale (thermalLength β) ≤ C₀ * thermalScale β
  tail : ∀ x : Site, C₀ * thermalLength β ≤ ‖x‖ → thermalPair β x
    ≤ C₀ * cubeAverage criticalCorr ⌊thermalLength β⌋₊ * Real.exp (-(c₀ * ‖x‖ / thermalLength β))

theorem ThermalFamily.exists_point {𝒳 : ProbabilityMeasure StrongField} {Δ : ℝ} (h : ThermalFamily 𝒳)
    (hin : CriticalInputs Δ) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ᶠ β in 𝓝[<] criticalCoupling, ThermalPoint c₀ C₀ β := by
  obtain ⟨c, hc, hscale⟩ := h.scale
  obtain ⟨a, A, ha, hA, htail⟩ := h.tail
  have hpos := criticalCoupling_pos hin
  refine ⟨a, max A c⁻¹, ha, by positivity, ?_⟩
  filter_upwards [hscale, htail, h.length.eventually_ge_atTop 1, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (lt_mem_nhds hpos)] with β h1 h2 h3 h4 h5
  have hle : β ≤ criticalCoupling := le_of_lt h4
  have hs := criticalScale_pos h3
  have hξ : 0 < thermalLength β := by linarith
  refine ⟨ha, by positivity, h5, hle, gap_tendsto_plusMean hin (le_of_lt h5) hle, h3, ?_, fun x hx => ?_⟩
  · have hS : 0 < thermalScale β := lt_of_lt_of_le (by positivity) h1
    calc criticalScale (thermalLength β) = c⁻¹ * (c * criticalScale (thermalLength β)) := by field_simp
      _ ≤ c⁻¹ * thermalScale β := by gcongr
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · have h6 : 1 ≤ ⌊thermalLength β⌋₊ := Nat.le_floor (by simpa using h3)
    have h7 : 0 < cubeAverage criticalCorr ⌊thermalLength β⌋₊ := avg_pos criticalCoupling_nonneg h6
    refine (h2 x ((mul_le_mul_of_nonneg_right (le_max_left _ _) hξ.le).trans hx)).trans ?_
    gcongr
    exact le_max_left _ _

namespace ThermalPoint

variable {c₀ C₀ β : ℝ} (h : ThermalPoint c₀ C₀ β)

include h

theorem nonneg : 0 ≤ β := h.pos.le

theorem length_pos : 0 < thermalLength β := by linarith [h.one_le]

theorem critical_pos : 0 < criticalScale (thermalLength β) := criticalScale_pos h.one_le

theorem scale_pos : 0 < thermalScale β :=
  pos_of_mul_pos_right (h.critical_pos.trans_le h.scale) h.const_pos.le

theorem avg_pos : 0 < cubeAverage criticalCorr ⌊thermalLength β⌋₊ :=
  IsingMag.avg_pos criticalCoupling_nonneg (Nat.le_floor (by simpa using h.one_le))

theorem pair_nonneg (x : Site) : 0 ≤ thermalPair β x := gap_thermalPair_nonneg h.nonneg x

theorem pair_le_one (x : Site) : thermalPair β x ≤ 1 :=
  (le_abs_self _).trans (abs_stateCorr_le_one h.nonneg _)

/-- The pair function decays exponentially, with the rate `c₀ / ξ` and some constant. -/
theorem exists_pair_le : ∃ A : ℝ, 0 < A ∧ ∀ x : Site,
    thermalPair β x ≤ A * Real.exp (-(c₀ * ‖x‖ / thermalLength β)) := by
  have hξ := h.length_pos
  have hA := h.avg_pos
  have hC := h.const_pos
  have hc := h.rate_pos
  refine ⟨C₀ * cubeAverage criticalCorr ⌊thermalLength β⌋₊ + Real.exp (c₀ * C₀), by positivity, fun x => ?_⟩
  rw [add_mul]
  rcases le_or_gt (C₀ * thermalLength β) ‖x‖ with hx | hx
  · exact (h.tail x hx).trans (le_add_of_nonneg_right (by positivity))
  · refine (h.pair_le_one x).trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have h1 : c₀ * ‖x‖ / thermalLength β ≤ c₀ * C₀ := by
      rw [div_le_iff₀ hξ]
      nlinarith
    linarith

theorem summable_pair : Summable (thermalPair β) := by
  obtain ⟨A, hA, hle⟩ := h.exists_pair_le
  have h1 := (summable_exp_norm (div_pos h.rate_pos h.length_pos)).mul_left A
  refine h1.of_nonneg_of_le h.pair_nonneg fun x => (hle x).trans (le_of_eq ?_)
  congr 2
  ring

theorem one_le_chi : 1 ≤ thermalChi β := by
  rw [← gap_thermalPair_zero h.nonneg]
  exact h.summable_pair.le_tsum 0 fun x _ => h.pair_nonneg x

theorem chi_pos : 0 < thermalChi β := by linarith [h.one_le_chi]

theorem scale_sq : thermalScale β ^ 2 = thermalChi β * thermalLength β ^ 3 := by
  have h1 := h.chi_pos
  have h2 := h.length_pos
  exact Real.sq_sqrt (by positivity)

/-- The inverse correlation length along an axis exists and is at least `c₀ / ξ`. -/
theorem exists_mass : ∃ μ : ℝ, 0 < μ ∧ c₀ / thermalLength β ≤ μ ∧
    Tendsto (fun j : ℕ => -Real.log (pairCov β 0 (axisPoint j)) / j) atTop (𝓝 μ) := by
  obtain ⟨A, hA, hle⟩ := h.exists_pair_le
  have h0 : pairCov β 0 0 = 1 := by
    rw [gap_pairCov_eq h.nonneg h.le, gap_thermalPair_zero h.nonneg]
  obtain ⟨μ, hμ, hge⟩ := gap_axis_limit h.pos h.plus h0 h.length_pos hA fun j => by
    rw [gap_pairCov_eq h.nonneg h.le]
    refine (hle _).trans (le_of_eq ?_)
    rw [norm_axisPoint]
  exact ⟨μ, (div_pos h.rate_pos h.length_pos).trans_le hge, hge, hμ⟩

end ThermalPoint

end IsingMag
