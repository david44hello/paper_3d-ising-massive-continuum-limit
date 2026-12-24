-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Objects
public import IsingMag.Limit.TestPoly
public import IsingMag.Thermal.UnitUpper

/-!
# What the limit theorem below the critical coupling uses

* `ThermalMoments`: the mixed moments of smears converge if `(β_c - β) V(R)` converges.
* `ThermalUnits`: the second moment length `ξ`, the susceptibility and the tail of the pair function in
  critical units at the scale `ξ`.
* `ThermalOscillation`: the printed oscillation bound below the critical coupling.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingMag

/-- The weight `V` of a bond at the scale `R` grows like a power with the exponent `θ`, and it is
comparable to `critWeight`.  If `β i ≤ β_c`, `R i → ∞` and `(β_c - β i) V(R i) → s`, then the moments of
smears with smooth compactly supported tests converge to numbers `M k s f` that depend only on `s` and on
the tests.  These numbers are invariant under rigid motions of the tests.

The values at `s = 0`, the continuity in `s` and the behaviour under dilations follow from these
properties, so they are not listed. -/
structure ThermalMoments (θ : ℝ) (V : ℝ → ℝ) (M : (k : ℕ) → ℝ → (Fin k → CTest) → ℝ) : Prop where
  exponent_pos : 0 < θ
  weight_atTop : Tendsto V atTop atTop
  weight_ratio : ∀ b : ℝ, 0 < b → Tendsto (fun R => V (b * R) / V R) atTop (𝓝 (b ^ θ))
  weight_compare : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ R in atTop, c * V R ≤ critWeight R ∧ critWeight R ≤ C * V R
  convergence : ∀ (ι : Type) (l : Filter ι) (β R : ι → ℝ) (s : ℝ), 0 ≤ s →
    (∀ᶠ i in l, β i ≤ criticalCoupling) → Tendsto R l atTop →
    Tendsto (fun i => (criticalCoupling - β i) * V (R i)) l (𝓝 s) →
    ∀ (k : ℕ) (f : Fin k → CTest),
      Tendsto (fun i => couplingMean (coupling (β i)) fun σ => ∏ j, smearAt (R i) 0 (f j).1 σ) l
        (𝓝 (M k s f))
  euclidean : ∀ s : ℝ, 0 ≤ s → ∀ (g : Space ≃ᵃⁱ[ℝ] Space) (k : ℕ) (f : Fin k → CTest),
    M k s (fun j => pullCTest g (f j)) = M k s f

/-- Theorem 7.1 at the scale of the second moment length `ξ`, for all `β < β_c` close to `β_c`: `ξ`
tends to infinity, `β_c - β` times the weight of a bond at the scale `ξ` stays between positive
constants, `χ` is comparable to `ξ³ A_ξ`, and beyond the scale `ξ` the pair function decays
exponentially, with the factor `A_ξ` in front.  Distances are maximum distances. -/
structure ThermalUnits : Prop where
  length_atTop : Tendsto thermalLength (𝓝[<] criticalCoupling) atTop
  weight : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ β in 𝓝[<] criticalCoupling,
    c ≤ (criticalCoupling - β) * critWeight (thermalLength β) ∧
      (criticalCoupling - β) * critWeight (thermalLength β) ≤ C
  chi : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ β in 𝓝[<] criticalCoupling,
    c * (thermalLength β ^ 3 * cubeAverage criticalCorr ⌊thermalLength β⌋₊) ≤ thermalChi β ∧
      thermalChi β ≤ C * (thermalLength β ^ 3 * cubeAverage criticalCorr ⌊thermalLength β⌋₊)
  tail : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ β in 𝓝[<] criticalCoupling, ∀ x : Site,
    C * thermalLength β ≤ ‖x‖ → thermalPair β x
      ≤ C * cubeAverage criticalCorr ⌊thermalLength β⌋₊ * Real.exp (-(c * ‖x‖ / thermalLength β))

end IsingMag
