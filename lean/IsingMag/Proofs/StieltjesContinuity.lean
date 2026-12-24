-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-! # Continuity principle for a Stieltjes transform -/

@[expose] public section
open Filter Topology Set MeasureTheory
namespace IsingMag

/-- An analysis input independent of the magnetic model. For finite measures on
the positive half-line obtained by rescaling a probability, convergence of
Stieltjes transforms to that of a continuous density implies convergence
of masses on bounded intervals whose boundary has zero limiting mass.
The probability may itself have an atom at zero. -/
def StieltjesContinuity : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b f : ℝ → ℝ),
    (∀ᵐ x ∂μ, 0 ≤ x) → (∀ᶠ R in atTop, 0 < a R ∧ 0 < b R) →
    ContinuousOn f (Ioi 0) → (∀ x, 0 < x → 0 ≤ f x) →
    (∀ z : ℝ, 0 < z → IntegrableOn (fun x => f x / (z + x)) (Ioi 0)) →
    (∀ z : ℝ, 0 < z →
      Tendsto (fun R => a R * ∫ x, 1 / (z + b R * x) ∂μ)
        atTop (𝓝 (∫ x in Ioi (0 : ℝ), f x / (z + x)))) →
    ∀ u : ℝ, 0 < u → Tendsto (fun R => a R * μ.real (Icc 0 (u / b R)))
      atTop (𝓝 (∫ x in Ioc (0 : ℝ) u, f x))

end IsingMag
