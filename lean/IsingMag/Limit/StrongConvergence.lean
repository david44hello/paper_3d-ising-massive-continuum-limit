-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.StrongTopology
public import IsingMag.Lattice.LawLimit

/-!
# Convergence in law for the strong topology

Laws on tempered distributions that are tight, in the sense that polar sets of continuous seminorms
carry almost all of the mass, converge for the strong topology if their images converge for the
pointwise topology.  A bounded function that is continuous for the strong topology agrees on a polar
set with a bounded function that is continuous for the pointwise topology.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

section Convergence

variable {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure StrongField}
  {ν : ProbabilityMeasure TemperedField}

/-- Convergence for the strong topology implies convergence of the images. -/
theorem strong_tendsto_map {𝒳 : ProbabilityMeasure StrongField} (h : Tendsto μ l (𝓝 𝒳)) :
    Tendsto (fun i => (μ i).map toPointwise) l (𝓝 (𝒳.map toPointwise)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at h ⊢
  intro G
  simp only [strong_integral_map]
  exact h (G.compContinuous ⟨toPointwise, strong_continuous_toPointwise⟩)

end Convergence

/-! ### Characteristic functionals and uniqueness of limits -/

/-- The characteristic functional of a law for the strong topology. -/
noncomputable def strongChar (f : 𝓢(Space, ℝ)) (P : ProbabilityMeasure StrongField) : ℂ :=
  ∫ T : StrongField, Complex.exp ((T f : ℝ) * Complex.I) ∂(P : Measure StrongField)

theorem strongChar_eq (f : 𝓢(Space, ℝ)) (P : ProbabilityMeasure StrongField) :
    strongChar f P = fieldChar f (P.map toPointwise) :=
  (strong_integral_map P fun T => Complex.exp ((T f : ℝ) * Complex.I)).symm

theorem strong_continuous_char (f : 𝓢(Space, ℝ)) : Continuous (strongChar f) := by
  have h1 : Continuous fun P : ProbabilityMeasure StrongField => P.map toPointwise :=
    continuous_iff_continuousAt.mpr fun P => strong_tendsto_map (tendsto_id (x := 𝓝 P))
  have h2 : strongChar f = fun P => fieldChar f (P.map toPointwise) := funext (strongChar_eq f)
  rw [h2]
  exact (continuous_charFun f).comp h1

/-- A law for the strong topology is determined by its characteristic functional. -/
theorem strong_law_eq_of_char {P Q : ProbabilityMeasure StrongField}
    (h : ∀ f : 𝓢(Space, ℝ), strongChar f P = strongChar f Q) : P = Q :=
  strong_law_ext (law_eq_of_charFun fun f => by rw [← strongChar_eq, ← strongChar_eq, h f])

end IsingMag
