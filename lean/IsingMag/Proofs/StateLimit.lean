-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-! Differentiation of the limiting pressure by bounds on secant slopes. -/

open Filter Topology Set MeasureTheory

namespace IsingMag

/-- Section 7.1. A pointwise limit of differentiable pressures whose
monotone derivatives converge pointwise to a continuous function has
that function as its derivative. -/
public theorem sec7_1_pressure_limit_proof (P m : ℝ → ℝ) (Q : ℕ → ℝ → ℝ)
    (hQ : ∀ n, Differentiable ℝ (Q n)) (hmono : ∀ n, Monotone (deriv (Q n)))
    (hP : ∀ h, Tendsto (fun n => Q n h) atTop (𝓝 (P h)))
    (hm : ∀ h, Tendsto (fun n => deriv (Q n) h) atTop (𝓝 (m h))) (hc : Continuous m) :
    Monotone m ∧ ∀ h, HasDerivAt P (m h) h := by
  constructor
  · intro x y hxy
    exact le_of_tendsto_of_tendsto' (hm x) (hm y) fun n => hmono n hxy
  have hbound (x y : ℝ) (hxy : x < y) : slope P x y ∈ Icc (m x) (m y) := by
    have hfinite (n : ℕ) : slope (Q n) x y ∈ Icc (deriv (Q n) x) (deriv (Q n) y) := by
      obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope' (Q n) hxy
        (hQ n).continuous.continuousOn (hQ n).differentiableOn
      rw [← he]
      exact ⟨hmono n hz.1.le, hmono n hz.2.le⟩
    have hs : Tendsto (fun n => slope (Q n) x y) atTop (𝓝 (slope P x y)) := by
      simp only [slope_def_field]
      exact ((hP y).sub (hP x)).div_const (y - x)
    exact ⟨le_of_tendsto_of_tendsto' (hm x) hs fun n => (hfinite n).1,
      le_of_tendsto_of_tendsto' hs (hm y) fun n => (hfinite n).2⟩
  intro x
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · have hl : Tendsto m (𝓝[<] x) (𝓝 (m x)) := hc.continuousWithinAt
    apply (hl.Icc tendsto_const_nhds).of_smallSets
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_comm]
    exact hbound y x hy
  · have hr : Tendsto m (𝓝[>] x) (𝓝 (m x)) := hc.continuousWithinAt
    apply (tendsto_const_nhds.Icc hr).of_smallSets
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hbound x y hy

end IsingMag
