-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PointMajorant
public import IsingMag.Lattice.CellIntegral
public import IsingMag.Lattice.LimitLaw

/-!
# The density of the joint cumulants of the limit field

The joint cumulant of the smeared fields at the scale `R` is an exact integral of the scaled cumulant at
the sites `⌊R x_i⌋` against the rounded tests.  The scaled cumulants converge at distinct points and
have one integrable majorant, so their limit is the density of the joint cumulants of the limit field.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Function
open scoped SchwartzMap

namespace IsingMag

/-! ### Locally uniform limits -/

/-- Locally uniform convergence to a continuous function is joint convergence. -/
theorem tendstoLocallyUniformlyOn_iff_joint {X κ : Type*} [TopologicalSpace X] {F : κ → X → ℝ}
    {f : X → ℝ} {l : Filter κ} {s : Set X} (hf : ContinuousOn f s) :
    TendstoLocallyUniformlyOn F f l s
      ↔ ∀ x ∈ s, Tendsto (fun p : κ × X => F p.1 p.2) (l ×ˢ 𝓝[s] x) (𝓝 (f x)) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  refine forall₂_congr fun x hx => ?_
  have hfx : Tendsto (fun p : κ × X => f p.2) (l ×ˢ 𝓝[s] x) (𝓝 (f x)) :=
    (hf x hx).tendsto.comp tendsto_snd
  rw [tendsto_uniformity_iff_dist_tendsto_zero]
  constructor
  · intro h
    have h1 : Tendsto (fun p : κ × X => F p.1 p.2 - f p.2) (l ×ˢ 𝓝[s] x) (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine h.congr fun p => ?_
      rw [Function.comp_apply, dist_comm, Real.dist_eq]
    simpa using h1.add hfx
  · intro h
    simpa using hfx.dist h

/-! ### The cumulants of the smeared fields -/

/-! ### The limit -/

end IsingMag
