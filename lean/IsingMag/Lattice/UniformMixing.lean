-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Decay
public import IsingMag.Lattice.Averages
public import IsingMag.Lattice.Finite
public import IsingMag.Lattice.Riemann
public import IsingMag.Lattice.Objects
public import IsingMag.Lattice.CylinderEvents
public import IsingMag.Lattice.Flip
public import IsingMag.Lattice.Steps
public import IsingMag.Lattice.StateBounds

/-!
# The printed form of (1.2)

`uniform_mixing` is the first clause of Theorem 1.2, and `pair_decay` is its consequence for the
covariance of two spins.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {Δ : ℝ}

/-- The critical model satisfies the assumptions of the general estimates. -/
theorem CriticalInputs.basic (hin : CriticalInputs Δ) :
    Tendsto (plusMean criticalCoupling) atTop (𝓝 0) ∧
      ∃ ε K, AvgBounds criticalCoupling ε K :=
  ⟨tendsto_plusMean criticalCoupling_nonneg hin.limit.toZeroFieldMoments hin.plus,
    exists_avgBounds criticalCoupling_nonneg hin.pair hin.ratio⟩

end IsingMag
