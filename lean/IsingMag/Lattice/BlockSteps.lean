-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Decay
public import IsingMag.Lattice.EuclidShell
public import IsingMag.Lattice.Steps

/-!
# The intermediate results of Section 6

* `BlockDecay t m lam`: (6.2), the covariance of two block spins of radius `lam R` at Euclidean
  distance at least `r R` is at most a constant times `exp (-m r)`, for each fixed `r` and all large
  `R`.
* `PinnedDecay t m lam`: (6.3), the same for the range of the normalized indicator of a constant
  assignment of one block over the assignments of the other.
* `RateBelow t ν`: exponential decay of the pair covariance at the rate `ν / R` in the Euclidean norm,
  with a constant that may depend on `R`.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingMag

/-- The radius of the blocks. -/
noncomputable abbrev blockRadius (lam R : ℝ) : ℕ := ⌊lam * R⌋₊

end IsingMag
