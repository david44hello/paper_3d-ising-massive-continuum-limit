-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Steps
public import IsingMag.Lattice.MomentBound

/-!
# The intermediate results between the parts of the proof of Proposition 8.1

* `scaledMoment R t z B`: `b_R ^ |B|` times the mean of the product of the spins at `z i`, `i ∈ B`, in
  the state at the field `t / s_R`.
* `CellIntegral`: integrals of functions of the sites `⌊R y i⌋` are sums over the lattice.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

/-- The sites `⌊R x i⌋`. -/
noncomputable def latticeTuple (R : ℝ) {n : ℕ} (x : Fin n → Space) : Fin n → Site :=
  fun i => latticePoint R (x i)

/-- The scaled moment of the spins at the sites `z i` with `i ∈ B`. -/
noncomputable def scaledMoment (R t : ℝ) {n : ℕ} (z : Fin n → Site) (B : Finset (Fin n)) : ℝ :=
  bScale criticalScale R ^ B.card *
    ∫ σ, ∏ i ∈ B, spin (σ (z i)) ∂(criticalState (t / criticalScale R) : Measure (Site → Bool))

/-- The integral of a summable function of the sites `⌊R y i⌋`. -/
def CellIntegral : Prop :=
  ∀ (k : ℕ) (R : ℝ), 1 ≤ R → ∀ G : (Fin k → Site) → ℝ, Summable G →
    ∫ y : Fin k → Space, G (latticeTuple R y) = (∑' z, G z) / R ^ (3 * k)

end IsingMag
