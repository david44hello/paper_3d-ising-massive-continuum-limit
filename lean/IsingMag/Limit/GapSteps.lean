-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.GapFamily
public import IsingMag.Lattice.BlockSteps

/-!
# The intermediate results for the lower bound of the lattice mass of a scaling family

* `FamilyBlockDecay`: the covariance of two block spins of radius `lam R` at Euclidean distance at
  least `r R` is at most a constant times `exp (-m r)`, for each fixed `r` and all late members of the
  family.
* `FamilyPinnedDecay`: the same for the range of the normalized indicator of a constant assignment of
  one block over the assignments of the other.
* `FamilyRateBelow`: exponential decay of the pair covariance at the rate `ν / R` in the Euclidean
  norm, with a constant that may depend on the member of the family.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingMag

variable {ι : Type*}

/-- Decay of the covariances of block spins. -/
def FamilyBlockDecay (l : Filter ι) (β R : ι → ℝ) (m lam : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ∀ᶠ i in l, ∀ z : Site, r * R i ≤ siteNorm z →
    covar (β i) (constField 0)
        (blockSpin (closedCube 0 (blockRadius lam (R i)))
          (avg criticalCoupling (blockRadius lam (R i))))
        (blockSpin (closedCube z (blockRadius lam (R i)))
          (avg criticalCoupling (blockRadius lam (R i))))
      ≤ C * Real.exp (-(m * r))

/-- Decay of the ranges of constant assignments. -/
def FamilyPinnedDecay (l : Filter ι) (β R : ι → ℝ) (m lam : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ∀ᶠ i in l, ∀ z : Site, r * R i ≤ siteNorm z →
    ∀ e : Bool, stateRange (β i) (constField 0) (closedCube z (blockRadius lam (R i)))
        (signedAgree (closedCube 0 (blockRadius lam (R i))) e)
      ≤ C * Real.exp (-(m * r)) * stateExpect (β i) (constField 0)
          (agreeOn (closedCube 0 (blockRadius lam (R i)) : Finset Site) fun _ => e)

/-- Exponential decay of the pair covariance at the rate `ν / R` for all late members. -/
def FamilyRateBelow (l : Filter ι) (β R : ι → ℝ) (ν : ℝ) : Prop :=
  ∀ᶠ i in l, ∃ C : ℝ, ∀ x : Site, pairCov (β i) 0 x ≤ C * Real.exp (-(ν * siteNorm x / R i))

end IsingMag
