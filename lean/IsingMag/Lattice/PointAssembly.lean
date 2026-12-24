-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.LatticeSumRule
public import IsingMag.Lattice.PointSteps
public import IsingMag.Lattice.MassUpper
public import IsingMag.Lattice.BlockMajorant
public import IsingMag.Lattice.BlockSteps
public import IsingMag.Lattice.LimitCovariance
public import IsingMag.Lattice.LimitLaw
public import IsingMag.Lattice.UniformMixing
public import IsingMag.Lattice.PinnedBlocks
public import IsingMag.Lattice.TwoShells
public import IsingMag.Lattice.PairBounds
public import IsingMag.Lattice.GapTransport
public import IsingMag.Lattice.EquationOfState

/-!
# Proposition 8.1 from its parts

The density, the weighted convergence, the sums of cumulants and the integrals over cells give all
clauses of Proposition 8.1.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ : ℝ}

theorem latticePoint_zero (R : ℝ) : latticePoint R 0 = 0 := by
  funext i
  simp [latticePoint]

theorem latticeTuple_cons (R : ℝ) {k : ℕ} (y : Fin k → Space) :
    latticeTuple R (Fin.cons (0 : Space) y : Fin (k + 1) → Space)
      = (Fin.cons 0 (latticeTuple R y) : Fin (k + 1) → Site) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact latticePoint_zero R
  · rfl

theorem measurable_latticeTuple (R : ℝ) (k : ℕ) :
    Measurable (latticeTuple R : (Fin k → Space) → Fin k → Site) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun c => ?_
  change Measurable fun y : Fin k → Space => ⌊R * y i c⌋
  refine Int.measurable_floor.comp (measurable_const.mul ?_)
  fun_prop

end IsingMag
