-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PairEstimates
public import IsingMag.Lattice.PlaneReflection
import IsingMag.Proofs.Sequences

/-!
# The lower bound for the pair covariance at all distances

Log convexity of the even terms of `j ↦ K_h(j e₁)` continues the lower bound at distances of order
`R` to all larger distances.  The comparison of neighbours gives the odd terms, and the diagonal
reflections give all other sites.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β ε K Δ : ℝ}

theorem norm_axisPoint (j : ℕ) : ‖axisPoint j‖ = j := by
  rw [axisPoint, Pi.norm_single, Int.norm_natCast]

theorem axisPoint_zero : axisPoint 0 = 0 := by simp [axisPoint]

section Axis

variable (hβ : 0 < β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- The covariances along the axis are positive if the variance is. -/
theorem pairCov_axis_pos {h : ℝ} (h0 : 0 < pairCov β h 0) (j : ℕ) :
    0 < pairCov β h (axisPoint j) := by
  induction j with
  | zero => rwa [axisPoint_zero]
  | succ j ih =>
    exact (mul_pos (neighbourConst_pos hβ _) ih).trans_le
      (pairCov_axis_succ hβ.le hplus (le_refl |h|) j)

end Axis

end IsingMag
