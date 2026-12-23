-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.FilterOrthogonal
public import IsingMag.Radial.FilterPairLaw
public import IsingMag.Radial.FilterPrimary

/-!
# The common eigenvector of all overlap filters

At the first even energy there is a common eigenvector of all overlap filters that is invariant under
rotations and couples to a pair of spins.  Every vector of this energy that is orthogonal to it has
vanishing matrix elements for products of an even number of overlaps.
-/

@[expose] public section

open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

/-- There is a common eigenvector of all overlap filters at the first even energy, invariant under
rotations, and coupled to a pair of spins. -/
theorem common_eigenvector : CommonEigenvector := by
  intro Δ E H _ _ _ vec Ψ Ψ₂ Q hS
  obtain ⟨E', hleast, v₀, hE₀, he₀, hr₀, f, g, hf, hg, hd, hne⟩ := hS.scalar
  have hEE : E' = E := hleast.unique hS.least
  subst hEE
  obtain ⟨v, hv, hrot, heig⟩ := OverlapFilter.exists_eigenvector hS ⟨hE₀, he₀⟩ hr₀
    (innerSL ℝ (vec 2 ![f, g])).toLinearMap (by
      change ⟪vec 2 ![f, g], v₀⟫_ℝ ≠ 0
      rwa [real_inner_comm])
  have hv' : ⟪(v : H), vec 2 ![f, g]⟫_ℝ ≠ 0 := by
    rw [real_inner_comm]
    exact hv
  obtain ⟨K, hK, hKi⟩ := OverlapFilter.exists_pair_density hS (v : H)
  obtain ⟨C, hC⟩ := OverlapFilter.exists_pair_coupling
    (OverlapFilter.primary_of_first hS v.2.1 v.2.2) hrot v.2.1 hK hKi
  refine ⟨v, v.2.1, v.2.2, hrot, ⟨C, ?_, hC⟩, fun w hw hwe hwv => ?_⟩
  · rintro rfl
    exact hv' (by rw [hC f g hf hg hd, zero_mul])
  · exact OverlapFilter.overlapOrthogonal_of_eigen hS (w := ⟨w, hw, hwe⟩) heig hwv

end IsingMag
