-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Response
public import IsingMag.Lattice.Averages
public import IsingMag.Lattice.Patches

/-!
# A shell of patches in a constant field
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β ε K : ℝ}

/-- The odds bound for a set in a cube of radius `L` and a set at distance at least `3 L` from its centre. -/
def FarOdds (β c : ℝ) : Prop :=
  ∀ (x : Site) (L : ℕ) (B S : Finset Site), 1 ≤ L → B ⊆ closedCube x L →
    (∀ y ∈ S, 3 * (L : ℝ) ≤ dist y x) → OddsBound β B S c

theorem inside_not_mem_shell {x y : Site} {v : ℕ} (hy : y ∈ shell x v) :
    y ∉ {u : Site | dist u x < v} := by
  rw [mem_shell] at hy
  simp [hy]

theorem dependsOn_mono_set {F : (Site → Bool) → ℝ} {S T : Set Site} (hST : S ⊆ T)
    (hF : DependsOn F S) : DependsOn F T := fun _ _ h => hF fun x hx => h x (hST hx)

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (hA : AvgBounds β ε K)

include hβ hplus hA

end State

end IsingMag
