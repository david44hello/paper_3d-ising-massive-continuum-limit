-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.FieldDerivative
public import IsingMag.Lattice.CumulantDerivative

/-!
# The sum rule on the lattice

* `spinCumulant β h z`: the joint cumulant of the spins at the sites `z 0, …, z (k - 1)` in the constant
  field `h`.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingMag

variable {β : ℝ}

/-- The joint cumulant of the spins at the sites `z i` in the constant field `h`. -/
noncomputable def spinCumulant (β h : ℝ) {k : ℕ} (z : Fin k → Site) : ℝ :=
  jointCumulant (fieldState β (constField h) : Measure (Site → Bool)) fun i σ => spin (σ (z i))

theorem isLocal_prod_spin {ι : Type*} (B : Finset ι) (z : ι → Site) :
    IsLocal fun σ => ∏ i ∈ B, spin (σ (z i)) := by
  classical
  exact isLocal_of_dependsOn (A := B.image z) fun σ τ h => Finset.prod_congr rfl fun i hi => by
    rw [h (z i) (Finset.mem_coe.mpr (Finset.mem_image_of_mem z hi))]

/-- The cumulant of one spin is its mean. -/
theorem spinCumulant_one (β h : ℝ) (z : Fin 1 → Site) :
    spinCumulant β h z = stateExpect β (constField h) fun σ => spin (σ (z 0)) := by
  have hatom : IsAtom (Finset.univ : Finset (Fin 1)) := by
    rw [Finset.univ_unique]; exact Finset.isAtom_singleton _
  let _ := hatom.uniqueFinpartition (P := Finpartition.indiscrete hatom.1)
  rw [spinCumulant, jointCumulant, Fintype.sum_unique]
  have hparts : (default : Finpartition (Finset.univ : Finset (Fin 1))).parts = {Finset.univ} := rfl
  rw [hparts]
  simp [stateExpect]

/-! ### Sums over the last site -/

/-- A summable function of `n + 1` sites is summable as a function of the first `n` sites and the last
site. -/
theorem summable_snoc {n : ℕ} {f : (Fin (n + 1) → Site) → ℝ} (hf : Summable f) :
    Summable fun p : (Fin n → Site) × Site => f (Fin.snoc p.1 p.2 : Fin (n + 1) → Site) :=
  ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ : Fin (n + 1) => Site)).summable_iff.mpr hf

/-- A sum over `n + 1` sites is a sum over the first `n` sites and the last site. -/
theorem tsum_snoc {n : ℕ} {f : (Fin (n + 1) → Site) → ℝ} (hf : Summable f) :
    ∑' z : Fin n → Site, ∑' y, f (Fin.snoc z y : Fin (n + 1) → Site) = ∑' w, f w := by
  rw [← ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ : Fin (n + 1) => Site)).tsum_eq f]
  exact (summable_snoc hf).tsum_prod.symm

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

end State

end IsingMag
