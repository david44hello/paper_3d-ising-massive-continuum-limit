-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.CumulantDerivative
public import IsingMag.Lattice.LatticeSumRule
public import IsingMag.Lattice.ClusterDecay
public import IsingMag.Limit.GapFamily

/-!
# The fourth cumulant

* `resp_cumulantOf_four`: if all means vanish, the fourth cumulant is the fourth moment minus the three
  products of second moments.
* `resp_fourth_nonpos`: at zero field the fourth cumulant of four spins is not positive.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

/-- A sum over the partitions of `n + 1` labels: the last label is alone or joins a block. -/
theorem resp_sum_partition_succ (n : ℕ) (f : Finset (Finset (Fin (n + 1))) → ℝ) :
    ∑ ρ : Finpartition (Finset.univ : Finset (Fin (n + 1))), f ρ.parts
      = ∑ π : Finpartition (Finset.univ : Finset (Fin n)), ∑ B ∈ insert ∅ π.parts,
          f (insertBlocks Fin.castSuccEmb (Fin.last n) π.parts B) := by
  have hlast : ∀ i : Fin n, Fin.castSuccEmb i ≠ Fin.last n := fun i => (Fin.castSucc_lt_last i).ne
  have huniv : insert (Fin.last n) ((Finset.univ : Finset (Fin n)).map Fin.castSuccEmb) = Finset.univ := by
    rw [Fin.univ_castSuccEmb n, Finset.cons_eq_insert]
  have key := sum_finpartition_insert hlast (Finset.univ : Finset (Fin n)) f
  rw [huniv] at key
  exact key

theorem resp_sum_partition_one (f : Finset (Finset (Fin 1)) → ℝ) :
    ∑ ρ : Finpartition (Finset.univ : Finset (Fin 1)), f ρ.parts = f {{0}} := by
  have hatom : IsAtom (Finset.univ : Finset (Fin 1)) := by
    rw [Finset.univ_unique]; exact Finset.isAtom_singleton _
  let _ := hatom.uniqueFinpartition (P := Finpartition.indiscrete hatom.1)
  rw [Fintype.sum_unique]
  have hparts : (default : Finpartition (Finset.univ : Finset (Fin 1))).parts = {Finset.univ} := rfl
  rw [hparts]
  rfl

theorem resp_sum_partition_two (f : Finset (Finset (Fin 2)) → ℝ) :
    ∑ ρ : Finpartition (Finset.univ : Finset (Fin 2)), f ρ.parts = f {{0}, {1}} + f {{0, 1}} := by
  rw [resp_sum_partition_succ 1, resp_sum_partition_one fun P => ∑ B ∈ insert ∅ P,
    f (insertBlocks Fin.castSuccEmb (Fin.last 1) P B)]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  congr 2 <;> decide

theorem resp_sum_partition_three (f : Finset (Finset (Fin 3)) → ℝ) :
    ∑ ρ : Finpartition (Finset.univ : Finset (Fin 3)), f ρ.parts
      = f {{0}, {1}, {2}} + f {{0, 2}, {1}} + f {{1, 2}, {0}} + f {{0, 1}, {2}} + f {{0, 1, 2}} := by
  rw [resp_sum_partition_succ 2, resp_sum_partition_two fun P => ∑ B ∈ insert ∅ P,
    f (insertBlocks Fin.castSuccEmb (Fin.last 2) P B)]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h1 : insertBlocks Fin.castSuccEmb (Fin.last 2) {{0}, {1}} ∅ = {{0}, {1}, {2}} := by decide
  have h2 : insertBlocks Fin.castSuccEmb (Fin.last 2) {{0}, {1}} {0} = {{0, 2}, {1}} := by decide
  have h3 : insertBlocks Fin.castSuccEmb (Fin.last 2) {{0}, {1}} {1} = {{1, 2}, {0}} := by decide
  have h4 : insertBlocks Fin.castSuccEmb (Fin.last 2) {{0, 1}} ∅ = {{0, 1}, {2}} := by decide
  have h5 : insertBlocks Fin.castSuccEmb (Fin.last 2) {{0, 1}} {0, 1} = {{0, 1, 2}} := by decide
  rw [h1, h2, h3, h4, h5]
  ring

/-- **The fourth cumulant of centred variables.** -/
theorem resp_cumulantOf_four (m : Finset (Fin 4) → ℝ) (h0 : ∀ i, m {i} = 0) :
    cumulantOf m Finset.univ = m Finset.univ - m {0, 1} * m {2, 3} - m {0, 2} * m {1, 3}
      - m {0, 3} * m {1, 2} := by
  have hlast : ∀ i : Fin 3, Fin.castSuccEmb i ≠ Fin.last 3 := fun i => (Fin.castSucc_lt_last i).ne
  have huniv : insert (Fin.last 3) ((Finset.univ : Finset (Fin 3)).map Fin.castSuccEmb) = Finset.univ := by
    rw [Fin.univ_castSuccEmb 3, Finset.cons_eq_insert]
  have key := cumulantOf_insert hlast (s := (Finset.univ : Finset (Fin 3))) Finset.univ_nonempty m
  rw [huniv] at key
  rw [key, resp_sum_partition_three fun P => cumulantCoeff P.card * ∑ B ∈ P,
    (∏ D ∈ P.erase B, m (D.map Fin.castSuccEmb))
      * (m (insert (Fin.last 3) (B.map Fin.castSuccEmb)) - m (B.map Fin.castSuccEmb) * m {Fin.last 3})]
  -- the images of the blocks
  have e0 : ({0} : Finset (Fin 3)).map Fin.castSuccEmb = ({0} : Finset (Fin 4)) := by decide
  have e1 : ({1} : Finset (Fin 3)).map Fin.castSuccEmb = ({1} : Finset (Fin 4)) := by decide
  have e2 : ({2} : Finset (Fin 3)).map Fin.castSuccEmb = ({2} : Finset (Fin 4)) := by decide
  have e01 : ({0, 1} : Finset (Fin 3)).map Fin.castSuccEmb = ({0, 1} : Finset (Fin 4)) := by decide
  have e02 : ({0, 2} : Finset (Fin 3)).map Fin.castSuccEmb = ({0, 2} : Finset (Fin 4)) := by decide
  have e12 : ({1, 2} : Finset (Fin 3)).map Fin.castSuccEmb = ({1, 2} : Finset (Fin 4)) := by decide
  have i0 : insert (Fin.last 3) ({0} : Finset (Fin 4)) = {0, 3} := by decide
  have i1 : insert (Fin.last 3) ({1} : Finset (Fin 4)) = {1, 3} := by decide
  have i2 : insert (Fin.last 3) ({2} : Finset (Fin 4)) = {2, 3} := by decide
  have i012 : insert (Fin.last 3) (({0, 1, 2} : Finset (Fin 3)).map Fin.castSuccEmb) = Finset.univ := by
    decide
  -- the blocks without one block
  have a1 : ({{0}, {1}, {2}} : Finset (Finset (Fin 3))).erase {0} = {{1}, {2}} := by decide
  have a2 : ({{0}, {1}, {2}} : Finset (Finset (Fin 3))).erase {1} = {{0}, {2}} := by decide
  have a3 : ({{0}, {1}, {2}} : Finset (Finset (Fin 3))).erase {2} = {{0}, {1}} := by decide
  have b1 : ({{0, 2}, {1}} : Finset (Finset (Fin 3))).erase {0, 2} = {{1}} := by decide
  have b2 : ({{0, 2}, {1}} : Finset (Finset (Fin 3))).erase {1} = {{0, 2}} := by decide
  have c1 : ({{1, 2}, {0}} : Finset (Finset (Fin 3))).erase {1, 2} = {{0}} := by decide
  have c2 : ({{1, 2}, {0}} : Finset (Finset (Fin 3))).erase {0} = {{1, 2}} := by decide
  have d1 : ({{0, 1}, {2}} : Finset (Finset (Fin 3))).erase {0, 1} = {{2}} := by decide
  have d2 : ({{0, 1}, {2}} : Finset (Finset (Fin 3))).erase {2} = {{0, 1}} := by decide
  have g1 : ({{0, 1, 2}} : Finset (Finset (Fin 3))).erase {0, 1, 2} = ∅ := by decide
  have n1 : ({{0}, {1}, {2}} : Finset (Finset (Fin 3))).card = 3 := by decide
  have n2 : ({{0, 2}, {1}} : Finset (Finset (Fin 3))).card = 2 := by decide
  have n3 : ({{1, 2}, {0}} : Finset (Finset (Fin 3))).card = 2 := by decide
  have n4 : ({{0, 1}, {2}} : Finset (Finset (Fin 3))).card = 2 := by decide
  have k1 : cumulantCoeff 1 = 1 := by simp [cumulantCoeff]
  have k2 : cumulantCoeff 2 = -1 := by simp [cumulantCoeff]
  rw [n1, n2, n3, n4, Finset.card_singleton, k1, k2]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_insert (by decide),
    Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton]
  rw [a1, a2, a3, b1, b2, c1, c2, d1, d2, g1, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide)]
  simp only [Finset.prod_singleton, Finset.prod_empty, e0, e1, e2, e01, e02, e12, i0, i1, i2, i012, h0]
  ring

/-- **The fourth cumulant of four spins at zero field is not positive.** -/
theorem resp_fourth_nonpos {Δ β : ℝ} (hin : CriticalInputs Δ) (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling)
    (z : Fin 4 → Site) : spinCumulant β 0 z ≤ 0 := by
  have hplus := gap_tendsto_plusMean hin hβ hβc
  set m : Finset (Fin 4) → ℝ := listMoment β (constField 0) z with hm
  have hcum : spinCumulant β 0 z = cumulantOf m Finset.univ := rfl
  have h0 : ∀ i, m {i} = 0 := fun i => by
    have h1 := gap_expect_spin hβ hβc (z i)
    simp only [hm, listMoment, Finset.prod_singleton]
    exact h1
  have h2 : ∀ i j : Fin 4, i ≠ j →
      stateExpect β (constField 0) (fun σ => spin (σ (z i)) * spin (σ (z j))) = m {i, j} := fun i j hij => by
    simp only [hm, listMoment, Finset.prod_pair hij]
    rfl
  have key := listMoment_pairing hβ hplus (g := constField 0) (fun _ => le_rfl) z Finset.univ
    (Finset.mem_univ (0 : Fin 4))
  have h3 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  have h4 : ({1, 2, 3} : Finset (Fin 4)).erase 1 = {2, 3} := by decide
  have h5 : ({1, 2, 3} : Finset (Fin 4)).erase 2 = {1, 3} := by decide
  have h6 : ({1, 2, 3} : Finset (Fin 4)).erase 3 = {1, 2} := by decide
  rw [h3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, h4, h5, h6,
    h2 0 1 (by decide), h2 0 2 (by decide), h2 0 3 (by decide), gap_expect_spin hβ hβc, zero_mul,
    zero_add] at key
  rw [hcum, resp_cumulantOf_four m h0]
  change m Finset.univ ≤ m {0, 1} * m {2, 3} + (m {0, 2} * m {1, 3} + m {0, 3} * m {1, 2}) at key
  linarith

end IsingMag
