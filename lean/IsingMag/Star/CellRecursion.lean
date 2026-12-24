-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Star.CellSetup

/-!
# The identities of the recursion over the cells

* `step_identity`, `const_eq`: one step for a cell.
* `part_eq_sum`: all scales of a cell at once.
* `total_eq`: the whole system.
-/

@[expose] public section

open Finset

namespace IsingMag

namespace CellSetup

open SetSeries

variable (s : CellSetup)

/-! ### Auxiliary facts for one step -/

private theorem recursion_meanCell_one (n : ℕ) (q : Site) :
    s.meanCell n q (1 : s.Series) = 1 := by
  exact seriesMean_one s.weight.pos (gridCell s.ω n q)

private theorem recursion_meanAll_one :
    s.meanAll (1 : s.Series) = 1 := by
  exact seriesMean_one s.weight.pos s.box

private theorem recursion_cell_recompose (n : ℕ) (q : Site) :
    s.cell n q = s.const n q * (1 + s.part n q) := by
  have hi : s.const n q * ginv (s.const n q) = (1 : s.Series) :=
    mul_ginv (s.const_empty n q)
  rw [part]
  calc
    s.cell n q =
        s.cell n q * (s.const n q * ginv (s.const n q)) := by
      rw [hi, mul_one]
    _ = s.const n q *
        (1 + (s.cell n q * ginv (s.const n q) - 1)) := by
      ring

private theorem recursion_atomProduct_split
    (T : Finset (Atom s.M s.p s.k)) :
    atomProduct T s.value =
      atomProduct T s.average * atomProduct T s.deviation := by
  unfold atomProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a ha
  have hv : s.average a + s.deviation a = s.value a := by
    dsimp only [deviation]
    abel
  simpa only [hv] using
    (one_add_atom_add a (s.average a) (s.deviation a))

private theorem recursion_const_mem (n : ℕ) (q : Site) :
    s.const n q ∈ localSeries (Atom s.M s.p s.k) s.box ∅ := by
  exact seriesMean_full_mem s.w (s.cell n q)

private theorem recursion_averageProduct_mem
    (T : Finset (Atom s.M s.p s.k)) :
    atomProduct T s.average ∈
      localSeries (Atom s.M s.p s.k) s.box ∅ := by
  apply mem_coeffRing.mpr
  intro S
  rw [atomProduct_apply]
  split_ifs with hS
  · exact (localRing s.box ∅).prod_mem fun a ha =>
      cellMean_full_mem s.w (s.value a)
  · exact (localRing s.box ∅).zero_mem

private noncomputable def recursionFactor (n : ℕ) (q : Site) : s.Series :=
  (∏ c ∈ gridDesc 1 q, s.const (n - 1) c) *
    atomProduct (s.newOf n q) s.average

private theorem recursionFactor_mem (n : ℕ) (q : Site) :
    s.recursionFactor n q ∈
      localSeries (Atom s.M s.p s.k) s.box ∅ := by
  unfold recursionFactor
  apply (localSeries (Atom s.M s.p s.k) s.box ∅).mul_mem
  · exact (localSeries (Atom s.M s.p s.k) s.box ∅).prod_mem
      fun c hc => s.recursion_const_mem (n - 1) c
  · exact s.recursion_averageProduct_mem (s.newOf n q)

private theorem recursion_valueProduct_mem
    (T : Finset (Atom s.M s.p s.k)) (V : Finset Site)
    (hV : ∀ a ∈ T, atomSupport a ⊆ V) :
    atomProduct T s.value ∈
      localSeries (Atom s.M s.p s.k) s.box V := by
  apply mem_coeffRing.mpr
  intro S
  rw [atomProduct_apply]
  split_ifs with hS
  · exact (localRing s.box V).prod_mem fun a ha =>
      localRing_mono (hV a (hS ha)) (s.value_mem a)
  · exact (localRing s.box V).zero_mem

private theorem recursion_cell_mem_closure
    {n : ℕ} {q : Site} (hQ : gridClosure s.ω n q ⊆ s.box) :
    s.cell n q ∈
      localSeries (Atom s.M s.p s.k) s.box (gridClosure s.ω n q) := by
  have hshell :
      outerShell (gridCell s.ω n q) ⊆ gridClosure s.ω n q := by
    intro x hx
    exact s.outerShell_gridCell_subset n q
      (Finset.mem_union.mpr (Or.inr hx))
  have hc :
      s.const n q ∈
        localSeries (Atom s.M s.p s.k) s.box (gridClosure s.ω n q) :=
    coeffRing_mono (localRing_mono (Finset.empty_subset _))
      (s.recursion_const_mem n q)
  have hp :
      s.part n q ∈
        localSeries (Atom s.M s.p s.k) s.box (gridClosure s.ω n q) :=
    coeffRing_mono (localRing_mono hshell) (s.part_mem_localSeries hQ)
  rw [s.recursion_cell_recompose n q]
  exact (localSeries (Atom s.M s.p s.k) s.box (gridClosure s.ω n q)).mul_mem
    hc
    ((localSeries (Atom s.M s.p s.k) s.box (gridClosure s.ω n q)).add_mem
      (localSeries (Atom s.M s.p s.k) s.box (gridClosure s.ω n q)).one_mem hp)

private theorem recursion_closure_disjoint_cell
    (n : ℕ) {q r : Site} (hqr : q ≠ r) :
    Disjoint (gridClosure s.ω n q) (gridCell s.ω n r) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  apply hqr
  funext j
  have hxj := mem_gridClosure.mp hx j
  have hyj := mem_gridCell.mp hy j
  have hp : (0 : ℤ) ≤ 2 ^ n := by positivity
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hj : q j + 1 ≤ r j := by omega
    have hm := mul_le_mul_of_nonneg_left hj hp
    linarith only [hxj.2, hyj.1, hm]
  · have hj : r j + 1 ≤ q j := by omega
    have hm := mul_le_mul_of_nonneg_left hj hp
    linarith only [hxj.1, hyj.2, hm]

/-- The conditional-independence step, before normalizing the child factors. -/
private theorem recursion_cell_children_factorization
    {n : ℕ} (hn : 1 ≤ n) {q : Site}
    (hQ : gridClosure s.ω n q ⊆ s.box) :
    s.cell n q =
      s.meanCell n q
        ((∏ c ∈ gridDesc 1 q, s.cell (n - 1) c) *
          atomProduct (s.newOf n q) s.value) := by
  classical
  have hs : n - (n - 1) = 1 := by omega
  have hchildQ (c : Site) (hc : c ∈ gridDesc 1 q) :
      gridClosure s.ω (n - 1) c ⊆ s.box := by
    have hdesc : c ∈ gridDesc (n - (n - 1)) q := by
      simpa only [hs] using hc
    exact
      (gridClosure_subset_of_mem_gridDesc s.ω (Nat.sub_le n 1) hdesc).trans hQ
  have hUQ :
      (gridDesc 1 q).biUnion (gridCell s.ω (n - 1)) ⊆ gridCell s.ω n q := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨c, hc, hxc⟩
    have hdesc : c ∈ gridDesc (n - (n - 1)) q := by
      simpa only [hs] using hc
    exact gridCell_subset_of_mem_gridDesc s.ω (Nat.sub_le n 1) hdesc hxc
  have hat :
      s.atomsOf n q =
        s.newOf n q ∪ (gridDesc 1 q).biUnion (s.atomsOf (n - 1)) := by
    change cellAtoms s.M s.p s.k s.ω n q =
      (cellAtoms s.M s.p s.k s.ω n q ∩ wallAtoms s.M s.p s.k s.ω (n - 1)) ∪
        (gridDesc 1 q).biUnion (cellAtoms s.M s.p s.k s.ω (n - 1))
    simpa only [hs] using
      (cellAtoms_eq (M := s.M) (p := s.p) (k := s.k)
        s.ω (Nat.sub_le n 1) q)
  have hdis :
      Disjoint (s.newOf n q)
        ((gridDesc 1 q).biUnion (s.atomsOf (n - 1))) := by
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    rcases Finset.mem_biUnion.mp ha' with ⟨c, hc, hac⟩
    have haw : a ∈ wallAtoms s.M s.p s.k s.ω (n - 1) :=
      (Finset.mem_inter.mp ha).2
    exact
      (Finset.disjoint_left.mp
        (cellAtoms_wallAtoms_disjoint (M := s.M) (p := s.p) (k := s.k)
          s.ω (le_refl (n - 1)) c)) hac haw
  have hpair :
      (gridDesc 1 q : Set Site).PairwiseDisjoint (s.atomsOf (n - 1)) := by
    intro c hc d hd hcd
    exact cellAtoms_disjoint s.ω (n - 1) hcd
  have hprod :
      atomProduct (s.atomsOf n q) s.value =
        atomProduct (s.newOf n q) s.value *
          ∏ c ∈ gridDesc 1 q, atomProduct (s.atomsOf (n - 1) c) s.value := by
    unfold atomProduct
    rw [hat, Finset.prod_union hdis, Finset.prod_biUnion hpair]
  have hnew :
      atomProduct (s.newOf n q) s.value ∈
        localSeries (Atom s.M s.p s.k) s.box
          (s.box \ (gridDesc 1 q).biUnion (gridCell s.ω (n - 1))) := by
    apply s.recursion_valueProduct_mem
    intro a ha x hx
    apply Finset.mem_sdiff.mpr
    refine ⟨s.atomSupport_subset_box a hx, ?_⟩
    intro hxU
    rcases Finset.mem_biUnion.mp hxU with ⟨c, hc, hxc⟩
    apply (mem_gridCell_iff.mp hxc).1
    have haw : a ∈ wallAtoms s.M s.p s.k s.ω (n - 1) :=
      (Finset.mem_inter.mp ha).2
    unfold wallAtoms at haw
    exact (Finset.mem_filter.mp haw).2 x hx
  have hfac :
      seriesMean s.w ((gridDesc 1 q).biUnion (gridCell s.ω (n - 1)))
        (atomProduct (s.newOf n q) s.value *
          ∏ c ∈ gridDesc 1 q, atomProduct (s.atomsOf (n - 1) c) s.value) =
        atomProduct (s.newOf n q) s.value *
          ∏ c ∈ gridDesc 1 q, s.cell (n - 1) c := by
    refine seriesMean_mul_prod s.weight.pos
      (gridDesc 1 q) (gridCell s.ω (n - 1)) (gridClosure s.ω (n - 1))
      ?_ ?_ ?_
      (fun c => (atomProduct (s.atomsOf (n - 1) c) s.value : s.Series))
      ?_ ?_ hnew
    · intro c hc
      exact gridCell_subset_gridClosure s.ω (n - 1) c
    · intro c hc
      exact hchildQ c hc
    · intro c hc d hd hcd
      exact s.recursion_closure_disjoint_cell (n - 1) hcd
    · intro c hc
      apply s.recursion_valueProduct_mem
      intro a ha x hx
      exact (atomSupport_subset s.ω (n - 1) c ha hx).1
    · intro c hc
      change s.cell (n - 1) c ∈
        localSeries (Atom s.M s.p s.k) s.box (gridClosure s.ω (n - 1) c)
      exact s.recursion_cell_mem_closure (hchildQ c hc)
  calc
    s.cell n q =
        s.meanCell n q
          (seriesMean s.w ((gridDesc 1 q).biUnion (gridCell s.ω (n - 1)))
            (atomProduct (s.atomsOf n q) s.value)) := by
      exact
        (seriesMean_seriesMean s.weight.pos hUQ
          (atomProduct (s.atomsOf n q) s.value)).symm
    _ = s.meanCell n q
        (atomProduct (s.newOf n q) s.value *
          ∏ c ∈ gridDesc 1 q, s.cell (n - 1) c) := by
      rw [hprod, hfac]
    _ = s.meanCell n q
        ((∏ c ∈ gridDesc 1 q, s.cell (n - 1) c) *
          atomProduct (s.newOf n q) s.value) :=
      congrArg (s.meanCell n q) (mul_comm _ _)

private theorem recursion_cell_factorization
    {n : ℕ} (hn : 1 ≤ n) {q : Site}
    (hQ : gridClosure s.ω n q ⊆ s.box) :
    s.cell n q =
      s.recursionFactor n q *
        (1 + s.meanCell n q (s.product n q)) := by
  have hchildren :
      (∏ c ∈ gridDesc 1 q, s.cell (n - 1) c) =
        (∏ c ∈ gridDesc 1 q, s.const (n - 1) c) *
          (∏ c ∈ gridDesc 1 q, (1 + s.part (n - 1) c)) := by
    calc
      (∏ c ∈ gridDesc 1 q, s.cell (n - 1) c) =
          ∏ c ∈ gridDesc 1 q,
            s.const (n - 1) c * (1 + s.part (n - 1) c) := by
        apply Finset.prod_congr rfl
        intro c hc
        exact s.recursion_cell_recompose (n - 1) c
      _ = _ := by rw [Finset.prod_mul_distrib]
  have harg :
      (∏ c ∈ gridDesc 1 q, s.cell (n - 1) c) *
          atomProduct (s.newOf n q) s.value =
        s.recursionFactor n q * (1 + s.product n q) := by
    rw [hchildren, s.recursion_atomProduct_split (s.newOf n q)]
    dsimp only [recursionFactor, product]
    ring
  have hκ :
      s.recursionFactor n q ∈
        localSeries (Atom s.M s.p s.k) s.box
          (s.box \ gridCell s.ω n q) := by
    exact coeffRing_mono
      (localRing_mono (Finset.empty_subset _))
      (s.recursionFactor_mem n q)
  calc
    s.cell n q =
        s.meanCell n q
          ((∏ c ∈ gridDesc 1 q, s.cell (n - 1) c) *
            atomProduct (s.newOf n q) s.value) :=
      s.recursion_cell_children_factorization hn hQ
    _ = s.meanCell n q
        (s.recursionFactor n q * (1 + s.product n q)) :=
      congrArg (s.meanCell n q) harg
    _ = s.recursionFactor n q *
        s.meanCell n q (1 + s.product n q) := by
      exact seriesMean_mul_of_mem s.weight.pos _ hκ _
    _ = s.recursionFactor n q *
        (1 + s.meanCell n q (s.product n q)) := by
      rw [map_add, s.recursion_meanCell_one]

private theorem recursion_const_factorization
    {n : ℕ} (hn : 1 ≤ n) {q : Site}
    (hQ : gridClosure s.ω n q ⊆ s.box) :
    s.const n q =
      s.recursionFactor n q * (1 + s.shift n q) := by
  have hκ :
      s.recursionFactor n q ∈
        localSeries (Atom s.M s.p s.k) s.box (s.box \ s.box) := by
    exact coeffRing_mono
      (localRing_mono (Finset.empty_subset _))
      (s.recursionFactor_mem n q)
  have ht (f : s.Series) :
      s.meanAll (s.meanCell n q f) = s.meanAll f := by
    exact seriesMean_seriesMean s.weight.pos
      ((gridCell_subset_gridClosure s.ω n q).trans hQ) f
  calc
    s.const n q =
        s.meanAll
          (s.recursionFactor n q *
            (1 + s.meanCell n q (s.product n q))) := by
      unfold const
      rw [s.recursion_cell_factorization hn hQ]
    _ = s.recursionFactor n q *
        s.meanAll (1 + s.meanCell n q (s.product n q)) := by
      exact seriesMean_mul_of_mem s.weight.pos s.box hκ _
    _ = s.recursionFactor n q * (1 + s.shift n q) := by
      change
        s.recursionFactor n q *
            s.meanAll (1 + s.meanCell n q (s.product n q)) =
          s.recursionFactor n q *
            (1 + s.meanAll (s.product n q))
      rw [map_add, s.recursion_meanAll_one, ht]

/-! ### The identities of the recursion -/

/-- One step for the cell `q` of the scale `n`. -/
theorem step_identity {n : ℕ} (hn : 1 ≤ n) {q : Site} (hQ : gridClosure s.ω n q ⊆ s.box) :
    (1 + s.part n q) * (1 + s.shift n q) = 1 + s.meanCell n q (s.product n q) := by
  have hc := s.recursion_const_factorization hn hQ
  have hi : s.const n q * ginv (s.const n q) = (1 : s.Series) :=
    mul_ginv (s.const_empty n q)
  calc
    (1 + s.part n q) * (1 + s.shift n q) =
        (1 + s.meanCell n q (s.product n q)) *
          ((s.recursionFactor n q * (1 + s.shift n q)) *
            ginv (s.const n q)) := by
      rw [part, s.recursion_cell_factorization hn hQ]
      ring
    _ = 1 + s.meanCell n q (s.product n q) := by
      rw [← hc, hi, mul_one]

theorem const_eq {n : ℕ} (hn : 1 ≤ n) {q : Site} (hQ : gridClosure s.ω n q ⊆ s.box) :
    s.const n q = (∏ c ∈ gridDesc 1 q, s.const (n - 1) c) * atomProduct (s.newOf n q) s.average
      * (1 + s.shift n q) := by
  simpa only [recursionFactor] using
    (s.recursion_const_factorization hn hQ)

/-! ### Auxiliary facts for the sum over all scales -/

private theorem recursion_meanCell_part
    {n : ℕ} {q : Site} (hQ : gridClosure s.ω n q ⊆ s.box) :
    s.meanCell n q (s.part n q) = s.part n q := by
  have hshell :
      outerShell (gridCell s.ω n q) ⊆ s.box \ gridCell s.ω n q := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · exact hQ (s.outerShell_gridCell_subset n q
        (Finset.mem_union.mpr (Or.inr hx)))
    · exact (Finset.mem_sdiff.mp hx).2
  have hp :
      s.part n q ∈
        localSeries (Atom s.M s.p s.k) s.box
          (s.box \ gridCell s.ω n q) :=
    coeffRing_mono (localRing_mono hshell) (s.part_mem_localSeries hQ)
  exact seriesMean_of_mem s.weight.pos (gridCell s.ω n q) hp

private theorem recursion_part_children
    {n : ℕ} {q : Site} (hQ : gridClosure s.ω n q ⊆ s.box) :
    s.part n q =
      (∑ c ∈ gridDesc 1 q, s.meanCell n q (s.part (n - 1) c)) +
      (∑ a ∈ s.newOf n q, s.meanCell n q (atom a (s.deviation a))) +
      s.meanCell n q (s.rest n q) := by
  have hp := s.recursion_meanCell_part hQ
  have ht (f : s.Series) :
      s.meanCell n q (s.meanCell n q f) = s.meanCell n q f := by
    exact seriesMean_seriesMean s.weight.pos (Finset.Subset.refl _) f
  have hr :
      s.meanCell n q (s.rest n q) =
        s.part n q - s.meanCell n q (s.linear n q) := by
    unfold rest
    rw [map_sub, hp, ht]
  rw [hr]
  unfold linear
  rw [map_add, map_sum, map_sum]
  abel

private theorem recursion_sum_atoms_children
    {n : ℕ} (hn : 1 ≤ n) (q : Site)
    (F : Atom s.M s.p s.k → s.Series) :
    (∑ a ∈ s.atomsOf n q, F a) =
      (∑ c ∈ gridDesc 1 q, ∑ a ∈ s.atomsOf (n - 1) c, F a) +
      ∑ a ∈ s.newOf n q, F a := by
  classical
  have hs : n - (n - 1) = 1 := by omega
  have hat :
      s.atomsOf n q =
        s.newOf n q ∪ (gridDesc 1 q).biUnion (s.atomsOf (n - 1)) := by
    change cellAtoms s.M s.p s.k s.ω n q =
      (cellAtoms s.M s.p s.k s.ω n q ∩ wallAtoms s.M s.p s.k s.ω (n - 1)) ∪
        (gridDesc 1 q).biUnion (cellAtoms s.M s.p s.k s.ω (n - 1))
    simpa only [hs] using
      (cellAtoms_eq (M := s.M) (p := s.p) (k := s.k)
        s.ω (Nat.sub_le n 1) q)
  have hdis :
      Disjoint (s.newOf n q)
        ((gridDesc 1 q).biUnion (s.atomsOf (n - 1))) := by
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    rcases Finset.mem_biUnion.mp ha' with ⟨c, hc, hac⟩
    have haw : a ∈ wallAtoms s.M s.p s.k s.ω (n - 1) :=
      (Finset.mem_inter.mp ha).2
    exact
      (Finset.disjoint_left.mp
        (cellAtoms_wallAtoms_disjoint (M := s.M) (p := s.p) (k := s.k)
          s.ω (le_refl (n - 1)) c)) hac haw
  have hpair :
      (gridDesc 1 q : Set Site).PairwiseDisjoint (s.atomsOf (n - 1)) := by
    intro c hc d hd hcd
    exact cellAtoms_disjoint s.ω (n - 1) hcd
  rw [hat, Finset.sum_union hdis, Finset.sum_biUnion hpair]
  exact add_comm _ _

private theorem recursion_sum_desc
    (q : Site) (l : ℕ) (F : Site → s.Series) :
    (∑ c ∈ gridDesc 1 q, ∑ r ∈ gridDesc l c, F r) =
      ∑ r ∈ gridDesc (1 + l) q, F r := by
  have hpair :
      (gridDesc 1 q : Set Site).PairwiseDisjoint (gridDesc l) := by
    intro c hc d hd hcd
    exact gridDesc_disjoint l hcd
  rw [gridDesc_add 1 l q, Finset.sum_biUnion hpair]

/-- All scales at once. -/
theorem part_eq_sum {n : ℕ} {q : Site} (hQ : gridClosure s.ω n q ⊆ s.box) :
    s.part n q = ∑ a ∈ s.atomsOf n q, s.meanCell n q (atom a (s.deviation a))
      + ∑ i ∈ Finset.Icc 1 n, ∑ q' ∈ gridDesc (n - i) q, s.meanCell n q (s.rest i q') := by
  induction n generalizing q with
  | zero =>
      have he : Finset.Icc 1 (0 : ℕ) = ∅ := by decide
      simp only [s.part_zero, atomsOf, cellAtoms_zero, he,
        Finset.sum_empty, add_zero]
  | succ m ih =>
      have hchildQ (c : Site) (hc : c ∈ gridDesc 1 q) :
          gridClosure s.ω m c ⊆ s.box := by
        have hd : c ∈ gridDesc ((m + 1) - m) q := by
          simpa using hc
        exact
          (gridClosure_subset_of_mem_gridDesc s.ω (Nat.le_succ m) hd).trans hQ
      have hchild (c : Site) (hc : c ∈ gridDesc 1 q) :
          s.meanCell (m + 1) q (s.part m c) =
            (∑ a ∈ s.atomsOf m c,
              s.meanCell (m + 1) q (atom a (s.deviation a))) +
            ∑ i ∈ Finset.Icc 1 m, ∑ r ∈ gridDesc (m - i) c,
              s.meanCell (m + 1) q (s.rest i r) := by
        have hd : c ∈ gridDesc ((m + 1) - m) q := by
          simpa using hc
        have ht (f : s.Series) :
            s.meanCell (m + 1) q (s.meanCell m c f) =
              s.meanCell (m + 1) q f := by
          exact seriesMean_seriesMean s.weight.pos
            (gridCell_subset_of_mem_gridDesc s.ω (Nat.le_succ m) hd) f
        have hh := congrArg (s.meanCell (m + 1) q)
          (ih (q := c) (hchildQ c hc))
        simpa only [map_add, map_sum, ht] using hh
      have hchildren :
          (∑ c ∈ gridDesc 1 q,
            s.meanCell (m + 1) q (s.part m c)) =
            (∑ c ∈ gridDesc 1 q, ∑ a ∈ s.atomsOf m c,
              s.meanCell (m + 1) q (atom a (s.deviation a))) +
            ∑ i ∈ Finset.Icc 1 m, ∑ r ∈ gridDesc ((m + 1) - i) q,
              s.meanCell (m + 1) q (s.rest i r) := by
        calc
          (∑ c ∈ gridDesc 1 q,
              s.meanCell (m + 1) q (s.part m c)) =
              ∑ c ∈ gridDesc 1 q,
                ((∑ a ∈ s.atomsOf m c,
                    s.meanCell (m + 1) q (atom a (s.deviation a))) +
                  ∑ i ∈ Finset.Icc 1 m, ∑ r ∈ gridDesc (m - i) c,
                    s.meanCell (m + 1) q (s.rest i r)) := by
            apply Finset.sum_congr rfl
            intro c hc
            exact hchild c hc
          _ =
              (∑ c ∈ gridDesc 1 q, ∑ a ∈ s.atomsOf m c,
                s.meanCell (m + 1) q (atom a (s.deviation a))) +
              ∑ c ∈ gridDesc 1 q, ∑ i ∈ Finset.Icc 1 m,
                ∑ r ∈ gridDesc (m - i) c,
                  s.meanCell (m + 1) q (s.rest i r) := by
            rw [Finset.sum_add_distrib]
          _ = _ := by
            congr 1
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i hi
            have him : i ≤ m := (Finset.mem_Icc.mp hi).2
            have hsub : 1 + (m - i) = (m + 1) - i := by omega
            rw [← hsub]
            exact s.recursion_sum_desc q (m - i)
              (fun r => s.meanCell (m + 1) q (s.rest i r))
      have hatoms :
          (∑ a ∈ s.atomsOf (m + 1) q,
            s.meanCell (m + 1) q (atom a (s.deviation a))) =
            (∑ c ∈ gridDesc 1 q, ∑ a ∈ s.atomsOf m c,
              s.meanCell (m + 1) q (atom a (s.deviation a))) +
            ∑ a ∈ s.newOf (m + 1) q,
              s.meanCell (m + 1) q (atom a (s.deviation a)) := by
        simpa only [Nat.add_sub_cancel] using
          (s.recursion_sum_atoms_children (n := m + 1) (by omega) q
            (fun a => s.meanCell (m + 1) q (atom a (s.deviation a))))
      have hscales :
          (∑ i ∈ Finset.Icc 1 (m + 1),
            ∑ r ∈ gridDesc ((m + 1) - i) q,
              s.meanCell (m + 1) q (s.rest i r)) =
            (∑ i ∈ Finset.Icc 1 m,
              ∑ r ∈ gridDesc ((m + 1) - i) q,
                s.meanCell (m + 1) q (s.rest i r)) +
            s.meanCell (m + 1) q (s.rest (m + 1) q) := by
        have hIcc :
            Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext i
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : m + 1 ∉ Finset.Icc 1 m := by
          intro hi
          have him := (Finset.mem_Icc.mp hi).2
          omega
        rw [hIcc, Finset.sum_insert hnot]
        simp only [Nat.sub_self, gridDesc_zero, Finset.sum_singleton]
        exact add_comm _ _
      have hrec :
          s.part (m + 1) q =
            (∑ c ∈ gridDesc 1 q,
              s.meanCell (m + 1) q (s.part m c)) +
            (∑ a ∈ s.newOf (m + 1) q,
              s.meanCell (m + 1) q (atom a (s.deviation a))) +
            s.meanCell (m + 1) q (s.rest (m + 1) q) := by
        simpa only [Nat.add_sub_cancel] using
          (s.recursion_part_children (n := m + 1) hQ)
      rw [hrec, hchildren, hatoms, hscales]
      abel

/-! ### Auxiliary facts for the whole system -/

private theorem recursion_const_zero (q : Site) :
    s.const 0 q = 1 := by
  have hat : atomProduct (s.atomsOf 0 q) s.value = (1 : s.Series) := by
    simp only [atomsOf, cellAtoms_zero, atomProduct, Finset.prod_empty]
  change s.meanAll (s.meanCell 0 q (atomProduct (s.atomsOf 0 q) s.value)) = 1
  rw [hat, s.recursion_meanCell_one, s.recursion_meanAll_one]

private noncomputable def recursionLevel (n : ℕ) : s.Series :=
  (∏ q ∈ allCells s.M s.ω s.N n, s.const n q) *
    atomProduct (wallAtoms s.M s.p s.k s.ω n) s.average

private theorem recursionLevel_mem (n : ℕ) :
    s.recursionLevel n ∈
      localSeries (Atom s.M s.p s.k) s.box ∅ := by
  unfold recursionLevel
  apply (localSeries (Atom s.M s.p s.k) s.box ∅).mul_mem
  · exact (localSeries (Atom s.M s.p s.k) s.box ∅).prod_mem
      fun q hq => s.recursion_const_mem n q
  · exact s.recursion_averageProduct_mem (wallAtoms s.M s.p s.k s.ω n)

private theorem recursionLevel_zero :
    s.recursionLevel 0 = atomProduct Finset.univ s.average := by
  have hc :
      (∏ q ∈ allCells s.M s.ω s.N 0, s.const 0 q) = (1 : s.Series) := by
    apply Finset.prod_eq_one
    intro q hq
    exact s.recursion_const_zero q
  unfold recursionLevel
  rw [hc, one_mul, wallAtoms_zero]

private theorem recursionLevel_step
    {n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ s.N) :
    s.recursionLevel n =
      s.recursionLevel (n - 1) *
        ∏ q ∈ allCells s.M s.ω s.N n, (1 + s.shift n q) := by
  classical
  have hdesc :
      (allCells s.M s.ω s.N n : Set Site).PairwiseDisjoint (gridDesc 1) := by
    intro q hq r hr hqr
    exact gridDesc_disjoint 1 hqr
  have hchildren :
      (∏ q ∈ allCells s.M s.ω s.N n,
        ∏ c ∈ gridDesc 1 q, s.const (n - 1) c) =
      ∏ c ∈ allCells s.M s.ω s.N (n - 1), s.const (n - 1) c := by
    rw [allCells_pred s.M s.ω hn hnN, Finset.prod_biUnion hdesc]
  have hconst :
      (∏ q ∈ allCells s.M s.ω s.N n, s.const n q) =
        (∏ c ∈ allCells s.M s.ω s.N (n - 1), s.const (n - 1) c) *
          (∏ q ∈ allCells s.M s.ω s.N n,
            atomProduct (s.newOf n q) s.average) *
          (∏ q ∈ allCells s.M s.ω s.N n, (1 + s.shift n q)) := by
    calc
      (∏ q ∈ allCells s.M s.ω s.N n, s.const n q) =
          ∏ q ∈ allCells s.M s.ω s.N n,
            ((∏ c ∈ gridDesc 1 q, s.const (n - 1) c) *
              atomProduct (s.newOf n q) s.average) *
              (1 + s.shift n q) := by
        apply Finset.prod_congr rfl
        intro q hq
        exact s.const_eq hn (s.gridClosure_subset_box hnN hq)
      _ = _ := by
        simp only [Finset.prod_mul_distrib, hchildren]
  have hnewpair :
      (allCells s.M s.ω s.N n : Set Site).PairwiseDisjoint (s.newOf n) := by
    intro q hq r hr hqr
    apply Finset.disjoint_left.mpr
    intro a haq har
    exact
      (Finset.disjoint_left.mp
        (cellAtoms_disjoint (M := s.M) (p := s.p) (k := s.k)
          s.ω n hqr))
        (Finset.mem_inter.mp haq).1 (Finset.mem_inter.mp har).1
  have hdis :
      Disjoint (wallAtoms s.M s.p s.k s.ω n)
        ((allCells s.M s.ω s.N n).biUnion (s.newOf n)) := by
    apply Finset.disjoint_left.mpr
    intro a haw ha
    rcases Finset.mem_biUnion.mp ha with ⟨q, hq, haq⟩
    exact
      (Finset.disjoint_left.mp
        (cellAtoms_wallAtoms_disjoint (M := s.M) (p := s.p) (k := s.k)
          s.ω (le_refl n) q))
        (Finset.mem_inter.mp haq).1 haw
  have hwall :
      atomProduct (wallAtoms s.M s.p s.k s.ω (n - 1)) s.average =
        atomProduct (wallAtoms s.M s.p s.k s.ω n) s.average *
          ∏ q ∈ allCells s.M s.ω s.N n,
            atomProduct (s.newOf n q) s.average := by
    unfold atomProduct
    rw [wallAtoms_pred_eq (M := s.M) (p := s.p) (k := s.k) s.ω hn hnN,
      Finset.prod_union hdis, Finset.prod_biUnion hnewpair]
  unfold recursionLevel
  rw [hconst, hwall]
  ring

private theorem recursion_prod_Icc_succ
    (n : ℕ) (F : ℕ → s.Series) :
    (∏ i ∈ Finset.Icc 1 (n + 1), F i) =
      (∏ i ∈ Finset.Icc 1 n, F i) * F (n + 1) := by
  have hIcc :
      Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n + 1 ∉ Finset.Icc 1 n := by
    intro hi
    have hin := (Finset.mem_Icc.mp hi).2
    omega
  rw [hIcc, Finset.prod_insert hnot]
  exact mul_comm _ _

private theorem recursionLevel_eq
    {n : ℕ} (hn : n ≤ s.N) :
    s.recursionLevel n =
      atomProduct Finset.univ s.average *
        ∏ i ∈ Finset.Icc 1 n,
          ∏ q ∈ allCells s.M s.ω s.N i, (1 + s.shift i q) := by
  revert hn
  induction n with
  | zero =>
      intro hn
      have he : Finset.Icc 1 (0 : ℕ) = ∅ := by decide
      rw [s.recursionLevel_zero, he, Finset.prod_empty, mul_one]
  | succ m ih =>
      intro hn
      have hm : m ≤ s.N := by omega
      have hs := s.recursionLevel_step (n := m + 1) (by omega) hn
      rw [Nat.add_sub_cancel] at hs
      rw [hs, ih hm, s.recursion_prod_Icc_succ]
      exact mul_assoc _ _ _

private theorem recursion_allCells_top :
    allCells s.M s.ω s.N s.N = topCells s.M s.ω s.N := by
  ext q
  simp only [allCells, Nat.sub_self, gridDesc_zero, Finset.mem_biUnion,
    Finset.mem_singleton]
  constructor
  · rintro ⟨r, hr, hqr⟩
    simpa only [hqr] using hr
  · intro hq
    exact ⟨q, hq, rfl⟩

private theorem recursion_top_children_factorization :
    s.total =
      s.meanAll
        ((∏ q ∈ topCells s.M s.ω s.N, s.cell s.N q) *
          atomProduct (wallAtoms s.M s.p s.k s.ω s.N) s.value) := by
  classical
  have hQ (q : Site) (hq : q ∈ topCells s.M s.ω s.N) :
      gridClosure s.ω s.N q ⊆ s.box := by
    apply s.gridClosure_subset_box (le_refl s.N)
    rw [s.recursion_allCells_top]
    exact hq
  have hUBox :
      (topCells s.M s.ω s.N).biUnion (gridCell s.ω s.N) ⊆ s.box := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨q, hq, hxq⟩
    exact hQ q hq (gridCell_subset_gridClosure s.ω s.N q hxq)
  have hat :
      (Finset.univ : Finset (Atom s.M s.p s.k)) =
        wallAtoms s.M s.p s.k s.ω s.N ∪
          (topCells s.M s.ω s.N).biUnion (s.atomsOf s.N) := by
    simpa only [s.recursion_allCells_top] using
      (univ_eq_wallAtoms_union (M := s.M) (p := s.p) (k := s.k)
        s.ω (le_refl s.N))
  have hdis :
      Disjoint (wallAtoms s.M s.p s.k s.ω s.N)
        ((topCells s.M s.ω s.N).biUnion (s.atomsOf s.N)) := by
    apply Finset.disjoint_left.mpr
    intro a haw ha
    rcases Finset.mem_biUnion.mp ha with ⟨q, hq, haq⟩
    exact
      (Finset.disjoint_left.mp
        (cellAtoms_wallAtoms_disjoint (M := s.M) (p := s.p) (k := s.k)
          s.ω (le_refl s.N) q)) haq haw
  have hpair :
      (topCells s.M s.ω s.N : Set Site).PairwiseDisjoint (s.atomsOf s.N) := by
    intro q hq r hr hqr
    exact cellAtoms_disjoint s.ω s.N hqr
  have hprod :
      atomProduct Finset.univ s.value =
        atomProduct (wallAtoms s.M s.p s.k s.ω s.N) s.value *
          ∏ q ∈ topCells s.M s.ω s.N,
            atomProduct (s.atomsOf s.N q) s.value := by
    unfold atomProduct
    rw [hat, Finset.prod_union hdis, Finset.prod_biUnion hpair]
  have hwall :
      atomProduct (wallAtoms s.M s.p s.k s.ω s.N) s.value ∈
        localSeries (Atom s.M s.p s.k) s.box
          (s.box \ (topCells s.M s.ω s.N).biUnion (gridCell s.ω s.N)) := by
    apply s.recursion_valueProduct_mem
    intro a ha x hx
    apply Finset.mem_sdiff.mpr
    refine ⟨s.atomSupport_subset_box a hx, ?_⟩
    intro hxU
    rcases Finset.mem_biUnion.mp hxU with ⟨q, hq, hxq⟩
    apply (mem_gridCell_iff.mp hxq).1
    have haw : a ∈ wallAtoms s.M s.p s.k s.ω s.N := ha
    unfold wallAtoms at haw
    exact (Finset.mem_filter.mp haw).2 x hx
  have hfac :
      seriesMean s.w ((topCells s.M s.ω s.N).biUnion (gridCell s.ω s.N))
        (atomProduct (wallAtoms s.M s.p s.k s.ω s.N) s.value *
          ∏ q ∈ topCells s.M s.ω s.N,
            atomProduct (s.atomsOf s.N q) s.value) =
        atomProduct (wallAtoms s.M s.p s.k s.ω s.N) s.value *
          ∏ q ∈ topCells s.M s.ω s.N, s.cell s.N q := by
    refine seriesMean_mul_prod s.weight.pos
      (topCells s.M s.ω s.N) (gridCell s.ω s.N) (gridClosure s.ω s.N)
      ?_ ?_ ?_
      (fun q => (atomProduct (s.atomsOf s.N q) s.value : s.Series))
      ?_ ?_ hwall
    · intro q hq
      exact gridCell_subset_gridClosure s.ω s.N q
    · intro q hq
      exact hQ q hq
    · intro q hq r hr hqr
      exact s.recursion_closure_disjoint_cell s.N hqr
    · intro q hq
      apply s.recursion_valueProduct_mem
      intro a ha x hx
      exact (atomSupport_subset s.ω s.N q ha hx).1
    · intro q hq
      change s.cell s.N q ∈
        localSeries (Atom s.M s.p s.k) s.box (gridClosure s.ω s.N q)
      exact s.recursion_cell_mem_closure (hQ q hq)
  calc
    s.total =
        s.meanAll
          (seriesMean s.w ((topCells s.M s.ω s.N).biUnion (gridCell s.ω s.N))
            (atomProduct Finset.univ s.value)) := by
      exact
        (seriesMean_seriesMean s.weight.pos hUBox
          (atomProduct Finset.univ s.value)).symm
    _ = s.meanAll
        (atomProduct (wallAtoms s.M s.p s.k s.ω s.N) s.value *
          ∏ q ∈ topCells s.M s.ω s.N, s.cell s.N q) := by
      rw [hprod, hfac]
    _ = s.meanAll
        ((∏ q ∈ topCells s.M s.ω s.N, s.cell s.N q) *
          atomProduct (wallAtoms s.M s.p s.k s.ω s.N) s.value) :=
      congrArg s.meanAll (mul_comm _ _)

private theorem recursion_top_factorization :
    s.total = s.recursionLevel s.N * (1 + s.topShift) := by
  have hchildren :
      (∏ q ∈ topCells s.M s.ω s.N, s.cell s.N q) =
        (∏ q ∈ topCells s.M s.ω s.N, s.const s.N q) *
          (∏ q ∈ topCells s.M s.ω s.N, (1 + s.part s.N q)) := by
    calc
      (∏ q ∈ topCells s.M s.ω s.N, s.cell s.N q) =
          ∏ q ∈ topCells s.M s.ω s.N,
            s.const s.N q * (1 + s.part s.N q) := by
        apply Finset.prod_congr rfl
        intro q hq
        exact s.recursion_cell_recompose s.N q
      _ = _ := by rw [Finset.prod_mul_distrib]
  have harg :
      (∏ q ∈ topCells s.M s.ω s.N, s.cell s.N q) *
          atomProduct (wallAtoms s.M s.p s.k s.ω s.N) s.value =
        s.recursionLevel s.N * (1 + s.topProduct) := by
    rw [hchildren,
      s.recursion_atomProduct_split (wallAtoms s.M s.p s.k s.ω s.N)]
    dsimp only [recursionLevel, topProduct]
    rw [s.recursion_allCells_top]
    ring
  have hκ :
      s.recursionLevel s.N ∈
        localSeries (Atom s.M s.p s.k) s.box (s.box \ s.box) := by
    exact coeffRing_mono
      (localRing_mono (Finset.empty_subset _))
      (s.recursionLevel_mem s.N)
  calc
    s.total =
        s.meanAll
          ((∏ q ∈ topCells s.M s.ω s.N, s.cell s.N q) *
            atomProduct (wallAtoms s.M s.p s.k s.ω s.N) s.value) :=
      s.recursion_top_children_factorization
    _ = s.meanAll (s.recursionLevel s.N * (1 + s.topProduct)) :=
      congrArg s.meanAll harg
    _ = s.recursionLevel s.N * s.meanAll (1 + s.topProduct) := by
      exact seriesMean_mul_of_mem s.weight.pos s.box hκ _
    _ = s.recursionLevel s.N * (1 + s.topShift) := by
      change
        s.recursionLevel s.N * s.meanAll (1 + s.topProduct) =
          s.recursionLevel s.N * (1 + s.meanAll s.topProduct)
      rw [map_add, s.recursion_meanAll_one]

/-- The whole system. -/
theorem total_eq :
    s.total = atomProduct Finset.univ s.average
      * (∏ i ∈ Finset.Icc 1 s.N, ∏ q ∈ allCells s.M s.ω s.N i, (1 + s.shift i q))
      * (1 + s.topShift) := by
  rw [s.recursion_top_factorization, s.recursionLevel_eq (le_refl s.N)]

end CellSetup

end IsingMag
