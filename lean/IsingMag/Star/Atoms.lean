-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Star.GridCubes
public import IsingMag.Star.Weights

/-!
# Atoms: labelled sites and labelled bonds of a cube

An atom is a site of `cube M` with a label `< p`, or a bond of `cube M` with a label `< k`.  So a tuple
of `p` sites and `k` bonds is a set of `p + k` different atoms, also if sites or bonds repeat.

* `cellAtoms ω n q`: the atoms that meet the cell `q` of the scale `n`.
* `wallAtoms ω n`: the atoms on the walls of the scale `n`.
* `newAtoms ω n q`: the atoms of a cell that lie on the walls one scale below.
* `topCells`, `allCells`: the cells of the scale `N` that are needed, and their descendants.
* `markRatio`: the change of the mark factor from the scale `i` to the scale `n`.
-/

@[expose] public section

open Finset

namespace IsingMag

/-- The bonds `{x, x + e_j}` in the cube of radius `M`. -/
def boxBonds (M : ℕ) : Finset (Site × Fin 3) :=
  (cube M ×ˢ Finset.univ).filter fun e => e.1 + Pi.single e.2 1 ∈ cube M

/-- The other end of a bond. -/
def bondEnd (e : Site × Fin 3) : Site := e.1 + Pi.single e.2 1

/-- Labelled sites and labelled bonds. -/
abbrev Atom (M p k : ℕ) := (cube M × Fin p) ⊕ (boxBonds M × Fin k)

variable {M p k : ℕ}

/-- The sites of an atom. -/
def atomSupport : Atom M p k → Finset Site
  | .inl a => {(a.1 : Site)}
  | .inr a => {(a.1 : Site × Fin 3).1, bondEnd (a.1 : Site × Fin 3)}

/-- The base point of an atom. -/
def atomBase : Atom M p k → Site
  | .inl a => a.1
  | .inr a => (a.1 : Site × Fin 3).1

/-- The spin atoms. -/
def spinAtoms (M p k : ℕ) : Finset (Atom M p k) := Finset.univ.filter fun a => a.isLeft

/-- The atoms that meet a cell. -/
def cellAtoms (M p k : ℕ) (ω : Site) (n : ℕ) (q : Site) : Finset (Atom M p k) :=
  Finset.univ.filter fun a => ∃ x ∈ atomSupport a, x ∈ gridCell ω n q

open scoped Classical in
/-- The atoms on the walls of the scale `n`. -/
noncomputable def wallAtoms (M p k : ℕ) (ω : Site) (n : ℕ) : Finset (Atom M p k) :=
  Finset.univ.filter fun a => ∀ x ∈ atomSupport a, x ∈ gridWall ω n

/-- The atoms of a cell on the walls one scale below. -/
noncomputable def newAtoms (M p k : ℕ) (ω : Site) (n : ℕ) (q : Site) : Finset (Atom M p k) :=
  cellAtoms M p k ω n q ∩ wallAtoms M p k ω (n - 1)

/-- The cells of the top scale at the cube of radius `M`. -/
def topCells (M : ℕ) (ω : Site) (N : ℕ) : Finset Site := (cube M).image (cellIndex ω N)

/-- The cells of the scale `i` below the top cells. -/
def allCells (M : ℕ) (ω : Site) (N i : ℕ) : Finset Site :=
  (topCells M ω N).biUnion (gridDesc (N - i))

set_option maxHeartbeats 4000000 in
private theorem atom_bond_adjacent (e : Site × Fin 3) :
    Adjacent e.1 (bondEnd e) := by
  classical
  unfold Adjacent bondEnd
  calc
    (∑ j : Fin 3, |e.1 j - (e.1 + Pi.single e.2 1 : Site) j|) =
        ∑ j : Fin 3, if j = e.2 then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = e.2
      · subst j
        simp [Pi.single_apply, sub_add_eq_sub_sub]
      · simp [Pi.single_apply, hj, Ne.symm hj]
    _ = 1 := by simp

private theorem atom_support_eq_or_adjacent {a : Atom M p k} {x y : Site}
    (hx : x ∈ atomSupport a) (hy : y ∈ atomSupport a) :
    x = y ∨ Adjacent x y := by
  classical
  rcases a with ⟨s, l⟩ | ⟨e, l⟩
  · simp only [atomSupport, mem_singleton] at hx hy
    exact Or.inl (hx.trans hy.symm)
  · simp only [atomSupport, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (atom_bond_adjacent (e : Site × Fin 3))
    · exact Or.inr
        ((adjacent_comm _ _).mp (atom_bond_adjacent (e : Site × Fin 3)))
    · exact Or.inl rfl

theorem atomBase_mem_support (a : Atom M p k) : atomBase a ∈ atomSupport a := by
  classical
  cases a <;> simp [atomBase, atomSupport]

theorem atomSupport_subset_cube (a : Atom M p k) : atomSupport a ⊆ cube M := by
  classical
  rcases a with ⟨s, l⟩ | ⟨e, l⟩
  · intro x hx
    simp only [atomSupport, mem_singleton] at hx
    subst x
    exact s.property
  · intro x hx
    have he := Finset.mem_filter.mp e.property
    simp only [atomSupport, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (Finset.mem_product.mp he.1).1
    · exact he.2

/-- All sites of an atom of a cell lie in the cell or on its walls. -/
theorem atomSupport_subset (ω : Site) (n : ℕ) (q : Site) {a : Atom M p k}
    (ha : a ∈ cellAtoms M p k ω n q) {x : Site} (hx : x ∈ atomSupport a) :
    x ∈ gridClosure ω n q ∧ (x ∈ gridCell ω n q ∨ x ∈ gridWall ω n ∧
      ∃ y ∈ gridCell ω n q, Adjacent y x) := by
  classical
  rcases (Finset.mem_filter.mp ha).2 with ⟨y, hy, hyc⟩
  rcases atom_support_eq_or_adjacent hy hx with hxy | hxy
  · subst x
    exact ⟨gridCell_subset_gridClosure ω n q hyc, Or.inl hyc⟩
  · refine ⟨mem_gridClosure_of_adjacent hyc hxy, ?_⟩
    rcases mem_gridCell_or_gridWall_of_adjacent hyc hxy with hxc | hxw
    · exact Or.inl hxc
    · exact Or.inr ⟨hxw, y, hyc, hxy⟩

theorem cellAtoms_disjoint (ω : Site) (n : ℕ) {q q' : Site} (h : q ≠ q') :
    Disjoint (cellAtoms M p k ω n q) (cellAtoms M p k ω n q') := by
  classical
  apply Finset.disjoint_left.mpr
  intro a ha ha'
  rcases (Finset.mem_filter.mp ha').2 with ⟨y, hy, hyc⟩
  have hyq : y ∈ gridCell ω n q := by
    rcases (atomSupport_subset ω n q ha hy).2 with hyq | ⟨hyw, _⟩
    · exact hyq
    · exact False.elim ((mem_gridCell_iff.mp hyc).1 hyw)
  exact (Finset.disjoint_left.mp (gridCell_disjoint ω n h)) hyq hyc

theorem cellAtoms_wallAtoms_disjoint (ω : Site) {i n : ℕ} (h : i ≤ n) (q : Site) :
    Disjoint (cellAtoms M p k ω i q) (wallAtoms M p k ω n) := by
  classical
  apply Finset.disjoint_left.mpr
  intro a ha haw
  rcases (Finset.mem_filter.mp ha).2 with ⟨x, hx, hxc⟩
  have hxw : x ∈ gridWall ω n := (Finset.mem_filter.mp haw).2 x hx
  exact (mem_gridCell_iff.mp hxc).1 (gridWall_antitone ω h hxw)

theorem cellAtoms_subset (ω : Site) {i n : ℕ} (h : i ≤ n) {q q' : Site}
    (hq : q' ∈ gridDesc (n - i) q) : cellAtoms M p k ω i q' ⊆ cellAtoms M p k ω n q := by
  classical
  intro a ha
  rcases (Finset.mem_filter.mp ha).2 with ⟨x, hx, hxc⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, x, hx, gridCell_subset_of_mem_gridDesc ω h hq hxc⟩

theorem cellAtoms_zero (ω q : Site) : cellAtoms M p k ω 0 q = ∅ := by
  classical
  ext a
  simp [cellAtoms, gridCell_zero]

theorem wallAtoms_zero (ω : Site) : wallAtoms M p k ω 0 = Finset.univ := by
  classical
  ext a
  simp [wallAtoms, gridWall_zero]

/-- Every atom lies on the walls or in a cell. -/
theorem univ_eq_wallAtoms_union (ω : Site) {i N : ℕ} (h : i ≤ N) :
    (Finset.univ : Finset (Atom M p k))
      = wallAtoms M p k ω i ∪ (allCells M ω N i).biUnion (cellAtoms M p k ω i) := by
  classical
  ext a
  constructor
  · intro _
    by_cases haw : a ∈ wallAtoms M p k ω i
    · exact Finset.mem_union.mpr (Or.inl haw)
    · have hnot : ¬ ∀ x ∈ atomSupport a, x ∈ gridWall ω i := by
        intro hall
        exact haw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
      push_neg at hnot
      obtain ⟨x, hx, hxw⟩ := hnot
      have hq : cellIndex ω i x ∈ allCells M ω N i := by
        unfold allCells
        refine Finset.mem_biUnion.mpr
          ⟨cellIndex ω N x, ?_, cellIndex_mem_gridDesc ω h x⟩
        exact Finset.mem_image.mpr ⟨x, atomSupport_subset_cube a hx, rfl⟩
      apply Finset.mem_union.mpr
      right
      refine Finset.mem_biUnion.mpr ⟨cellIndex ω i x, hq, ?_⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, x, hx, mem_gridCell_iff.mpr ⟨hxw, rfl⟩⟩
  · intro _
    exact Finset.mem_univ _

/-- The atoms on the walls of the scale `i - 1`. -/
theorem wallAtoms_pred_eq (ω : Site) {i N : ℕ} (hi : 1 ≤ i) (h : i ≤ N) :
    wallAtoms M p k ω (i - 1)
      = wallAtoms M p k ω i ∪ (allCells M ω N i).biUnion (newAtoms M p k ω i) := by
  classical
  ext a
  constructor
  · intro ha
    have hall :
        a ∈ wallAtoms M p k ω i ∪
          (allCells M ω N i).biUnion (cellAtoms M p k ω i) := by
      rw [← univ_eq_wallAtoms_union ω h]
      exact Finset.mem_univ _
    rcases Finset.mem_union.mp hall with hai | hac
    · exact Finset.mem_union.mpr (Or.inl hai)
    · rcases Finset.mem_biUnion.mp hac with ⟨q, hq, haq⟩
      exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_biUnion.mpr
          ⟨q, hq, Finset.mem_inter.mpr ⟨haq, ha⟩⟩))
  · intro ha
    rcases Finset.mem_union.mp ha with hai | han
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro x hx
      exact gridWall_antitone ω (Nat.sub_le i 1)
        ((Finset.mem_filter.mp hai).2 x hx)
    · rcases Finset.mem_biUnion.mp han with ⟨q, hq, haq⟩
      exact (Finset.mem_inter.mp haq).2

/-- The atoms of one cell. -/
theorem cellAtoms_eq (ω : Site) {i n : ℕ} (h : i ≤ n) (q : Site) :
    cellAtoms M p k ω n q = (cellAtoms M p k ω n q ∩ wallAtoms M p k ω i)
      ∪ (gridDesc (n - i) q).biUnion (cellAtoms M p k ω i) := by
  classical
  ext a
  constructor
  · intro ha
    by_cases haw : a ∈ wallAtoms M p k ω i
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨ha, haw⟩))
    · have hnot : ¬ ∀ x ∈ atomSupport a, x ∈ gridWall ω i := by
        intro hall
        exact haw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
      push_neg at hnot
      obtain ⟨x, hx, hxw⟩ := hnot
      have hxn : x ∈ gridCell ω n q := by
        rcases (atomSupport_subset ω n q ha hx).2 with hxc | ⟨hwall, _⟩
        · exact hxc
        · exact False.elim (hxw (gridWall_antitone ω h hwall))
      have hidx : cellIndex ω n x = q := (mem_gridCell_iff.mp hxn).2
      have hdesc : cellIndex ω i x ∈ gridDesc (n - i) q := by
        simpa only [hidx] using cellIndex_mem_gridDesc ω h x
      apply Finset.mem_union.mpr
      right
      refine Finset.mem_biUnion.mpr ⟨cellIndex ω i x, hdesc, ?_⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, x, hx, mem_gridCell_iff.mpr ⟨hxw, rfl⟩⟩
  · intro ha
    rcases Finset.mem_union.mp ha with haw | hac
    · exact (Finset.mem_inter.mp haw).1
    · rcases Finset.mem_biUnion.mp hac with ⟨q', hq', haq'⟩
      exact cellAtoms_subset ω h hq' haq'

theorem allCells_pred (M : ℕ) (ω : Site) {i N : ℕ} (hi : 1 ≤ i) (h : i ≤ N) :
    allCells M ω N (i - 1) = (allCells M ω N i).biUnion (gridDesc 1) := by
  classical
  have hsub : N - (i - 1) = (N - i) + 1 := by omega
  unfold allCells
  rw [hsub]
  ext r
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨t, ht, hrt⟩
    rw [gridDesc_add] at hrt
    obtain ⟨u, hu, hru⟩ := Finset.mem_biUnion.mp hrt
    exact ⟨u, ⟨t, ht, hu⟩, hru⟩
  · rintro ⟨u, ⟨t, ht, hu⟩, hru⟩
    refine ⟨t, ht, ?_⟩
    rw [gridDesc_add]
    exact Finset.mem_biUnion.mpr ⟨u, hu, hru⟩

/-! ### Counting -/

theorem card_topCells_le (ω : Site) {N : ℕ} {C : ℝ} (hM : (M : ℝ) + 1 ≤ C * 2 ^ N) :
    ((topCells M ω N).card : ℝ) ≤ (2 * C + 4) ^ 3 := by
  classical
  let d : ℤ := 2 ^ N
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hMR : (M : ℝ) + 1 ≤ C * (d : ℝ) := by
    simpa [d] using hM
  have hmono (a b : ℤ) (hab : a ≤ b) : a / d ≤ b / d := by
    by_contra hnot
    have hq : b / d + 1 ≤ a / d := by omega
    have hm := mul_le_mul_of_nonneg_right hq hd.le
    have ha := Int.emod_add_ediv_mul a d
    have hb := Int.emod_add_ediv_mul b d
    have hra := Int.emod_nonneg a (ne_of_gt hd)
    have hrb := Int.emod_lt_of_pos b hd
    nlinarith
  let lo : Fin 3 → ℤ := fun j => (-(M : ℤ) - ω j) / d
  let hi : Fin 3 → ℤ := fun j => ((M : ℤ) - ω j) / d
  let T : Finset Site := Fintype.piFinset fun j => Finset.Icc (lo j) (hi j)
  have hsub : topCells M ω N ⊆ T := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    have hxc := mem_cube.mp hx
    change cellIndex ω N x ∈
      Fintype.piFinset (fun j => Finset.Icc (lo j) (hi j))
    apply Fintype.mem_piFinset.mpr
    intro j
    apply Finset.mem_Icc.mpr
    constructor
    · change (-(M : ℤ) - ω j) / d ≤ (x j - ω j) / d
      apply hmono
      have hj := (abs_le.mp (hxc j)).1
      omega
    · change (x j - ω j) / d ≤ ((M : ℤ) - ω j) / d
      apply hmono
      have hj := (abs_le.mp (hxc j)).2
      omega
  have hcoord (j : Fin 3) :
      ((Finset.Icc (lo j) (hi j)).card : ℝ) ≤ 2 * C + 4 := by
    let a : ℤ := -(M : ℤ) - ω j
    let b : ℤ := (M : ℤ) - ω j
    have hab : a ≤ b := by
      dsimp [a, b]
      omega
    have hquot : a / d ≤ b / d := hmono a b hab
    have hcardInt :
        ((Finset.Icc (a / d) (b / d)).card : ℤ) = b / d + 1 - a / d :=
      Int.card_Icc_of_le (a / d) (b / d) (by omega)
    have hcardReal :
        ((Finset.Icc (a / d) (b / d)).card : ℝ) =
          ((b / d + 1 - a / d : ℤ) : ℝ) := by
      exact_mod_cast hcardInt
    have hdiff : b - a = 2 * (M : ℤ) := by
      dsimp [a, b]
      ring
    have hlen :
        (b / d + 1 - a / d) * d ≤ 2 * (M : ℤ) + 2 * d := by
      have ha := Int.emod_add_ediv_mul a d
      have hb := Int.emod_add_ediv_mul b d
      have hra := Int.emod_lt_of_pos a hd
      have hrb := Int.emod_nonneg b (ne_of_gt hd)
      nlinarith
    have hlenR :
        ((b / d + 1 - a / d : ℤ) : ℝ) * (d : ℝ) ≤
          2 * (M : ℝ) + 2 * (d : ℝ) := by
      exact_mod_cast hlen
    change ((Finset.Icc (a / d) (b / d)).card : ℝ) ≤ 2 * C + 4
    rw [hcardReal]
    by_contra hnot
    have hgap :
        0 ≤ ((b / d + 1 - a / d : ℤ) : ℝ) - (2 * C + 4) := by
      linarith
    have hmul := mul_nonneg hgap hdR.le
    nlinarith
  have hC0 : 0 ≤ 2 * C + 4 := by
    have hc := hcoord 0
    have hn : 0 ≤ ((Finset.Icc (lo 0) (hi 0)).card : ℝ) := by positivity
    linarith
  have hprod : (T.card : ℝ) ≤ (2 * C + 4) ^ 3 := by
    calc
      (T.card : ℝ) =
          ∏ j : Fin 3, ((Finset.Icc (lo j) (hi j)).card : ℝ) := by
        simp only [T, Fintype.card_piFinset, Nat.cast_prod]
      _ ≤ ∏ _j : Fin 3, (2 * C + 4) := by
        have h01 :
            ((Finset.Icc (lo 0) (hi 0)).card : ℝ) *
                ((Finset.Icc (lo 1) (hi 1)).card : ℝ)
              ≤ (2 * C + 4) * (2 * C + 4) :=
          mul_le_mul (hcoord 0) (hcoord 1) (by positivity) hC0
        have h012 :
            (((Finset.Icc (lo 0) (hi 0)).card : ℝ) *
                ((Finset.Icc (lo 1) (hi 1)).card : ℝ)) *
                ((Finset.Icc (lo 2) (hi 2)).card : ℝ)
              ≤ ((2 * C + 4) * (2 * C + 4)) * (2 * C + 4) :=
          mul_le_mul h01 (hcoord 2) (by positivity) (mul_nonneg hC0 hC0)
        simpa only [Fin.prod_univ_three, mul_assoc] using h012
      _ = (2 * C + 4) ^ 3 := by simp
  have hcard : ((topCells M ω N).card : ℝ) ≤ (T.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans hprod

private def atomCode :
    Atom M p k → (Site × Fin p) ⊕ ((Site × Fin 3) × Fin k)
  | .inl a => .inl ((a.1 : Site), a.2)
  | .inr a => .inr ((a.1 : Site × Fin 3), a.2)

private theorem atomCode_injective : Function.Injective (@atomCode M p k) := by
  intro a b hab
  rcases a with ⟨x, j⟩ | ⟨e, l⟩ <;>
    rcases b with ⟨y, j'⟩ | ⟨f, l'⟩
  · have hc : (x : Site) = (y : Site) ∧ j = j' := by
      simpa only [atomCode, Sum.inl.injEq, Prod.mk.injEq] using hab
    have hxy : x = y := Subtype.ext hc.1
    have hj : j = j' := hc.2
    cases hxy
    cases hj
    rfl
  · simp [atomCode] at hab
  · simp [atomCode] at hab
  · have hc : (e : Site × Fin 3) = (f : Site × Fin 3) ∧ l = l' := by
      simpa only [atomCode, Sum.inr.injEq, Prod.mk.injEq] using hab
    have hef : e = f := Subtype.ext hc.1
    have hl : l = l' := hc.2
    cases hef
    cases hl
    rfl

theorem card_spin_cellAtoms_le (ω : Site) (n : ℕ) (q : Site) :
    (cellAtoms M p k ω n q ∩ spinAtoms M p k).card ≤ 8 ^ n * p := by
  classical
  let A := cellAtoms M p k ω n q ∩ spinAtoms M p k
  let T : Finset ((Site × Fin p) ⊕ ((Site × Fin 3) × Fin k)) :=
    (gridCell ω n q ×ˢ (Finset.univ : Finset (Fin p))).image Sum.inl
  have hsub : A.image atomCode ⊆ T := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    rcases Finset.mem_inter.mp ha with ⟨hac, has⟩
    rcases a with ⟨x, j⟩ | ⟨e, l⟩
    · have hxc : (x : Site) ∈ gridCell ω n q := by
        rcases (Finset.mem_filter.mp hac).2 with ⟨y, hy, hyc⟩
        have hyx : y = (x : Site) := Finset.mem_singleton.mp hy
        rw [hyx] at hyc
        exact hyc
      refine Finset.mem_image.mpr ⟨((x : Site), j), ?_, rfl⟩
      exact Finset.mem_product.mpr ⟨hxc, Finset.mem_univ _⟩
    · simp [spinAtoms] at has
  change A.card ≤ 8 ^ n * p
  calc
    A.card = (A.image atomCode).card :=
      (Finset.card_image_of_injective A atomCode_injective).symm
    _ ≤ T.card := Finset.card_le_card hsub
    _ ≤ (gridCell ω n q ×ˢ (Finset.univ : Finset (Fin p))).card :=
      Finset.card_image_le
    _ = (gridCell ω n q).card * p := by simp
    _ ≤ 8 ^ n * p := Nat.mul_le_mul_right p (card_gridCell_le ω n q)

theorem card_bond_cellAtoms_le (ω : Site) (n : ℕ) (q : Site) :
    (cellAtoms M p k ω n q \ spinAtoms M p k).card ≤ 6 * 8 ^ n * k := by
  classical
  let A := cellAtoms M p k ω n q \ spinAtoms M p k
  let B : Finset ((Site × Fin 3) × Fin k) :=
    (gridCell ω n q ×ˢ (Finset.univ : Finset (Fin 3))) ×ˢ
      (Finset.univ : Finset (Fin k))
  let f : ((Site × Fin 3) × Fin k) →
      (Site × Fin p) ⊕ ((Site × Fin 3) × Fin k) :=
    fun b => .inr b
  let g : ((Site × Fin 3) × Fin k) →
      (Site × Fin p) ⊕ ((Site × Fin 3) × Fin k) :=
    fun b => .inr ((b.1.1 - Pi.single b.1.2 1, b.1.2), b.2)
  have hsub : A.image atomCode ⊆ B.image f ∪ B.image g := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    rcases Finset.mem_sdiff.mp ha with ⟨hac, has⟩
    rcases a with ⟨x, j⟩ | ⟨e, l⟩
    · simp [spinAtoms] at has
    · rcases (Finset.mem_filter.mp hac).2 with ⟨y, hy, hyc⟩
      simp only [atomSupport, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · apply Finset.mem_union.mpr
        left
        refine Finset.mem_image.mpr ⟨((e : Site × Fin 3), l), ?_, rfl⟩
        exact Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨hyc, Finset.mem_univ _⟩, Finset.mem_univ _⟩
      · apply Finset.mem_union.mpr
        right
        refine Finset.mem_image.mpr
          ⟨((bondEnd (e : Site × Fin 3), (e : Site × Fin 3).2), l), ?_, ?_⟩
        · exact Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨hyc, Finset.mem_univ _⟩, Finset.mem_univ _⟩
        · simp [g, atomCode, bondEnd]
  have hB : B.card = (gridCell ω n q).card * 3 * k := by
    simp [B]
  have hB_le : B.card ≤ 8 ^ n * 3 * k := by
    rw [hB]
    exact Nat.mul_le_mul_right k
      (Nat.mul_le_mul_right 3 (card_gridCell_le ω n q))
  change A.card ≤ 6 * 8 ^ n * k
  calc
    A.card = (A.image atomCode).card :=
      (Finset.card_image_of_injective A atomCode_injective).symm
    _ ≤ (B.image f ∪ B.image g).card := Finset.card_le_card hsub
    _ ≤ (B.image f).card + (B.image g).card := Finset.card_union_le _ _
    _ ≤ B.card + B.card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ (8 ^ n * 3 * k) + (8 ^ n * 3 * k) := Nat.add_le_add hB_le hB_le
    _ = 6 * 8 ^ n * k := by ring

/-! ### The marked cell -/

/-- The change of the mark factor from the scale `i` to the scale `n` for the marked cell `q₀` of the
scale `ν`. -/
noncomputable def markRatio (ω : Site) (ν : ℕ) (q₀ : Site) (i n : ℕ) (q' : Site) : ℝ :=
  if Disjoint (gridCell ω i q') (gridCell ω ν q₀) then 1
  else fineBase ^ (310 * ((n - ν) - (i - ν)))

theorem markRatio_pos (ω : Site) (ν : ℕ) (q₀ : Site) (i n : ℕ) (q' : Site) :
    0 < markRatio ω ν q₀ i n q' := by
  classical
  have hbase : 0 < fineBase := lt_trans zero_lt_one one_lt_fineBase
  unfold markRatio
  split_ifs <;> positivity

private theorem cellAtoms_disjoint_of_cells_disjoint (ω : Site) {i j : ℕ}
    {q r : Site} (hd : Disjoint (gridCell ω i q) (gridCell ω j r)) :
    Disjoint (cellAtoms M p k ω i q) (cellAtoms M p k ω j r) := by
  classical
  apply Finset.disjoint_left.mpr
  intro a hai haj
  rcases (Finset.mem_filter.mp hai).2 with ⟨x, hx, hxc⟩
  rcases (Finset.mem_filter.mp haj).2 with ⟨y, hy, hyc⟩
  rcases le_total i j with hij | hji
  · have hxj : x ∈ gridCell ω j r := by
      rcases (atomSupport_subset ω j r haj hx).2 with hcell | ⟨hwall, _⟩
      · exact hcell
      · exact False.elim
          ((mem_gridCell_iff.mp hxc).1 (gridWall_antitone ω hij hwall))
    exact (Finset.disjoint_left.mp hd) hxc hxj
  · have hyi : y ∈ gridCell ω i q := by
      rcases (atomSupport_subset ω i q hai hy).2 with hcell | ⟨hwall, _⟩
      · exact hcell
      · exact False.elim
          ((mem_gridCell_iff.mp hyc).1 (gridWall_antitone ω hji hwall))
    exact (Finset.disjoint_left.mp hd) hyi hyc

theorem markFactor_le_markRatio_mul (ω : Site) (ν : ℕ) (q₀ : Site) {i n : ℕ} (h : i ≤ n)
    {q' : Site} {S : Finset (Atom M p k)} (hS : S ⊆ cellAtoms M p k ω i q') :
    markFactor (n - ν) (S ∩ cellAtoms M p k ω ν q₀).card
      ≤ markRatio ω ν q₀ i n q' * markFactor (i - ν) (S ∩ cellAtoms M p k ω ν q₀).card := by
  classical
  by_cases hd : Disjoint (gridCell ω i q') (gridCell ω ν q₀)
  · have hdis :
        Disjoint (cellAtoms M p k ω i q') (cellAtoms M p k ω ν q₀) :=
      cellAtoms_disjoint_of_cells_disjoint ω hd
    have hempty : S ∩ cellAtoms M p k ω ν q₀ = ∅ := by
      ext a
      constructor
      · intro ha
        rcases Finset.mem_inter.mp ha with ⟨haS, haC⟩
        exact False.elim ((Finset.disjoint_left.mp hdis) (hS haS) haC)
      · intro ha
        exfalso
        simpa using ha
    simp [markRatio, hd, hempty, markFactor]
  · rw [markRatio, if_neg hd]
    exact markFactor_le_mul (Nat.sub_le_sub_right h ν) _

private theorem atom_mem_gridDesc_of_not_disjoint (ω : Site) {i n : ℕ} (h : i ≤ n)
    {q r : Site} (hd : ¬ Disjoint (gridCell ω i q) (gridCell ω n r)) :
    q ∈ gridDesc (n - i) r := by
  classical
  by_contra hn
  exact hd (gridCell_disjoint_of_notMem_gridDesc ω h hn)

private theorem atom_fineBase_pow_310 (l : ℕ) :
    fineBase ^ (310 * l) = (8 : ℝ) ^ l * fineBase ^ (10 * l) := by
  have h300 : fineBase ^ 300 = (8 : ℝ) := by
    calc
      fineBase ^ 300 = (fineBase ^ 100) ^ 3 := by rw [← pow_mul]
      _ = 8 := by rw [fineBase_pow_hundred]; norm_num
  rw [show 310 * l = 300 * l + 10 * l by omega, pow_add, pow_mul, h300]

theorem sum_markRatio_le (ω : Site) (ν : ℕ) (q₀ : Site) {i n : ℕ} (h : i ≤ n) (q : Site) :
    ∑ q' ∈ gridDesc (n - i) q, markRatio ω ν q₀ i n q'
      ≤ 2 * 8 ^ (n - i) * fineBase ^ (10 * (n - i)) := by
  classical
  have hbase : 1 ≤ fineBase := one_lt_fineBase.le
  have hbase_pos : 0 < fineBase := lt_trans zero_lt_one one_lt_fineBase
  have htail : 1 ≤ fineBase ^ (10 * (n - i)) := one_le_pow₀ hbase
  have h8 : 0 ≤ (8 : ℝ) ^ (n - i) := by positivity
  have hdom :
      (8 : ℝ) ^ (n - i) ≤ (8 : ℝ) ^ (n - i) * fineBase ^ (10 * (n - i)) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left htail h8
  by_cases hnν : n ≤ ν
  · have hz : (n - ν) - (i - ν) = 0 := by omega
    have hs :
        (∑ r ∈ gridDesc (n - i) q, markRatio ω ν q₀ i n r) =
          (8 : ℝ) ^ (n - i) := by
      simp [markRatio, hz, card_gridDesc, nsmul_eq_mul]
    rw [hs]
    nlinarith
  · let D := gridDesc (n - i) q
    let T := D.filter fun r => ¬ Disjoint (gridCell ω i r) (gridCell ω ν q₀)
    let A : ℝ := fineBase ^ (310 * ((n - ν) - (i - ν)))
    have hA : 0 ≤ A := by
      dsimp [A]
      exact (pow_pos hbase_pos _).le
    have hcard : (D.card : ℝ) = (8 : ℝ) ^ (n - i) := by
      simp [D, card_gridDesc]
    have hsum :
        (∑ r ∈ D, markRatio ω ν q₀ i n r) ≤
          (D.card : ℝ) + (T.card : ℝ) * A := by
      calc
        (∑ r ∈ D, markRatio ω ν q₀ i n r)
            ≤ ∑ r ∈ D,
                (1 + if ¬ Disjoint (gridCell ω i r) (gridCell ω ν q₀) then A else 0) := by
          apply Finset.sum_le_sum
          intro r hr
          by_cases hd : Disjoint (gridCell ω i r) (gridCell ω ν q₀)
          · simp [markRatio, hd]
          · simp [markRatio, hd, A] <;> linarith
        _ = (D.card : ℝ) + (T.card : ℝ) * A := by
          rw [Finset.sum_add_distrib]
          have hfilter :
              (∑ r ∈ D,
                if ¬ Disjoint (gridCell ω i r) (gridCell ω ν q₀) then A else 0) =
                ∑ _r ∈ T, A := by
            simp only [T, Finset.sum_filter]
          rw [hfilter]
          simp [nsmul_eq_mul]
    by_cases hνi : ν ≤ i
    · have hT : T.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro r hr s hs
        have hdr : ¬ Disjoint (gridCell ω i r) (gridCell ω ν q₀) :=
          (Finset.mem_filter.mp hr).2
        have hds : ¬ Disjoint (gridCell ω i s) (gridCell ω ν q₀) :=
          (Finset.mem_filter.mp hs).2
        have hdesc : q₀ ∈ gridDesc (i - ν) s := by
          apply atom_mem_gridDesc_of_not_disjoint ω hνi
          intro hd
          exact hds hd.symm
        have hsub : gridCell ω ν q₀ ⊆ gridCell ω i s :=
          gridCell_subset_of_mem_gridDesc ω hνi hdesc
        by_contra hrs
        apply hdr
        apply Finset.disjoint_left.mpr
        intro x hxr hx₀
        exact (Finset.disjoint_left.mp (gridCell_disjoint ω i hrs)) hxr (hsub hx₀)
      have hTreal : (T.card : ℝ) ≤ 1 := by exact_mod_cast hT
      have hAeq :
          A = (8 : ℝ) ^ (n - i) * fineBase ^ (10 * (n - i)) := by
        have he : (n - ν) - (i - ν) = n - i := by omega
        dsimp [A]
        rw [he, atom_fineBase_pow_310]
      calc
        (∑ r ∈ gridDesc (n - i) q, markRatio ω ν q₀ i n r)
            ≤ (D.card : ℝ) + (T.card : ℝ) * A := hsum
        _ ≤ (D.card : ℝ) + A := by
          simpa only [one_mul] using
            add_le_add (le_refl (D.card : ℝ))
              (mul_le_mul_of_nonneg_right hTreal hA)
        _ = (8 : ℝ) ^ (n - i) +
              (8 : ℝ) ^ (n - i) * fineBase ^ (10 * (n - i)) := by
          rw [hcard, hAeq]
        _ ≤ 2 * 8 ^ (n - i) * fineBase ^ (10 * (n - i)) := by
          nlinarith
    · have hiν : i ≤ ν := by omega
      have hTsub : T ⊆ gridDesc (ν - i) q₀ := by
        intro r hr
        exact atom_mem_gridDesc_of_not_disjoint ω hiν (Finset.mem_filter.mp hr).2
      have hT : T.card ≤ 8 ^ (ν - i) := by
        simpa only [card_gridDesc] using Finset.card_le_card hTsub
      have hTreal : (T.card : ℝ) ≤ (8 : ℝ) ^ (ν - i) := by
        exact_mod_cast hT
      have hscale :
          (8 : ℝ) ^ (ν - i) * A =
            (8 : ℝ) ^ (n - i) * fineBase ^ (10 * (n - ν)) := by
        have he : (n - ν) - (i - ν) = n - ν := by omega
        have he' : (ν - i) + (n - ν) = n - i := by omega
        dsimp [A]
        rw [he, atom_fineBase_pow_310, ← mul_assoc, ← pow_add, he']
      have hp :
          fineBase ^ (10 * (n - ν)) ≤ fineBase ^ (10 * (n - i)) :=
        pow_le_pow_right₀ hbase (by omega)
      calc
        (∑ r ∈ gridDesc (n - i) q, markRatio ω ν q₀ i n r)
            ≤ (D.card : ℝ) + (T.card : ℝ) * A := hsum
        _ ≤ (D.card : ℝ) + (8 : ℝ) ^ (ν - i) * A :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hTreal hA)
        _ = (8 : ℝ) ^ (n - i) +
              (8 : ℝ) ^ (n - i) * fineBase ^ (10 * (n - ν)) := by
          rw [hcard, hscale]
        _ ≤ (8 : ℝ) ^ (n - i) +
              (8 : ℝ) ^ (n - i) * fineBase ^ (10 * (n - i)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hp h8)
        _ ≤ 2 * 8 ^ (n - i) * fineBase ^ (10 * (n - i)) := by
          nlinarith

end IsingMag
