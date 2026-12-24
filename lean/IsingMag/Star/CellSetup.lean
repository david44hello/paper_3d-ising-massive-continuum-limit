-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Star.CellMean
public import IsingMag.Star.Atoms

/-!
# The recursion over the cells of a shifted dyadic grid

`CellSetup` collects the data: the cube of radius `M` with the labelled atoms, the top scale `N`, the shift
of the grids, and the weight of the spins in a larger box.  For a cell `q` of the scale `n`:

* `cell n q`: the mean over the spins of the cell of `∏ (1 + t a * O a)` over the atoms of the cell, and
  `const n q`: the full mean of this series, a series with constant coefficients.
* `part n q = cell n q / const n q - 1`.
* `product n q`: `∏ (1 + part)` over the children times `∏ (1 + t a * (O a - E O a))` over the atoms on the
  walls between them, minus one.  `linear n q` is its linear part.
* `rest n q = part n q - E_q (linear n q)` and `shift n q`, the full mean of `product n q`.
* `total`: the full mean of the product over all atoms.  Its coefficients are the moments.
-/

@[expose] public section

open Finset

namespace IsingMag

/-- The data of the recursion. -/
structure CellSetup where
  /-- the radius of the cube of the atoms -/
  M : ℕ
  /-- the number of the labels of the sites -/
  p : ℕ
  /-- the number of the labels of the bonds -/
  k : ℕ
  /-- the top scale -/
  N : ℕ
  /-- the shift of the grids -/
  ω : Site
  /-- the box of the spins -/
  box : Finset Site
  /-- the weight of the spins in the box -/
  w : (box → Bool) → ℝ
  weight : CellWeight box w
  box_large : cube (M + 2 ^ (N + 1)) ⊆ box

namespace CellSetup

open SetSeries

variable (s : CellSetup)

/-- Functions of the spins in the box. -/
abbrev Fn : Type := (s.box → Bool) → ℝ

/-- Square-free series in the atoms. -/
abbrev Series : Type := SetSeries (Atom s.M s.p s.k) s.Fn

instance : CommRing s.Series := SetSeries.instCommRing

/-- The value of an atom: the product of its spins. -/
noncomputable def value (a : Atom s.M s.p s.k) : s.Fn :=
  fun σ => ∏ x ∈ atomSupport a, spin (extend s.box σ x)

/-- The full mean of the value of an atom, a constant function. -/
noncomputable def average (a : Atom s.M s.p s.k) : s.Fn := cellMean s.w s.box (s.value a)

/-- The value of an atom minus its mean. -/
noncomputable def deviation (a : Atom s.M s.p s.k) : s.Fn := s.value a - s.average a

/-- The mean over the spins in the cell `q` of the scale `n`. -/
noncomputable def meanCell (n : ℕ) (q : Site) : s.Series →+ s.Series :=
  seriesMean s.w (gridCell s.ω n q)

/-- The mean over all spins of the box. -/
noncomputable def meanAll : s.Series →+ s.Series := seriesMean s.w s.box

/-- The atoms of a cell. -/
abbrev atomsOf (n : ℕ) (q : Site) : Finset (Atom s.M s.p s.k) := cellAtoms s.M s.p s.k s.ω n q

/-- The atoms on the walls between the children of a cell. -/
noncomputable abbrev newOf (n : ℕ) (q : Site) : Finset (Atom s.M s.p s.k) :=
  newAtoms s.M s.p s.k s.ω n q

noncomputable def cell (n : ℕ) (q : Site) : s.Series :=
  s.meanCell n q (atomProduct (s.atomsOf n q) s.value)

noncomputable def const (n : ℕ) (q : Site) : s.Series := s.meanAll (s.cell n q)

noncomputable def part (n : ℕ) (q : Site) : s.Series := s.cell n q * ginv (s.const n q) - 1

noncomputable def linear (n : ℕ) (q : Site) : s.Series :=
  ∑ c ∈ gridDesc 1 q, s.part (n - 1) c + ∑ a ∈ s.newOf n q, atom a (s.deviation a)

noncomputable def product (n : ℕ) (q : Site) : s.Series :=
  (∏ c ∈ gridDesc 1 q, (1 + s.part (n - 1) c)) * atomProduct (s.newOf n q) s.deviation - 1

noncomputable def rest (n : ℕ) (q : Site) : s.Series := s.part n q - s.meanCell n q (s.linear n q)

noncomputable def shift (n : ℕ) (q : Site) : s.Series := s.meanAll (s.product n q)

noncomputable def total : s.Series := s.meanAll (atomProduct Finset.univ s.value)

/-- The product over the cells of the top scale and the atoms on their walls, minus one. -/
noncomputable def topProduct : s.Series :=
  (∏ q ∈ topCells s.M s.ω s.N, (1 + s.part s.N q))
    * atomProduct (wallAtoms s.M s.p s.k s.ω s.N) s.deviation - 1

noncomputable def topShift : s.Series := s.meanAll s.topProduct

/-- The series that are unchanged by the flip of all spins with a sign for every spin atom. -/
noncomputable def parity : s.Series →+* s.Series := twist (spinAtoms s.M s.p s.k) (flipHom s.box)

/-! ### Geometry -/

/-- The cells of the recursion lie with their walls in the box. -/
theorem gridClosure_subset_box {n : ℕ} (hn : n ≤ s.N) {q : Site}
    (hq : q ∈ allCells s.M s.ω s.N n) : gridClosure s.ω n q ⊆ s.box := by
  rcases Finset.mem_biUnion.mp hq with ⟨r, hr, hqr⟩
  rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
  intro y hy
  apply s.box_large
  have hy' : y ∈ gridClosure s.ω s.N (cellIndex s.ω s.N x) :=
    gridClosure_subset_of_mem_gridDesc s.ω hn hqr hy
  have hx' := mem_gridClosure_cellIndex s.ω s.N x
  have hxM : ∀ j, -(s.M : ℤ) ≤ x j ∧ x j ≤ (s.M : ℤ) := by
    simpa only [cube, Fintype.mem_piFinset, Finset.mem_Icc] using hx
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
  intro j
  have hxj := mem_gridClosure.mp hx' j
  have hyj := mem_gridClosure.mp hy' j
  have hmj := hxM j
  have hp : (0 : ℤ) ≤ 2 ^ s.N := le_of_lt (pow_pos (by norm_num) _)
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  simp only [pow_succ]
  constructor <;> nlinarith [hxj.1, hxj.2, hyj.1, hyj.2, hmj.1, hmj.2]

theorem atomSupport_subset_box (a : Atom s.M s.p s.k) : atomSupport a ⊆ s.box := by
  intro x hx
  apply s.box_large
  apply mem_cube_iff_norm.mpr
  apply (mem_cube_iff_norm.mp (atomSupport_subset_cube a hx)).trans
  exact_mod_cast (Nat.le_add_right s.M (2 ^ (s.N + 1)))

theorem outerShell_gridCell_subset (n : ℕ) (q : Site) :
    (gridCell s.ω n q) ∪ outerShell (gridCell s.ω n q) ⊆ gridClosure s.ω n q := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact gridCell_subset_gridClosure s.ω n q hx
  · rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hx).1 with ⟨y, hy, hxy⟩
    exact mem_gridClosure_of_adjacent hy (mem_neighbours.mp hxy)

/-! ### Values of the atoms -/

theorem value_mem (a : Atom s.M s.p s.k) : s.value a ∈ localRing s.box (atomSupport a) := by
  rw [mem_localRing]
  intro σ τ h
  change (∏ x ∈ atomSupport a, spin (extend s.box σ x)) =
    ∏ x ∈ atomSupport a, spin (extend s.box τ x)
  apply Finset.prod_congr rfl
  intro x hx
  have hxb := s.atomSupport_subset_box a hx
  simp only [extend, dif_pos hxb]
  rw [h ⟨x, hxb⟩ hx]

theorem abs_value (a : Atom s.M s.p s.k) (σ : s.box → Bool) : |s.value a σ| = 1 := by
  simp [value, Finset.abs_prod, abs_spin]

private theorem value_flip (a : Atom s.M s.p s.k) :
    flipHom s.box (s.value a) =
      if a ∈ spinAtoms s.M s.p s.k then -s.value a else s.value a := by
  classical
  cases a with
  | inl b =>
      have hx : (b.1 : Site) ∈ s.box :=
        s.atomSupport_subset_box (.inl b) (by simp [atomSupport])
      funext σ
      simp [flipHom_apply, value, atomSupport, spinAtoms, extend, hx, spin_not]
  | inr b =>
      have hne :
          (b.1 : Site × Fin 3).1 ≠ bondEnd (b.1 : Site × Fin 3) := by
        intro h
        have hh := congrFun h (b.1 : Site × Fin 3).2
        have hh' :
            (b.1 : Site × Fin 3).1 (b.1 : Site × Fin 3).2 =
              (b.1 : Site × Fin 3).1 (b.1 : Site × Fin 3).2 + 1 := by
          simpa [bondEnd] using hh
        omega
      have hx : (b.1 : Site × Fin 3).1 ∈ s.box :=
        s.atomSupport_subset_box (.inr b) (by simp [atomSupport])
      have hy : bondEnd (b.1 : Site × Fin 3) ∈ s.box :=
        s.atomSupport_subset_box (.inr b) (by simp [atomSupport])
      funext σ
      simp [flipHom_apply, value, atomSupport, spinAtoms, hne, extend, hx, hy, spin_not]

private theorem flipHom_of_mem_empty {f : s.Fn}
    (hf : f ∈ localRing s.box ∅) : flipHom s.box f = f := by
  funext σ
  change f (fun v => !σ v) = f σ
  exact (mem_localRing.mp hf) _ _ (by
    intro v hv
    simp at hv)

theorem average_of_spin {a : Atom s.M s.p s.k} (ha : a ∈ spinAtoms s.M s.p s.k) : s.average a = 0 := by
  have hf : flipHom s.box (s.value a) = -s.value a := by
    simpa only [if_pos ha] using s.value_flip a
  have heven : flipHom s.box (s.average a) = s.average a :=
    s.flipHom_of_mem_empty (cellMean_full_mem s.w (s.value a))
  have hneg : -(s.average a) = s.average a := by
    calc
      -(s.average a) = cellMean s.w s.box (-s.value a) :=
        (map_neg (cellMeanHom s.w s.box) (s.value a)).symm
      _ = cellMean s.w s.box (flipHom s.box (s.value a)) := by rw [hf]
      _ = flipHom s.box (s.average a) :=
        cellMean_flipHom s.weight.flip s.box (s.value a)
      _ = s.average a := heven
  funext σ
  have hσ := congrFun hneg σ
  change -(s.average a σ) = s.average a σ at hσ
  change s.average a σ = 0
  linarith

theorem flipHom_value (a : Atom s.M s.p s.k) :
    flipHom s.box (s.value a) = if a ∈ spinAtoms s.M s.p s.k then -s.value a else s.value a := by
  exact s.value_flip a

private theorem meanFn_zero (U : Finset Site) :
    cellMean s.w U (0 : s.Fn) = 0 :=
  map_zero (cellMeanHom s.w U)

theorem cellMean_deviation (a : Atom s.M s.p s.k) : cellMean s.w s.box (s.deviation a) = 0 := by
  change cellMeanHom s.w s.box (s.value a - s.average a) = 0
  rw [map_sub]
  change cellMean s.w s.box (s.value a) -
    cellMean s.w s.box (cellMean s.w s.box (s.value a)) = 0
  rw [cellMean_cellMean s.weight.pos (Finset.Subset.refl s.box), sub_self]

theorem norm_deviation_le (a : Atom s.M s.p s.k) : ‖s.deviation a‖ ≤ 2 := by
  have hv : ‖s.value a‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
    intro σ
    simp only [Real.norm_eq_abs, s.abs_value, le_refl]
  have ha : ‖s.average a‖ ≤ 1 :=
    (norm_cellMean_le s.weight.pos s.box (s.value a)).trans hv
  calc
    ‖s.deviation a‖ ≤ ‖s.value a‖ + ‖s.average a‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add hv ha
    _ = 2 := by norm_num

/-! ### Auxiliary rules for support and locality -/

private theorem mean_mem_support (U : Finset Site)
    {T : Finset (Atom s.M s.p s.k)} {f : s.Series}
    (hf : f ∈ supportRing s.Fn T) :
    seriesMean s.w U f ∈ supportRing s.Fn T := by
  rw [mem_supportRing] at hf ⊢
  intro S hS
  change cellMean s.w U (f S) = 0
  rw [hf S hS]
  exact s.meanFn_zero U

private theorem atomProduct_mem_support (T : Finset (Atom s.M s.p s.k))
    (O : Atom s.M s.p s.k → s.Fn) :
    (atomProduct T O : s.Series) ∈ supportRing s.Fn T := by
  rw [mem_supportRing]
  intro S hS
  rw [atomProduct_apply, if_neg hS]

private theorem atom_mem_support {T : Finset (Atom s.M s.p s.k)}
    (a : Atom s.M s.p s.k) (ha : a ∈ T) (c : s.Fn) :
    (atom a c : s.Series) ∈ supportRing s.Fn T := by
  rw [mem_supportRing]
  intro S hS
  change (if S = {a} then c else 0) = 0
  apply if_neg
  intro h
  apply hS
  rw [h]
  exact Finset.singleton_subset_iff.mpr ha

private theorem atom_mem_local {T : Finset Site}
    (a : Atom s.M s.p s.k) (c : s.Fn) (hc : c ∈ localRing s.box T) :
    (atom a c : s.Series) ∈ localSeries (Atom s.M s.p s.k) s.box T := by
  rw [mem_coeffRing]
  intro S
  change (if S = {a} then c else 0) ∈ localRing s.box T
  split_ifs
  · exact hc
  · exact (localRing s.box T).zero_mem

private theorem atomSupport_subset_cell_shell {n : ℕ} {q : Site}
    {a : Atom s.M s.p s.k} (ha : a ∈ s.atomsOf n q) :
    atomSupport a ⊆ (gridCell s.ω n q) ∪ outerShell (gridCell s.ω n q) := by
  intro x hx
  rcases (atomSupport_subset s.ω n q ha hx).2 with hxQ | ⟨_, y, hy, hxy⟩
  · exact Finset.mem_union.mpr (Or.inl hxQ)
  · by_cases hxQ : x ∈ gridCell s.ω n q
    · exact Finset.mem_union.mpr (Or.inl hxQ)
    · apply Finset.mem_union.mpr
      right
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨y, hy, mem_neighbours.mpr hxy⟩, hxQ⟩

private theorem atomProduct_mem_cell_local (n : ℕ) (q : Site) :
    (atomProduct (s.atomsOf n q) s.value : s.Series) ∈
      localSeries (Atom s.M s.p s.k) s.box
        ((gridCell s.ω n q) ∪ outerShell (gridCell s.ω n q)) := by
  rw [mem_coeffRing]
  intro S
  rw [atomProduct_apply]
  by_cases hS : S ⊆ s.atomsOf n q
  · rw [if_pos hS]
    apply (localRing s.box
      ((gridCell s.ω n q) ∪ outerShell (gridCell s.ω n q))).prod_mem
    intro a ha
    exact (localRing_mono (s.atomSupport_subset_cell_shell (hS ha))) (s.value_mem a)
  · rw [if_neg hS]
    exact (localRing s.box
      ((gridCell s.ω n q) ∪ outerShell (gridCell s.ω n q))).zero_mem

private theorem meanCell_mem_shell {n : ℕ} {q : Site} {f : s.Series}
    (hQ : gridClosure s.ω n q ⊆ s.box)
    (hf : f ∈ localSeries (Atom s.M s.p s.k) s.box
      ((gridCell s.ω n q) ∪ outerShell (gridCell s.ω n q))) :
    s.meanCell n q f ∈
      localSeries (Atom s.M s.p s.k) s.box (outerShell (gridCell s.ω n q)) := by
  rw [mem_coeffRing] at hf ⊢
  intro S
  exact s.weight.markov (gridCell s.ω n q)
    ((s.outerShell_gridCell_subset n q).trans hQ) (f S) (hf S)

private theorem mean_atom (U : Finset Site) (a : Atom s.M s.p s.k) (c : s.Fn) :
    seriesMean s.w U (atom a c : s.Series) = atom a (cellMean s.w U c) := by
  ext1 S
  change cellMean s.w U (if S = {a} then c else 0) =
    if S = {a} then cellMean s.w U c else 0
  by_cases h : S = {a}
  · simp only [if_pos h]
  · simp only [if_neg h]
    exact s.meanFn_zero U

private theorem meanAll_atom_deviation (a : Atom s.M s.p s.k) :
    s.meanAll (atom a (s.deviation a)) = 0 := by
  change seriesMean s.w s.box (atom a (s.deviation a) : s.Series) = 0
  rw [s.mean_atom, s.cellMean_deviation]
  ext1 S
  simp [atom]

private theorem meanAll_mean (U : Finset Site) (f : s.Series) :
    s.meanAll (seriesMean s.w U f) = s.meanAll f := by
  have hp :
      ({v : s.box | (v : Site) ∉ s.box ∪ U} : Set s.box) =
        {v : s.box | (v : Site) ∉ s.box} := by
    ext v
    simp [v.property]
  have hfull (g : s.Series) :
      seriesMean s.w (s.box ∪ U) g = s.meanAll g := by
    ext1 S
    funext σ
    change pinMean s.w {v : s.box | (v : Site) ∉ s.box ∪ U} σ (g S) =
      pinMean s.w {v : s.box | (v : Site) ∉ s.box} σ (g S)
    rw [hp]
  have ht := seriesMean_seriesMean s.weight.pos
    (show U ⊆ s.box ∪ U from Finset.subset_union_right) f
  simpa only [hfull] using ht

private theorem shell_subset_union {U V : Finset Site} (h : U ⊆ V) :
    outerShell U ⊆ V ∪ outerShell V := by
  intro x hx
  rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hx).1 with ⟨y, hy, hxy⟩
  by_cases hxV : x ∈ V
  · exact Finset.mem_union.mpr (Or.inl hxV)
  · exact Finset.mem_union.mpr (Or.inr
      (Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨y, h hy, hxy⟩, hxV⟩))

private theorem child_desc {n : ℕ} (hn : 1 ≤ n) {q c : Site}
    (hc : c ∈ gridDesc 1 q) : c ∈ gridDesc (n - (n - 1)) q := by
  have h : n - (n - 1) = 1 := by omega
  simpa only [h] using hc

private theorem parity_atom_of_flip (a : Atom s.M s.p s.k) (c : s.Fn)
    (hc : flipHom s.box c =
      if a ∈ spinAtoms s.M s.p s.k then -c else c) :
    s.parity (atom a c) = atom a c := by
  ext1 S
  change (-1 : s.Fn) ^ (S ∩ spinAtoms s.M s.p s.k).card *
    flipHom s.box (atom a c S) = atom a c S
  by_cases hS : S = {a}
  · subst S
    simp only [atom, if_pos rfl, ite_true]
    rw [hc]
    by_cases ha : a ∈ spinAtoms s.M s.p s.k
    · simp [ha]
    · simp [ha]
  · simp only [atom, if_neg hS, map_zero, mul_zero]

private theorem parity_atom_value (a : Atom s.M s.p s.k) :
    s.parity (atom a (s.value a)) = atom a (s.value a) :=
  s.parity_atom_of_flip a (s.value a) (s.flipHom_value a)

private theorem flipHom_deviation (a : Atom s.M s.p s.k) :
    flipHom s.box (s.deviation a) =
      if a ∈ spinAtoms s.M s.p s.k then -s.deviation a else s.deviation a := by
  have hav : flipHom s.box (s.average a) = s.average a :=
    s.flipHom_of_mem_empty (cellMean_full_mem s.w (s.value a))
  change flipHom s.box (s.value a - s.average a) =
    if a ∈ spinAtoms s.M s.p s.k then
      -(s.value a - s.average a) else s.value a - s.average a
  rw [map_sub, s.flipHom_value, hav]
  by_cases ha : a ∈ spinAtoms s.M s.p s.k
  · simp only [if_pos ha, s.average_of_spin ha, sub_zero]
  · simp only [if_neg ha]

private theorem parity_atom_deviation (a : Atom s.M s.p s.k) :
    s.parity (atom a (s.deviation a)) = atom a (s.deviation a) :=
  s.parity_atom_of_flip a (s.deviation a) (s.flipHom_deviation a)

private theorem parity_mean (U : Finset Site) (f : s.Series) :
    s.parity (seriesMean s.w U f) = seriesMean s.w U (s.parity f) := by
  exact (seriesMean_twist s.weight.flip U (spinAtoms s.M s.p s.k) f).symm

private theorem parity_ginv {f : s.Series} (hf : s.parity f = f) :
    s.parity (ginv f) = ginv f := by
  unfold ginv
  simp only [map_sum, map_pow, map_sub, map_one, hf]

private theorem cell_empty (n : ℕ) (q : Site) : s.cell n q ∅ = 1 := by
  change cellMean s.w (gridCell s.ω n q)
    (atomProduct (s.atomsOf n q) s.value ∅) = 1
  rw [atomProduct_apply, if_pos (Finset.empty_subset _), Finset.prod_empty]
  exact cellMean_one s.weight.pos _

/-! ### Properties of the series of a cell -/

section Properties

variable {n : ℕ} {q : Site}

theorem const_empty (n : ℕ) (q : Site) : s.const n q ∅ = 1 := by
  change cellMean s.w s.box (s.cell n q ∅) = 1
  rw [s.cell_empty]
  exact cellMean_one s.weight.pos _

theorem part_zero (q : Site) : s.part 0 q = 0 := by
  have hc : s.cell 0 q = 1 := by
    simpa only [cell, atomsOf, cellAtoms_zero, atomProduct, Finset.prod_empty, meanCell]
      using (seriesMean_one (A := Atom s.M s.p s.k)
        s.weight.pos (gridCell s.ω 0 q))
  have hk : s.const 0 q = 1 := by
    rw [const, hc]
    exact seriesMean_one s.weight.pos s.box
  have hi : ginv (1 : s.Series) = 1 := by
    simpa only [one_mul] using
      (mul_ginv (f := (1 : s.Series)) (one_empty : (1 : s.Series) ∅ = 1))
  rw [part, hc, hk, hi, one_mul, sub_self]

theorem part_empty (n : ℕ) (q : Site) : s.part n q ∅ = 0 := by
  rw [part, SetSeries.sub_apply, SetSeries.mul_empty, s.cell_empty,
    ginv_empty (s.const_empty n q), one_empty, one_mul, sub_self]

theorem part_mem_supportRing (n : ℕ) (q : Site) : s.part n q ∈ supportRing s.Fn (s.atomsOf n q) := by
  let R : Subring s.Series := supportRing s.Fn (s.atomsOf n q)
  have hm : s.cell n q ∈ R :=
    s.mean_mem_support (gridCell s.ω n q)
      (s.atomProduct_mem_support (s.atomsOf n q) s.value)
  have hc : s.const n q ∈ R := s.mean_mem_support s.box hm
  exact R.sub_mem (R.mul_mem hm (ginv_mem hc)) R.one_mem

theorem part_mem_localSeries (hQ : gridClosure s.ω n q ⊆ s.box) :
    s.part n q ∈ localSeries (Atom s.M s.p s.k) s.box (outerShell (gridCell s.ω n q)) := by
  let R : Subring s.Series :=
    localSeries (Atom s.M s.p s.k) s.box (outerShell (gridCell s.ω n q))
  have hm : s.cell n q ∈ R :=
    s.meanCell_mem_shell hQ (s.atomProduct_mem_cell_local n q)
  have hc0 : s.const n q ∈ localSeries (Atom s.M s.p s.k) s.box ∅ :=
    seriesMean_full_mem s.w (s.cell n q)
  have hc : s.const n q ∈ R :=
    (coeffRing_mono (localRing_mono (Finset.empty_subset _))) hc0
  exact R.sub_mem (R.mul_mem hm (ginv_mem hc)) R.one_mem

theorem parity_part (n : ℕ) (q : Site) : s.parity (s.part n q) = s.part n q := by
  have hp : s.parity (atomProduct (s.atomsOf n q) s.value) =
      atomProduct (s.atomsOf n q) s.value := by
    simp only [atomProduct, map_prod, map_add, map_one, s.parity_atom_value]
  have hm : s.parity (s.cell n q) = s.cell n q := by
    change s.parity (seriesMean s.w (gridCell s.ω n q)
      (atomProduct (s.atomsOf n q) s.value)) =
      seriesMean s.w (gridCell s.ω n q) (atomProduct (s.atomsOf n q) s.value)
    rw [s.parity_mean, hp]
  have hc : s.parity (s.const n q) = s.const n q := by
    change s.parity (seriesMean s.w s.box (s.cell n q)) =
      seriesMean s.w s.box (s.cell n q)
    rw [s.parity_mean, hm]
  unfold part
  rw [map_sub, map_mul, hm, s.parity_ginv hc, map_one]

theorem meanAll_part (n : ℕ) (q : Site) : s.meanAll (s.part n q) = 0 := by
  have hc0 : s.const n q ∈
      localSeries (Atom s.M s.p s.k) s.box ∅ :=
    seriesMean_full_mem s.w (s.cell n q)
  have hc : ginv (s.const n q) ∈
      localSeries (Atom s.M s.p s.k) s.box (s.box \ s.box) := by
    rw [Finset.sdiff_self]
    exact ginv_mem hc0
  change seriesMean s.w s.box (s.cell n q * ginv (s.const n q) - 1) = 0
  rw [map_sub, seriesMean_one s.weight.pos,
    mul_comm (s.cell n q) (ginv (s.const n q)),
    seriesMean_mul_of_mem s.weight.pos s.box hc]
  change ginv (s.const n q) * s.const n q - 1 = 0
  rw [mul_comm (ginv (s.const n q)) (s.const n q),
    mul_ginv (s.const_empty n q), sub_self]

private theorem linear_empty (n : ℕ) (q : Site) : s.linear n q ∅ = 0 := by
  classical
  simp [linear, SetSeries.sum_apply, s.part_empty, atom]

theorem rest_empty (n : ℕ) (q : Site) : s.rest n q ∅ = 0 := by
  change s.part n q ∅ -
    cellMean s.w (gridCell s.ω n q) (s.linear n q ∅) = 0
  rw [s.part_empty, s.linear_empty, s.meanFn_zero, sub_self]

private theorem child_part_support (hn : 1 ≤ n) (q c : Site)
    (hc : c ∈ gridDesc 1 q) :
    s.part (n - 1) c ∈ supportRing s.Fn (s.atomsOf n q) := by
  exact (supportRing_mono
    (cellAtoms_subset s.ω (Nat.sub_le n 1) (child_desc hn hc)))
      (s.part_mem_supportRing (n - 1) c)

private theorem linear_mem_support (hn : 1 ≤ n) (q : Site) :
    s.linear n q ∈ supportRing s.Fn (s.atomsOf n q) := by
  let R : Subring s.Series := supportRing s.Fn (s.atomsOf n q)
  unfold linear
  apply R.add_mem
  · apply R.sum_mem
    intro c hc
    exact s.child_part_support hn q c hc
  · apply R.sum_mem
    intro a ha
    exact s.atom_mem_support a (Finset.mem_inter.mp ha).1 (s.deviation a)

theorem rest_mem_supportRing (hn : 1 ≤ n) (q : Site) :
    s.rest n q ∈ supportRing s.Fn (s.atomsOf n q) := by
  let R : Subring s.Series := supportRing s.Fn (s.atomsOf n q)
  exact R.sub_mem (s.part_mem_supportRing n q)
    (s.mean_mem_support (gridCell s.ω n q) (s.linear_mem_support hn q))

theorem rest_mem_localSeries (hn : 1 ≤ n) (hQ : gridClosure s.ω n q ⊆ s.box) :
    s.rest n q ∈ localSeries (Atom s.M s.p s.k) s.box (outerShell (gridCell s.ω n q)) := by
  let B : Finset Site := (gridCell s.ω n q) ∪ outerShell (gridCell s.ω n q)
  let R : Subring s.Series := localSeries (Atom s.M s.p s.k) s.box B
  have hl : s.linear n q ∈ R := by
    unfold linear
    apply R.add_mem
    · apply R.sum_mem
      intro c hc
      have hd := child_desc hn hc
      have hcQ : gridClosure s.ω (n - 1) c ⊆ s.box :=
        (gridClosure_subset_of_mem_gridDesc s.ω (Nat.sub_le n 1) hd).trans hQ
      have hshell : outerShell (gridCell s.ω (n - 1) c) ⊆ B :=
        shell_subset_union
          (gridCell_subset_of_mem_gridDesc s.ω (Nat.sub_le n 1) hd)
      exact (coeffRing_mono (localRing_mono hshell))
        (s.part_mem_localSeries hcQ)
    · apply R.sum_mem
      intro a ha
      have haQ : a ∈ s.atomsOf n q := (Finset.mem_inter.mp ha).1
      apply s.atom_mem_local
      exact (localRing s.box B).sub_mem
        ((localRing_mono (s.atomSupport_subset_cell_shell haQ)) (s.value_mem a))
        ((localRing_mono (Finset.empty_subset B))
          (cellMean_full_mem s.w (s.value a)))
  exact (localSeries (Atom s.M s.p s.k) s.box
    (outerShell (gridCell s.ω n q))).sub_mem
      (s.part_mem_localSeries hQ) (s.meanCell_mem_shell hQ hl)

private theorem parity_linear (n : ℕ) (q : Site) :
    s.parity (s.linear n q) = s.linear n q := by
  simp only [linear, map_add, map_sum, s.parity_part, s.parity_atom_deviation]

private theorem parity_product (n : ℕ) (q : Site) :
    s.parity (s.product n q) = s.product n q := by
  simp only [product, atomProduct, map_sub, map_mul, map_prod, map_add, map_one,
    s.parity_part, s.parity_atom_deviation]

theorem parity_rest (n : ℕ) (q : Site) : s.parity (s.rest n q) = s.rest n q := by
  change s.parity
      (s.part n q - seriesMean s.w (gridCell s.ω n q) (s.linear n q)) =
    s.part n q - seriesMean s.w (gridCell s.ω n q) (s.linear n q)
  rw [map_sub, s.parity_part, s.parity_mean, s.parity_linear]

private theorem meanAll_linear_zero (n : ℕ) (q : Site) :
    s.meanAll (s.linear n q) = 0 := by
  simp only [linear, map_add, map_sum, s.meanAll_part,
    s.meanAll_atom_deviation, Finset.sum_const_zero, add_zero]

theorem meanAll_rest (n : ℕ) (q : Site) : s.meanAll (s.rest n q) = 0 := by
  change s.meanAll
    (s.part n q - seriesMean s.w (gridCell s.ω n q) (s.linear n q)) = 0
  rw [map_sub, s.meanAll_part, s.meanAll_mean, s.meanAll_linear_zero, sub_self]

theorem parity_shift (n : ℕ) (q : Site) : s.parity (s.shift n q) = s.shift n q := by
  change s.parity (seriesMean s.w s.box (s.product n q)) =
    seriesMean s.w s.box (s.product n q)
  rw [s.parity_mean, s.parity_product]

theorem shift_mem_supportRing (hn : 1 ≤ n) (q : Site) :
    s.shift n q ∈ supportRing s.Fn (s.atomsOf n q) := by
  let R : Subring s.Series := supportRing s.Fn (s.atomsOf n q)
  have hp : s.product n q ∈ R := by
    unfold product
    apply R.sub_mem
    · apply R.mul_mem
      · apply R.prod_mem
        intro c hc
        exact R.add_mem R.one_mem (s.child_part_support hn q c hc)
      · exact (supportRing_mono
          (show s.newOf n q ⊆ s.atomsOf n q from Finset.inter_subset_left))
            (s.atomProduct_mem_support (s.newOf n q) s.deviation)
    · exact R.one_mem
  exact s.mean_mem_support s.box hp

end Properties

end CellSetup

end IsingMag
