-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Objects

/-!
# The derivative of a cumulant is a sum of cumulants with one more variable

* `cumulantOf m s`: the cumulant of the index set `s` for given moments `m B` of the subsets `B`.
* `sum_finpartition_insert`: a partition of `s ∪ {a}` is a partition of `s`, where `a` is put into one
  of the blocks or stands alone.
* `cumulantOf_insert`: so the cumulant of `s ∪ {a}` arises from the cumulant of `s` by the derivation
  that sends the moment `m B` to `m (B ∪ {a}) - m B * m {a}`.
* `hasDerivAt_cumulantOf`: if the moments have the derivatives `∑ y, (m (B ∪ {y}) - m B * m {y})`,
  then the derivative of a cumulant is the sum over `y` of the cumulants with the variable `y` added.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

/-- The coefficient `(-1)^(k-1) (k-1)!` of the partitions into `k` blocks. -/
noncomputable def cumulantCoeff (k : ℕ) : ℝ := (-1) ^ (k - 1) * ((k - 1).factorial : ℝ)

theorem cumulantCoeff_succ {k : ℕ} (hk : 1 ≤ k) : cumulantCoeff (k + 1) = -k * cumulantCoeff k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [cumulantCoeff, Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]
  push_cast
  ring

/-- The cumulant of the index set `s` for given moments `m B` of the subsets `B`. -/
noncomputable def cumulantOf {ι : Type*} [DecidableEq ι] (m : Finset ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ π : Finpartition s, cumulantCoeff π.parts.card * ∏ B ∈ π.parts, m B

theorem jointCumulant_eq_cumulantOf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {k : ℕ}
    (X : Fin k → Ω → ℝ) :
    jointCumulant μ X = cumulantOf (fun B => ∫ ω, ∏ i ∈ B, X i ω ∂μ) Finset.univ := rfl

/-! ### Partitions with one more element -/

section Partitions

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (e : ι ↪ κ) {a : κ}

/-- The part of a block that comes from the old elements. -/
noncomputable def oldPart (C : Finset κ) : Finset ι := C.preimage e e.injective.injOn

omit [DecidableEq ι] [DecidableEq κ] in
theorem mem_oldPart {C : Finset κ} {x : ι} : x ∈ oldPart e C ↔ e x ∈ C := by simp [oldPart]

omit [DecidableEq ι] [DecidableEq κ] in
theorem oldPart_map (B : Finset ι) : oldPart e (B.map e) = B := by
  ext x; simp [mem_oldPart]

variable {e}

omit [DecidableEq ι] in
theorem oldPart_insert (ha : ∀ i, e i ≠ a) (B : Finset ι) : oldPart e (insert a (B.map e)) = B := by
  ext x; simp [mem_oldPart, ha]

omit [DecidableEq ι] in
theorem map_oldPart {s : Finset ι} {C : Finset κ} (hC : C ⊆ insert a (s.map e)) (haC : a ∉ C) :
    (oldPart e C).map e = C := by
  ext x
  simp only [Finset.mem_map, mem_oldPart]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hx
    rcases mem_insert.mp (hC hx) with rfl | h
    · exact absurd hx haC
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp h
      exact ⟨i, hx, rfl⟩

omit [DecidableEq ι] in
theorem insert_map_oldPart (ha : ∀ i, e i ≠ a) {s : Finset ι} {C : Finset κ}
    (hC : C ⊆ insert a (s.map e)) (haC : a ∈ C) : insert a ((oldPart e C).map e) = C := by
  ext x
  simp only [mem_insert, Finset.mem_map, mem_oldPart]
  constructor
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact haC
    · exact hi
  · intro hx
    rcases mem_insert.mp (hC hx) with rfl | h
    · exact Or.inl rfl
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp h
      exact Or.inr ⟨i, hx, rfl⟩

/-- The blocks after `a` has been put into the block `B`.  For `B = ∅` the element `a` stands
alone. -/
def insertBlocks (e : ι ↪ κ) (a : κ) (P : Finset (Finset ι)) (B : Finset ι) : Finset (Finset κ) :=
  insert (insert a (B.map e)) ((P.erase B).image fun D => D.map e)

omit [DecidableEq ι] in
theorem insert_notMem_image (ha : ∀ i, e i ≠ a) (P : Finset (Finset ι)) (B : Finset ι) :
    insert a (B.map e) ∉ P.image fun D => D.map e := by
  intro h
  obtain ⟨D, -, hD⟩ := mem_image.mp h
  have h1 : a ∈ D.map e := by rw [hD]; exact mem_insert_self _ _
  obtain ⟨i, -, hi⟩ := Finset.mem_map.mp h1
  exact ha i hi

theorem card_insertBlocks (ha : ∀ i, e i ≠ a) (P : Finset (Finset ι)) (B : Finset ι) :
    (insertBlocks e a P B).card = (P.erase B).card + 1 := by
  rw [insertBlocks, card_insert_of_notMem (insert_notMem_image ha _ _),
    card_image_of_injective _ (Finset.map_injective e)]

theorem prod_insertBlocks (ha : ∀ i, e i ≠ a) (P : Finset (Finset ι)) (B : Finset ι)
    (m : Finset κ → ℝ) :
    ∏ C ∈ insertBlocks e a P B, m C
      = m (insert a (B.map e)) * ∏ D ∈ P.erase B, m (D.map e) := by
  rw [insertBlocks, prod_insert (insert_notMem_image ha _ _),
    prod_image fun _ _ _ _ h => Finset.map_injective e h]

/-- The partition of `s ∪ {a}` where `a` has been put into the block `B`. -/
def insertPartition (ha : ∀ i, e i ≠ a) {s : Finset ι} (π : Finpartition s) (B : Finset ι)
    (hB : B ∈ insert ∅ π.parts) : Finpartition (insert a (s.map e)) :=
  Finpartition.ofExistsUnique (insertBlocks e a π.parts B)
    (fun C hC => by
      rcases mem_insert.mp hC with rfl | h
      · refine insert_subset_insert a (Finset.map_subset_map.mpr ?_)
        rcases mem_insert.mp hB with rfl | h
        · exact empty_subset _
        · exact π.le h
      · obtain ⟨D, hD, rfl⟩ := mem_image.mp h
        exact (Finset.map_subset_map.mpr (π.le (mem_of_mem_erase hD))).trans (subset_insert _ _))
    (fun x hx => by
      rcases mem_insert.mp hx with rfl | h
      · refine ⟨insert x (B.map e), ⟨mem_insert_self _ _, mem_insert_self _ _⟩, ?_⟩
        rintro C ⟨hC, hxC⟩
        rcases mem_insert.mp hC with rfl | h
        · rfl
        · obtain ⟨D, -, rfl⟩ := mem_image.mp h
          obtain ⟨i, -, hi⟩ := Finset.mem_map.mp hxC
          exact absurd hi (ha i)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp h
        obtain ⟨D, hD, hiD⟩ := π.exists_mem hi
        by_cases hDB : D = B
        · subst hDB
          refine ⟨insert a (D.map e), ⟨mem_insert_self _ _,
            mem_insert_of_mem (Finset.mem_map_of_mem e hiD)⟩, ?_⟩
          rintro C ⟨hC, hxC⟩
          rcases mem_insert.mp hC with rfl | h
          · rfl
          · obtain ⟨D', hD', rfl⟩ := mem_image.mp h
            have h1 : i ∈ D' := (Finset.mem_map' e).mp hxC
            exact absurd (π.eq_of_mem_parts (mem_of_mem_erase hD') hD h1 hiD) (ne_of_mem_erase hD')
        · refine ⟨D.map e, ⟨mem_insert_of_mem (mem_image_of_mem _ (mem_erase.mpr ⟨hDB, hD⟩)),
            Finset.mem_map_of_mem e hiD⟩, ?_⟩
          rintro C ⟨hC, hxC⟩
          rcases mem_insert.mp hC with rfl | h
          · rcases mem_insert.mp hxC with h1 | h1
            · exact absurd h1 (ha i)
            · have h2 : i ∈ B := (Finset.mem_map' e).mp h1
              rcases mem_insert.mp hB with rfl | hB'
              · exact absurd h2 (notMem_empty i)
              · exact absurd (π.eq_of_mem_parts hD hB' hiD h2) hDB
          · obtain ⟨D', hD', rfl⟩ := mem_image.mp h
            have h1 : i ∈ D' := (Finset.mem_map' e).mp hxC
            simp only [π.eq_of_mem_parts (mem_of_mem_erase hD') hD h1 hiD])
    (fun h => by
      rcases mem_insert.mp h with h | h
      · exact insert_ne_empty _ _ h.symm
      · obtain ⟨D, hD, h1⟩ := mem_image.mp h
        exact π.ne_empty (mem_of_mem_erase hD) (Finset.map_eq_empty.mp h1))

/-- The partition of `s` that remains when `a` is removed. -/
noncomputable def removePartition (ha : ∀ i, e i ≠ a) {s : Finset ι}
    (ρ : Finpartition (insert a (s.map e))) : Finpartition s :=
  Finpartition.ofExistsUnique ((ρ.parts.image (oldPart e)).erase ∅)
    (fun D hD i hi => by
      obtain ⟨C, hC, rfl⟩ := mem_image.mp (mem_of_mem_erase hD)
      rcases mem_insert.mp (ρ.le hC ((mem_oldPart e).mp hi)) with h | h
      · exact absurd h (ha i)
      · exact (Finset.mem_map' e).mp h)
    (fun i hi => by
      obtain ⟨C, hC, hiC⟩ := ρ.exists_mem
        (show e i ∈ insert a (s.map e) from mem_insert_of_mem (Finset.mem_map_of_mem e hi))
      have hi' : i ∈ oldPart e C := (mem_oldPart e).mpr hiC
      refine ⟨oldPart e C, ⟨mem_erase.mpr ⟨ne_empty_of_mem hi', mem_image_of_mem _ hC⟩, hi'⟩, ?_⟩
      rintro D ⟨hD, hiD⟩
      obtain ⟨C', hC', rfl⟩ := mem_image.mp (mem_of_mem_erase hD)
      rw [ρ.eq_of_mem_parts hC' hC ((mem_oldPart e).mp hiD) hiC])
    (notMem_erase _ _)

theorem removePartition_insertPartition (ha : ∀ i, e i ≠ a) {s : Finset ι} (π : Finpartition s)
    (B : Finset ι) (hB : B ∈ insert ∅ π.parts) :
    removePartition ha (insertPartition ha π B hB) = π := by
  apply Finpartition.ext
  change ((insertBlocks e a π.parts B).image (oldPart e)).erase ∅ = π.parts
  have h1 : (insertBlocks e a π.parts B).image (oldPart e) = insert B (π.parts.erase B) := by
    rw [insertBlocks, image_insert, oldPart_insert ha, image_image]
    congr 1
    refine (image_congr fun D _ => ?_).trans image_id
    simp only [Function.comp_apply, oldPart_map, id]
  rw [h1]
  rcases mem_insert.mp hB with rfl | h
  · rw [erase_insert (notMem_erase _ _), erase_eq_of_notMem π.empty_notMem_parts]
  · rw [insert_erase h, erase_eq_of_notMem π.empty_notMem_parts]

theorem oldPart_part_insertPartition (ha : ∀ i, e i ≠ a) {s : Finset ι} (π : Finpartition s)
    (B : Finset ι) (hB : B ∈ insert ∅ π.parts) :
    oldPart e ((insertPartition ha π B hB).part a) = B := by
  have h : (insertPartition ha π B hB).part a = insert a (B.map e) :=
    (insertPartition ha π B hB).part_eq_of_mem (mem_insert_self _ _) (mem_insert_self _ _)
  rw [h, oldPart_insert ha]

theorem oldPart_part_mem (ha : ∀ i, e i ≠ a) {s : Finset ι}
    (ρ : Finpartition (insert a (s.map e))) :
    oldPart e (ρ.part a) ∈ insert ∅ (removePartition ha ρ).parts := by
  by_cases h : oldPart e (ρ.part a) = ∅
  · rw [h]; exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_erase.mpr
      ⟨h, mem_image_of_mem _ (ρ.part_mem.mpr (mem_insert_self _ _))⟩)

theorem insertPartition_removePartition (ha : ∀ i, e i ≠ a) {s : Finset ι}
    (ρ : Finpartition (insert a (s.map e))) :
    insertPartition ha (removePartition ha ρ) (oldPart e (ρ.part a)) (oldPart_part_mem ha ρ) = ρ := by
  apply Finpartition.ext
  change insert (insert a ((oldPart e (ρ.part a)).map e))
    ((((ρ.parts.image (oldPart e)).erase ∅).erase (oldPart e (ρ.part a))).image fun D => D.map e)
      = ρ.parts
  have haS : a ∈ insert a (s.map e) := mem_insert_self _ _
  have hA : ρ.part a ∈ ρ.parts := ρ.part_mem.mpr haS
  have haA : a ∈ ρ.part a := ρ.mem_part haS
  have hother : ∀ C ∈ ρ.parts, C ≠ ρ.part a → (oldPart e C).map e = C := fun C hC hne =>
    map_oldPart (ρ.le hC) fun haC => hne (ρ.eq_of_mem_parts hC hA haC haA)
  rw [insert_map_oldPart ha (ρ.le hA) haA]
  ext C
  constructor
  · intro hC
    rcases mem_insert.mp hC with rfl | h
    · exact hA
    · obtain ⟨D, hD, rfl⟩ := mem_image.mp h
      obtain ⟨hD1, hD2⟩ := mem_erase.mp hD
      obtain ⟨C', hC', rfl⟩ := mem_image.mp (mem_of_mem_erase hD2)
      have hne : C' ≠ ρ.part a := fun h => hD1 (by rw [h])
      simp only [hother C' hC' hne]
      exact hC'
  · intro hC
    by_cases hne : C = ρ.part a
    · rw [hne]; exact mem_insert_self _ _
    · have hmap := hother C hC hne
      have hnonempty : oldPart e C ≠ ∅ := fun h => by
        rw [h, Finset.map_empty] at hmap
        exact ρ.ne_empty hC hmap.symm
      refine mem_insert_of_mem (mem_image.mpr ⟨oldPart e C, mem_erase.mpr ⟨fun h => ?_,
        mem_erase.mpr ⟨hnonempty, mem_image_of_mem _ hC⟩⟩, hmap⟩)
      obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hnonempty
      have hi' : i ∈ oldPart e (ρ.part a) := h ▸ hi
      exact hne (ρ.eq_of_mem_parts hC hA ((mem_oldPart e).mp hi) ((mem_oldPart e).mp hi'))

/-- A sum over the partitions of `s ∪ {a}` is a sum over the partitions of `s` and the places for
`a`. -/
theorem sum_finpartition_insert (ha : ∀ i, e i ≠ a) (s : Finset ι) (f : Finset (Finset κ) → ℝ) :
    ∑ ρ : Finpartition (insert a (s.map e)), f ρ.parts
      = ∑ π : Finpartition s, ∑ B ∈ insert ∅ π.parts, f (insertBlocks e a π.parts B) := by
  rw [Finset.sum_sigma']
  refine (Finset.sum_bij' (fun p hp => insertPartition ha p.1 p.2 (mem_sigma.mp hp).2)
    (fun ρ _ => ⟨removePartition ha ρ, oldPart e (ρ.part a)⟩) (fun _ _ => mem_univ _)
    (fun ρ _ => mem_sigma.mpr ⟨mem_univ _, oldPart_part_mem ha ρ⟩) (fun p hp => ?_)
    (fun ρ _ => insertPartition_removePartition ha ρ) fun p hp => rfl).symm
  exact Sigma.ext (removePartition_insertPartition ha p.1 p.2 _)
    (heq_of_eq (oldPart_part_insertPartition ha p.1 p.2 _))

/-- The cumulant with one more variable. -/
theorem cumulantOf_insert (ha : ∀ i, e i ≠ a) {s : Finset ι} (hs : s.Nonempty)
    (m : Finset κ → ℝ) :
    cumulantOf m (insert a (s.map e))
      = ∑ π : Finpartition s, cumulantCoeff π.parts.card * ∑ B ∈ π.parts,
          (∏ D ∈ π.parts.erase B, m (D.map e))
            * (m (insert a (B.map e)) - m (B.map e) * m {a}) := by
  rw [cumulantOf, sum_finpartition_insert ha s fun P => cumulantCoeff P.card * ∏ C ∈ P, m C]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hcard : 1 ≤ π.parts.card := card_pos.mpr (π.parts_nonempty hs.ne_empty)
  rw [sum_insert π.empty_notMem_parts, card_insertBlocks ha, prod_insertBlocks ha,
    erase_eq_of_notMem π.empty_notMem_parts, cumulantCoeff_succ hcard, Finset.map_empty,
    insert_empty_eq]
  have h1 : ∀ B ∈ π.parts, cumulantCoeff (insertBlocks e a π.parts B).card
      * ∏ C ∈ insertBlocks e a π.parts B, m C
      = cumulantCoeff π.parts.card
        * ((∏ D ∈ π.parts.erase B, m (D.map e)) * m (insert a (B.map e))) := fun B hB => by
    rw [card_insertBlocks ha, prod_insertBlocks ha, card_erase_add_one hB, mul_comm (m _)]
  have h2 : ∑ B ∈ π.parts, (∏ D ∈ π.parts.erase B, m (D.map e)) * (m (B.map e) * m {a})
      = π.parts.card * ((∏ D ∈ π.parts, m (D.map e)) * m {a}) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [← mul_assoc, prod_erase_mul _ _ hB]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h2]
  ring

/-- **The derivative of a cumulant.**  If the moment `m t B` has the derivative
`∑ y, (M y (B ∪ {a}) - m t B * M y {a})` for all blocks `B`, where `M y` are the moments of the system
with the additional variable `y` at `a`, then the derivative of the cumulant is the sum over `y` of
the cumulants of `M y`. -/
theorem hasDerivAt_cumulantOf (ha : ∀ i, e i ≠ a) {s : Finset ι} (hs : s.Nonempty) {Y : Type*}
    {m : ℝ → Finset ι → ℝ} {t : ℝ} {M : Y → Finset κ → ℝ} (hM : ∀ y B, M y (B.map e) = m t B)
    (hsum : ∀ B, Summable fun y => M y (insert a (B.map e)) - m t B * M y {a})
    (hderiv : ∀ B, HasDerivAt (fun t => m t B)
      (∑' y, (M y (insert a (B.map e)) - m t B * M y {a})) t) :
    Summable (fun y => cumulantOf (M y) (insert a (s.map e))) ∧
      HasDerivAt (fun t => cumulantOf (m t) s)
        (∑' y, cumulantOf (M y) (insert a (s.map e))) t := by
  have hall : HasSum (fun y => cumulantOf (M y) (insert a (s.map e)))
      (∑ π : Finpartition s, cumulantCoeff π.parts.card * ∑ B ∈ π.parts,
        (∏ D ∈ π.parts.erase B, m t D)
          * ∑' y, (M y (insert a (B.map e)) - m t B * M y {a})) := by
    simp only [cumulantOf_insert ha hs, hM]
    exact hasSum_sum fun π _ => (hasSum_sum fun B _ => (hsum B).hasSum.mul_left _).mul_left _
  refine ⟨hall.summable, ?_⟩
  rw [hall.tsum_eq]
  refine HasDerivAt.fun_sum fun π _ => ?_
  have h := (HasDerivAt.fun_finsetProd (u := π.parts) fun B _ => hderiv B).const_mul
    (cumulantCoeff π.parts.card)
  simpa only [smul_eq_mul] using h

end Partitions

end IsingMag
