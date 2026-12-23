-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.CumulantDerivative

/-!
# Cumulants as the solution of a linear system

For moments `m` with `m ∅ = 1` and an index `a`, the cumulants of the sets `insert a T` are the only
solution of the linear system `∑ T ⊆ s, c T * m (s \ T) = m (insert a s)`.
-/

@[expose] public section

open Finset

namespace IsingMag

variable {ι : Type*} [DecidableEq ι]

private theorem cumulantCoeff_add_pred (k : ℕ) (hk : 1 ≤ k) :
    cumulantCoeff k + ((k - 1 : ℕ) : ℝ) * cumulantCoeff (k - 1) =
      if k = 1 then 1 else 0 := by
  by_cases h : k = 1
  · subst k
    norm_num [cumulantCoeff]
  · have hpred : 1 ≤ k - 1 := by omega
    have hsucc : k - 1 + 1 = k := by omega
    have hrec := cumulantCoeff_succ hpred
    rw [hsucc] at hrec
    rw [hrec, if_neg h]
    ring

private theorem card_parts_filter_notMem {t : Finset ι} (π : Finpartition t)
    {a : ι} (ha : a ∈ t) :
    (π.parts.filter (fun B => a ∉ B)).card = π.parts.card - 1 := by
  classical
  obtain ⟨C, hC, haC⟩ := π.exists_mem ha
  have hfilter : π.parts.filter (fun B => a ∉ B) = π.parts.erase C := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hB, haB⟩
      refine ⟨?_, hB⟩
      intro hBC
      subst B
      exact haB haC
    · rintro ⟨hBC, hB⟩
      refine ⟨hB, ?_⟩
      intro haB
      exact hBC (π.eq_of_mem_parts hB hC haB haC)
  rw [hfilter, Finset.card_erase_of_mem hC]

private theorem sum_finpartition_card_one (m : Finset ι → ℝ) (t : Finset ι)
    (ht : t.Nonempty) :
    (∑ π : Finpartition t,
      if π.parts.card = 1 then ∏ B ∈ π.parts, m B else 0) = m t := by
  classical
  let π₀ : Finpartition t :=
    Finpartition.ofExistsUnique {t}
      (by
        intro B hB
        exact le_of_eq (Finset.mem_singleton.mp hB))
      (by
        intro x hx
        refine ⟨t, ⟨Finset.mem_singleton_self t, hx⟩, ?_⟩
        intro B hB
        exact Finset.mem_singleton.mp hB.1)
      (by
        intro h
        exact ht.ne_empty (Finset.mem_singleton.mp h).symm)
  have hπ₀ : π₀.parts = {t} := rfl
  have hone : ∀ π : Finpartition t, π.parts.card = 1 → π = π₀ := by
    intro π hπ
    obtain ⟨B, hparts⟩ := Finset.card_eq_one.mp hπ
    have hBt : B = t := by
      apply Finset.Subset.antisymm
      · apply π.le
        rw [hparts]
        exact Finset.mem_singleton_self B
      · intro x hx
        obtain ⟨C, hC, hxC⟩ := π.exists_mem hx
        have hCB : C = B := by
          simpa only [hparts, Finset.mem_singleton] using hC
        simpa only [hCB] using hxC
    apply Finpartition.ext
    calc
      π.parts = {B} := hparts
      _ = {t} := by rw [hBt]
      _ = π₀.parts := hπ₀.symm
  calc
    _ = (if π₀.parts.card = 1 then ∏ B ∈ π₀.parts, m B else 0) := by
      apply Finset.sum_eq_single π₀
      · intro π _ hne
        have hcard : π.parts.card ≠ 1 := fun h => hne (hone π h)
        rw [if_neg hcard]
      · intro hnot
        exact (hnot (Finset.mem_univ π₀)).elim
    _ = m t := by
      rw [hπ₀]
      simp

private theorem complement_twice_of_subset {s T : Finset ι} (hTS : T ⊆ s) :
    s \ (s \ T) = T := by
  classical
  ext x
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨hxs, hn⟩
    by_contra hxT
    exact hn ⟨hxs, hxT⟩
  · intro hx
    exact ⟨hTS hx, fun h => h.2 hx⟩

private theorem complement_mem_proper {s C : Finset ι}
    (hCS : C ⊆ s) (hC : C.Nonempty) :
    s \ C ∈ s.powerset.erase s := by
  classical
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr Finset.sdiff_subset⟩
  intro he
  obtain ⟨x, hx⟩ := hC
  have hx' : x ∈ s \ C := by
    rw [he]
    exact hCS hx
  exact (Finset.mem_sdiff.mp hx').2 hx

/-- Remove a whole block, specifying the resulting ground set explicitly. -/
private def erase_partition_block {t u : Finset ι} (ρ : Finpartition t)
    {C : Finset ι} (hC : C ∈ ρ.parts) (hu : t \ C = u) : Finpartition u :=
  Finpartition.ofExistsUnique (ρ.parts.erase C)
    (by
      intro B hB x hx
      have hBρ : B ∈ ρ.parts := Finset.mem_of_mem_erase hB
      have hBC : B ≠ C := (Finset.mem_erase.mp hB).1
      have hxC : x ∉ C := by
        intro hxc
        exact hBC (ρ.eq_of_mem_parts hBρ hC hx hxc)
      have hx' : x ∈ t \ C :=
        Finset.mem_sdiff.mpr ⟨ρ.le hBρ hx, hxC⟩
      rwa [hu] at hx')
    (by
      intro x hx
      have hx' : x ∈ t \ C := by
        rwa [hu]
      obtain ⟨hxt, hxC⟩ := Finset.mem_sdiff.mp hx'
      obtain ⟨B, hB, hxB⟩ := ρ.exists_mem hxt
      have hBC : B ≠ C := by
        intro h
        exact hxC (h ▸ hxB)
      refine ⟨B, ⟨Finset.mem_erase.mpr ⟨hBC, hB⟩, hxB⟩, ?_⟩
      rintro D ⟨hD, hxD⟩
      exact ρ.eq_of_mem_parts (Finset.mem_of_mem_erase hD) hB hxD hxB)
    (by
      intro h
      exact ρ.ne_empty (Finset.mem_of_mem_erase h) rfl)

/-- Reindex partitions by adjoining one prescribed nonempty, disjoint block. -/
private theorem sum_finpartition_extend_block
    (m : Finset ι → ℝ) (w : ℕ → ℝ) {u C t : Finset ι}
    (hC : C.Nonempty) (hdisj : Disjoint u C) (ht : u ∪ C = t) :
    (∑ π : Finpartition u,
      w π.parts.card * ∏ B ∈ π.parts, m B) * m C =
      ∑ ρ : Finpartition t,
        if C ∈ ρ.parts then
          w (ρ.parts.card - 1) * ∏ B ∈ ρ.parts, m B
        else 0 := by
  classical
  have hremove : t \ C = u := by
    rw [← ht]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx, hn⟩
      exact hx.resolve_right hn
    · intro hx
      exact ⟨Or.inl hx, fun hxc => Finset.disjoint_left.mp hdisj hx hxc⟩
  have hnot (π : Finpartition u) : C ∉ π.parts := by
    intro h
    obtain ⟨x, hx⟩ := hC
    exact Finset.disjoint_left.mp hdisj (π.le h hx) hx
  let addBlock (π : Finpartition u) : Finpartition t :=
    π.extend (b := C) hC.ne_empty hdisj ht
  have hparts (π : Finpartition u) :
      (addBlock π).parts = insert C π.parts := rfl
  calc
    _ = ∑ π : Finpartition u,
        (w π.parts.card * ∏ B ∈ π.parts, m B) * m C := by
      rw [Finset.sum_mul]
    _ = ∑ ρ ∈ Finset.univ.filter (fun ρ : Finpartition t => C ∈ ρ.parts),
        w (ρ.parts.card - 1) * ∏ B ∈ ρ.parts, m B := by
      refine Finset.sum_bij (fun π _ => addBlock π) ?_ ?_ ?_ ?_
      · intro π _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hparts π]
        exact Finset.mem_insert_self C π.parts
      · intro π _ σ _ heq
        apply Finpartition.ext
        have hp : insert C π.parts = insert C σ.parts := by
          simpa only [hparts] using
            congrArg (fun p : Finpartition t => p.parts) heq
        have he := congrArg (fun P : Finset (Finset ι) => P.erase C) hp
        simpa [hnot π, hnot σ] using he
      · intro ρ hρ
        have hCρ : C ∈ ρ.parts := (Finset.mem_filter.mp hρ).2
        let π : Finpartition u := erase_partition_block ρ hCρ hremove
        refine ⟨π, Finset.mem_univ _, ?_⟩
        apply Finpartition.ext
        calc
          (addBlock π).parts = insert C π.parts := hparts π
          _ = insert C (ρ.parts.erase C) := rfl
          _ = ρ.parts := Finset.insert_erase hCρ
      · intro π _
        rw [hparts π, Finset.card_insert_of_notMem (hnot π),
          Nat.add_sub_cancel, Finset.prod_insert (hnot π)]
        ring
    _ = _ := by
      rw [Finset.sum_filter]

/-- Complementation reindexes proper subsets by the blocks not containing `a`. -/
private theorem sum_complement_parts {a : ι} {s : Finset ι}
    (ρ : Finpartition (insert a s)) (ha : a ∉ s) (K : ℝ) :
    (∑ T ∈ s.powerset.erase s, if s \ T ∈ ρ.parts then K else 0) =
      ∑ C ∈ ρ.parts.filter (fun C => a ∉ C), K := by
  classical
  calc
    _ = ∑ T ∈ (s.powerset.erase s).filter (fun T => s \ T ∈ ρ.parts), K := by
      rw [Finset.sum_filter]
    _ = _ := by
      refine Finset.sum_bij (fun T _ => s \ T) ?_ ?_ ?_ ?_
      · intro T hT
        obtain ⟨_, hCT⟩ := Finset.mem_filter.mp hT
        refine Finset.mem_filter.mpr ⟨hCT, ?_⟩
        intro haT
        exact ha (Finset.mem_sdiff.mp haT).1
      · intro T hT U hU hTU
        have hTS : T ⊆ s :=
          Finset.mem_powerset.mp
            (Finset.mem_of_mem_erase (Finset.mem_filter.mp hT).1)
        have hUS : U ⊆ s :=
          Finset.mem_powerset.mp
            (Finset.mem_of_mem_erase (Finset.mem_filter.mp hU).1)
        calc
          T = s \ (s \ T) := (complement_twice_of_subset hTS).symm
          _ = s \ (s \ U) := by rw [hTU]
          _ = U := complement_twice_of_subset hUS
      · intro C hCfilter
        obtain ⟨hC, haC⟩ := Finset.mem_filter.mp hCfilter
        have hCS : C ⊆ s := by
          intro x hx
          rcases Finset.mem_insert.mp (ρ.le hC hx) with hxa | hxs
          · subst x
            exact (haC hx).elim
          · exact hxs
        have hCn : C.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr (ρ.ne_empty hC)
        have hproper : s \ C ∈ s.powerset.erase s :=
          complement_mem_proper hCS hCn
        have hcc : s \ (s \ C) = C := complement_twice_of_subset hCS
        refine ⟨s \ C, Finset.mem_filter.mpr ⟨hproper, ?_⟩, hcc⟩
        rw [hcc]
        exact hC
      · intro T _
        rfl

/--
The remaining combinatorial step: adjoining the nonempty block `s \ T` identifies a proper
subset and a partition of `insert a T` with a partition of `insert a s` and a marked block
not containing `a`.
-/
private theorem sum_finpartition_proper_insert_mul
    (m : Finset ι → ℝ) (w : ℕ → ℝ) {a : ι} {s : Finset ι} (ha : a ∉ s) :
    (∑ T ∈ s.powerset.erase s,
      (∑ π : Finpartition (insert a T),
        w π.parts.card * ∏ B ∈ π.parts, m B) * m (s \ T)) =
      ∑ ρ : Finpartition (insert a s),
        ∑ C ∈ ρ.parts.filter (fun C => a ∉ C),
          w (ρ.parts.card - 1) * ∏ B ∈ ρ.parts, m B := by
  classical
  have hterm (T : Finset ι) (hT : T ∈ s.powerset.erase s) :
      (∑ π : Finpartition (insert a T),
        w π.parts.card * ∏ B ∈ π.parts, m B) * m (s \ T) =
        ∑ ρ : Finpartition (insert a s),
          if s \ T ∈ ρ.parts then
            w (ρ.parts.card - 1) * ∏ B ∈ ρ.parts, m B
          else 0 := by
    have hTS : T ⊆ s :=
      Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
    have hC : (s \ T).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro hempty
      apply (Finset.mem_erase.mp hT).1
      apply Finset.Subset.antisymm hTS
      intro x hxs
      by_contra hxT
      have hx : x ∈ s \ T := Finset.mem_sdiff.mpr ⟨hxs, hxT⟩
      rw [hempty] at hx
      exact Finset.notMem_empty x hx
    have hdisj : Disjoint (insert a T) (s \ T) := by
      apply Finset.disjoint_left.mpr
      intro x hx hxC
      rcases Finset.mem_insert.mp hx with hxa | hxT
      · subst x
        exact ha (Finset.mem_sdiff.mp hxC).1
      · exact (Finset.mem_sdiff.mp hxC).2 hxT
    have hcover : insert a T ∪ (s \ T) = insert a s := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · rintro (hx | hx)
        · rcases hx with hxa | hxT
          · exact Or.inl hxa
          · exact Or.inr (hTS hxT)
        · exact Or.inr hx.1
      · rintro (hxa | hxs)
        · exact Or.inl (Or.inl hxa)
        · by_cases hxT : x ∈ T
          · exact Or.inl (Or.inr hxT)
          · exact Or.inr ⟨hxs, hxT⟩
    exact sum_finpartition_extend_block m w hC hdisj hcover
  calc
    _ = ∑ T ∈ s.powerset.erase s,
        ∑ ρ : Finpartition (insert a s),
          if s \ T ∈ ρ.parts then
            w (ρ.parts.card - 1) * ∏ B ∈ ρ.parts, m B
          else 0 := by
      apply Finset.sum_congr rfl
      intro T hT
      exact hterm T hT
    _ = ∑ ρ : Finpartition (insert a s),
        ∑ T ∈ s.powerset.erase s,
          if s \ T ∈ ρ.parts then
            w (ρ.parts.card - 1) * ∏ B ∈ ρ.parts, m B
          else 0 := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ρ _
      exact sum_complement_parts ρ ha _

/-- The moment of `insert a s` is the sum over the block of `a`. -/
theorem sum_cumulantOf_insert_mul (m : Finset ι → ℝ) (hm : m ∅ = 1) {a : ι} {s : Finset ι}
    (ha : a ∉ s) :
    ∑ T ∈ s.powerset, cumulantOf m (insert a T) * m (s \ T) = m (insert a s) := by
  classical
  have hmem : s ∈ s.powerset :=
    Finset.mem_powerset.mpr (Finset.Subset.refl s)
  have htail :
      (∑ T ∈ s.powerset.erase s, cumulantOf m (insert a T) * m (s \ T)) =
        ∑ ρ : Finpartition (insert a s),
          ∑ C ∈ ρ.parts.filter (fun C => a ∉ C),
            cumulantCoeff (ρ.parts.card - 1) * ∏ B ∈ ρ.parts, m B := by
    simpa only [cumulantOf] using
      (sum_finpartition_proper_insert_mul m cumulantCoeff ha)
  calc
    _ = cumulantOf m (insert a s) +
        ∑ T ∈ s.powerset.erase s, cumulantOf m (insert a T) * m (s \ T) := by
      calc
        _ = ∑ T ∈ insert s (s.powerset.erase s),
            cumulantOf m (insert a T) * m (s \ T) := by
          rw [Finset.insert_erase hmem]
        _ = _ := by
          rw [Finset.sum_insert (Finset.notMem_erase _ _)]
          simp only [Finset.sdiff_self, hm, mul_one]
    _ = ∑ ρ : Finpartition (insert a s),
        (cumulantCoeff ρ.parts.card +
          ((ρ.parts.card - 1 : ℕ) : ℝ) * cumulantCoeff (ρ.parts.card - 1)) *
            ∏ B ∈ ρ.parts, m B := by
      rw [htail, cumulantOf, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ρ _
      rw [Finset.sum_const, nsmul_eq_mul,
        card_parts_filter_notMem ρ (Finset.mem_insert_self a s)]
      ring
    _ = ∑ ρ : Finpartition (insert a s),
        if ρ.parts.card = 1 then ∏ B ∈ ρ.parts, m B else 0 := by
      apply Finset.sum_congr rfl
      intro ρ _
      obtain ⟨B, hB, _⟩ := ρ.exists_mem (Finset.mem_insert_self a s)
      have hcard : 1 ≤ ρ.parts.card :=
        Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨B, hB⟩)
      rw [cumulantCoeff_add_pred ρ.parts.card hcard]
      by_cases hρ : ρ.parts.card = 1 <;> simp [hρ]
    _ = m (insert a s) :=
      sum_finpartition_card_one m (insert a s) ⟨a, Finset.mem_insert_self a s⟩

/-- The linear system has at most one solution. -/
theorem eq_of_moment_system {c c' m₀ m₁ : Finset ι → ℝ} (hm : m₀ ∅ = 1) {s : Finset ι}
    (h : ∀ S ⊆ s, ∑ T ∈ S.powerset, c T * m₀ (S \ T) = m₁ S)
    (h' : ∀ S ⊆ s, ∑ T ∈ S.powerset, c' T * m₀ (S \ T) = m₁ S) : c s = c' s := by
  classical
  suffices H : ∀ (n : ℕ) (S : Finset ι), S.card = n →
      (∀ U ⊆ S, ∑ T ∈ U.powerset, c T * m₀ (U \ T) = m₁ U) →
      (∀ U ⊆ S, ∑ T ∈ U.powerset, c' T * m₀ (U \ T) = m₁ U) →
      c S = c' S by
    exact H s.card s rfl h h'
  intro n
  refine Nat.strong_induction_on n ?_
  intro k ih S hcard hS hS'
  have hrest :
      (∑ T ∈ S.powerset.erase S, c T * m₀ (S \ T)) =
        ∑ T ∈ S.powerset.erase S, c' T * m₀ (S \ T) := by
    apply Finset.sum_congr rfl
    intro T hT
    have hTS : T ⊆ S :=
      Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
    have hne : T ≠ S := (Finset.mem_erase.mp hT).1
    have hlt : T.card < k := by
      by_contra hnot
      have hcardST : S.card ≤ T.card := by omega
      exact hne (Finset.eq_of_subset_of_card_le hTS hcardST)
    have hcT : c T = c' T :=
      ih T.card hlt T rfl
        (fun U hU => hS U (hU.trans hTS))
        (fun U hU => hS' U (hU.trans hTS))
    rw [hcT]
  have hmem : S ∈ S.powerset :=
    Finset.mem_powerset.mpr (Finset.Subset.refl S)
  have hsplit (d : Finset ι → ℝ) :
      (∑ T ∈ S.powerset, d T * m₀ (S \ T)) =
        d S + ∑ T ∈ S.powerset.erase S, d T * m₀ (S \ T) := by
    calc
      _ = ∑ T ∈ insert S (S.powerset.erase S), d T * m₀ (S \ T) := by
        rw [Finset.insert_erase hmem]
      _ = _ := by
        rw [Finset.sum_insert (Finset.notMem_erase _ _)]
        simp only [Finset.sdiff_self, hm, mul_one]
  have hc := hS S (Finset.Subset.refl S)
  have hc' := hS' S (Finset.Subset.refl S)
  rw [hsplit c] at hc
  rw [hsplit c'] at hc'
  rw [hrest] at hc
  exact add_right_cancel (hc.trans hc'.symm)

end IsingMag
