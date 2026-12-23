-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PairingSum

/-!
# Comparison of sums over partial pairings

* `pairingSum_le_mul`: for the union of two groups whose cross weights are at most `A`, the sum over the
  partial pairings is at most a constant times the product of the sums of the two groups.
* `mul_pairingSum_le`: the product of the sums of two disjoint sets of indices is at most a constant
  times the sum of their union.
* `prod_pairingSum_le`: the same for the blocks of a partition.
-/

@[expose] public section

open Finset

namespace IsingMag

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem apply_mem_of_mem {I : Finset ι} {π : Equiv.Perm ι} (hπ : π ∈ partialPairings I) {j : ι}
    (hj : j ∈ I) : π j ∈ I := by
  have h := mem_partialPairings.mp hπ
  by_contra hk
  have h1 := h.2 _ hk
  rw [h.1] at h1
  exact hk (h1 ▸ hj)

/-! ### Two groups with bounded cross weights -/

section Restrict

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- A partial pairing of a set `U` restricts to the part `I` of `U`: the pairs inside `I` are kept, and
the members of `I` that are paired with other indices become single. -/
theorem exists_restrict_pairing (e : ι ↪o κ) {P : κ → κ → ℝ} (hP : ∀ j k, 0 ≤ P j k) {A : ℝ}
    (hA : 1 ≤ A) (I : Finset ι) {U : Finset κ}
    (hcross : ∀ j ∈ I, ∀ u ∈ U, (∀ k ∈ I, e k ≠ u) → P (e j) u ≤ A) {π : Equiv.Perm κ}
    (hπ : π ∈ partialPairings U) :
    ∃ ρ ∈ partialPairings I, ∀ j ∈ I, pairingFactor P (fun _ => 1) π (e j)
      ≤ A * pairingFactor (fun j k => P (e j) (e k)) (fun _ => 1) ρ j := by
  classical
  have hinv := (mem_partialPairings.mp hπ).1
  let p : ι → ι → Prop := fun j k => j ∈ I ∧ k ∈ I ∧ π (e j) = e k
  have hsymm : ∀ j k, p j k → p k j := fun j k h => ⟨h.2.1, h.1, by rw [← h.2.2, hinv]⟩
  let f : ι → ι := fun j => if h : ∃ k, p j k then h.choose else j
  have hf1 : ∀ j k, p j k → f j = k := fun j k h => by
    have h1 : ∃ k, p j k := ⟨k, h⟩
    have h2 : f j = h1.choose := dif_pos h1
    rw [h2]
    exact e.injective (h1.choose_spec.2.2.symm.trans h.2.2)
  have hf2 : ∀ j, (¬ ∃ k, p j k) → f j = j := fun j h => dif_neg h
  have hinvol : Function.Involutive f := fun j => by
    by_cases h : ∃ k, p j k
    · obtain ⟨k, hk⟩ := h
      rw [hf1 j k hk, hf1 k j (hsymm j k hk)]
    · rw [hf2 j h, hf2 j h]
  let ρ : Equiv.Perm ι := Function.Involutive.toPerm f hinvol
  have hval : ∀ j, ρ j = f j := fun j => rfl
  refine ⟨ρ, mem_partialPairings.mpr ⟨hinvol, fun j hj => hf2 j ?_⟩, fun j hj => ?_⟩
  · rintro ⟨k, hk⟩
    exact hj hk.1
  by_cases hfix : π (e j) = e j
  · have h1 : f j = j := hf1 j j ⟨hj, hj, hfix⟩
    rw [pairingFactor, if_pos hfix, pairingFactor, hval, if_pos h1, mul_one]
    exact hA
  by_cases h : ∃ k, p j k
  · obtain ⟨k, hk⟩ := h
    have h1 : f j = k := hf1 j k hk
    have hkj : k ≠ j := fun h' => hfix (by rw [hk.2.2, h'])
    have hek : e k ≠ e j := fun h' => hkj (e.injective h')
    rw [pairingFactor, pairingFactor, hval, h1, hk.2.2, if_neg hek, if_neg hkj]
    simp only [e.lt_iff_lt]
    split_ifs
    · exact le_mul_of_one_le_left (hP _ _) hA
    · rw [mul_one]; exact hA
  · have h1 : f j = j := hf2 j h
    rw [pairingFactor, if_neg hfix, pairingFactor, hval, if_pos h1, mul_one]
    split_ifs
    · have hU : π (e j) ∈ U := by
        by_contra hU
        have h3 := (mem_partialPairings.mp hπ).2 _ hU
        rw [hinv] at h3
        exact hfix h3.symm
      exact hcross j hj _ hU fun k hk h' => h ⟨k, hj, hk, h'.symm⟩
    · exact hA

/-- The sum over the partial pairings of the union of two groups whose cross weights are at most
`A`. -/
theorem pairingSum_le_mul (e₁ e₂ : ι ↪o κ) {P : κ → κ → ℝ} (hP : ∀ j k, 0 ≤ P j k) {A : ℝ}
    (hA : 1 ≤ A) (I J : Finset ι) (hd : ∀ j k, e₁ j ≠ e₂ k)
    (h12 : ∀ j ∈ I, ∀ k ∈ J, P (e₁ j) (e₂ k) ≤ A) (h21 : ∀ j ∈ I, ∀ k ∈ J, P (e₂ k) (e₁ j) ≤ A) :
    pairingSum P (fun _ => 1) (I.map e₁.toEmbedding ∪ J.map e₂.toEmbedding)
      ≤ (Fintype.card κ).factorial * (A ^ I.card * A ^ J.card)
        * (pairingSum (fun j k => P (e₁ j) (e₁ k)) (fun _ => 1) I
          * pairingSum (fun j k => P (e₂ j) (e₂ k)) (fun _ => 1) J) := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  set U := I.map e₁.toEmbedding ∪ J.map e₂.toEmbedding with hU
  set W₁ := pairingSum (fun j k => P (e₁ j) (e₁ k)) (fun _ => 1) I with hW₁
  set W₂ := pairingSum (fun j k => P (e₂ j) (e₂ k)) (fun _ => 1) J with hW₂
  have hW₁0 : 0 ≤ W₁ := pairingSum_nonneg (fun _ _ => hP _ _) (fun _ => zero_le_one) I
  have hW₂0 : 0 ≤ W₂ := pairingSum_nonneg (fun _ _ => hP _ _) (fun _ => zero_le_one) J
  have hdisj : Disjoint (I.map e₁.toEmbedding) (J.map e₂.toEmbedding) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨k, -, hk⟩ := Finset.mem_map.mp hu'
    exact hd j k hk.symm
  have hcross₁ : ∀ j ∈ I, ∀ u ∈ U, (∀ k ∈ I, e₁ k ≠ u) → P (e₁ j) u ≤ A := fun j hj u hu hne => by
    rcases mem_union.mp hu with h | h
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp h
      exact absurd rfl (hne k hk)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp h
      exact h12 j hj k hk
  have hcross₂ : ∀ j ∈ J, ∀ u ∈ U, (∀ k ∈ J, e₂ k ≠ u) → P (e₂ j) u ≤ A := fun j hj u hu hne => by
    rcases mem_union.mp hu with h | h
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp h
      exact h21 k hk j hj
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp h
      exact absurd rfl (hne k hk)
  -- one group
  have hgroup : ∀ (e : ι ↪o κ) (L : Finset ι),
      (∀ j ∈ L, ∀ u ∈ U, (∀ k ∈ L, e k ≠ u) → P (e j) u ≤ A) → ∀ π ∈ partialPairings U,
        ∏ j ∈ L, pairingFactor P (fun _ => 1) π (e j)
          ≤ A ^ L.card * pairingSum (fun j k => P (e j) (e k)) (fun _ => 1) L := by
    intro e L hcross π hπ
    obtain ⟨ρ, hρ, hle⟩ := exists_restrict_pairing e hP hA L hcross hπ
    refine (Finset.prod_le_prod₀
      (fun j _ => pairingFactor_nonneg hP (fun _ => zero_le_one) π _) hle).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hA0 _)
    exact Finset.single_le_sum
      (f := fun ρ => ∏ j ∈ L, pairingFactor (fun j k => P (e j) (e k)) (fun _ => 1) ρ j)
      (fun ρ _ => Finset.prod_nonneg fun j _ =>
        pairingFactor_nonneg (fun _ _ => hP _ _) (fun _ => zero_le_one) ρ j) hρ
  have hterm : ∀ π ∈ partialPairings U, ∏ u ∈ U, pairingFactor P (fun _ => 1) π u
      ≤ A ^ I.card * W₁ * (A ^ J.card * W₂) := fun π hπ => by
    rw [hU, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
    exact mul_le_mul (hgroup e₁ I hcross₁ π hπ) (hgroup e₂ J hcross₂ π hπ)
      (Finset.prod_nonneg fun j _ => pairingFactor_nonneg hP (fun _ => zero_le_one) π _)
      (mul_nonneg (pow_nonneg hA0 _) hW₁0)
  rw [pairingSum]
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  have hcard : ((partialPairings U).card : ℝ) ≤ (Fintype.card κ).factorial := by
    rw [← Fintype.card_perm]
    exact_mod_cast Finset.card_filter_le _ _
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_of_eq ?_)
  ring

end Restrict

/-! ### Disjoint unions -/

/-- The product of the sums over the partial pairings of two disjoint sets. -/
theorem mul_pairingSum_le {P : ι → ι → ℝ} (hP : ∀ j k, 0 ≤ P j k) {I J : Finset ι}
    (hd : Disjoint I J) :
    pairingSum P (fun _ => 1) I * pairingSum P (fun _ => 1) J
      ≤ ((Fintype.card ι).factorial : ℝ) ^ 2 * pairingSum P (fun _ => 1) (I ∪ J) := by
  set W := pairingSum P (fun _ => 1) (I ∪ J) with hW
  have hW0 : 0 ≤ W := pairingSum_nonneg hP (fun _ => zero_le_one) _
  have hterm : ∀ π ∈ partialPairings I, ∀ ρ ∈ partialPairings J,
      (∏ j ∈ I, pairingFactor P (fun _ => 1) π j) * ∏ j ∈ J, pairingFactor P (fun _ => 1) ρ j
        ≤ W := by
    intro π hπ ρ hρ
    have h1 := mem_partialPairings.mp hπ
    have h2 := mem_partialPairings.mp hρ
    have hvI : ∀ j ∈ I, (π * ρ) j = π j := fun j hj => by
      rw [Equiv.Perm.mul_apply, h2.2 j (Finset.disjoint_left.mp hd hj)]
    have hvJ : ∀ j ∈ J, (π * ρ) j = ρ j := fun j hj => by
      rw [Equiv.Perm.mul_apply]
      exact h1.2 _ (Finset.disjoint_right.mp hd (apply_mem_of_mem hρ hj))
    have hvn : ∀ j, j ∉ I ∪ J → (π * ρ) j = j := fun j hj => by
      rw [mem_union, not_or] at hj
      rw [Equiv.Perm.mul_apply, h2.2 j hj.2, h1.2 j hj.1]
    have hmem : π * ρ ∈ partialPairings (I ∪ J) := by
      refine mem_partialPairings.mpr ⟨fun j => ?_, hvn⟩
      by_cases hj : j ∈ I
      · rw [hvI j hj, hvI _ (apply_mem_of_mem hπ hj), h1.1]
      by_cases hj' : j ∈ J
      · rw [hvJ j hj', hvJ _ (apply_mem_of_mem hρ hj'), h2.1]
      · have h3 := hvn j (by simp [hj, hj'])
        rw [h3, h3]
    have hfac : ∀ (τ : Equiv.Perm ι) j, (π * ρ) j = τ j →
        pairingFactor P (fun _ => 1) (π * ρ) j = pairingFactor P (fun _ => 1) τ j :=
      fun τ j h => by rw [pairingFactor, pairingFactor, h]
    have hprod : (∏ j ∈ I, pairingFactor P (fun _ => 1) π j)
        * ∏ j ∈ J, pairingFactor P (fun _ => 1) ρ j
          = ∏ j ∈ I ∪ J, pairingFactor P (fun _ => 1) (π * ρ) j := by
      rw [Finset.prod_union hd]
      congr 1
      · exact Finset.prod_congr rfl fun j hj => (hfac π j (hvI j hj)).symm
      · exact Finset.prod_congr rfl fun j hj => (hfac ρ j (hvJ j hj)).symm
    rw [hprod]
    exact Finset.single_le_sum
      (f := fun τ => ∏ j ∈ I ∪ J, pairingFactor P (fun _ => 1) τ j)
      (fun τ _ => Finset.prod_nonneg fun j _ =>
        pairingFactor_nonneg hP (fun _ => zero_le_one) τ j) hmem
  have hcard : ∀ L : Finset ι, ((partialPairings L).card : ℝ) ≤ (Fintype.card ι).factorial :=
    fun L => by
      rw [← Fintype.card_perm]
      exact_mod_cast Finset.card_filter_le _ _
  rw [pairingSum, pairingSum, Finset.sum_mul_sum]
  calc _ ≤ ∑ _π ∈ partialPairings I, ∑ _ρ ∈ partialPairings J, W :=
        Finset.sum_le_sum fun π hπ => Finset.sum_le_sum fun ρ hρ => hterm π hπ ρ hρ
    _ = (partialPairings I).card * ((partialPairings J).card * W) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card ι).factorial * ((Fintype.card ι).factorial * W) := by
        have h1 := hcard I
        have h2 := hcard J
        gcongr
    _ = _ := by ring

/-- The product of the sums over the partial pairings of the blocks of a partition. -/
theorem prod_pairingSum_le {P : ι → ι → ℝ} (hP : ∀ j k, 0 ≤ P j k) {s : Finset ι}
    (π : Finpartition s) :
    ∏ B ∈ π.parts, pairingSum P (fun _ => 1) B
      ≤ (((Fintype.card ι).factorial : ℝ) ^ 2) ^ s.card * pairingSum P (fun _ => 1) s := by
  have hK : (1 : ℝ) ≤ ((Fintype.card ι).factorial : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
  have key : ∀ T : Finset (Finset ι), (T : Set (Finset ι)).PairwiseDisjoint id →
      ∏ B ∈ T, pairingSum P (fun _ => 1) B
        ≤ (((Fintype.card ι).factorial : ℝ) ^ 2) ^ T.card * pairingSum P (fun _ => 1) (T.sup id) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp [pairingSum_empty]
    | insert B T hB ih =>
      intro hdisj
      rw [coe_insert] at hdisj
      have h1 := ih (hdisj.subset (Set.subset_insert _ _))
      have h2 : Disjoint B (T.sup id) := Finset.disjoint_sup_right.mpr fun D hD =>
        hdisj (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hD) fun h => hB (h ▸ hD)
      have hB0 : 0 ≤ pairingSum P (fun _ => 1) B := pairingSum_nonneg hP (fun _ => zero_le_one) B
      rw [prod_insert hB, card_insert_of_notMem hB, sup_insert, id]
      calc pairingSum P (fun _ => 1) B * ∏ D ∈ T, pairingSum P (fun _ => 1) D
          ≤ pairingSum P (fun _ => 1) B * ((((Fintype.card ι).factorial : ℝ) ^ 2) ^ T.card
              * pairingSum P (fun _ => 1) (T.sup id)) := mul_le_mul_of_nonneg_left h1 hB0
        _ = (((Fintype.card ι).factorial : ℝ) ^ 2) ^ T.card
              * (pairingSum P (fun _ => 1) B * pairingSum P (fun _ => 1) (T.sup id)) := by ring
        _ ≤ (((Fintype.card ι).factorial : ℝ) ^ 2) ^ T.card
              * (((Fintype.card ι).factorial : ℝ) ^ 2
                * pairingSum P (fun _ => 1) (B ∪ T.sup id)) :=
            mul_le_mul_of_nonneg_left (mul_pairingSum_le hP h2) (by positivity)
        _ = _ := by rw [pow_succ]; simp only [Finset.sup_eq_union]; ring
  have h := key π.parts π.disjoint
  rw [π.sup_parts] at h
  refine h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK π.card_parts_le_card)
    (pairingSum_nonneg hP (fun _ => zero_le_one) s))

end IsingMag
