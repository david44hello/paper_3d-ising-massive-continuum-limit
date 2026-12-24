-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Sums over partial pairings

A partial pairing of a finite set `I` of indices is a permutation `π` with `π ∘ π = id` that moves only
members of `I`: the pairs are `{j, π j}` with `π j ≠ j`, the fixed points stay single.  `pairingSum P m I`
is the sum over all partial pairings of the products of `P j (π j)` over the pairs and of `m j` over the
single members.  A function `S` of finite sets with `S ∅ ≤ 1` that satisfies the pairing inequality is
bounded by it.
-/

@[expose] public section

open Finset

namespace IsingMag

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The partial pairings of `I`. -/
def partialPairings (I : Finset ι) : Finset (Equiv.Perm ι) :=
  Finset.univ.filter fun π => (∀ j, π (π j) = j) ∧ ∀ j, j ∉ I → π j = j

theorem mem_partialPairings {I : Finset ι} {π : Equiv.Perm ι} :
    π ∈ partialPairings I ↔ (∀ j, π (π j) = j) ∧ ∀ j, j ∉ I → π j = j := by
  simp [partialPairings]

/-- The factor of the index `j` in the product that belongs to the partial pairing `π`.  Every pair is
counted at its smaller member. -/
noncomputable def pairingFactor (P : ι → ι → ℝ) (m : ι → ℝ) (π : Equiv.Perm ι) (j : ι) : ℝ :=
  if π j = j then m j else if j < π j then P j (π j) else 1

/-- The sum over the partial pairings of `I`. -/
noncomputable def pairingSum (P : ι → ι → ℝ) (m : ι → ℝ) (I : Finset ι) : ℝ :=
  ∑ π ∈ partialPairings I, ∏ j ∈ I, pairingFactor P m π j

omit [Fintype ι] in
theorem pairingFactor_nonneg {P : ι → ι → ℝ} {m : ι → ℝ} (hP : ∀ j k, 0 ≤ P j k)
    (hm : ∀ j, 0 ≤ m j) (π : Equiv.Perm ι) (j : ι) : 0 ≤ pairingFactor P m π j := by
  rw [pairingFactor]
  split_ifs
  exacts [hm j, hP _ _, zero_le_one]

theorem pairingSum_nonneg {P : ι → ι → ℝ} {m : ι → ℝ} (hP : ∀ j k, 0 ≤ P j k)
    (hm : ∀ j, 0 ≤ m j) (I : Finset ι) : 0 ≤ pairingSum P m I :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => pairingFactor_nonneg hP hm _ _

theorem pairingSum_mono {P P' : ι → ι → ℝ} {m m' : ι → ℝ} (hP : ∀ j k, 0 ≤ P j k)
    (hm : ∀ j, 0 ≤ m j) (hPP : ∀ j k, j ≠ k → P j k ≤ P' j k) (hmm : ∀ j, m j ≤ m' j)
    (I : Finset ι) : pairingSum P m I ≤ pairingSum P' m' I := by
  refine Finset.sum_le_sum fun π _ => Finset.prod_le_prod₀
    (fun j _ => pairingFactor_nonneg hP hm π j) fun j _ => ?_
  rw [pairingFactor, pairingFactor]
  split_ifs with h1 h2
  exacts [hmm j, hPP _ _ (Ne.symm h1), le_rfl]

theorem pairingSum_empty (P : ι → ι → ℝ) (m : ι → ℝ) : pairingSum P m ∅ = 1 := by
  have h : partialPairings (∅ : Finset ι) = {1} := by
    ext π
    rw [mem_partialPairings, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩
      exact Equiv.ext fun j => h j (Finset.notMem_empty j)
    · rintro rfl
      exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  rw [pairingSum, h, Finset.sum_singleton, Finset.prod_empty]

/-- The partial pairings that leave `i` single, and those that pair `i` with `k`, are different partial
pairings of `I`. -/
theorem pairingSum_step {P : ι → ι → ℝ} {m : ι → ℝ} (hP : ∀ j k, 0 ≤ P j k) (hm : ∀ j, 0 ≤ m j)
    (hsymm : ∀ j k, P j k = P k j) {I : Finset ι} {i : ι} (hi : i ∈ I) :
    m i * pairingSum P m (I.erase i)
        + ∑ k ∈ I.erase i, P i k * pairingSum P m ((I.erase i).erase k) ≤ pairingSum P m I := by
  classical
  let F : Equiv.Perm ι → ℝ := fun π => ∏ j ∈ I, pairingFactor P m π j
  have hF : ∀ π, 0 ≤ F π := fun π => Finset.prod_nonneg fun j _ => pairingFactor_nonneg hP hm π j
  -- the part of the partial pairings with a given partner of `i`
  have hfiber : pairingSum P m I
      = ∑ k, ∑ π ∈ (partialPairings I).filter (fun π => π i = k), F π :=
    (Finset.sum_fiberwise _ _ _).symm
  have hself : m i * pairingSum P m (I.erase i)
      ≤ ∑ π ∈ (partialPairings I).filter (fun π => π i = i), F π := by
    rw [pairingSum, Finset.mul_sum]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (s := partialPairings (I.erase i)) ?_ fun π _ _ => hF π)
    · refine Finset.sum_congr rfl fun π hπ => ?_
      have hii : π i = i := (mem_partialPairings.mp hπ).2 i (Finset.notMem_erase i I)
      change _ = ∏ j ∈ I, pairingFactor P m π j
      rw [← Finset.mul_prod_erase I _ hi, pairingFactor, if_pos hii]
    · intro π hπ
      have h := mem_partialPairings.mp hπ
      exact Finset.mem_filter.mpr ⟨mem_partialPairings.mpr
        ⟨h.1, fun j hj => h.2 j fun hj' => hj (Finset.mem_of_mem_erase hj')⟩,
        h.2 i (Finset.notMem_erase i I)⟩
  have hother : ∀ k ∈ I.erase i, P i k * pairingSum P m ((I.erase i).erase k)
      ≤ ∑ π ∈ (partialPairings I).filter (fun π => π i = k), F π := by
    intro k hk
    obtain ⟨hki, hkI⟩ := Finset.mem_erase.mp hk
    -- the values of `swap i k * π` for a partial pairing `π` without `i` and `k`
    have hval : ∀ π ∈ partialPairings ((I.erase i).erase k),
        (Equiv.swap i k * π) i = k ∧ (Equiv.swap i k * π) k = i ∧
          ∀ j, j ≠ i → j ≠ k → (Equiv.swap i k * π) j = π j := by
      intro π hπ
      have h := mem_partialPairings.mp hπ
      have h1 : π i = i := h.2 i (by simp)
      have h2 : π k = k := h.2 k (by simp)
      refine ⟨by rw [Equiv.Perm.mul_apply, h1, Equiv.swap_apply_left],
        by rw [Equiv.Perm.mul_apply, h2, Equiv.swap_apply_right], fun j hji hjk => ?_⟩
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
      · exact fun h' => hji (π.injective (h'.trans h1.symm))
      · exact fun h' => hjk (π.injective (h'.trans h2.symm))
    rw [pairingSum, Finset.mul_sum]
    have hinj : Set.InjOn (fun π => Equiv.swap i k * π)
        (partialPairings ((I.erase i).erase k) : Set (Equiv.Perm ι)) :=
      fun π _ ρ _ h => mul_left_cancel h
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (s := (partialPairings ((I.erase i).erase k)).image fun π => Equiv.swap i k * π) ?_
      fun π _ _ => hF π)
    · rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun π hπ => ?_
      obtain ⟨h1, h2, h3⟩ := hval π hπ
      change _ = ∏ j ∈ I, pairingFactor P m (Equiv.swap i k * π) j
      rw [← Finset.mul_prod_erase I _ hi, ← Finset.mul_prod_erase (I.erase i) _ hk, ← mul_assoc]
      congr 1
      · rw [pairingFactor, pairingFactor, h1, h2, if_neg hki, if_neg (Ne.symm hki)]
        rcases lt_or_gt_of_ne hki with hlt | hlt
        · rw [if_neg (not_lt.mpr hlt.le), if_pos hlt, one_mul, hsymm]
        · rw [if_pos hlt, if_neg (not_lt.mpr hlt.le), mul_one]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
        rw [pairingFactor, pairingFactor, h3 j hji hjk]
    · intro ρ hρ
      obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hρ
      obtain ⟨h1, h2, h3⟩ := hval π hπ
      have h := mem_partialPairings.mp hπ
      refine Finset.mem_filter.mpr ⟨mem_partialPairings.mpr ⟨fun j => ?_, fun j hj => ?_⟩, h1⟩
      · by_cases hji : j = i
        · subst hji; rw [h1, h2]
        · by_cases hjk : j = k
          · subst hjk; rw [h2, h1]
          · have hi' : π i = i := h.2 i (by simp)
            have hk' : π k = k := h.2 k (by simp)
            rw [h3 j hji hjk, h3 (π j) (fun h' => hji (π.injective (h'.trans hi'.symm)))
              (fun h' => hjk (π.injective (h'.trans hk'.symm))), h.1]
      · have hji : j ≠ i := fun h' => hj (h' ▸ hi)
        have hjk : j ≠ k := fun h' => hj (h' ▸ hkI)
        rw [h3 j hji hjk]
        exact h.2 j fun h' => hj (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h'))
  rw [hfiber, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  refine add_le_add hself ((Finset.sum_le_sum hother).trans ?_)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset_erase i (Finset.subset_univ I))
    fun k _ _ => Finset.sum_nonneg fun π _ => hF π

/-- A function `S` of finite sets with `S ∅ ≤ 1` that satisfies the pairing inequality is at most the sum
over the partial pairings. -/
theorem le_pairingSum {P : ι → ι → ℝ} {m : ι → ℝ} (hP : ∀ j k, 0 ≤ P j k) (hm : ∀ j, 0 ≤ m j)
    (hsymm : ∀ j k, P j k = P k j) (S : Finset ι → ℝ) (h0 : S ∅ ≤ 1)
    (hstep : ∀ I : Finset ι, ∀ i ∈ I, S I ≤ m i * S (I.erase i)
      + ∑ k ∈ I.erase i, P i k * S ((I.erase i).erase k)) (I : Finset ι) :
    S I ≤ pairingSum P m I := by
  induction I using Finset.strongInduction with
  | H I ih =>
  rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · rw [pairingSum_empty]; exact h0
  · refine (hstep I i hi).trans (le_trans (add_le_add ?_ ?_) (pairingSum_step hP hm hsymm hi))
    · exact mul_le_mul_of_nonneg_left (ih _ (Finset.erase_ssubset hi)) (hm i)
    · refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (ih _ ?_) (hP i k)
      exact (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hi)

end IsingMag
