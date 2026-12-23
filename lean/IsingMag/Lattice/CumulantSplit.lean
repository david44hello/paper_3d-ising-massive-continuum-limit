-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.CumulantDerivative

/-!
# Cumulants of two almost independent groups

* `cumulantOf_split`: if the moments factorize along a split `I ∪ J` of the index set into two nonempty
  groups, then the cumulant vanishes.
* `abs_cumulantOf_le`: a cumulant is at most a constant times the largest product of bounds for the
  moments of the blocks of a partition.
* `abs_cumulantOf_le_of_split`: if the moments factorize along the split up to a factor `ε`, then the
  cumulant is at most `ε` times such a bound.
-/

@[expose] public section

open Filter Topology Finset

namespace IsingMag

/-! ### The cumulant of two independent groups -/

/-- The cumulant vanishes if the moments factorize along a split into two nonempty groups. -/
theorem cumulantOf_split_aux (n : ℕ) : ∀ {κ : Type*} [DecidableEq κ] (I J : Finset κ),
    I.card = n + 1 → Disjoint I J → J.Nonempty → ∀ p q : Finset κ → ℝ, p ∅ = 1 → q ∅ = 1 →
      cumulantOf (fun B => p (B ∩ I) * q (B ∩ J)) (I ∪ J) = 0 := by
  induction n with
  | zero =>
    intro κ _ I J hI hd hJ p q hp hq
    obtain ⟨a, rfl⟩ := card_eq_one.mp hI
    have haJ : a ∉ J := disjoint_singleton_left.mp hd
    let e : {x : κ // x ≠ a} ↪ κ := Function.Embedding.subtype _
    have ha : ∀ i, e i ≠ a := fun i => i.2
    have hmap : (J.subtype (· ≠ a)).map e = J :=
      subtype_map_of_mem fun x hx h => haJ (h ▸ hx)
    have hs : (J.subtype (· ≠ a)).Nonempty := by
      rw [← Finset.map_nonempty (f := e), hmap]; exact hJ
    have hU : ({a} ∪ J : Finset κ) = insert a ((J.subtype (· ≠ a)).map e) := by
      rw [hmap]; rfl
    rw [hU, cumulantOf_insert ha hs]
    refine Finset.sum_eq_zero fun π _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun B _ => ?_)
    refine mul_eq_zero_of_right _ ?_
    have hB : a ∉ B.map e := fun h => by
      obtain ⟨i, -, hi⟩ := Finset.mem_map.mp h
      exact ha i hi
    rw [insert_inter_of_mem (mem_singleton_self a), insert_inter_of_notMem haJ,
      inter_singleton_of_notMem hB, singleton_inter_of_notMem haJ, inter_self, hp, hq,
      insert_empty_eq]
    ring
  | succ n ih =>
    intro κ _ I J hI hd hJ p q hp hq
    obtain ⟨a, haI⟩ : I.Nonempty := card_pos.mp (by omega)
    have haJ : a ∉ J := Finset.disjoint_left.mp hd haI
    let e : {x : κ // x ≠ a} ↪ κ := Function.Embedding.subtype _
    have ha : ∀ i, e i ≠ a := fun i => i.2
    set I' := (I.erase a).subtype (· ≠ a) with hI'
    set J' := J.subtype (· ≠ a) with hJ'
    have hmapI : I'.map e = I.erase a := subtype_map_of_mem fun x hx => ne_of_mem_erase hx
    have hmapJ : J'.map e = J := subtype_map_of_mem fun x hx h => haJ (h ▸ hx)
    have hcard : I'.card = n + 1 := by
      rw [← Finset.card_map e, hmapI, card_erase_of_mem haI, hI]; omega
    have hJ'ne : J'.Nonempty := by
      rw [← Finset.map_nonempty (f := e), hmapJ]; exact hJ
    have hd' : Disjoint I' J' := by
      rw [← Finset.disjoint_map e, hmapI, hmapJ]
      exact hd.mono_left (erase_subset _ _)
    have hU : I ∪ J = insert a ((I' ∪ J').map e) := by
      rw [Finset.map_union, hmapI, hmapJ, ← insert_union, insert_erase haI]
    have hnot : ∀ B : Finset {x : κ // x ≠ a}, a ∉ B.map e := fun B h => by
      obtain ⟨i, -, hi⟩ := Finset.mem_map.mp h
      exact ha i hi
    have hBI : ∀ B : Finset {x : κ // x ≠ a}, B.map e ∩ I = (B ∩ I').map e := fun B => by
      rw [Finset.map_inter, hmapI, ← erase_inter_comm, erase_eq_of_notMem (hnot B)]
    have hBJ : ∀ B : Finset {x : κ // x ≠ a}, B.map e ∩ J = (B ∩ J').map e := fun B => by
      rw [Finset.map_inter, hmapJ]
    -- the moments of the first group move along a line
    let r : ℝ → Finset {x : κ // x ≠ a} → ℝ := fun t A =>
      p (A.map e) + t * (p (insert a (A.map e)) - p (A.map e) * p {a})
    let q' : Finset {x : κ // x ≠ a} → ℝ := fun A => q (A.map e)
    have hzero : ∀ t, cumulantOf (fun B => r t (B ∩ I') * q' (B ∩ J')) (I' ∪ J') = 0 := fun t =>
      ih I' J' hcard hd' hJ'ne (r t) q' (by simp [r, hp]) (by simp [q', hq])
    have hdiff : ∀ B : Finset {x : κ // x ≠ a},
        p (insert a (B.map e) ∩ I) * q (insert a (B.map e) ∩ J)
          - r 0 (B ∩ I') * q' (B ∩ J') * (p ({a} ∩ I) * q ({a} ∩ J))
        = (p (insert a ((B ∩ I').map e)) - p ((B ∩ I').map e) * p {a}) * q ((B ∩ J').map e) :=
      fun B => by
        rw [insert_inter_of_mem haI, insert_inter_of_notMem haJ, hBI, hBJ,
          singleton_inter_of_mem haI, singleton_inter_of_notMem haJ, hq]
        simp only [r, q']
        ring
    have key := (hasDerivAt_cumulantOf (e := e) (a := a) ha (s := I' ∪ J')
      (hJ'ne.mono subset_union_right) (Y := Unit)
      (m := fun t B => r t (B ∩ I') * q' (B ∩ J')) (t := 0)
      (M := fun _ B => p (B ∩ I) * q (B ∩ J))
      (fun _ B => by simp only [hBI, hBJ, r, q']; ring)
      (fun B => Summable.of_finite)
      (fun B => by
        rw [tsum_fintype, Fintype.sum_unique, hdiff]
        have h1 : HasDerivAt (fun t : ℝ => r t (B ∩ I'))
            (p (insert a ((B ∩ I').map e)) - p ((B ∩ I').map e) * p {a}) 0 := by
          exact (((hasDerivAt_id (0 : ℝ)).mul_const
            (p (insert a ((B ∩ I').map e)) - p ((B ∩ I').map e) * p {a})).const_add
              (p ((B ∩ I').map e))).congr_deriv (one_mul _)
        exact h1.mul_const _)).2
    rw [tsum_fintype, Fintype.sum_unique, ← hU] at key
    simp only [hzero] at key
    exact key.unique (hasDerivAt_const _ _)

theorem cumulantOf_split {κ : Type*} [DecidableEq κ] {I J : Finset κ} (hd : Disjoint I J)
    (hI : I.Nonempty) (hJ : J.Nonempty) {p q : Finset κ → ℝ} (hp : p ∅ = 1) (hq : q ∅ = 1) :
    cumulantOf (fun B => p (B ∩ I) * q (B ∩ J)) (I ∪ J) = 0 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (card_pos.mpr hI)
  exact cumulantOf_split_aux n I J hn hd hJ p q hp hq

/-! ### Bounds -/

/-- The constant in the bounds for cumulants: the sum over all partitions of the absolute value of the
coefficient times the number of blocks plus one. -/
noncomputable def cumulantConst {κ : Type*} [DecidableEq κ] (s : Finset κ) : ℝ :=
  ∑ π : Finpartition s, |cumulantCoeff π.parts.card| * (π.parts.card + 1)

theorem cumulantConst_nonneg {κ : Type*} [DecidableEq κ] (s : Finset κ) : 0 ≤ cumulantConst s :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- The difference of two products whose factors differ by at most `ε` times a common bound. -/
theorem abs_prod_sub_prod_le {κ : Type*} (T : Finset κ) {m m' w : κ → ℝ} {ε : ℝ}
    (hm : ∀ B ∈ T, |m B| ≤ w B) (hm' : ∀ B ∈ T, |m' B| ≤ w B)
    (hd : ∀ B ∈ T, |m B - m' B| ≤ ε * w B) :
    |∏ B ∈ T, m B - ∏ B ∈ T, m' B| ≤ T.card * ε * ∏ B ∈ T, w B := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert B T hB ih =>
    have hw : ∀ D ∈ insert B T, 0 ≤ w D := fun D hD => (abs_nonneg _).trans (hm D hD)
    have hBm := mem_insert_self B T
    have h1 := ih (fun D hD => hm D (mem_insert_of_mem hD)) (fun D hD => hm' D (mem_insert_of_mem hD))
      fun D hD => hd D (mem_insert_of_mem hD)
    have h2 : |∏ D ∈ T, m D| ≤ ∏ D ∈ T, w D := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun D hD => hm D (mem_insert_of_mem hD)
    rw [prod_insert hB, prod_insert hB, prod_insert hB, card_insert_of_notMem hB]
    have h3 : m B * ∏ D ∈ T, m D - m' B * ∏ D ∈ T, m' D
        = (m B - m' B) * ∏ D ∈ T, m D + m' B * (∏ D ∈ T, m D - ∏ D ∈ T, m' D) := by ring
    rw [h3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h4 : |m B - m' B| * |∏ D ∈ T, m D| ≤ ε * w B * ∏ D ∈ T, w D :=
      mul_le_mul (hd B hBm) h2 (abs_nonneg _) ((abs_nonneg _).trans (hd B hBm))
    have h5 : |m' B| * |∏ D ∈ T, m D - ∏ D ∈ T, m' D| ≤ w B * (T.card * ε * ∏ D ∈ T, w D) :=
      mul_le_mul (hm' B hBm) h1 (abs_nonneg _) (hw B hBm)
    push_cast
    linarith

section Bounds

variable {κ : Type*} [DecidableEq κ] {s : Finset κ} {m m' w : Finset κ → ℝ} {P : ℝ}

/-- A cumulant is bounded by the products of bounds for the moments of the blocks. -/
theorem abs_cumulantOf_le (hm : ∀ B, B ⊆ s → |m B| ≤ w B) (hP0 : 0 ≤ P)
    (hP : ∀ π : Finpartition s, ∏ B ∈ π.parts, w B ≤ P) :
    |cumulantOf m s| ≤ cumulantConst s * P := by
  rw [cumulantOf, cumulantConst, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : |∏ B ∈ π.parts, m B| ≤ P := by
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun B hB => hm B (π.le hB)).trans (hP π)
  have h2 : 0 ≤ (π.parts.card : ℝ) * P := mul_nonneg (Nat.cast_nonneg _) hP0
  linarith

/-- If the moments factorize along a split into two nonempty groups up to the factor `ε`, then the
cumulant is at most `ε` times the products of the bounds for the moments. -/
theorem abs_cumulantOf_le_of_split {I J : Finset κ} (hd : Disjoint I J) (hI : I.Nonempty)
    (hJ : J.Nonempty) (hs : I ∪ J = s) (h0 : m ∅ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hm : ∀ B, B ⊆ s → |m B| ≤ w B) (hm' : ∀ B, B ⊆ s → |m (B ∩ I) * m (B ∩ J)| ≤ w B)
    (hdiff : ∀ B, B ⊆ s → |m B - m (B ∩ I) * m (B ∩ J)| ≤ ε * w B)
    (hP0 : 0 ≤ P) (hP : ∀ π : Finpartition s, ∏ B ∈ π.parts, w B ≤ P) :
    |cumulantOf m s| ≤ cumulantConst s * (ε * P) := by
  have hzero : cumulantOf (fun B => m (B ∩ I) * m (B ∩ J)) s = 0 := by
    rw [← hs]; exact cumulantOf_split hd hI hJ h0 h0
  rw [← sub_zero (cumulantOf m s), ← hzero, cumulantOf, cumulantOf, ← Finset.sum_sub_distrib,
    cumulantConst, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
  rw [← mul_sub, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (abs_prod_sub_prod_le π.parts (fun B hB => hm B (π.le hB)) (fun B hB => hm' B (π.le hB))
    fun B hB => hdiff B (π.le hB)).trans ?_
  have h1 : (π.parts.card : ℝ) * ε * ∏ B ∈ π.parts, w B ≤ π.parts.card * ε * P :=
    mul_le_mul_of_nonneg_left (hP π) (by positivity)
  have h2 : 0 ≤ ε * P := mul_nonneg hε hP0
  linarith

end Bounds

end IsingMag
