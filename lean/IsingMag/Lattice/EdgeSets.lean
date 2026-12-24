-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Finite edge sets and one switch

A finite graph with vertices `V` and edges `E`, where the edge `e` joins `a e` and `b e`.  The boundary of
a set `A` of edges is the set of vertices of odd degree, as a function with values in `ZMod 2`.
`edgeSum x s` is the sum over all edge sets with boundary `s` of the products of the edge weights `x`.
The switch moves a path from one edge set to another.  For weights `x ≥ 0` it gives

`edgeSum x s * edgeSum x 0 ≤ ∑ k, edgeSum x (s + δ_i + δ_k) * edgeSum x (δ_i + δ_k)`

where `s i = 1`, and `k ≠ i` runs over the other vertices with `s k = 1`.
-/

@[expose] public section

open Finset

namespace IsingMag

section Edges

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- The boundary of a set of edges modulo two. -/
def edgeBoundary (a b : E → V) (A : Finset E) : V → ZMod 2 :=
  ∑ e ∈ A, (Pi.single (a e) 1 + Pi.single (b e) 1)

theorem add_self_zmod (f : V → ZMod 2) : f + f = 0 := by
  funext v
  exact CharTwo.add_self_eq_zero (f v)

theorem edgeBoundary_symmDiff (a b : E → V) (A B : Finset E) :
    edgeBoundary a b (symmDiff A B) = edgeBoundary a b A + edgeBoundary a b B := by
  have hA : edgeBoundary a b A = edgeBoundary a b (A \ B) + edgeBoundary a b (A ∩ B) := by
    rw [edgeBoundary, edgeBoundary, edgeBoundary, add_comm, Finset.sum_inter_add_sum_sdiff]
  have hB : edgeBoundary a b B = edgeBoundary a b (B \ A) + edgeBoundary a b (A ∩ B) := by
    rw [edgeBoundary, edgeBoundary, edgeBoundary, add_comm, Finset.inter_comm,
      Finset.sum_inter_add_sum_sdiff]
  have hD : edgeBoundary a b (symmDiff A B)
      = edgeBoundary a b (A \ B) + edgeBoundary a b (B \ A) := by
    rw [symmDiff_def, Finset.sup_eq_union, edgeBoundary,
      Finset.sum_union (disjoint_sdiff_sdiff : Disjoint (A \ B) (B \ A))]
    rfl
  rw [hD, hA, hB, add_add_add_comm, add_self_zmod, add_zero]

/-- An edge set that has odd degree at `i` contains a path from `i` to another vertex of odd degree. -/
theorem exists_path (a b : E → V) (D : Finset E) : ∀ i : V, edgeBoundary a b D i = 1 →
    ∃ k, k ≠ i ∧ edgeBoundary a b D k = 1 ∧
      ∃ P ⊆ D, edgeBoundary a b P = Pi.single i 1 + Pi.single k 1 := by
  induction D using Finset.strongInduction with
  | H D ih =>
  intro i hi
  -- an edge that has `i` as exactly one of its ends
  obtain ⟨e, heD, j, hji, hej⟩ : ∃ e ∈ D, ∃ j, j ≠ i ∧
      (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2) = Pi.single i 1 + Pi.single j 1 := by
    by_contra hcon
    push Not at hcon
    have hzero : edgeBoundary a b D i = 0 := by
      rw [edgeBoundary, Finset.sum_apply]
      refine Finset.sum_eq_zero fun e he => ?_
      by_cases h1 : a e = i
      · by_cases h2 : b e = i
        · rw [h1, h2, add_self_zmod]; rfl
        · exact absurd (by rw [h1]) (hcon e he (b e) h2)
      · by_cases h2 : b e = i
        · exact absurd (by rw [h2, add_comm]) (hcon e he (a e) h1)
        · rw [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm h1), Pi.single_eq_of_ne (Ne.symm h2),
            add_zero]
    rw [hzero] at hi
    exact zero_ne_one hi
  by_cases hj : edgeBoundary a b D j = 1
  · refine ⟨j, hji, hj, {e}, Finset.singleton_subset_iff.mpr heD, ?_⟩
    rw [edgeBoundary, Finset.sum_singleton, hej]
  · have hj0 : edgeBoundary a b D j = 0 := by
      have h01 : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
      exact h01 _ hj
    have hsplit : edgeBoundary a b D
        = (Pi.single i 1 + Pi.single j 1) + edgeBoundary a b (D.erase e) := by
      rw [edgeBoundary, ← Finset.add_sum_erase D _ heD, hej]
      rfl
    have hD' : edgeBoundary a b (D.erase e)
        = edgeBoundary a b D + (Pi.single i 1 + Pi.single j 1) := by
      rw [hsplit, add_right_comm, add_self_zmod, zero_add]
    have hj' : edgeBoundary a b (D.erase e) j = 1 := by
      rw [hD', Pi.add_apply, Pi.add_apply, hj0, Pi.single_eq_of_ne hji, Pi.single_eq_same]
      rfl
    have hi' : edgeBoundary a b (D.erase e) i = 0 := by
      rw [hD', Pi.add_apply, Pi.add_apply, hi, Pi.single_eq_same,
        Pi.single_eq_of_ne (Ne.symm hji)]
      decide
    obtain ⟨k, hkj, hk, P, hP, hPb⟩ := ih (D.erase e) (Finset.erase_ssubset heD) j hj'
    have hki : k ≠ i := by
      rintro rfl
      rw [hi'] at hk
      exact zero_ne_one hk
    refine ⟨k, hki, ?_, insert e P, Finset.insert_subset heD (hP.trans (Finset.erase_subset _ _)),
      ?_⟩
    · rw [hsplit, Pi.add_apply, hk, Pi.add_apply, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
      rfl
    · have he : e ∉ P := fun h => Finset.notMem_erase e D (hP h)
      rw [edgeBoundary, Finset.sum_insert he, hej]
      change _ + edgeBoundary a b P = _
      rw [hPb, add_assoc, ← add_assoc (Pi.single j 1), add_self_zmod, zero_add]

variable [Fintype E]

/-- The sum over the edge sets with boundary `s` of the products of the weights. -/
noncomputable def edgeSum [Fintype V] (a b : E → V) (x : E → ℝ) (s : V → ZMod 2) : ℝ :=
  ∑ A : Finset E with edgeBoundary a b A = s, ∏ e ∈ A, x e

omit [Fintype E] in
theorem prod_symmDiff_mul [Finite E] (x : E → ℝ) {A B P : Finset E} (hP : P ⊆ symmDiff A B) :
    (∏ e ∈ symmDiff A P, x e) * ∏ e ∈ symmDiff B P, x e = (∏ e ∈ A, x e) * ∏ e ∈ B, x e := by
  have := Fintype.ofFinite E
  have hprod : ∀ C : Finset E, ∏ e ∈ C, x e = ∏ e, if e ∈ C then x e else 1 := fun C => by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [hprod, hprod, hprod A, hprod B, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  have h := @hP e
  simp only [Finset.mem_symmDiff] at h ⊢
  by_cases h1 : e ∈ A <;> by_cases h2 : e ∈ B <;> by_cases h3 : e ∈ P <;> simp_all

/-- **The switch.** -/
theorem edgeSum_mul_le [Fintype V] (a b : E → V) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (s : V → ZMod 2) (i : V) (hi : s i = 1) :
    edgeSum a b x s * edgeSum a b x 0
      ≤ ∑ k : V with k ≠ i ∧ s k = 1,
          edgeSum a b x (s + (Pi.single i 1 + Pi.single k 1))
            * edgeSum a b x (Pi.single i 1 + Pi.single k 1) := by
  classical
  have hpath : ∀ D : Finset E, edgeBoundary a b D = s → ∃ (k : V) (P : Finset E),
      (k ≠ i ∧ s k = 1) ∧ P ⊆ D ∧ edgeBoundary a b P = Pi.single i 1 + Pi.single k 1 := by
    intro D hD
    obtain ⟨k, hk, hk1, P, hP, hPb⟩ := exists_path a b D i (by rw [hD, hi])
    exact ⟨k, P, ⟨hk, by rw [← hD, hk1]⟩, hP, hPb⟩
  have : Nonempty V := ⟨i⟩
  choose! k P hk hPD hPb using hpath
  -- both sides as sums over pairs and triples
  let S : Finset (Finset E × Finset E) :=
    (Finset.univ.filter fun A => edgeBoundary a b A = s) ×ˢ
      Finset.univ.filter fun B => edgeBoundary a b B = 0
  let T : Finset (V × (Finset E × Finset E)) :=
    Finset.univ.filter fun q => (q.1 ≠ i ∧ s q.1 = 1) ∧
      edgeBoundary a b q.2.1 = s + (Pi.single i 1 + Pi.single q.1 1) ∧
      edgeBoundary a b q.2.2 = Pi.single i 1 + Pi.single q.1 1
  let F : Finset E × Finset E → ℝ := fun p => (∏ e ∈ p.1, x e) * ∏ e ∈ p.2, x e
  have hF : ∀ p, 0 ≤ F p := fun p =>
    mul_nonneg (Finset.prod_nonneg fun e _ => hx e) (Finset.prod_nonneg fun e _ => hx e)
  have hleft : edgeSum a b x s * edgeSum a b x 0 = ∑ p ∈ S, F p := by
    rw [edgeSum, edgeSum, Finset.sum_mul_sum, ← Finset.sum_product']
  have hright : ∑ k : V with k ≠ i ∧ s k = 1,
      edgeSum a b x (s + (Pi.single i 1 + Pi.single k 1))
        * edgeSum a b x (Pi.single i 1 + Pi.single k 1) = ∑ q ∈ T, F q.2 := by
    have hTsum : ∑ q ∈ T, F q.2 = ∑ v : V with v ≠ i ∧ s v = 1,
        ∑ p : Finset E × Finset E with
          edgeBoundary a b p.1 = s + (Pi.single i 1 + Pi.single v 1) ∧
          edgeBoundary a b p.2 = Pi.single i 1 + Pi.single v 1, F p := by
      simp only [T, Finset.sum_filter, ← Finset.univ_product_univ (α := V), Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v ≠ i ∧ s v = 1
      · simp [hv.1, hv.2]
      · simp only [hv, false_and, if_false, Finset.sum_const_zero]
    rw [hTsum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [edgeSum, edgeSum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp
  let Φ : Finset E × Finset E → V × (Finset E × Finset E) := fun p =>
    (k (symmDiff p.1 p.2),
      (symmDiff p.1 (P (symmDiff p.1 p.2)), symmDiff p.2 (P (symmDiff p.1 p.2))))
  have hS : ∀ p ∈ S, edgeBoundary a b p.1 = s ∧ edgeBoundary a b p.2 = 0 := fun p hp => by
    simpa [S] using hp
  have hSD : ∀ p ∈ S, edgeBoundary a b (symmDiff p.1 p.2) = s := fun p hp => by
    rw [edgeBoundary_symmDiff, (hS p hp).1, (hS p hp).2, add_zero]
  have hΦT : ∀ p ∈ S, Φ p ∈ T := by
    intro p hp
    have hD := hSD p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk _ hD, ?_, ?_⟩
    · change edgeBoundary a b (symmDiff p.1 _) = _
      rw [edgeBoundary_symmDiff, (hS p hp).1, hPb _ hD]
    · change edgeBoundary a b (symmDiff p.2 _) = _
      rw [edgeBoundary_symmDiff, (hS p hp).2, hPb _ hD, zero_add]
  have hΦinj : Set.InjOn Φ (S : Set (Finset E × Finset E)) := by
    intro p _ q _ hpq
    have h1 : symmDiff p.1 (P (symmDiff p.1 p.2)) = symmDiff q.1 (P (symmDiff q.1 q.2)) :=
      congrArg (fun r => r.2.1) hpq
    have h2 : symmDiff p.2 (P (symmDiff p.1 p.2)) = symmDiff q.2 (P (symmDiff q.1 q.2)) :=
      congrArg (fun r => r.2.2) hpq
    have hsame : ∀ A B C : Finset E, symmDiff (symmDiff A C) (symmDiff B C) = symmDiff A B := by
      intro A B C
      rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, symmDiff_bot]
    have hD : symmDiff p.1 p.2 = symmDiff q.1 q.2 := by
      rw [← hsame p.1 p.2 (P (symmDiff p.1 p.2)), h1, h2, hsame]
    rw [hD] at h1 h2
    exact Prod.ext (symmDiff_left_injective _ h1) (symmDiff_left_injective _ h2)
  have hΦF : ∀ p ∈ S, F (Φ p).2 = F p := fun p hp =>
    prod_symmDiff_mul x (hPD _ (hSD p hp))
  rw [hleft, hright, ← Finset.sum_congr rfl hΦF, ← Finset.sum_image (f := fun q => F q.2) hΦinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.image_subset_iff.mpr hΦT) fun q _ _ => hF _

end Edges

end IsingMag
