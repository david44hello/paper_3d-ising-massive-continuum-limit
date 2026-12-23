-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.Complex.Basic
import IsingMag.Proofs.Finite

/-!
# The finite Lee–Yang theorem

We attach the two ends of one new edge at a time. Each attachment
is a single Asano contraction on a subset sum. A spin reversal then
excludes roots outside the disk.
-/

open Finset

namespace IsingMag

section FiniteLeeYang

variable {V : Type*} [Fintype V]

/-- Multivariate partition sum with arbitrary spin weights. A subset
records the vertices with negative spin. -/
private noncomputable def subsetSum (W : Finset V → ℂ) (z : V → ℂ) : ℂ :=
  ∑ A ∈ (univ : Finset V).powerset, (∏ i ∈ A, z i) * W A

private def diskStable (W : Finset V → ℂ) : Prop :=
  ∀ z : V → ℂ, (∀ i, ‖z i‖ < 1) → subsetSum W z ≠ 0

/-- With no edges the sites are independent, including the isolated ones. -/
private theorem empty_stable : diskStable (fun _ : Finset V => (1 : ℂ)) := by
  intro z hz
  simp only [subsetSum, mul_one, ← prod_one_add]
  apply prod_ne_zero_iff.mpr
  intro i _ he
  have h : z i = -1 := eq_neg_of_add_eq_zero_right he
  simpa [h] using hz i

variable [DecidableEq V]

/-- Contract a fresh variable into the field at vertex i. If the fresh
variable has coefficients C and D, a negative spin selects D and a
positive spin selects C. No division by a site field is needed. -/
private theorem attach_end (i : V) (C D : Finset V → ℂ)
    (h : ∀ v : ℂ, ‖v‖ < 1 → diskStable (fun A => C A + D A * v)) :
    diskStable (fun A => if i ∈ A then D A else C A) := by
  intro z hz
  let L := fun W : Finset V → ℂ => ∑ A ∈ (univ : Finset V).powerset,
    if i ∈ A then 0 else (∏ j ∈ A, z j) * W A
  let H := fun W : Finset V → ℂ => ∑ A ∈ (univ : Finset V).powerset,
    if i ∈ A then (∏ j ∈ A \ {i}, z j) * W A else 0
  have hquad (u v : ℂ) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
      L C + H C * u + L D * v + H D * u * v ≠ 0 := by
    have hz' : ∀ j, ‖Function.update z i u j‖ < 1 := by
      intro j
      rw [Function.update_apply]
      split
      · exact hu
      · exact hz j
    refine ne_of_eq_of_ne ?_ (h v hv (Function.update z i u) hz')
    simp only [subsetSum, L, H, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro A _
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte, prod_update_of_mem hi]
      ring
    · simp only [hi, ↓reduceIte, prod_update_of_notMem hi]
      ring
  have hc := (sec7_2_asano_contraction_proof (L C) (H C) (L D) (H D) hquad).2.2 (z i) (hz i)
  refine ne_of_eq_of_ne ?_ hc
  simp only [subsetSum, L, H, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro A _
  by_cases hi : i ∈ A
  · have hprod := prod_update_of_mem hi z (z i)
    rw [Function.update_eq_self] at hprod
    simp only [hi, ↓reduceIte, hprod]
    ring
  · simp [hi]

/-- Inserting a bond multiplies the weight by the edge parameter
precisely when the endpoint spins differ. -/
private theorem attach_bond (i j : V) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    {W : Finset V → ℂ} (hw : diskStable W) :
    diskStable (fun A => W A * (if j ∈ A then (if i ∈ A then 1 else (lam : ℂ))
      else (if i ∈ A then (lam : ℂ) else 1))) := by
  let C := fun A => W A * (if i ∈ A then (lam : ℂ) else 1)
  let D := fun A => W A * (if i ∈ A then 1 else (lam : ℂ))
  have hright (v : ℂ) (hv : ‖v‖ < 1) : diskStable (fun A => C A + D A * v) := by
    let P := fun A => W A * (1 + (lam : ℂ) * v)
    let Q := fun A => W A * ((lam : ℂ) + v)
    have hleft (u : ℂ) (hu : ‖u‖ < 1) : diskStable (fun A => P A + Q A * u) := by
      intro z hz
      have hfac := (sec7_2_edge_factor_proof lam h0 h1).2 u v hu hv
      refine ne_of_eq_of_ne ?_ (mul_ne_zero (hw z hz) hfac)
      rw [subsetSum, subsetSum, sum_mul]
      apply sum_congr rfl
      intro A _
      dsimp [P, Q]
      ring
    have he : (fun A => C A + D A * v) = fun A => if i ∈ A then Q A else P A := by
      funext A
      by_cases hi : i ∈ A <;> simp [C, D, P, Q, hi] <;> ring
    rw [he]
    exact attach_end i P Q hleft
  simpa only [C, D, mul_ite] using attach_end j C D hright

/-- One parameter factor for each crossing edge, with every bond
represented by its unordered pair of endpoints. -/
private noncomputable def cutWeight (lam : ℝ) (E : Finset (Sym2 V)) (A : Finset V) : ℂ :=
  (lam : ℂ) ^ (E.filter fun e => ¬ (e.toFinset ⊆ A) ∧ ¬ (e.toFinset ⊆ Aᶜ)).card

private theorem cutWeight_insert (lam : ℝ) (E : Finset (Sym2 V)) (i j : V)
    (he : s(i, j) ∉ E) (A : Finset V) :
    cutWeight lam (insert s(i, j) E) A =
      cutWeight lam E A * (if j ∈ A then (if i ∈ A then 1 else (lam : ℂ))
        else (if i ∈ A then (lam : ℂ) else 1)) := by
  unfold cutWeight
  rw [filter_insert]
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
    simp [Sym2.toFinset_mk_eq, insert_subset_iff, hi, hj, he, pow_succ]

private theorem graph_stable (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (E : Finset (Sym2 V)) : diskStable (cutWeight lam E) := by
  induction E using Finset.induction_on with
  | empty =>
    have h : cutWeight lam ∅ = fun _ : Finset V => (1 : ℂ) := by
      funext A
      simp [cutWeight]
    rw [h]
    exact empty_stable
  | @insert e E he ih =>
    induction e using Sym2.inductionOn with
    | _ i j =>
      rw [funext (cutWeight_insert lam E i j he)]
      exact attach_bond i j lam h0 h1 ih

/-- Spin reversal preserves the set of crossing edges. -/
private theorem cutWeight_compl (lam : ℝ) (E : Finset (Sym2 V)) (A : Finset V) :
    cutWeight lam E Aᶜ = cutWeight lam E A := by
  unfold cutWeight
  rw [compl_compl]
  congr 2
  ext e
  simp only [mem_filter, and_comm]

/-- Pair each term with the term indexed by the complementary subset. -/
private theorem spin_reversal (lam : ℝ) (E : Finset (Sym2 V)) (w : ℂ) (hw : w ≠ 0) :
    w ^ Fintype.card V * subsetSum (cutWeight lam E) (fun _ => w⁻¹) =
      subsetSum (cutWeight lam E) (fun _ => w) := by
  simp only [subsetSum, prod_const, mul_sum]
  refine sum_bij' (fun A _ => Aᶜ) (fun A _ => Aᶜ) (by simp) (by simp)
    (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) ?_
  intro A _
  rw [cutWeight_compl, ← card_add_card_compl A, add_comm, pow_add, inv_pow,
    mul_assoc, ← mul_assoc (w ^ A.card), mul_inv_cancel₀ (pow_ne_zero _ hw), one_mul]

/-- Disk stability of the multivariate partition sum together with
spin reversal puts every zero of the diagonal polynomial on the circle. -/
private theorem diagonal_circle (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (E : Finset (Sym2 V)) (w : ℂ) (hw : subsetSum (cutWeight lam E) (fun _ => w) = 0) :
    ‖w‖ = 1 := by
  rcases lt_trichotomy ‖w‖ 1 with h | h | h
  · exact (graph_stable lam h0 h1 E (fun _ => w) (fun _ => h) hw).elim
  · exact h
  · have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h)
    have hinv : ‖w⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
    rw [← spin_reversal lam E w hw0] at hw
    exact (mul_ne_zero (pow_ne_zero _ hw0)
      (graph_stable lam h0 h1 E (fun _ => w⁻¹) (fun _ => hinv)) hw).elim

end FiniteLeeYang

/-- For every finite graph, all zeros of the ferromagnetic partition
polynomial are on the unit circle. -/
public theorem sec7_2_finite_lee_yang_proof {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    ∀ w : ℂ, (∑ A ∈ (Finset.univ : Finset V).powerset,
      w ^ A.card * (lam : ℂ) ^ (G.edgeFinset.filter fun e =>
        ¬ (e.toFinset ⊆ A) ∧ ¬ (e.toFinset ⊆ Aᶜ)).card) = 0 → ‖w‖ = 1 := by
  intro w hw
  apply diagonal_circle lam h0 h1 G.edgeFinset w
  simpa only [subsetSum, prod_const, cutWeight] using hw

end IsingMag
