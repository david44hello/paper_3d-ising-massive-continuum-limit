-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Exponential
public import IsingMag.Lattice.Exterior
import IsingMag.Proofs.LeeYang

/-!
# The zeros of the partition function of a free box

The partition function at a constant field `h` is `exp (|Λ| h)` times the partition polynomial at
`exp (-2 h)`.  The polynomial has degree `|Λ|` and, by the theorem of Lee and Yang, all its zeros lie
on the unit circle.
-/

@[expose] public section

open Finset Polynomial

namespace IsingMag

/-- The set of the minus spins of a configuration. -/
def minusSet {V : Type*} [Fintype V] (σ : V → Bool) : Finset V := univ.filter fun v => σ v = false

/-- The nearest-neighbour graph on a box. -/
def boxGraph (Λ : Finset Site) : SimpleGraph Λ where
  Adj u v := Adjacent u v
  symm := ⟨fun u v h => (adjacent_comm (u : Site) v).mp h⟩
  loopless := ⟨fun u => not_adjacent_self (u : Site)⟩

instance (Λ : Finset Site) : DecidableRel (boxGraph Λ).Adj := fun u v =>
  inferInstanceAs (Decidable (Adjacent (u : Site) v))

/-- The number of bonds between a set of vertices and its complement. -/
def cutCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) : ℕ :=
  (G.edgeFinset.filter fun e => ¬ (e.toFinset ⊆ A) ∧ ¬ (e.toFinset ⊆ Aᶜ)).card

/-- Crossing bonds are counted by their ordered endpoints. -/
theorem cutCount_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) :
    cutCount G A = ((univ : Finset (V × V)).filter
      fun p => G.Adj p.1 p.2 ∧ p.1 ∈ A ∧ p.2 ∉ A).card := by
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp
    simp only [mem_filter, mem_univ, true_and] at hp
    simp only [mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.toFinset_mk_eq,
      insert_subset_iff, singleton_subset_iff, mem_compl]
    exact ⟨hp.1, fun h => hp.2.2 h.2, fun h => h.1 hp.2.1⟩
  · rintro ⟨u, v⟩ hp ⟨u', v'⟩ hp' heq
    simp only [mem_filter, mem_univ, true_and] at hp hp'
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd ((show u = v' from h1) ▸ hp.2.1) hp'.2.2
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Sym2.toFinset_mk_eq, insert_subset_iff, singleton_subset_iff, mem_compl] at he
      obtain ⟨hadj, h1, h2⟩ := he
      by_cases hu : u ∈ A
      · have hv : v ∉ A := fun hv => h1 ⟨hu, hv⟩
        exact ⟨(u, v), by simp [hadj, hu, hv], rfl⟩
      · have hv : v ∈ A := by
          by_contra hv
          exact h2 ⟨hu, hv⟩
        exact ⟨(v, u), by simp [hadj.symm, hu, hv], Sym2.eq_swap⟩

/-- The energy of the constant configuration of a free box. -/
noncomputable def constantEnergy (β : ℝ) (Λ : Finset Site) : ℝ :=
  (1 / 2) * ∑ u : Λ, ∑ v : Λ, coupling β u v

theorem interaction_eq_cut (β : ℝ) (Λ : Finset Site) (σ : Λ → Bool) :
    interaction (fun u v : Λ => coupling β u v) (fun _ => 0) σ
      = constantEnergy β Λ - 2 * β * cutCount (boxGraph Λ) (minusSet σ) := by
  have hterm : ∀ u v : Λ, coupling β u v * (spin (σ u) * spin (σ v)) = coupling β u v
      - (2 * β * (if (boxGraph Λ).Adj u v ∧ u ∈ minusSet σ ∧ v ∉ minusSet σ then 1 else 0)
        + 2 * β * (if (boxGraph Λ).Adj v u ∧ v ∈ minusSet σ ∧ u ∉ minusSet σ then 1 else 0)) := by
    intro u v
    have h1 : (boxGraph Λ).Adj u v ↔ Adjacent u v := Iff.rfl
    have h2 : (boxGraph Λ).Adj v u ↔ Adjacent u v := adjacent_comm _ _
    simp only [h1, h2, minusSet, mem_filter, mem_univ, true_and, coupling]
    by_cases hadj : Adjacent (u : Site) v
    · cases σ u <;> cases σ v <;> simp [hadj, spin] <;> ring
    · simp [hadj]
  have hcount : ∑ u : Λ, ∑ v : Λ,
      (if (boxGraph Λ).Adj u v ∧ u ∈ minusSet σ ∧ v ∉ minusSet σ then (1 : ℝ) else 0)
        = cutCount (boxGraph Λ) (minusSet σ) := by
    rw [cutCount_eq, ← Fintype.sum_prod_type' (f := fun u v : Λ =>
      if (boxGraph Λ).Adj u v ∧ u ∈ minusSet σ ∧ v ∉ minusSet σ then (1 : ℝ) else 0),
      Finset.sum_boole]
  have hcount' : ∑ u : Λ, ∑ v : Λ,
      (if (boxGraph Λ).Adj v u ∧ v ∈ minusSet σ ∧ u ∉ minusSet σ then (1 : ℝ) else 0)
        = cutCount (boxGraph Λ) (minusSet σ) := by
    rw [Finset.sum_comm, hcount]
  simp only [interaction, hterm, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, hcount, hcount', constantEnergy]
  ring

theorem weight_eq_cut (β : ℝ) (Λ : Finset Site) (σ : Λ → Bool) :
    weight (fun u v : Λ => coupling β u v) (fun _ => 0) σ
      = Real.exp (constantEnergy β Λ)
        * Real.exp (-(2 * β)) ^ cutCount (boxGraph Λ) (minusSet σ) := by
  rw [weight, interaction_eq_cut, ← Real.exp_nat_mul, ← Real.exp_add]
  ring_nf

theorem zeroPolynomial_eval (β : ℝ) (Λ : Finset Site) (w : ℂ) :
    (zeroPolynomial β Λ).eval w = ∑ σ : Λ → Bool,
      ((weight (fun u v : Λ => coupling β u v) (fun _ => 0) σ : ℝ) : ℂ) * w ^ (minusSet σ).card := by
  simp only [zeroPolynomial, eval_finsetSum, eval_monomial, minusSet]

/-- Configurations correspond to their sets of minus spins. -/
theorem sum_minusSet {V : Type*} [Fintype V] [DecidableEq V] (F : Finset V → ℂ) :
    ∑ σ : V → Bool, F (minusSet σ) = ∑ A ∈ (univ : Finset V).powerset, F A := by
  refine Finset.sum_nbij' (fun σ => minusSet σ) (fun A v => decide (v ∉ A)) ?_ ?_ ?_ ?_ ?_
  · intro σ _; simp
  · intro A _; simp
  · intro σ _
    funext v
    cases h : σ v <;> simp [minusSet, h]
  · intro A _
    ext v
    simp [minusSet]
  · intro σ _; rfl

/-- The theorem of Lee and Yang for the free box. -/
theorem norm_eq_one_of_root {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) {w : ℂ}
    (hw : (zeroPolynomial β Λ).eval w = 0) : ‖w‖ = 1 := by
  set lam := Real.exp (-(2 * β)) with hlam
  have hsum : ∑ A ∈ (univ : Finset Λ).powerset, w ^ A.card * (lam : ℂ) ^ cutCount (boxGraph Λ) A
      = 0 := by
    have hexp : ((Real.exp (constantEnergy β Λ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    refine (mul_eq_zero.mp ?_).resolve_left hexp
    rw [← hw, zeroPolynomial_eval, ← sum_minusSet, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [weight_eq_cut, ← hlam]
    push_cast
    ring
  rcases hβ.eq_or_lt with rfl | hpos
  · have h1 : lam = 1 := by simp [hlam]
    simp only [h1, Complex.ofReal_one, one_pow, mul_one] at hsum
    have h2 := Finset.sum_pow_mul_eq_add_pow w 1 (univ : Finset Λ)
    simp only [one_pow, mul_one] at h2
    rw [h2] at hsum
    have h3 : w = -1 := eq_neg_of_add_eq_zero_left (by
      by_contra hne
      exact pow_ne_zero _ hne hsum)
    rw [h3, norm_neg, norm_one]
  · exact sec7_2_finite_lee_yang_proof (boxGraph Λ) lam (Real.exp_pos _).le
      (by rw [hlam, Real.exp_lt_one_iff]; linarith) w hsum

/-- The partition function at a constant field in terms of the partition polynomial. -/
theorem partitionFn_eq_eval (β : ℝ) (Λ : Finset Site) (h : ℝ) :
    ((partitionFn (fun u v : Λ => coupling β u v) fun _ => h : ℝ) : ℂ)
      = Real.exp (Λ.card * h) * (zeroPolynomial β Λ).eval (Real.exp (-2 * h) : ℂ) := by
  rw [zeroPolynomial_eval, partitionFn, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hw := weight_eq_tilt (fun u v : Λ => coupling β u v) (fun _ => 1) h σ
  simp only [mul_one] at hw
  have hspin : linearSpin (fun _ => 1) σ = Λ.card - 2 * (minusSet σ).card := by
    have h1 : ∀ v : Λ, 1 * spin (σ v) = 1 - 2 * (if σ v = false then (1 : ℝ) else 0) := fun v => by
      cases σ v <;> norm_num [spin]
    simp only [linearSpin, h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, minusSet]
    simp
  have hexp : Real.exp (h * linearSpin (fun _ => 1) σ)
      = Real.exp (Λ.card * h) * Real.exp (-2 * h) ^ (minusSet σ).card := by
    rw [hspin, ← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  rw [hw, hexp]
  push_cast
  ring

theorem zeroPolynomial_natDegree (β : ℝ) (Λ : Finset Site) :
    (zeroPolynomial β Λ).natDegree = Λ.card ∧ zeroPolynomial β Λ ≠ 0 := by
  have hcoeff : (zeroPolynomial β Λ).coeff Λ.card ≠ 0 := by
    rw [zeroPolynomial, finsetSum_coeff, Finset.sum_eq_single fun _ => false]
    · rw [coeff_monomial, if_pos (by simp)]
      exact Complex.ofReal_ne_zero.mpr (weight_pos _ _ _).ne'
    · intro σ _ hσ
      rw [coeff_monomial, if_neg]
      intro hcard
      apply hσ
      have hall : (univ.filter fun v => σ v = false) = univ :=
        Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_coe])
      funext v
      have : v ∈ univ.filter fun v => σ v = false := by rw [hall]; exact mem_univ v
      exact (Finset.mem_filter.mp this).2
    · intro hnot; exact absurd (mem_univ _) hnot
  refine ⟨le_antisymm ?_ (le_natDegree_of_ne_zero hcoeff), fun h => hcoeff (by rw [h, coeff_zero])⟩
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_monomial_le _).trans ?_
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_coe Λ)

theorem card_roots_zeroPolynomial (β : ℝ) (Λ : Finset Site) :
    (zeroPolynomial β Λ).roots.card = Λ.card := by
  rw [← (IsAlgClosed.splits (zeroPolynomial β Λ)).natDegree_eq_card_roots,
    (zeroPolynomial_natDegree β Λ).1]

theorem norm_of_mem_roots {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) {w : ℂ}
    (hw : w ∈ (zeroPolynomial β Λ).roots) : ‖w‖ = 1 :=
  norm_eq_one_of_root hβ Λ (isRoot_of_mem_roots hw)

theorem eval_one_ne_zero (β : ℝ) (Λ : Finset Site) : (zeroPolynomial β Λ).eval 1 ≠ 0 := by
  have h := partitionFn_eq_eval β Λ 0
  simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul] at h
  rw [← h]
  exact Complex.ofReal_ne_zero.mpr (partitionFn_pos _ _).ne'

/-- A point of the unit circle other than one, by its half-angle. -/
theorem exists_half_angle {w : ℂ} (hw : ‖w‖ = 1) (hne : w ≠ 1) :
    ∃ θ : ℝ, Real.sin θ ≠ 0 ∧ Complex.exp (-2 * (θ : ℂ) * Complex.I) = w ∧
      Real.sin θ ^ 2 = (1 - w.re) / 2 := by
  let θ := -w.arg / 2
  have he : Complex.exp (-2 * (θ : ℂ) * Complex.I) = w := by
    have hθ : -2 * (θ : ℂ) = (w.arg : ℂ) := by
      simp only [θ, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
      ring
    rw [hθ]
    simpa only [hw, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I w
  have hsq : Real.sin θ ^ 2 = (1 - w.re) / 2 := by
    have hre : w.re = Real.cos (2 * θ) := by
      have h2 : -2 * (θ : ℂ) * Complex.I = ((-(2 * θ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [← he, h2, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    rw [hre, Real.sin_sq_eq_half_sub]
    ring
  refine ⟨θ, fun hs => hne ?_, he, hsq⟩
  have hre : w.re = 1 := by
    rw [hs] at hsq
    linarith
  have him : w.im = 0 := by
    have h1 := Complex.sq_norm w
    rw [hw, Complex.normSq_apply, hre] at h1
    have : w.im * w.im = 0 := by linarith
    exact mul_self_eq_zero.mp this
  exact Complex.ext hre him

/-- The zeros of the partition polynomial by their half-angles, with multiplicity. -/
theorem exists_angles {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) (n : ℕ) (hn : Λ.card = n) :
    ∃ θ : Fin n → ℝ, (∀ i, Real.sin (θ i) ≠ 0) ∧
      (∀ h : ℝ, partitionFn (fun u v : Λ => coupling β u v) (fun _ => h)
          / partitionFn (fun u v : Λ => coupling β u v) (fun _ => 0)
        = Real.exp (n * h) * ∏ i, ‖(Real.exp (-2 * h) : ℂ)
            - Complex.exp (-2 * (θ i : ℂ) * Complex.I)‖
          / ‖1 - Complex.exp (-2 * (θ i : ℂ) * Complex.I)‖) ∧
      ∀ F : ℝ → ℝ, (∑ i, F (Real.sin (θ i) ^ 2)) / n = zeroAverage β Λ F := by
  set p := zeroPolynomial β Λ with hp
  have hlen : p.roots.toList.length = n := by
    rw [Multiset.length_toList, card_roots_zeroPolynomial, hn]
  subst hlen
  have hang : ∀ i : Fin p.roots.toList.length, ∃ θ : ℝ, Real.sin θ ≠ 0 ∧
      Complex.exp (-2 * (θ : ℂ) * Complex.I) = p.roots.toList[i.val] ∧
      Real.sin θ ^ 2 = (1 - (p.roots.toList[i.val]).re) / 2 := fun i => by
    have hmem : p.roots.toList[i.val] ∈ p.roots :=
      Multiset.mem_toList.mp (List.getElem_mem i.isLt)
    refine exists_half_angle (norm_of_mem_roots hβ Λ hmem) fun h1 => eval_one_ne_zero β Λ ?_
    rw [← h1]
    exact isRoot_of_mem_roots hmem
  choose θ hsin hθ hsq using hang
  refine ⟨θ, hsin, fun h => ?_, fun F => ?_⟩
  · have hnorm : ∀ u : ℝ, partitionFn (fun u v : Λ => coupling β u v) (fun _ => u)
        = Real.exp (p.roots.toList.length * u) * (‖p.leadingCoeff‖
          * ∏ i, ‖(Real.exp (-2 * u) : ℂ) - Complex.exp (-2 * (θ i : ℂ) * Complex.I)‖) := by
      intro u
      have h1 := congrArg norm (partitionFn_eq_eval β Λ u)
      rw [Complex.norm_of_nonneg (partitionFn_pos _ _).le, norm_mul,
        Complex.norm_of_nonneg (Real.exp_pos _).le, ← hp,
        (IsAlgClosed.splits p).eval_eq_prod_roots, ← Multiset.prod_map_toList,
        ← Fin.prod_univ_fun_getElem, norm_mul, norm_prod, hn] at h1
      rw [h1]
      simp only [hθ]
    have hlead : ‖p.leadingCoeff‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr (zeroPolynomial_natDegree β Λ).2)
    rw [hnorm h, hnorm 0]
    simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul, Finset.prod_div_distrib]
    rw [mul_left_comm, mul_div_mul_left _ _ hlead, mul_div_assoc]
  · rw [zeroAverage, hn, ← hp, ← Multiset.sum_map_toList, ← Fin.sum_univ_fun_getElem]
    simp only [hsq]

end IsingMag
