-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.EdgeSets
public import IsingMag.Lattice.Griffiths

/-!
# The pairing bound

For nonnegative couplings, a nonnegative field and a list of spins with one chosen member `i`, the mean of
the product is at most

`E[σ_i] E[∏ others] + ∑ k, E[σ_i σ_k] E[∏ without i and k]`.

At zero field this is the inequality behind Wick domination.  The proof expands the weight over edge
sets and uses the switch of `EdgeSets.lean`.  A field is a coupling to one more spin.
-/

@[expose] public section

open Finset

namespace IsingMag

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The multiplicities modulo two. -/
def parity (n : V → ℕ) : V → ZMod 2 := fun v => (n v : ZMod 2)

omit [Fintype V] [DecidableEq V] in
theorem parity_add (n n' : V → ℕ) : parity (n + n') = parity n + parity n' := by
  funext v; simp [parity]

omit [Fintype V] in
theorem parity_single (v : V) : parity (Pi.single v 1) = Pi.single v 1 := by
  funext w
  by_cases h : w = v
  · subst h; simp [parity]
  · simp [parity, Pi.single_eq_of_ne h]

theorem sum_spinProd_eq (e : V → ℕ) :
    ∑ σ : V → Bool, spinProd e σ = if parity e = 0 then 2 ^ Fintype.card V else 0 := by
  have h : ∑ σ : V → Bool, spinProd e σ = ∏ v, ∑ b : Bool, spin b ^ e v := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rfl
  rw [h]
  split_ifs with hp
  · have : ∀ v, ∑ b : Bool, spin b ^ e v = 2 := by
      intro v
      have hv : Even (e v) := (ZMod.natCast_eq_zero_iff_even).mp (congrFun hp v)
      rw [Fintype.sum_bool]
      simp only [spin, if_true, Bool.false_eq_true, if_false, one_pow, hv.neg_one_pow]
      norm_num
    rw [Finset.prod_congr rfl fun v _ => this v, Finset.prod_const, Finset.card_univ]
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp hp
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    have hodd : Odd (e v) := by
      rw [← Nat.not_even_iff_odd]
      exact fun h => hv ((ZMod.natCast_eq_zero_iff_even).mpr h)
    rw [Fintype.sum_bool]
    simp only [spin, if_true, Bool.false_eq_true, if_false, one_pow, hodd.neg_one_pow]
    norm_num

omit [DecidableEq V] in
theorem spinProd_sum {ι : Type*} (A : Finset ι) (f : ι → V → ℕ) (σ : V → Bool) :
    spinProd (∑ e ∈ A, f e) σ = ∏ e ∈ A, spinProd (f e) σ := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [spinProd]
  | insert e A he ih => rw [Finset.sum_insert he, Finset.prod_insert he, spinProd_add, ih]

/-- The weight of the edge `e` in the expansion of the Gibbs weight. -/
noncomputable def edgeRate (J : V → V → ℝ) (e : V × V) : ℝ := Real.tanh (J e.1 e.2 / 2)

omit [Fintype V] [DecidableEq V] in
theorem edgeRate_nonneg {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (e : V × V) :
    0 ≤ edgeRate J e := by
  rw [edgeRate, Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr (div_nonneg (hJ _ _) zero_le_two))
    (Real.cosh_pos _).le

/-- The normalization in the expansion of the Gibbs weight. -/
noncomputable def edgeConst (J : V → V → ℝ) : ℝ := ∏ e : V × V, Real.cosh (J e.1 e.2 / 2)

theorem weight_zero_eq (J : V → V → ℝ) (σ : V → Bool) :
    weight J 0 σ = edgeConst J * ∑ A : Finset (V × V), (∏ e ∈ A, edgeRate J e)
      * spinProd (∑ e ∈ A, (Pi.single e.1 1 + Pi.single e.2 1)) σ := by
  have h1 : weight J 0 σ = ∏ e : V × V, Real.cosh (J e.1 e.2 / 2)
      * (1 + edgeRate J e * spinProd (Pi.single e.1 1 + Pi.single e.2 1) σ) := by
    rw [weight, interaction]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [← Fintype.sum_prod_type' (f := fun u v => J u v * (spin (σ u) * spin (σ v))),
      Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun e _ => ?_
    have hc : Real.cosh (J e.1 e.2 / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have hsinh : Real.cosh (J e.1 e.2 / 2) * edgeRate J e = Real.sinh (J e.1 e.2 / 2) := by
      rw [edgeRate, Real.tanh_eq_sinh_div_cosh]
      field_simp
    rw [spinProd_add, spinProd_single, spinProd_single, mul_add, mul_one,
      ← mul_assoc (Real.cosh _) (edgeRate J e), hsinh]
    have hs : spin (σ e.1) * spin (σ e.2) = 1 ∨ spin (σ e.1) * spin (σ e.2) = -1 := by
      cases σ e.1 <;> cases σ e.2 <;> norm_num [spin]
    rcases hs with h | h
    · rw [h, mul_one, mul_one, Real.cosh_add_sinh]
      congr 1; ring
    · rw [h, mul_neg_one, mul_neg_one, ← sub_eq_add_neg, Real.cosh_sub_sinh]
      congr 1; ring
  rw [h1, Finset.prod_mul_distrib, Finset.prod_one_add, Finset.powerset_univ]
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.prod_mul_distrib, spinProd_sum]

theorem edgeBoundary_eq_parity (A : Finset (V × V)) :
    edgeBoundary Prod.fst Prod.snd A = parity (∑ e ∈ A, (Pi.single e.1 1 + Pi.single e.2 1)) := by
  induction A using Finset.induction_on with
  | empty => funext v; simp [edgeBoundary, parity]
  | insert e A he ih =>
    rw [edgeBoundary, Finset.sum_insert he, Finset.sum_insert he, parity_add, parity_add,
      parity_single, parity_single, ← ih]
    rfl

/-- The sum of the Gibbs weights against a product of spins. -/
theorem sum_weight_mul_spinProd_eq (J : V → V → ℝ) (n : V → ℕ) :
    ∑ σ, weight J 0 σ * spinProd n σ = edgeConst J * 2 ^ Fintype.card V
      * edgeSum Prod.fst Prod.snd (edgeRate J) (parity n) := by
  have h2 : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  calc ∑ σ, weight J 0 σ * spinProd n σ
      = edgeConst J * ∑ A : Finset (V × V), (∏ e ∈ A, edgeRate J e)
          * ∑ σ, spinProd (∑ e ∈ A, (Pi.single e.1 1 + Pi.single e.2 1) + n) σ := by
        simp only [weight_zero_eq, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun σ _ => ?_
        rw [spinProd_add]
        ring
    _ = _ := by
        rw [edgeSum, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [sum_spinProd_eq, parity_add, ← edgeBoundary_eq_parity]
        have hiff : edgeBoundary Prod.fst Prod.snd A + parity n = 0
            ↔ edgeBoundary Prod.fst Prod.snd A = parity n := by
          rw [funext_iff, funext_iff]
          exact forall_congr' fun v => h2 _ _
        by_cases h : edgeBoundary Prod.fst Prod.snd A = parity n
        · rw [if_pos (hiff.mpr h), if_pos h]; ring
        · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]; ring

theorem edgeConst_pos (J : V → V → ℝ) : 0 < edgeConst J :=
  Finset.prod_pos fun _ _ => Real.cosh_pos _

theorem partitionFn_zero_eq (J : V → V → ℝ) :
    partitionFn J 0 = edgeConst J * 2 ^ Fintype.card V
      * edgeSum Prod.fst Prod.snd (edgeRate J) 0 := by
  have h := sum_weight_mul_spinProd_eq J 0
  have h0 : parity (0 : V → ℕ) = 0 := by funext v; simp [parity]
  rw [h0] at h
  rw [← h, partitionFn]
  exact Finset.sum_congr rfl fun σ _ => by simp [spinProd]

theorem gibbsMean_spinProd_eq (J : V → V → ℝ) (n : V → ℕ) :
    gibbsMean J 0 (spinProd n) = edgeSum Prod.fst Prod.snd (edgeRate J) (parity n)
      / edgeSum Prod.fst Prod.snd (edgeRate J) 0 := by
  rw [gibbsMean, partitionFn_zero_eq, sum_weight_mul_spinProd_eq, mul_div_mul_left]
  exact (mul_pos (edgeConst_pos J) (by positivity)).ne'

/-- **The pairing bound at zero field**, for a product with multiplicities. -/
theorem gibbsMean_spinProd_le (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (n : V → ℕ) (i : V)
    (hi : Odd (n i)) :
    gibbsMean J 0 (spinProd n) ≤ ∑ k : V with k ≠ i ∧ Odd (n k),
      gibbsMean J 0 (spinProd (Pi.single i 1 + Pi.single k 1))
        * gibbsMean J 0 (spinProd (n + (Pi.single i 1 + Pi.single k 1))) := by
  have hodd : ∀ v, parity n v = 1 ↔ Odd (n v) := fun v => ZMod.natCast_eq_one_iff_odd
  have hZ : 0 < edgeSum Prod.fst Prod.snd (edgeRate J) (0 : V → ZMod 2) := by
    have h := partitionFn_pos J 0
    rw [partitionFn_zero_eq] at h
    exact pos_of_mul_pos_right h (mul_pos (edgeConst_pos J) (by positivity)).le
  have h := edgeSum_mul_le Prod.fst Prod.snd (edgeRate J) (edgeRate_nonneg hJ) (parity n) i
    ((hodd i).mpr hi)
  simp only [hodd] at h
  simp only [gibbsMean_spinProd_eq, parity_add, parity_single]
  rw [div_le_iff₀ hZ, Finset.sum_mul, ← mul_le_mul_iff_left₀ hZ, Finset.sum_mul]
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  field_simp

/-! ### Lists of spins -/

theorem gibbsMean_one (J : V → V → ℝ) (g : V → ℝ) : gibbsMean J g (fun _ => 1) = 1 := by
  rw [gibbsMean]
  simp only [mul_one]
  exact div_self (partitionFn_pos J g).ne'

variable {ι : Type*} [DecidableEq ι]

/-- The product of the spins at the sites `z i`, `i ∈ I`. -/
def spinList (z : ι → V) (I : Finset ι) (σ : V → Bool) : ℝ := ∏ i ∈ I, spin (σ (z i))

omit [DecidableEq ι] in
theorem spinList_eq_spinProd (z : ι → V) (I : Finset ι) :
    spinList z I = spinProd (∑ i ∈ I, Pi.single (z i) 1) := by
  funext σ
  rw [spinProd_sum, spinList]
  exact Finset.prod_congr rfl fun i _ => (spinProd_single _ _).symm

theorem gibbsMean_spinList_nonneg (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (g : V → ℝ)
    (hg : ∀ v, 0 ≤ g v) (z : ι → V) (I : Finset ι) : 0 ≤ gibbsMean J g (spinList z I) := by
  rw [spinList_eq_spinProd]
  exact gibbsMean_spinProd_nonneg J hJ g hg _

theorem gibbsMean_pair_nonneg (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (g : V → ℝ)
    (hg : ∀ v, 0 ≤ g v) (u v : V) :
    0 ≤ gibbsMean J g (fun σ => spin (σ u) * spin (σ v)) := by
  have h := gibbsMean_spinProd_nonneg J hJ g hg (Pi.single u 1 + Pi.single v 1)
  have he : spinProd (Pi.single u 1 + Pi.single v 1) = fun σ => spin (σ u) * spin (σ v) := by
    funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
  rwa [he] at h

/-- **The pairing bound at zero field** for a list of spins.  Sites may repeat. -/
theorem gibbsMean_spinList_le (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (z : ι → V) (I : Finset ι)
    {i : ι} (hi : i ∈ I) :
    gibbsMean J 0 (spinList z I) ≤ ∑ k ∈ I.erase i,
      gibbsMean J 0 (fun σ => spin (σ (z i)) * spin (σ (z k)))
        * gibbsMean J 0 (spinList z ((I.erase i).erase k)) := by
  have hz0 : ∀ v : V, 0 ≤ (0 : V → ℝ) v := fun _ => le_rfl
  have hterm : ∀ k ∈ I.erase i, 0 ≤ gibbsMean J 0 (fun σ => spin (σ (z i)) * spin (σ (z k)))
      * gibbsMean J 0 (spinList z ((I.erase i).erase k)) := fun k _ =>
    mul_nonneg (gibbsMean_pair_nonneg J hJ 0 hz0 _ _) (gibbsMean_spinList_nonneg J hJ 0 hz0 _ _)
  set n : V → ℕ := ∑ j ∈ I, Pi.single (z j) 1 with hn
  have hsplit : ∀ k ∈ I.erase i, ∀ σ, spinList z I σ
      = spin (σ (z i)) * (spin (σ (z k)) * spinList z ((I.erase i).erase k) σ) := by
    intro k hk σ
    rw [spinList, spinList, Finset.mul_prod_erase _ (fun j => spin (σ (z j))) hk,
      Finset.mul_prod_erase _ (fun j => spin (σ (z j))) hi]
  by_cases hodd : Odd (n (z i))
  · -- the site `z i` occurs an odd number of times
    have hex : ∀ v : V, v ≠ z i ∧ Odd (n v) → ∃ k ∈ I.erase i, z k = v := by
      rintro v ⟨hv, hvn⟩
      by_contra hcon
      push Not at hcon
      have h0 : n v = 0 := by
        rw [hn, Finset.sum_apply]
        refine Finset.sum_eq_zero fun j hj => Pi.single_eq_of_ne ?_ _
        by_cases hji : j = i
        · rw [hji]; exact hv
        · exact (hcon j (Finset.mem_erase.mpr ⟨hji, hj⟩)).symm
      rw [h0] at hvn
      exact absurd hvn (by decide)
    have : Nonempty ι := ⟨i⟩
    choose! f hf hzf using hex
    rw [spinList_eq_spinProd]
    refine (gibbsMean_spinProd_le J hJ n (z i) hodd).trans ?_
    have hmem : ∀ v ∈ Finset.univ.filter (fun k : V => k ≠ z i ∧ Odd (n k)),
        v ≠ z i ∧ Odd (n v) := fun v hv => (Finset.mem_filter.mp hv).2
    rw [Finset.sum_congr rfl (g := fun v => gibbsMean J 0
        (fun σ => spin (σ (z i)) * spin (σ (z (f v))))
          * gibbsMean J 0 (spinList z ((I.erase i).erase (f v)))) fun v hv => ?_]
    · rw [← Finset.sum_image (f := fun k => gibbsMean J 0
        (fun σ => spin (σ (z i)) * spin (σ (z k)))
          * gibbsMean J 0 (spinList z ((I.erase i).erase k))) (g := f)]
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k hk _ => hterm k hk
        exact Finset.image_subset_iff.mpr fun v hv => hf v (hmem v hv)
      · intro v hv w hw hvw
        rw [← hzf v (hmem v hv), ← hzf w (hmem w hw), hvw]
    · have hv' := hmem v hv
      congr 1
      · congr 1
        funext σ
        rw [spinProd_add, spinProd_single, spinProd_single, hzf v hv']
      · congr 1
        funext σ
        rw [spinProd_add, hn, ← congrFun (spinList_eq_spinProd z I) σ, hsplit _ (hf v hv') σ,
          spinProd_add, spinProd_single, spinProd_single, hzf v hv']
        have h1 := spin_mul_self (σ (z i))
        have h2 := spin_mul_self (σ v)
        linear_combination (spinList z ((I.erase i).erase (f v)) σ * spin (σ v) * spin (σ v)) * h1
          + spinList z ((I.erase i).erase (f v)) σ * h2
  · -- the site `z i` occurs once more
    obtain ⟨k, hk, hzk⟩ : ∃ k ∈ I.erase i, z k = z i := by
      by_contra hcon
      push Not at hcon
      refine hodd ?_
      have h1 : n (z i) = 1 := by
        rw [hn, Finset.sum_apply, ← Finset.add_sum_erase I _ hi, Pi.single_eq_same,
          Finset.sum_eq_zero fun j hj => Pi.single_eq_of_ne (hcon j hj).symm _, add_zero]
      rw [h1]
      exact odd_one
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum hterm hk)
    have h1 : (fun σ : V → Bool => spin (σ (z i)) * spin (σ (z k))) = fun _ => 1 := by
      funext σ; rw [hzk, spin_mul_self]
    rw [h1, gibbsMean_one, one_mul]
    congr 1
    funext σ
    rw [hsplit k hk σ, hzk, ← mul_assoc, spin_mul_self, one_mul]

/-! ### A field is a coupling to one more spin -/

/-- The couplings of the system with one more spin `none`, which is coupled to `v` by `g v`. -/
def ghostCoupling (J : V → V → ℝ) (g : V → ℝ) : Option V → Option V → ℝ
  | some u, some v => J u v
  | some u, none => g u
  | none, some v => g v
  | none, none => 0

omit [Fintype V] [DecidableEq V] in
theorem ghostCoupling_nonneg {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) {g : V → ℝ}
    (hg : ∀ v, 0 ≤ g v) : ∀ u v, 0 ≤ ghostCoupling J g u v
  | some _, some _ => hJ _ _
  | some _, none => hg _
  | none, some _ => hg _
  | none, none => le_rfl

omit [DecidableEq V] in
theorem weight_ghost (J : V → V → ℝ) (g : V → ℝ) (τ : Option V → Bool) :
    weight (ghostCoupling J g) 0 τ = weight J g (fun v => τ (some v) == τ none) := by
  rw [weight, weight]
  congr 1
  simp only [interaction, Fintype.sum_option, ghostCoupling, spin_beq, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, Finset.sum_add_distrib]
  have h : ∀ u v, spin (τ (some u)) * spin (τ none) * (spin (τ (some v)) * spin (τ none))
      = spin (τ (some u)) * spin (τ (some v)) := fun u v => by
    linear_combination (spin (τ (some u)) * spin (τ (some v))) * spin_mul_self (τ none)
  simp only [h]
  have h' : ∑ v, g v * (spin (τ none) * spin (τ (some v)))
      = ∑ v, g v * (spin (τ (some v)) * spin (τ none)) :=
    Finset.sum_congr rfl fun v _ => by ring
  rw [h']
  ring

theorem sum_ghost (H : (V → Bool) → ℝ) :
    ∑ τ : Option V → Bool, H (fun v => τ (some v) == τ none) = 2 * ∑ σ, H σ := by
  rw [← (Equiv.piOptionEquivProd (β := fun _ : Option V => Bool)).symm.sum_comp,
    Fintype.sum_prod_type]
  have h : ∀ b : Bool, ∑ σ : V → Bool, H (fun v => σ v == b) = ∑ σ, H σ := by
    intro b
    have hinv : Function.Involutive fun (σ : V → Bool) (v : V) => σ v == b := by
      intro σ
      funext v
      change ((σ v == b) == b) = σ v
      cases σ v <;> cases b <;> rfl
    exact Equiv.sum_comp hinv.toPerm H
  calc _ = ∑ b : Bool, ∑ σ : V → Bool, H (fun v => σ v == b) := rfl
    _ = _ := by rw [Fintype.sum_bool, h, h, two_mul]

/-- The system with one more spin has the means of the system in the field. -/
theorem gibbsMean_ghost (J : V → V → ℝ) (g : V → ℝ) (G : (V → Bool) → ℝ) :
    gibbsMean (ghostCoupling J g) 0 (fun τ => G (fun v => τ (some v) == τ none))
      = gibbsMean J g G := by
  rw [gibbsMean, gibbsMean, partitionFn, partitionFn]
  simp only [weight_ghost]
  rw [sum_ghost (fun σ => weight J g σ * G σ), sum_ghost (fun σ => weight J g σ),
    mul_div_mul_left _ _ two_ne_zero]

/-- The list `I`, with the additional spin if `I` has an odd number of members. -/
def ghostList (I : Finset ι) : Finset (Option ι) :=
  if Even I.card then I.map Function.Embedding.some else Finset.insertNone I

theorem gibbsMean_ghostList (J : V → V → ℝ) (g : V → ℝ) (z : ι → V) (I : Finset ι) :
    gibbsMean (ghostCoupling J g) 0 (spinList (Option.map z) (ghostList I))
      = gibbsMean J g (spinList z I) := by
  rw [← gibbsMean_ghost J g]
  congr 1
  funext τ
  simp only [spinList, spin_beq, Finset.prod_mul_distrib, Finset.prod_const]
  by_cases h : Even I.card
  · have hs : spin (τ none) ^ I.card = 1 := by
      obtain ⟨m, hm⟩ := h
      rw [hm, ← two_mul, pow_mul, pow_two, spin_mul_self, one_pow]
    rw [ghostList, if_pos h, Finset.prod_map, hs, mul_one]
    rfl
  · have hs : spin (τ none) ^ I.card = spin (τ none) := by
      obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp h
      rw [hm, pow_succ, pow_mul, pow_two, spin_mul_self, one_pow, one_mul]
    rw [ghostList, if_neg h, Finset.prod_insertNone, hs, mul_comm]
    rfl

/-- **The pairing bound** in a nonnegative field, for a list of spins.  Sites may repeat. -/
theorem gibbsMean_pairing (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (g : V → ℝ)
    (hg : ∀ v, 0 ≤ g v) (z : ι → V) (I : Finset ι) {i : ι} (hi : i ∈ I) :
    gibbsMean J g (spinList z I)
      ≤ gibbsMean J g (fun σ => spin (σ (z i))) * gibbsMean J g (spinList z (I.erase i))
        + ∑ k ∈ I.erase i, gibbsMean J g (fun σ => spin (σ (z i)) * spin (σ (z k)))
            * gibbsMean J g (spinList z ((I.erase i).erase k)) := by
  have hpair : ∀ k, gibbsMean (ghostCoupling J g) 0
      (fun τ => spin (τ (Option.map z (some i))) * spin (τ (Option.map z (some k))))
        = gibbsMean J g (fun σ => spin (σ (z i)) * spin (σ (z k))) := by
    intro k
    rw [← gibbsMean_ghost J g]
    congr 1
    funext τ
    simp only [spin_beq, Option.map_some]
    linear_combination -(spin (τ (some (z i))) * spin (τ (some (z k)))) * spin_mul_self (τ none)
  have hone : gibbsMean (ghostCoupling J g) 0
      (fun τ => spin (τ (Option.map z (some i))) * spin (τ (Option.map z none)))
        = gibbsMean J g (fun σ => spin (σ (z i))) := by
    rw [← gibbsMean_ghost J g]
    congr 1
    funext τ
    simp only [spin_beq, Option.map_some, Option.map_none]
  have hmem : some i ∈ ghostList I := by
    rw [ghostList]; split_ifs <;> simp [hi]
  have hmain := gibbsMean_spinList_le (ghostCoupling J g) (ghostCoupling_nonneg hJ hg)
    (Option.map z) (ghostList I) hmem
  rw [gibbsMean_ghostList] at hmain
  refine hmain.trans ?_
  have hcard : (I.erase i).card + 1 = I.card := Finset.card_erase_add_one hi
  have hrest : ∀ k ∈ I.erase i,
      ((ghostList I).erase (some i)).erase (some k) = ghostList ((I.erase i).erase k) := by
    intro k hk
    have hcard' : ((I.erase i).erase k).card + 1 = (I.erase i).card :=
      Finset.card_erase_add_one hk
    have hpar : Even ((I.erase i).erase k).card ↔ Even I.card := by
      rw [← hcard, ← hcard', add_assoc]
      simp [Nat.even_add]
    rw [ghostList, ghostList]
    by_cases h : Even I.card
    · rw [if_pos h, if_pos (hpar.mpr h)]
      ext o; cases o <;> simp
    · rw [if_neg h, if_neg (fun h' => h (hpar.mp h'))]
      ext o; cases o <;> simp
  have hsome : ∀ T : Finset ι, T = I.erase i → ∑ q ∈ T.map Function.Embedding.some,
      gibbsMean (ghostCoupling J g) 0
          (fun τ => spin (τ (Option.map z (some i))) * spin (τ (Option.map z q)))
        * gibbsMean (ghostCoupling J g) 0
            (spinList (Option.map z) (((ghostList I).erase (some i)).erase q))
      = ∑ k ∈ I.erase i, gibbsMean J g (fun σ => spin (σ (z i)) * spin (σ (z k)))
          * gibbsMean J g (spinList z ((I.erase i).erase k)) := by
    rintro T rfl
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun k hk => ?_
    change gibbsMean _ 0 (fun τ => spin (τ (Option.map z (some i)))
      * spin (τ (Option.map z (some k)))) * gibbsMean _ 0
        (spinList (Option.map z) (((ghostList I).erase (some i)).erase (some k))) = _
    rw [hpair, hrest k hk, gibbsMean_ghostList]
  by_cases h : Even I.card
  · have hset : (ghostList I).erase (some i) = (I.erase i).map Function.Embedding.some := by
      rw [ghostList, if_pos h]
      ext o; cases o <;> simp
    have h0 := hsome _ rfl
    rw [← hset] at h0
    rw [h0]
    refine le_add_of_nonneg_left (mul_nonneg ?_ (gibbsMean_spinList_nonneg J hJ g hg _ _))
    have h1 := gibbsMean_spinProd_nonneg J hJ g hg (Pi.single (z i) 1)
    have he : spinProd (Pi.single (z i) 1) = fun σ : V → Bool => spin (σ (z i)) := by
      funext σ; rw [spinProd_single]
    rwa [he] at h1
  · have hset : (ghostList I).erase (some i)
        = insert none ((I.erase i).map Function.Embedding.some) := by
      rw [ghostList, if_neg h]
      ext o; cases o <;> simp
    have hnone : ((ghostList I).erase (some i)).erase none = ghostList (I.erase i) := by
      have hev : Even (I.erase i).card := by
        have := Nat.not_even_iff_odd.mp h
        rw [← hcard] at this
        simpa [Nat.odd_add_one] using this
      rw [hset, ghostList, if_pos hev]
      ext o; cases o <;> simp
    have h0 := hsome _ rfl
    have hsum := Finset.sum_insert (s := (I.erase i).map Function.Embedding.some) (a := none)
      (f := fun q => gibbsMean (ghostCoupling J g) 0
          (fun τ => spin (τ (Option.map z (some i))) * spin (τ (Option.map z q)))
        * gibbsMean (ghostCoupling J g) 0
            (spinList (Option.map z) (((ghostList I).erase (some i)).erase q))) (by simp)
    rw [← hset] at hsum
    rw [hsum, h0, hone, hnone, gibbsMean_ghostList]

end Finite

end IsingMag
