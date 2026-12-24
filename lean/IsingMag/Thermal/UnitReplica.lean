-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PairingBound

/-!
# Two copies of a finite Ising model

For two independent copies `σ`, `ρ` of a ferromagnet without field let `τ = σ ρ`.  In the coordinates
`(σ, τ)` the joint weight is `replicaWeight J σ τ`, an Ising weight in `σ` for every `τ`.

* `replica_gap_nonneg`: a list `I` of spins at which `τ = -1` can be reduced to a pair of spins, also in the
  presence of a list of spins at which `τ = 1`.  The proof explores the cluster of the second list: every
  coupling between the explored set and a new site is either absent or adds this site to the set.
-/

@[expose] public section

namespace IsingMag

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V] {κ : Type*} [DecidableEq κ]

/-! ### More functions with nonnegative sums -/

theorem SpinPositive.add' {F G : (V → Bool) → ℝ} (hF : SpinPositive F) (hG : SpinPositive G) :
    SpinPositive fun σ => F σ + G σ := by
  intro e
  simp only [add_mul, Finset.sum_add_distrib]
  exact add_nonneg (hF e) (hG e)

theorem SpinPositive.mul_exp_sub_one {F : (V → Bool) → ℝ} (hF : SpinPositive F) {c : ℝ} (hc : 0 ≤ c)
    (a : V → ℕ) : SpinPositive fun σ => F σ * (Real.exp (c * spinProd a σ) - 1) := by
  intro e
  have hexp : ∀ σ, Real.exp (c * spinProd a σ) = Real.cosh c + spinProd a σ * Real.sinh c := by
    intro σ
    rcases spinProd_eq_or a σ with h | h
    · rw [h, mul_one, one_mul, Real.cosh_add_sinh]
    · rw [h, mul_neg_one, neg_one_mul, ← sub_eq_add_neg, Real.cosh_sub_sinh]
  have hsplit : ∑ σ, F σ * (Real.exp (c * spinProd a σ) - 1) * spinProd e σ
      = (Real.cosh c - 1) * ∑ σ, F σ * spinProd e σ
        + Real.sinh c * ∑ σ, F σ * spinProd (a + e) σ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hexp, spinProd_add]
    ring
  rw [hsplit]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_cosh c)) (hF e))
    (mul_nonneg (Real.sinh_nonneg_iff.mpr hc) (hF _))

theorem SpinPositive.mul_exp_sum {F : (V → Bool) → ℝ} (hF : SpinPositive F) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (a : ι → V → ℕ) :
    SpinPositive fun σ => F σ * Real.exp (∑ i ∈ s, c i * spinProd (a i) σ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hF
  | insert i s hi ih =>
    have h := ih.mul_exp (hc i) (a i)
    simp only [Finset.sum_insert hi, add_comm (c i * _), Real.exp_add, ← mul_assoc]
    exact h

theorem SpinPositive.mul_exp_sum_sub_one {F : (V → Bool) → ℝ} (hF : SpinPositive F) {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (a : ι → V → ℕ) :
    SpinPositive fun σ => F σ * (Real.exp (∑ i ∈ s, c i * spinProd (a i) σ) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro e; simp
  | insert i s hi ih =>
    have h := (ih.mul_exp (hc i) (a i)).add' (hF.mul_exp_sub_one (hc i) (a i))
    have he : (fun σ => F σ * (Real.exp (∑ i ∈ insert i s, c i * spinProd (a i) σ) - 1))
        = fun σ => F σ * (Real.exp (∑ i ∈ s, c i * spinProd (a i) σ) - 1)
          * Real.exp (c i * spinProd (a i) σ) + F σ * (Real.exp (c i * spinProd (a i) σ) - 1) := by
      funext σ
      rw [Finset.sum_insert hi, Real.exp_add]
      ring
    rw [he]
    exact h

theorem SpinPositive.mul_weight {F : (V → Bool) → ℝ} (hF : SpinPositive F) (J : V → V → ℝ)
    (hJ : ∀ u v, 0 ≤ J u v) : SpinPositive fun σ => F σ * weight J 0 σ := by
  simp only [weight_eq_exp_sum]
  refine hF.mul_exp_sum Finset.univ _ (fun i => ?_) _
  rcases i with p | v
  · exact div_nonneg (hJ _ _) zero_le_two
  · exact le_rfl

theorem unit_spinPositive_spinList (z : κ → V) (I : Finset κ) : SpinPositive (spinList z I) := by
  intro e
  rw [spinList_eq_spinProd]
  simp only [← spinProd_add]
  exact sum_spinProd_nonneg _

theorem SpinPositive.sum_nonneg {F : (V → Bool) → ℝ} (hF : SpinPositive F) : 0 ≤ ∑ σ, F σ := by
  have h := hF 0
  simpa [spinProd] using h

/-! ### The weight of two copies -/

/-- The joint weight of two copies `σ`, `ρ` without field, in the coordinates `σ` and `τ = σ ρ`. -/
noncomputable def replicaWeight (J : V → V → ℝ) (σ τ : V → Bool) : ℝ :=
  weight (fun u v => J u v + J u v * (spin (τ u) * spin (τ v))) 0 σ

theorem sum_replicaWeight (J : V → V → ℝ) (F : (V → Bool) → (V → Bool) → ℝ) :
    ∑ σ, ∑ τ, replicaWeight J σ τ * F σ (fun v => σ v == τ v)
      = ∑ σ, ∑ ρ, weight J 0 σ * weight J 0 ρ * F σ ρ := by
  have hinv : ∀ σ : V → Bool, Function.Involutive fun (τ : V → Bool) v => σ v == τ v := by
    intro σ τ
    funext v
    change (σ v == (σ v == τ v)) = τ v
    cases σ v <;> cases τ v <;> rfl
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.sum_comp (hinv σ).toPerm fun ρ => weight J 0 σ * weight J 0 ρ * F σ ρ]
  refine Finset.sum_congr rfl fun τ _ => ?_
  change _ = weight J 0 σ * weight J 0 (fun v => σ v == τ v) * F σ fun v => σ v == τ v
  rw [weight_mul_weight_beq, replicaWeight]
  congr 2
  funext v
  simp

theorem sum_replicaWeight_left (J : V → V → ℝ) (G : (V → Bool) → ℝ) :
    ∑ σ, ∑ τ, replicaWeight J σ τ * G σ = partitionFn J 0 ^ 2 * gibbsMean J 0 G := by
  have hZ := (partitionFn_pos J 0).ne'
  rw [sum_replicaWeight J fun σ _ => G σ]
  have h1 : ∑ σ, ∑ ρ, weight J 0 σ * weight J 0 ρ * G σ
      = (∑ σ, weight J 0 σ * G σ) * partitionFn J 0 := by
    rw [partitionFn, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ => by ring
  rw [h1, gibbsMean]
  field_simp

theorem sum_replicaWeight_right (J : V → V → ℝ) (G : (V → Bool) → ℝ) :
    ∑ σ, ∑ τ, replicaWeight J σ τ * G (fun v => σ v == τ v)
      = partitionFn J 0 ^ 2 * gibbsMean J 0 G := by
  have hZ := (partitionFn_pos J 0).ne'
  rw [sum_replicaWeight J fun _ ρ => G ρ]
  have h1 : ∑ σ, ∑ ρ, weight J 0 σ * weight J 0 ρ * G ρ
      = partitionFn J 0 * ∑ ρ, weight J 0 ρ * G ρ := by
    rw [partitionFn, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ => by ring
  rw [h1, gibbsMean]
  field_simp

theorem unit_one_add_spin_nonneg (a b : Bool) : 0 ≤ 1 + spin a * spin b := by
  cases a <;> cases b <;> norm_num [spin]

theorem replica_coupling_nonneg {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (τ : V → Bool) (u v : V) :
    0 ≤ J u v + J u v * (spin (τ u) * spin (τ v)) := by
  have h := mul_nonneg (hJ u v) (unit_one_add_spin_nonneg (τ u) (τ v))
  linarith

theorem sum_replica_spinList_nonneg {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (τ : V → Bool) (z : κ → V)
    (I : Finset κ) : 0 ≤ ∑ σ, replicaWeight J σ τ * spinList z I σ := by
  have h := ((unit_spinPositive_spinList z I).mul_weight _ (replica_coupling_nonneg hJ τ)).sum_nonneg
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun σ _ => mul_comm _ _))

theorem replicaWeight_flip (J : V → V → ℝ) (σ τ : V → Bool) :
    replicaWeight J σ (fun v => !τ v) = replicaWeight J σ τ := by
  simp only [replicaWeight, spin_not, neg_mul_neg]

theorem unit_sum_flip (F : (V → Bool) → ℝ) :
    ∑ τ : V → Bool, F (fun v => !τ v) = ∑ τ : V → Bool, F τ := by
  have hinv : Function.Involutive fun (τ : V → Bool) v => !τ v := fun τ => by funext v; simp
  exact Equiv.sum_comp hinv.toPerm F

theorem replicaWeight_add (J J' : V → V → ℝ) (σ τ : V → Bool) :
    replicaWeight (fun u v => J u v + J' u v) σ τ = replicaWeight J σ τ * replicaWeight J' σ τ := by
  rw [replicaWeight, replicaWeight, replicaWeight, weight, weight, weight, ← Real.exp_add]
  congr 1
  simp only [interaction, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- **Griffiths' second inequality** for two products of spins. -/
theorem unit_gibbsMean_spinProd_mul {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (a b : V → ℕ) :
    gibbsMean J 0 (spinProd a) * gibbsMean J 0 (spinProd b) ≤ gibbsMean J 0 (spinProd (a + b)) := by
  have hZ := partitionFn_pos J 0
  have h1 := sum_replicaWeight_left J (spinProd (a + b))
  have h2 := sum_replicaWeight J fun σ ρ => spinProd a σ * spinProd b ρ
  have h3 : ∑ σ, ∑ ρ, weight J 0 σ * weight J 0 ρ * (spinProd a σ * spinProd b ρ)
      = partitionFn J 0 ^ 2 * (gibbsMean J 0 (spinProd a) * gibbsMean J 0 (spinProd b)) := by
    have h4 : ∑ σ, ∑ ρ, weight J 0 σ * weight J 0 ρ * (spinProd a σ * spinProd b ρ)
        = (∑ σ, weight J 0 σ * spinProd a σ) * ∑ ρ, weight J 0 ρ * spinProd b ρ := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ => by ring
    rw [h4, gibbsMean, gibbsMean]
    field_simp
  have h5 : 0 ≤ ∑ σ, ∑ τ, (replicaWeight J σ τ * spinProd (a + b) σ
      - replicaWeight J σ τ * (spinProd a σ * spinProd b fun v => σ v == τ v)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun τ _ => ?_
    have h6 : ∑ σ, (replicaWeight J σ τ * spinProd (a + b) σ
        - replicaWeight J σ τ * (spinProd a σ * spinProd b fun v => σ v == τ v))
        = (1 - spinProd b τ) * ∑ σ, replicaWeight J σ τ * spinProd (a + b) σ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [spinProd_beq, spinProd_add]
      ring
    rw [h6]
    exact mul_nonneg (sub_nonneg.mpr (spinProd_le_one b τ))
      (sum_weight_mul_spinProd_nonneg _ (replica_coupling_nonneg hJ τ) 0 (fun _ => le_rfl) _)
  simp only [Finset.sum_sub_distrib] at h5
  rw [h1, h2, h3, ← mul_sub] at h5
  linarith [nonneg_of_mul_nonneg_right h5 (pow_pos hZ 2)]

/-! ### A list at which the copies differ -/

theorem sum_replica_differ_pair (J : V → V → ℝ) (x y : V) :
    ∑ σ, ∑ τ, replicaWeight J σ τ
        * (spin (σ x) * spin (σ y) * if τ x = false ∧ τ y = false then 1 else 0)
      = 1 / 2 * (partitionFn J 0 ^ 2 * gibbsMean J 0 fun σ => spin (σ x) * spin (σ y)) := by
  set P : ℝ := ∑ σ, ∑ τ, replicaWeight J σ τ
        * (spin (σ x) * spin (σ y) * if τ x = false ∧ τ y = false then 1 else 0) with hP
  have h1 : ∑ σ, ∑ τ, replicaWeight J σ τ
        * (spin (σ x) * spin (σ y) * if τ x = true ∧ τ y = true then 1 else 0) = P := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← unit_sum_flip]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [replicaWeight_flip]
    simp only [Bool.not_eq_true']
  have h2 := sum_replicaWeight_left J fun σ => spin (σ x) * spin (σ y)
  have h3 := sum_replicaWeight_right J fun σ => spin (σ x) * spin (σ y)
  have h4 : (∑ σ, ∑ τ, replicaWeight J σ τ
        * (spin (σ x) * spin (σ y) * if τ x = true ∧ τ y = true then 1 else 0)) + P
      = 1 / 2 * ((∑ σ, ∑ τ, replicaWeight J σ τ * (spin (σ x) * spin (σ y)))
        + ∑ σ, ∑ τ, replicaWeight J σ τ * (spin (σ x == τ x) * spin (σ y == τ y))) := by
    rw [hP, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [spin_beq, spin_beq]
    cases hx : τ x <;> cases hy : τ y <;> cases hx' : σ x <;> cases hy' : σ y <;> norm_num [spin] <;> ring
  rw [h1, h2, h3] at h4
  linarith

theorem sum_replica_differ_le {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (z : κ → V) {I : Finset κ}
    (hI : I.Nonempty) :
    ∑ σ, ∑ τ, replicaWeight J σ τ * (spinList z I σ * if ∀ j ∈ I, τ (z j) = false then 1 else 0)
      ≤ 1 / 2 * (partitionFn J 0 ^ 2 * gibbsMean J 0 (spinList z I)) := by
  rw [← sum_replicaWeight_left J (spinList z I)]
  set a : (V → Bool) → ℝ := fun τ => ∑ σ, replicaWeight J σ τ * spinList z I σ with ha
  have ha0 : ∀ τ, 0 ≤ a τ := fun τ => sum_replica_spinList_nonneg hJ τ z I
  have hflip : ∀ τ, a (fun v => !τ v) = a τ := fun τ => by simp only [ha, replicaWeight_flip]
  have e1 : ∑ σ, ∑ τ, replicaWeight J σ τ
        * (spinList z I σ * if ∀ j ∈ I, τ (z j) = false then 1 else 0)
      = ∑ τ, a τ * if ∀ j ∈ I, τ (z j) = false then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [ha, Finset.sum_mul, mul_assoc]
  have e2 : ∑ σ, ∑ τ, replicaWeight J σ τ * spinList z I σ = ∑ τ, a τ := Finset.sum_comm
  have e3 : (∑ τ, a τ * if ∀ j ∈ I, τ (z j) = false then 1 else 0)
      = ∑ τ, a τ * if ∀ j ∈ I, τ (z j) = true then 1 else 0 := by
    rw [← unit_sum_flip]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hflip]
    simp only [Bool.not_eq_false']
  obtain ⟨i, hi⟩ := hI
  have e4 : (∑ τ, a τ * if ∀ j ∈ I, τ (z j) = false then 1 else 0)
      + (∑ τ, a τ * if ∀ j ∈ I, τ (z j) = true then 1 else 0) ≤ ∑ τ, a τ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun τ _ => ?_
    have h0 := ha0 τ
    by_cases h1 : ∀ j ∈ I, τ (z j) = false
    · have h2 : ¬ ∀ j ∈ I, τ (z j) = true := fun h => by
        have := h1 i hi; rw [h i hi] at this; exact Bool.noConfusion this
      rw [if_pos h1, if_neg h2]; linarith
    · rw [if_neg h1]; split_ifs <;> linarith
  rw [e1, e2]
  linarith

/-! ### Independence of two sets of sites -/

theorem unit_sum_nonneg_of_split (C : Finset V) (g₁ g₂ : (V → Bool) → (V → Bool) → ℝ)
    (h₁ : ∀ σ σ' τ τ', (∀ v ∈ C, σ v = σ' v) → (∀ v ∈ C, τ v = τ' v) → g₁ σ τ = g₁ σ' τ')
    (h₂ : ∀ σ σ' τ τ', (∀ v, v ∉ C → σ v = σ' v) → (∀ v, v ∉ C → τ v = τ' v) → g₂ σ τ = g₂ σ' τ')
    (hn₁ : 0 ≤ ∑ σ, ∑ τ, g₁ σ τ) (hn₂ : 0 ≤ ∑ σ, ∑ τ, g₂ σ τ) :
    0 ≤ ∑ σ, ∑ τ, g₁ σ τ * g₂ σ τ := by
  set mix : (V → Bool) → (V → Bool) → V → Bool := fun a b v => if v ∈ C then a v else b v with hmix
  have hin : ∀ a b, ∀ v ∈ C, a v = mix a b v := fun a b v hv => by simp only [hmix, if_pos hv]
  have hout : ∀ a b, ∀ v, v ∉ C → b v = mix a b v := fun a b v hv => by simp only [hmix, if_neg hv]
  have hmm : ∀ a b, mix (mix a b) (mix b a) = a := fun a b => by
    funext v; simp only [hmix]; split_ifs <;> rfl
  let Φ : (((V → Bool) × (V → Bool)) × ((V → Bool) × (V → Bool))) →
      (((V → Bool) × (V → Bool)) × ((V → Bool) × (V → Bool))) :=
    fun q => ((mix q.1.1 q.2.1, mix q.1.2 q.2.2), (mix q.2.1 q.1.1, mix q.2.2 q.1.2))
  have hΦ : Function.Involutive Φ := fun q => by simp only [Φ, hmm]
  set hh : (V → Bool) × (V → Bool) → ℝ := fun p => g₁ p.1 p.2 * g₂ p.1 p.2 with hhh
  have e1 : (∑ σ, ∑ τ, g₁ σ τ) * (∑ σ, ∑ τ, g₂ σ τ) = ∑ q, hh (Φ q).1 := by
    rw [← Fintype.sum_prod_type' g₁, ← Fintype.sum_prod_type' g₂, Finset.sum_mul_sum,
      ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [hhh, Φ]
    rw [h₁ q.1.1 _ q.1.2 _ (hin q.1.1 q.2.1) (hin q.1.2 q.2.2),
      h₂ q.2.1 _ q.2.2 _ (hout q.1.1 q.2.1) (hout q.1.2 q.2.2)]
  have e2 : ∑ q, hh (Φ q).1 = ∑ q : ((V → Bool) × (V → Bool)) × ((V → Bool) × (V → Bool)), hh q.1 :=
    Equiv.sum_comp hΦ.toPerm fun q => hh q.1
  have e3 : ∑ q : ((V → Bool) × (V → Bool)) × ((V → Bool) × (V → Bool)), hh q.1
      = (Fintype.card ((V → Bool) × (V → Bool)) : ℝ) * ∑ p, hh p := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (0 : ℝ) < Fintype.card ((V → Bool) × (V → Bool)) := by
    exact_mod_cast Fintype.card_pos
  have h := mul_nonneg hn₁ hn₂
  rw [e1, e2, e3] at h
  have h' := nonneg_of_mul_nonneg_right h hcard
  rwa [Fintype.sum_prod_type] at h'

end Finite

end IsingMag
