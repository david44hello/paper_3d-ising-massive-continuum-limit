-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.UnitReplica

/-!
# The covariance of a pair of spins with a list of spins

* `replica_gap_nonneg`: two copies of a ferromagnet, and a set on which they agree.  A list of spins at which
  they differ costs at most the sum over pairs of this list, each with the mean of the other spins.
-/

@[expose] public section

namespace IsingMag

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V] {κ : Type*} [DecidableEq κ]

/-! ### Cutting the couplings between a set and one more site -/

/-- The couplings `J` without the ones between `C` and `v`. -/
def cutCoupling (J : V → V → ℝ) (C : Finset V) (v a b : V) : ℝ :=
  if (a ∈ C ∧ b = v) ∨ (a = v ∧ b ∈ C) then 0 else J a b

omit [Fintype V] in
theorem cutCoupling_nonneg {J : V → V → ℝ} (hJ : ∀ a b, 0 ≤ J a b) (C : Finset V) (v a b : V) :
    0 ≤ cutCoupling J C v a b := by
  rw [cutCoupling]; split_ifs
  · exact le_rfl
  · exact hJ a b

omit [Fintype V] in
theorem cutCoupling_le {J : V → V → ℝ} (hJ : ∀ a b, 0 ≤ J a b) (C : Finset V) (v a b : V) :
    cutCoupling J C v a b ≤ J a b := by
  rw [cutCoupling]; split_ifs
  · exact hJ a b
  · exact le_rfl

omit [Fintype V] in
theorem cutCoupling_symm {J : V → V → ℝ} (hJ : ∀ a b, J a b = J b a) (C : Finset V) (v a b : V) :
    cutCoupling J C v a b = cutCoupling J C v b a := by
  rw [cutCoupling, cutCoupling, hJ a b]
  refine if_congr ?_ rfl rfl
  tauto

theorem replicaWeight_cut {J : V → V → ℝ} (hJ : ∀ a b, J a b = J b a) {C : Finset V} {v : V}
    (hv : v ∉ C) (σ τ : V → Bool) :
    replicaWeight J σ τ = replicaWeight (cutCoupling J C v) σ τ
      * Real.exp (∑ u ∈ C, J u v * (1 + spin (τ u) * spin (τ v)) * (spin (σ u) * spin (σ v))) := by
  rw [replicaWeight, replicaWeight, weight, weight, ← Real.exp_add]
  congr 1
  simp only [interaction, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  set A : V → V → ℝ := fun a b =>
    (J a b + J a b * (spin (τ a) * spin (τ b))) * (spin (σ a) * spin (σ b)) with hA
  have hAs : ∀ a b, A a b = A b a := fun a b => by simp only [hA, hJ a b]; ring
  have hpt : ∀ a b, A a b
      = (cutCoupling J C v a b + cutCoupling J C v a b * (spin (τ a) * spin (τ b)))
          * (spin (σ a) * spin (σ b))
        + ((if b = v then if a ∈ C then A a v else 0 else 0)
          + if a = v then if b ∈ C then A b v else 0 else 0) := by
    intro a b
    by_cases hb : b = v
    · by_cases ha : a = v
      · rw [hb, ha]; simp [cutCoupling, hv, hA]
      · by_cases haC : a ∈ C
        · rw [hb]; simp [cutCoupling, haC, ha, hA]
        · rw [hb]; simp [cutCoupling, haC, ha, hA]
    · by_cases ha : a = v
      · by_cases hbC : b ∈ C
        · rw [ha, hAs v b]; simp [cutCoupling, hb, hbC]
        · rw [ha]; simp [cutCoupling, hb, hbC, hA]
      · simp [cutCoupling, hb, ha, hA]
  have hsum : ∑ a, ∑ b, A a b
      = (∑ a, ∑ b, (cutCoupling J C v a b + cutCoupling J C v a b * (spin (τ a) * spin (τ b)))
          * (spin (σ a) * spin (σ b))) + 2 * ∑ u ∈ C, A u v := by
    have h1 : ∑ a, ∑ b, (if b = v then if a ∈ C then A a v else 0 else 0) = ∑ u ∈ C, A u v := by
      simp [Finset.sum_ite_mem]
    have h2 : ∑ a, ∑ b, (if a = v then if b ∈ C then A b v else 0 else 0) = ∑ u ∈ C, A u v := by
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_mem]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hpt a b]
    simp only [Finset.sum_add_distrib]
    rw [h1, h2]
    ring
  change 1 / 2 * ∑ a, ∑ b, A a b = _
  rw [hsum, mul_add, ← mul_assoc]
  norm_num
  exact Finset.sum_congr rfl fun u _ => by simp only [hA]; ring

/-! ### The gap between a list and its pairs -/

/-- The sum over the pairs `{i, b}` of the list `I` with coefficients `c b`, minus the whole list, at sites
where the two copies differ. -/
noncomputable def replicaGap (c : κ → ℝ) (z : κ → V) (I : Finset κ) (i : κ) (σ τ : V → Bool) : ℝ :=
  (∑ b ∈ I.erase i, c b * (spin (σ (z i)) * spin (σ (z b))
      * if τ (z i) = false ∧ τ (z b) = false then 1 else 0))
    - spinList z I σ * if ∀ j ∈ I, τ (z j) = false then 1 else 0

/-- The same without the sites in `C`. -/
noncomputable def replicaGapOff (C : Finset V) (c : κ → ℝ) (z : κ → V) (I : Finset κ) (i : κ)
    (σ τ : V → Bool) : ℝ :=
  (∑ b ∈ I.erase i, c b * (spin (σ (z i)) * spin (σ (z b))
      * if (z i ∉ C ∧ z b ∉ C) ∧ (τ (z i) = false ∧ τ (z b) = false) then 1 else 0))
    - spinList z I σ * if ∀ j ∈ I, z j ∉ C ∧ τ (z j) = false then 1 else 0

omit [Fintype V] in
theorem replicaGap_eq_off {C : Finset V} {τ : V → Bool} (hτ : ∀ v ∈ C, τ v = true) (c : κ → ℝ)
    (z : κ → V) (I : Finset κ) (i : κ) (σ : V → Bool) :
    replicaGap c z I i σ τ = replicaGapOff C c z I i σ τ := by
  have h : ∀ j, τ (z j) = false → z j ∉ C := fun j hj hC => by
    rw [hτ _ hC] at hj; exact Bool.noConfusion hj
  rw [replicaGap, replicaGapOff]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    congr 2
    exact if_congr ⟨fun hh => ⟨⟨h _ hh.1, h _ hh.2⟩, hh⟩, fun hh => hh.2⟩ rfl rfl
  · congr 1
    exact if_congr ⟨fun hh j hj => ⟨h _ (hh j hj), hh j hj⟩, fun hh j hj => (hh j hj).2⟩ rfl rfl

theorem sum_replicaGapOff_nonneg {J J₀ : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v)
    (hJJ : ∀ u v, J u v ≤ J₀ u v) (C : Finset V) (z : κ → V) {I : Finset κ} {i : κ} (hi : i ∈ I) :
    0 ≤ ∑ σ, ∑ τ, replicaWeight J σ τ * replicaGapOff C
      (fun b => gibbsMean J₀ 0 (spinList z ((I.erase i).erase b))) z I i σ τ := by
  set c : κ → ℝ := fun b => gibbsMean J₀ 0 (spinList z ((I.erase i).erase b)) with hc
  have hJ₀ : ∀ u v, 0 ≤ J₀ u v := fun u v => (hJ u v).trans (hJJ u v)
  have hc0 : ∀ b, 0 ≤ c b := fun b => gibbsMean_spinList_nonneg J₀ hJ₀ 0 (fun _ => le_rfl) z _
  set p : κ → (V → Bool) → (V → Bool) → ℝ := fun b σ τ => spin (σ (z i)) * spin (σ (z b))
      * if (z i ∉ C ∧ z b ∉ C) ∧ (τ (z i) = false ∧ τ (z b) = false) then 1 else 0 with hp
  set q : (V → Bool) → (V → Bool) → ℝ := fun σ τ =>
    spinList z I σ * if ∀ j ∈ I, z j ∉ C ∧ τ (z j) = false then 1 else 0 with hq
  have hexp : ∑ σ, ∑ τ, replicaWeight J σ τ * replicaGapOff C c z I i σ τ
      = (∑ b ∈ I.erase i, c b * ∑ σ, ∑ τ, replicaWeight J σ τ * p b σ τ)
        - ∑ σ, ∑ τ, replicaWeight J σ τ * q σ τ := by
    have h1 : ∑ b ∈ I.erase i, c b * ∑ σ, ∑ τ, replicaWeight J σ τ * p b σ τ
        = ∑ σ, ∑ τ, ∑ b ∈ I.erase i, c b * (replicaWeight J σ τ * p b σ τ) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [replicaGapOff, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by simp only [hp]; ring
  rw [hexp, sub_nonneg]
  have hpair : ∀ x y : V, ∀ τ, 0 ≤ ∑ σ, replicaWeight J σ τ * (spin (σ x) * spin (σ y)) := by
    intro x y τ
    have h1 := sum_weight_mul_spinProd_nonneg _ (replica_coupling_nonneg hJ τ) 0 (fun _ => le_rfl)
      (Pi.single x 1 + Pi.single y 1)
    simp only [spinProd_add, spinProd_single] at h1
    exact h1
  by_cases hall : ∀ j ∈ I, z j ∉ C
  · have hq' : ∀ σ τ, q σ τ = spinList z I σ * if ∀ j ∈ I, τ (z j) = false then 1 else 0 := by
      intro σ τ
      simp only [hq]
      congr 1
      exact if_congr ⟨fun hh j hj => (hh j hj).2, fun hh j hj => ⟨hall j hj, hh j hj⟩⟩ rfl rfl
    have hp' : ∀ b ∈ I.erase i, ∑ σ, ∑ τ, replicaWeight J σ τ * p b σ τ
        = 1 / 2 * (partitionFn J 0 ^ 2 * gibbsMean J 0 fun σ => spin (σ (z i)) * spin (σ (z b))) := by
      intro b hb
      rw [← sum_replica_differ_pair]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
      simp only [hp]
      congr 2
      exact if_congr ⟨fun hh => hh.2,
        fun hh => ⟨⟨hall i hi, hall b (Finset.mem_of_mem_erase hb)⟩, hh⟩⟩ rfl rfl
    have h1 := sum_replica_differ_le hJ z ⟨i, hi⟩
    simp only [hq']
    refine h1.trans ?_
    rw [Finset.sum_congr rfl fun b hb => by rw [hp' b hb]]
    have h2 := gibbsMean_spinList_le J hJ z I hi
    have h3 : ∀ b ∈ I.erase i, gibbsMean J 0 (fun σ => spin (σ (z i)) * spin (σ (z b)))
          * gibbsMean J 0 (spinList z ((I.erase i).erase b))
        ≤ c b * gibbsMean J 0 fun σ => spin (σ (z i)) * spin (σ (z b)) := by
      intro b _
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_
        (gibbsMean_pair_nonneg J hJ 0 (fun _ => le_rfl) (z i) (z b))
      simp only [hc]
      rw [spinList_eq_spinProd]
      exact gibbsMean_spinProd_mono J J₀ hJ hJJ 0 0 (fun _ => le_rfl) (fun _ => le_rfl) _
    have h4 := h2.trans (Finset.sum_le_sum h3)
    have hZ : 0 ≤ 1 / 2 * partitionFn J 0 ^ 2 := by positivity
    calc 1 / 2 * (partitionFn J 0 ^ 2 * gibbsMean J 0 (spinList z I))
        = 1 / 2 * partitionFn J 0 ^ 2 * gibbsMean J 0 (spinList z I) := by ring
      _ ≤ 1 / 2 * partitionFn J 0 ^ 2 * ∑ b ∈ I.erase i,
          c b * gibbsMean J 0 fun σ => spin (σ (z i)) * spin (σ (z b)) :=
          mul_le_mul_of_nonneg_left h4 hZ
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
  · have hq' : ∀ σ τ, q σ τ = 0 := by
      intro σ τ
      simp only [hq]
      rw [if_neg fun hh => hall fun j hj => (hh j hj).1, mul_zero]
    simp only [hq', mul_zero, Finset.sum_const_zero]
    refine Finset.sum_nonneg fun b _ => mul_nonneg (hc0 b) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun τ _ => ?_
    simp only [hp, ← mul_assoc, ← Finset.sum_mul]
    refine mul_nonneg ?_ (by split_ifs <;> norm_num)
    simpa only [mul_assoc] using hpair (z i) (z b) τ

/-! ### Exploring the set on which the copies agree -/

theorem replica_gap_base {J J₀ : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (hsymm : ∀ u v, J u v = J v u)
    (hJJ : ∀ u v, J u v ≤ J₀ u v) (z : κ → V) {I : Finset κ} {i : κ} (hi : i ∈ I) (C : Finset V)
    (hcut : ∀ u ∈ C, ∀ v, v ∉ C → J u v = 0) {f : (V → Bool) → ℝ} (hf : SpinPositive f)
    (hfC : DependsOn f (C : Set V)) :
    0 ≤ ∑ σ, ∑ τ, (if ∀ v ∈ C, τ v = true then f σ else 0) * (replicaWeight J σ τ
      * replicaGap (fun b => gibbsMean J₀ 0 (spinList z ((I.erase i).erase b))) z I i σ τ) := by
  set c : κ → ℝ := fun b => gibbsMean J₀ 0 (spinList z ((I.erase i).erase b)) with hc
  set Jin : V → V → ℝ := fun a b => if a ∈ C ∧ b ∈ C then J a b else 0 with hin
  set Jout : V → V → ℝ := fun a b => if a ∉ C ∧ b ∉ C then J a b else 0 with hout
  have hin0 : ∀ a b, 0 ≤ Jin a b := fun a b => by
    simp only [hin]; split_ifs
    · exact hJ a b
    · exact le_rfl
  have hout0 : ∀ a b, 0 ≤ Jout a b := fun a b => by
    simp only [hout]; split_ifs
    · exact hJ a b
    · exact le_rfl
  have houtle : ∀ a b, Jout a b ≤ J₀ a b := fun a b => by
    simp only [hout]; split_ifs
    · exact hJJ a b
    · exact (hJ a b).trans (hJJ a b)
  have hsplit : J = fun a b => Jin a b + Jout a b := by
    funext a b
    by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;> simp only [hin, hout, ha, hb]
    · simp
    · simp [hcut a ha b hb]
    · simp [hsymm a b, hcut b hb a ha]
    · simp
  have hpt : ∀ σ τ, (if ∀ v ∈ C, τ v = true then f σ else 0) * (replicaWeight J σ τ
        * replicaGap c z I i σ τ)
      = ((if ∀ v ∈ C, τ v = true then f σ else 0) * replicaWeight Jin σ τ)
        * (replicaWeight Jout σ τ * replicaGapOff C c z I i σ τ) := by
    intro σ τ
    by_cases hτ : ∀ v ∈ C, τ v = true
    · rw [hsplit, replicaWeight_add, replicaGap_eq_off hτ]
      ring
    · rw [if_neg hτ]; ring
  simp only [hpt]
  refine unit_sum_nonneg_of_split C (fun σ τ => (if ∀ v ∈ C, τ v = true then f σ else 0)
      * replicaWeight Jin σ τ) (fun σ τ => replicaWeight Jout σ τ * replicaGapOff C c z I i σ τ)
    ?_ ?_ ?_ (sum_replicaGapOff_nonneg hout0 houtle C z hi)
  · intro σ σ' τ τ' hσ hτ
    have h1 : f σ = f σ' := hfC fun v hv => hσ v (Finset.mem_coe.mp hv)
    have h2 : (∀ v ∈ C, τ v = true) ↔ ∀ v ∈ C, τ' v = true :=
      ⟨fun h v hv => by rw [← hτ v hv]; exact h v hv, fun h v hv => by rw [hτ v hv]; exact h v hv⟩
    have h3 : replicaWeight Jin σ τ = replicaWeight Jin σ' τ' := by
      rw [replicaWeight, replicaWeight, weight, weight, interaction, interaction]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      congr 2
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a ∈ C ∧ b ∈ C
      · rw [hσ a hab.1, hσ b hab.2, hτ a hab.1, hτ b hab.2]
      · simp only [hin, if_neg hab]; ring
    change _ * _ = _ * _
    rw [h1, h3, if_congr h2 rfl rfl]
  · intro σ σ' τ τ' hσ hτ
    have h3 : replicaWeight Jout σ τ = replicaWeight Jout σ' τ' := by
      rw [replicaWeight, replicaWeight, weight, weight, interaction, interaction]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      congr 2
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a ∉ C ∧ b ∉ C
      · rw [hσ a hab.1, hσ b hab.2, hτ a hab.1, hτ b hab.2]
      · simp only [hout, if_neg hab]; ring
    have h4 : replicaGapOff C c z I i σ τ = replicaGapOff C c z I i σ' τ' := by
      rw [replicaGapOff, replicaGapOff]
      congr 1
      · refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : z i ∉ C ∧ z b ∉ C
        · rw [hσ _ hb.1, hσ _ hb.2, hτ _ hb.1, hτ _ hb.2]
        · rw [if_neg fun h => hb h.1, if_neg fun h => hb h.1]; simp only [mul_zero]
      · by_cases hall : ∀ j ∈ I, z j ∉ C
        · have h5 : spinList z I σ = spinList z I σ' :=
            Finset.prod_congr rfl fun j hj => by rw [hσ _ (hall j hj)]
          rw [h5]
          congr 1
          refine if_congr ⟨fun h j hj => ?_, fun h j hj => ?_⟩ rfl rfl
          · rw [← hτ _ (hall j hj)]; exact h j hj
          · rw [hτ _ (hall j hj)]; exact h j hj
        · rw [if_neg fun h => hall fun j hj => (h j hj).1,
            if_neg fun h => hall fun j hj => (h j hj).1, mul_zero, mul_zero]
    change _ * _ = _ * _
    rw [h3, h4]
  · rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun τ _ => ?_
    by_cases hτ : ∀ v ∈ C, τ v = true
    · simp only [if_pos hτ]
      exact (hf.mul_weight _ (replica_coupling_nonneg hin0 τ)).sum_nonneg
    · simp only [if_neg hτ, zero_mul, Finset.sum_const_zero, le_refl]

/-- The general step of the exploration.  `D` contains the sites outside `C` that may still be coupled
to `C`. -/
theorem replica_gap_nonneg {J₀ : V → V → ℝ} (z : κ → V) {I : Finset κ} {i : κ} (hi : i ∈ I) :
    ∀ (n : ℕ) (C : Finset V), Cᶜ.card = n → ∀ (D : Finset V) (J : V → V → ℝ), (∀ u v, 0 ≤ J u v) →
      (∀ u v, J u v = J v u) → (∀ u v, J u v ≤ J₀ u v) →
      (∀ u ∈ C, ∀ v, v ∉ C → v ∉ D → J u v = 0) → ∀ f : (V → Bool) → ℝ, SpinPositive f →
      DependsOn f (C : Set V) →
        0 ≤ ∑ σ, ∑ τ, (if ∀ v ∈ C, τ v = true then f σ else 0) * (replicaWeight J σ τ
          * replicaGap (fun b => gibbsMean J₀ 0 (spinList z ((I.erase i).erase b))) z I i σ τ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro C hC D
  induction D using Finset.induction_on with
  | empty =>
    intro J hJ hsymm hJJ hcut f hf hfC
    exact replica_gap_base hJ hsymm hJJ z hi C (fun u hu v hv => hcut u hu v hv (Finset.notMem_empty v))
      hf hfC
  | insert v D hvD ihD =>
    intro J hJ hsymm hJJ hcut f hf hfC
    by_cases hvC : v ∈ C
    · refine ihD J hJ hsymm hJJ (fun u hu w hw hwD => hcut u hu w hw fun h => ?_) f hf hfC
      rcases Finset.mem_insert.mp h with h | h
      · exact hw (h ▸ hvC)
      · exact hwD h
    set c : κ → ℝ := fun b => gibbsMean J₀ 0 (spinList z ((I.erase i).erase b)) with hc
    set J₁ := cutCoupling J C v with hJ₁
    have h10 : ∀ a b, 0 ≤ J₁ a b := cutCoupling_nonneg hJ C v
    have h1s : ∀ a b, J₁ a b = J₁ b a := cutCoupling_symm hsymm C v
    have h1l : ∀ a b, J₁ a b ≤ J₀ a b := fun a b => (cutCoupling_le hJ C v a b).trans (hJJ a b)
    set f' : (V → Bool) → ℝ := fun σ => f σ * (Real.exp (∑ u ∈ C, 2 * J u v
      * spinProd (Pi.single u 1 + Pi.single v 1) σ) - 1) with hf'
    have hf'p : SpinPositive f' := hf.mul_exp_sum_sub_one C (fun u => 2 * J u v)
      (fun u => mul_nonneg zero_le_two (hJ u v)) _
    have hf'C : DependsOn f' ((insert v C : Finset V) : Set V) := by
      intro σ σ' h
      have h1 : ∀ u ∈ C, σ u = σ' u := fun u hu => h u (by simp [hu])
      have h2 : σ v = σ' v := h v (by simp)
      simp only [hf', spinProd_add, spinProd_single]
      rw [hfC fun u hu => h1 u (Finset.mem_coe.mp hu), h2]
      congr 3
      exact Finset.sum_congr rfl fun u hu => by rw [h1 u hu]
    have hI := ihD J₁ h10 h1s h1l (fun u hu w hw hwD => by
      by_cases hwv : w = v
      · simp only [hJ₁, cutCoupling]; rw [if_pos (Or.inl ⟨hu, hwv⟩)]
      · have h2 := hcut u hu w hw (by simp [hwv, hwD])
        exact le_antisymm ((cutCoupling_le hJ C v u w).trans h2.le) (h10 u w)) f hf hfC
    have hlt : (insert v C)ᶜ.card < n := by
      rw [← hC]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun h => ?_⟩)
      · exact Finset.compl_subset_compl.mpr (Finset.subset_insert v C)
      · have h2 : v ∈ Cᶜ := Finset.mem_compl.mpr hvC
        rw [← h] at h2
        exact Finset.mem_compl.mp h2 (Finset.mem_insert_self v C)
    have hII := ihn _ hlt (insert v C) rfl Finset.univ J₁ h10 h1s h1l
      (fun u _ w _ hw => absurd (Finset.mem_univ w) hw) f' hf'p hf'C
    refine (add_nonneg hI hII).trans (le_of_eq ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hτ : ∀ u ∈ C, τ u = true
    · rw [replicaWeight_cut hsymm hvC σ τ]
      cases hv : τ v with
      | true =>
        have h1 : ∀ u ∈ insert v C, τ u = true := by
          intro u hu
          rcases Finset.mem_insert.mp hu with h | h
          · rw [h, hv]
          · exact hτ u h
        have h2 : ∑ u ∈ C, J u v * (1 + spin (τ u) * spin true) * (spin (σ u) * spin (σ v))
            = ∑ u ∈ C, 2 * J u v * spinProd (Pi.single u 1 + Pi.single v 1) σ := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [hτ u hu, spinProd_add, spinProd_single, spinProd_single]
          norm_num [spin]; ring
        rw [if_pos hτ, if_pos h1, h2]
        simp only [hf']
        ring
      | false =>
        have h1 : ¬ ∀ u ∈ insert v C, τ u = true := fun h => by
          have := h v (Finset.mem_insert_self v C)
          rw [hv] at this; exact Bool.noConfusion this
        have h2 : ∑ u ∈ C, J u v * (1 + spin (τ u) * spin false) * (spin (σ u) * spin (σ v)) = 0 := by
          refine Finset.sum_eq_zero fun u hu => ?_
          rw [hτ u hu]
          norm_num [spin]
        rw [if_neg h1, h2, Real.exp_zero]
        ring
    · have h1 : ¬ ∀ u ∈ insert v C, τ u = true := fun h =>
        hτ fun u hu => h u (Finset.mem_insert_of_mem hu)
      rw [if_neg hτ, if_neg h1]
      ring

/-! ### Two lists -/

/-- The sum over two copies that agree on the list `X` and differ on the list `I`. -/
noncomputable def replicaPair (J : V → V → ℝ) (z : κ → V) (X I : Finset κ) : ℝ :=
  ∑ σ, ∑ τ, (if ∀ j ∈ X, τ (z j) = true then spinList z X σ else 0)
    * (replicaWeight J σ τ * (spinList z I σ * if ∀ j ∈ I, τ (z j) = false then 1 else 0))

theorem replicaPair_nonneg {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (z : κ → V) (X I : Finset κ) :
    0 ≤ replicaPair J z X I := by
  rw [replicaPair, Finset.sum_comm]
  refine Finset.sum_nonneg fun τ _ => ?_
  have h1 := sum_weight_mul_spinProd_nonneg _ (replica_coupling_nonneg hJ τ) 0 (fun _ => le_rfl)
    ((∑ i ∈ X, Pi.single (z i) 1) + ∑ i ∈ I, Pi.single (z i) 1)
  have h2 : ∀ σ, (if ∀ j ∈ X, τ (z j) = true then spinList z X σ else 0)
        * (replicaWeight J σ τ * (spinList z I σ * if ∀ j ∈ I, τ (z j) = false then 1 else 0))
      = (replicaWeight J σ τ * spinProd ((∑ i ∈ X, Pi.single (z i) 1) + ∑ i ∈ I, Pi.single (z i) 1) σ)
        * ((if ∀ j ∈ X, τ (z j) = true then 1 else 0)
          * if ∀ j ∈ I, τ (z j) = false then 1 else 0) := by
    intro σ
    rw [spinProd_add, ← spinList_eq_spinProd, ← spinList_eq_spinProd]
    split_ifs <;> ring
  simp only [h2, ← Finset.sum_mul]
  exact mul_nonneg h1 (mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))

theorem replicaPair_symm (J : V → V → ℝ) (z : κ → V) (X I : Finset κ) :
    replicaPair J z X I = replicaPair J z I X := by
  rw [replicaPair, replicaPair]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← unit_sum_flip]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [replicaWeight_flip, Bool.not_eq_true', Bool.not_eq_false']
  split_ifs <;> ring

theorem replicaPair_le {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (hsymm : ∀ u v, J u v = J v u)
    (z : κ → V) (X : Finset κ) {I : Finset κ} {i : κ} (hi : i ∈ I) :
    replicaPair J z X I ≤ ∑ b ∈ I.erase i,
      gibbsMean J 0 (spinList z ((I.erase i).erase b)) * replicaPair J z X {i, b} := by
  have hdep : DependsOn (spinList z X) ((X.image z : Finset V) : Set V) := fun σ σ' h =>
    Finset.prod_congr rfl fun j hj => by
      rw [h (z j) (Finset.mem_coe.mpr (Finset.mem_image_of_mem z hj))]
  have h := replica_gap_nonneg (J₀ := J) z hi _ (X.image z) rfl Finset.univ J hJ hsymm
    (fun _ _ => le_rfl) (fun u _ w _ hw => absurd (Finset.mem_univ w) hw) (spinList z X)
    (unit_spinPositive_spinList z X) hdep
  refine sub_nonneg.mp (h.trans (le_of_eq ?_))
  have h1 : ∑ b ∈ I.erase i, gibbsMean J 0 (spinList z ((I.erase i).erase b)) * replicaPair J z X {i, b}
      = ∑ σ, ∑ τ, ∑ b ∈ I.erase i, gibbsMean J 0 (spinList z ((I.erase i).erase b))
        * ((if ∀ j ∈ X, τ (z j) = true then spinList z X σ else 0) * (replicaWeight J σ τ
          * (spinList z {i, b} σ * if ∀ j ∈ ({i, b} : Finset κ), τ (z j) = false then 1 else 0))) := by
    simp only [replicaPair, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm
  rw [h1, replicaPair, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h2 : (∀ v ∈ X.image z, τ v = true) ↔ ∀ j ∈ X, τ (z j) = true := Finset.forall_mem_image
  rw [if_congr h2 rfl rfl, replicaGap, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun b hb => ?_
  have hib : i ≠ b := (Finset.ne_of_mem_erase hb).symm
  have h3 : spinList z {i, b} σ = spin (σ (z i)) * spin (σ (z b)) := Finset.prod_pair hib
  have h4 : (∀ j ∈ ({i, b} : Finset κ), τ (z j) = false) ↔ τ (z i) = false ∧ τ (z b) = false := by
    simp
  rw [h3, if_congr h4 rfl rfl]
  ring

theorem replicaPair_le_pairs {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (hsymm : ∀ u v, J u v = J v u)
    (z : κ → V) {X I : Finset κ} {p i : κ} (hp : p ∈ X) (hi : i ∈ I) :
    replicaPair J z X I ≤ ∑ b ∈ I.erase i, ∑ a ∈ X.erase p,
      gibbsMean J 0 (spinList z ((I.erase i).erase b))
        * (gibbsMean J 0 (spinList z ((X.erase p).erase a)) * replicaPair J z {p, a} {i, b}) := by
  refine (replicaPair_le hJ hsymm z X hi).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_
    (gibbsMean_spinList_nonneg J hJ 0 (fun _ => le_rfl) z _)
  rw [replicaPair_symm]
  refine (replicaPair_le hJ hsymm z {i, b} hp).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun a _ => by rw [replicaPair_symm]

/-! ### The covariance -/

theorem unit_spinList_insert_insert (z : κ → V) {p q : κ} (hpq : p ≠ q) {A : Finset κ} (hp : p ∉ A)
    (hq : q ∉ A) (σ : V → Bool) :
    spinList z (insert p (insert q A)) σ = spin (σ (z p)) * spin (σ (z q)) * spinList z A σ := by
  rw [spinList, Finset.prod_insert (by simp [hpq, hp]), Finset.prod_insert hq, spinList]
  ring

/-- The covariance of a pair with a list as a sum over the ways to divide the list. -/
theorem cov_eq_sum_replicaPair (J : V → V → ℝ) (z : κ → V) {p q : κ} (hpq : p ≠ q) {A : Finset κ}
    (hp : p ∉ A) (hq : q ∉ A) :
    partitionFn J 0 ^ 2 * (gibbsMean J 0 (spinList z (insert p (insert q A)))
        - gibbsMean J 0 (spinList z {p, q}) * gibbsMean J 0 (spinList z A))
      = 4 * ∑ X ∈ A.powerset, replicaPair J z (insert p X) (insert q (A \ X)) := by
  have hZ := (partitionFn_pos J 0).ne'
  have hpair : ∀ σ : V → Bool, spinList z {p, q} σ = spin (σ (z p)) * spin (σ (z q)) := fun σ =>
    Finset.prod_pair hpq
  set F : Bool → (V → Bool) → (V → Bool) → ℝ := fun b σ τ => replicaWeight J σ τ
    * (spin (σ (z p)) * spin (σ (z q)) * spinList z A σ
      * if τ (z p) = b ∧ τ (z q) = !b then 1 else 0) with hF
  have hflip : ∑ σ, ∑ τ, F false σ τ = ∑ σ, ∑ τ, F true σ τ := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← unit_sum_flip]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [hF, replicaWeight_flip, Bool.not_eq_false', Bool.not_false, Bool.not_true,
      Bool.not_eq_true']
  have h1 : partitionFn J 0 ^ 2 * gibbsMean J 0 (spinList z (insert p (insert q A)))
      = ∑ σ, ∑ τ, replicaWeight J σ τ * (spin (σ (z p)) * spin (σ (z q)) * spinList z A σ) := by
    rw [← sum_replicaWeight_left]
    simp only [unit_spinList_insert_insert z hpq hp hq]
  have h2 : partitionFn J 0 ^ 2 * (gibbsMean J 0 (spinList z {p, q}) * gibbsMean J 0 (spinList z A))
      = ∑ σ, ∑ τ, replicaWeight J σ τ * (spinList z A σ
          * (spin (σ (z p) == τ (z p)) * spin (σ (z q) == τ (z q)))) := by
    have h3 := sum_replicaWeight J fun σ ρ => spinList z A σ * (spin (ρ (z p)) * spin (ρ (z q)))
    rw [h3]
    have h4 : ∑ σ, ∑ ρ, weight J 0 σ * weight J 0 ρ
          * (spinList z A σ * (spin (ρ (z p)) * spin (ρ (z q))))
        = (∑ σ, weight J 0 σ * spinList z A σ) * ∑ ρ, weight J 0 ρ * spinList z {p, q} ρ := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ => by rw [hpair]; ring
    rw [h4, gibbsMean, gibbsMean]
    field_simp
  have h5 : partitionFn J 0 ^ 2 * (gibbsMean J 0 (spinList z (insert p (insert q A)))
        - gibbsMean J 0 (spinList z {p, q}) * gibbsMean J 0 (spinList z A))
      = 4 * ∑ σ, ∑ τ, F true σ τ := by
    have h6 : ∑ σ, ∑ τ, replicaWeight J σ τ * (spin (σ (z p)) * spin (σ (z q)) * spinList z A σ)
        - ∑ σ, ∑ τ, replicaWeight J σ τ * (spinList z A σ
          * (spin (σ (z p) == τ (z p)) * spin (σ (z q) == τ (z q))))
        = 2 * (∑ σ, ∑ τ, F true σ τ + ∑ σ, ∑ τ, F false σ τ) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have ht : spin true = 1 := by simp [spin]
      have hf : spin false = -1 := by simp [spin]
      simp only [hF, spin_beq]
      cases τ (z p) <;> cases τ (z q) <;> norm_num [ht, hf] <;> ring
    rw [mul_sub, h1, h2, h6, hflip]
    ring
  rw [h5]
  congr 1
  simp only [replicaPair]
  rw [Finset.sum_comm (s := A.powerset)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm (s := A.powerset)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hterm : ∀ X ∈ A.powerset, (if ∀ j ∈ insert p X, τ (z j) = true then spinList z (insert p X) σ else 0)
        * (replicaWeight J σ τ * (spinList z (insert q (A \ X)) σ
          * if ∀ j ∈ insert q (A \ X), τ (z j) = false then 1 else 0))
      = F true σ τ * if X = A.filter fun j => τ (z j) = true then 1 else 0 := by
    intro X hX
    have hXA := Finset.mem_powerset.mp hX
    have h7 : spinList z (insert p X) σ * spinList z (insert q (A \ X)) σ
        = spin (σ (z p)) * spin (σ (z q)) * spinList z A σ := by
      have h8 : spinList z A σ = spinList z (A \ X) σ * spinList z X σ :=
        (Finset.prod_sdiff hXA).symm
      rw [h8, spinList, Finset.prod_insert fun h => hp (hXA h), spinList,
        Finset.prod_insert fun h => hq (Finset.mem_sdiff.mp h).1, spinList, spinList]
      ring
    have h9 : ((∀ j ∈ insert p X, τ (z j) = true) ∧ ∀ j ∈ insert q (A \ X), τ (z j) = false)
        ↔ ((τ (z p) = true ∧ τ (z q) = !true) ∧ X = A.filter fun j => τ (z j) = true) := by
      constructor
      · rintro ⟨h10, h11⟩
        refine ⟨⟨h10 p (Finset.mem_insert_self _ _), h11 q (Finset.mem_insert_self _ _)⟩, ?_⟩
        ext j
        rw [Finset.mem_filter]
        refine ⟨fun hj => ⟨hXA hj, h10 j (Finset.mem_insert_of_mem hj)⟩, fun hj => ?_⟩
        by_contra hjX
        have := h11 j (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hj.1, hjX⟩))
        rw [hj.2] at this
        exact Bool.noConfusion this
      · rintro ⟨⟨h10, h11⟩, rfl⟩
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · rcases Finset.mem_insert.mp hj with h | h
          · rw [h, h10]
          · exact (Finset.mem_filter.mp h).2
        · rcases Finset.mem_insert.mp hj with h | h
          · rw [h, h11]; rfl
          · obtain ⟨h12, h13⟩ := Finset.mem_sdiff.mp h
            by_contra h14
            exact h13 (Finset.mem_filter.mpr ⟨h12, by simpa using h14⟩)
    simp only [hF]
    by_cases hP : ∀ j ∈ insert p X, τ (z j) = true
    · by_cases hQ : ∀ j ∈ insert q (A \ X), τ (z j) = false
      · obtain ⟨h10, h11⟩ := h9.mp ⟨hP, hQ⟩
        rw [if_pos hP, if_pos hQ, if_pos h10, if_pos h11, ← h7]
        ring
      · rw [if_neg hQ]
        by_cases h10 : τ (z p) = true ∧ τ (z q) = !true
        · rw [if_neg fun h11 => hQ (h9.mpr ⟨h10, h11⟩).2]; ring
        · rw [if_neg h10]; ring
    · rw [if_neg hP]
      by_cases h10 : τ (z p) = true ∧ τ (z q) = !true
      · rw [if_neg fun h11 => hP (h9.mpr ⟨h10, h11⟩).1]; ring
      · rw [if_neg h10]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_ite_eq' A.powerset]
  rw [if_pos (Finset.mem_powerset.mpr (Finset.filter_subset _ _)), mul_one]

theorem unit_cov_list_nonneg {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (z : κ → V) {p q : κ} (hpq : p ≠ q)
    {A : Finset κ} (hp : p ∉ A) (hq : q ∉ A) :
    0 ≤ gibbsMean J 0 (spinList z (insert p (insert q A)))
        - gibbsMean J 0 (spinList z {p, q}) * gibbsMean J 0 (spinList z A) := by
  have h := cov_eq_sum_replicaPair J z hpq hp hq
  have h1 : 0 ≤ 4 * ∑ X ∈ A.powerset, replicaPair J z (insert p X) (insert q (A \ X)) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun X _ => replicaPair_nonneg hJ z _ _)
  rw [← h] at h1
  exact nonneg_of_mul_nonneg_right h1 (pow_pos (partitionFn_pos J 0) 2)

theorem replicaPair_le_cov {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (z : κ → V) {p q a b : κ}
    (hpq : p ≠ q) (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b) (hqa : q ≠ a) (hqb : q ≠ b) :
    4 * replicaPair J z {p, a} {q, b}
      ≤ partitionFn J 0 ^ 2 * (gibbsMean J 0 (spinList z (insert p (insert q {a, b})))
        - gibbsMean J 0 (spinList z {p, q}) * gibbsMean J 0 (spinList z {a, b})) := by
  rw [cov_eq_sum_replicaPair J z hpq (by simp [hpa, hpb]) (by simp [hqa, hqb])]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h1 : ({a, b} : Finset κ) \ {a} = {b} := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
    · rintro rfl
      exact ⟨Or.inr rfl, hab.symm⟩
  have h2 := Finset.single_le_sum (f := fun X => replicaPair J z (insert p X) (insert q ({a, b} \ X)))
    (fun X _ => replicaPair_nonneg hJ z _ _)
    (Finset.mem_powerset.mpr (show ({a} : Finset κ) ⊆ {a, b} by simp))
  simpa only [h1] using h2

theorem unit_gibbsMean_spinList_mul_le {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (z : κ → V) {X Y : Finset κ}
    (hXY : Disjoint X Y) :
    gibbsMean J 0 (spinList z X) * gibbsMean J 0 (spinList z Y) ≤ gibbsMean J 0 (spinList z (X ∪ Y)) := by
  rw [spinList_eq_spinProd, spinList_eq_spinProd, spinList_eq_spinProd, Finset.sum_union hXY]
  exact unit_gibbsMean_spinProd_mul hJ _ _

/-- At zero field the covariance of a pair of spins with a list of spins is at most the sum over the pairs of
the list, each with the mean of the other spins. -/
theorem unit_cov_list_le {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (hsymm : ∀ u v, J u v = J v u)
    (z : κ → V) {p q : κ} (hpq : p ≠ q) {A : Finset κ} (hp : p ∉ A) (hq : q ∉ A) :
    gibbsMean J 0 (spinList z (insert p (insert q A)))
        - gibbsMean J 0 (spinList z {p, q}) * gibbsMean J 0 (spinList z A)
      ≤ 2 ^ A.card * ∑ a ∈ A, ∑ b ∈ A.erase a, gibbsMean J 0 (spinList z ((A.erase a).erase b))
        * (gibbsMean J 0 (spinList z (insert p (insert q {a, b})))
          - gibbsMean J 0 (spinList z {p, q}) * gibbsMean J 0 (spinList z {a, b})) := by
  have hZ : 0 < partitionFn J 0 ^ 2 := pow_pos (partitionFn_pos J 0) 2
  set cv : κ → κ → ℝ := fun a b => gibbsMean J 0 (spinList z (insert p (insert q {a, b})))
          - gibbsMean J 0 (spinList z {p, q}) * gibbsMean J 0 (spinList z {a, b}) with hcv
  have hm : ∀ Y : Finset κ, 0 ≤ gibbsMean J 0 (spinList z Y) := fun Y =>
    gibbsMean_spinList_nonneg J hJ 0 (fun _ => le_rfl) z Y
  have hcv0 : ∀ a ∈ A, ∀ b ∈ A, 0 ≤ cv a b := fun a ha b hb =>
    unit_cov_list_nonneg hJ z hpq (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hp (h ▸ ha), fun h => hp (h ▸ hb)⟩) (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hq (h ▸ ha), fun h => hq (h ▸ hb)⟩)
  set T : ℝ := ∑ a ∈ A, ∑ b ∈ A.erase a, gibbsMean J 0 (spinList z ((A.erase a).erase b)) * cv a b
    with hT
  have hterm : ∀ X ∈ A.powerset, 4 * replicaPair J z (insert p X) (insert q (A \ X))
      ≤ partitionFn J 0 ^ 2 * T := by
    intro X hX
    have hXA := Finset.mem_powerset.mp hX
    have hpX : p ∉ X := fun h => hp (hXA h)
    have hqX : q ∉ A \ X := fun h => hq (Finset.mem_sdiff.mp h).1
    have h1 := replicaPair_le_pairs hJ hsymm z (Finset.mem_insert_self p X)
      (Finset.mem_insert_self q (A \ X))
    rw [Finset.erase_insert hpX, Finset.erase_insert hqX] at h1
    have h2 : ∀ b ∈ A \ X, ∀ a ∈ X, 4 * (gibbsMean J 0 (spinList z ((A \ X).erase b))
          * (gibbsMean J 0 (spinList z (X.erase a)) * replicaPair J z {p, a} {q, b}))
        ≤ partitionFn J 0 ^ 2 * (gibbsMean J 0 (spinList z ((A.erase a).erase b)) * cv a b) := by
      intro b hb a ha
      obtain ⟨hbA, hbX⟩ := Finset.mem_sdiff.mp hb
      have haA := hXA ha
      have hab : a ≠ b := fun h => hbX (h ▸ ha)
      have h3 := replicaPair_le_cov hJ z hpq hab (fun h => hp (h ▸ haA)) (fun h => hp (h ▸ hbA))
        (fun h => hq (h ▸ haA)) (fun h => hq (h ▸ hbA))
      have h4 : Disjoint ((A \ X).erase b) (X.erase a) :=
        Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
          (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) Finset.sdiff_disjoint)
      have h5 := unit_gibbsMean_spinList_mul_le hJ z h4
      have h6 : (A \ X).erase b ∪ X.erase a = (A.erase a).erase b := by
        ext j
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
        constructor
        · rintro (⟨h7, h8, h9⟩ | ⟨h7, h8⟩)
          · exact ⟨h7, fun h => h9 (h ▸ ha), h8⟩
          · exact ⟨fun h => hbX (h ▸ h8), h7, hXA h8⟩
        · rintro ⟨h7, h8, h9⟩
          by_cases h10 : j ∈ X
          · exact Or.inr ⟨h8, h10⟩
          · exact Or.inl ⟨h7, h9, h10⟩
      rw [h6] at h5
      have h7 := replicaPair_nonneg hJ z {p, a} {q, b}
      calc 4 * (gibbsMean J 0 (spinList z ((A \ X).erase b))
            * (gibbsMean J 0 (spinList z (X.erase a)) * replicaPair J z {p, a} {q, b}))
          = (gibbsMean J 0 (spinList z ((A \ X).erase b)) * gibbsMean J 0 (spinList z (X.erase a)))
            * (4 * replicaPair J z {p, a} {q, b}) := by ring
        _ ≤ gibbsMean J 0 (spinList z ((A.erase a).erase b)) * (partitionFn J 0 ^ 2 * cv a b) :=
            mul_le_mul h5 h3 (by positivity) (hm _)
        _ = _ := by ring
    calc 4 * replicaPair J z (insert p X) (insert q (A \ X))
        ≤ 4 * ∑ b ∈ A \ X, ∑ a ∈ X, gibbsMean J 0 (spinList z ((A \ X).erase b))
          * (gibbsMean J 0 (spinList z (X.erase a)) * replicaPair J z {p, a} {q, b}) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = ∑ b ∈ A \ X, ∑ a ∈ X, 4 * (gibbsMean J 0 (spinList z ((A \ X).erase b))
          * (gibbsMean J 0 (spinList z (X.erase a)) * replicaPair J z {p, a} {q, b})) := by
          simp only [Finset.mul_sum]
      _ ≤ ∑ b ∈ A \ X, ∑ a ∈ X,
          partitionFn J 0 ^ 2 * (gibbsMean J 0 (spinList z ((A.erase a).erase b)) * cv a b) :=
          Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun a ha => h2 b hb a ha
      _ = partitionFn J 0 ^ 2 * ∑ a ∈ X, ∑ b ∈ A \ X,
          gibbsMean J 0 (spinList z ((A.erase a).erase b)) * cv a b := by
          rw [Finset.sum_comm]; simp only [Finset.mul_sum]
      _ ≤ partitionFn J 0 ^ 2 * T := by
          refine mul_le_mul_of_nonneg_left ?_ hZ.le
          have h8 : ∀ a ∈ A, ∀ b ∈ A.erase a,
              0 ≤ gibbsMean J 0 (spinList z ((A.erase a).erase b)) * cv a b := fun a ha b hb =>
            mul_nonneg (hm _) (hcv0 a ha b (Finset.mem_of_mem_erase hb))
          refine (Finset.sum_le_sum fun a ha => Finset.sum_le_sum_of_subset_of_nonneg
            (t := A.erase a) (fun b hb => ?_) fun b hb _ => h8 a (hXA ha) b hb).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hXA fun a ha _ => Finset.sum_nonneg (h8 a ha))
          obtain ⟨hbA, hbX⟩ := Finset.mem_sdiff.mp hb
          exact Finset.mem_erase.mpr ⟨fun h => hbX (h ▸ ha), hbA⟩
  have h := cov_eq_sum_replicaPair J z hpq hp hq
  refine le_of_mul_le_mul_left ?_ hZ
  rw [h, Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans (le_of_eq ?_)
  rw [Finset.card_powerset, nsmul_eq_mul]
  push_cast
  ring

end Finite

end IsingMag
