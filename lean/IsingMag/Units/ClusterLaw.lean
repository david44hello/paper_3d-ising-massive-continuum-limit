-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.ClusterWeight

/-!
# The law of the cluster of a pair in two copies of a finite ferromagnet

For two independent copies `σ`, `τ` put `U = (σ + τ) / 2` and `W = (σ - τ) / 2`.  At every site exactly one
of the two is `±1`, and `U` and `W` are Ising models with twice the couplings on the two sets of sites.
The cluster expansion of `U_i U_j` gives a weight `clusterLaw J i j` on the sets of sites with total mass
`⟨σ_i σ_j⟩`, such that the pair function on the complement of the cluster gives the mean of
`U_i U_j W_k W_l`.
-/

@[expose] public section

open Finset

namespace IsingMag

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The pair function of the model with the couplings inside `S`, zero if a site is not in `S`. -/
noncomputable def regionPair (J : V → V → ℝ) (S : Finset V) (i j : V) : ℝ :=
  if i ∈ S ∧ j ∈ S then spinAvg (fun σ => spin (σ i) * spin (σ j) * regionWeight J S σ) / regionSum J S else 0

/-- The mean of four spins. -/
noncomputable def fourMean (J : V → V → ℝ) (i j k l : V) : ℝ :=
  spinAvg (fun σ => spin (σ i) * spin (σ j) * spin (σ k) * spin (σ l) * regionWeight J univ σ) / regionSum J univ

open scoped Classical in
/-- The cluster weight of the doubled couplings. -/
noncomputable def pairClusterWeight (J : V → V → ℝ) (i j : V) : Finset V → ℝ :=
  if h : ∃ T, IsClusterWeight (fun u v => 2 * J u v) i j T then h.choose else 0

/-- The weight of the cluster `C` of the pair `i`, `j`. -/
noncomputable def clusterLaw (J : V → V → ℝ) (i j : V) (C : Finset V) : ℝ :=
  2 * (1 / 2) ^ C.card * pairClusterWeight J i j C * (regionSum J Cᶜ / regionSum J univ) ^ 2

/-! Nonnegative finite linear combinations of spin products. -/

private inductive ClusterSpinPolynomial : ((V → Bool) → ℝ) → Prop where
  | monomial (e : V → ℕ) : ClusterSpinPolynomial (spinProd e)
  | add {F G : (V → Bool) → ℝ}
      (hF : ClusterSpinPolynomial F) (hG : ClusterSpinPolynomial G) :
      ClusterSpinPolynomial (fun σ => F σ + G σ)
  | scale (c : ℝ) (hc : 0 ≤ c) {F : (V → Bool) → ℝ}
      (hF : ClusterSpinPolynomial F) :
      ClusterSpinPolynomial (fun σ => c * F σ)

private theorem cluster_poly_one :
    ClusterSpinPolynomial (fun _ : V → Bool => (1 : ℝ)) := by
  have hzero :
      spinProd (0 : V → ℕ) = (fun _ : V → Bool => (1 : ℝ)) := by
    funext σ
    simp [spinProd]
  rw [← hzero]
  exact ClusterSpinPolynomial.monomial (0 : V → ℕ)

private theorem cluster_poly_mul {F G : (V → Bool) → ℝ}
    (hF : ClusterSpinPolynomial F) (hG : ClusterSpinPolynomial G) :
    ClusterSpinPolynomial (fun σ => F σ * G σ) := by
  induction hF with
  | monomial e =>
      induction hG with
      | monomial f =>
          simpa only [← spinProd_add] using
            (ClusterSpinPolynomial.monomial (e + f))
      | add h₁ h₂ ih₁ ih₂ =>
          simpa only [mul_add] using
            (ClusterSpinPolynomial.add ih₁ ih₂)
      | scale c hc h ih =>
          have hp := ClusterSpinPolynomial.scale c hc ih
          convert hp using 1 <;> funext σ <;> ring
  | add h₁ h₂ ih₁ ih₂ =>
      simpa only [add_mul] using
        (ClusterSpinPolynomial.add ih₁ ih₂)
  | scale c hc h ih =>
      simpa only [mul_assoc] using
        (ClusterSpinPolynomial.scale c hc ih)

private theorem cluster_mean_add (K : V → V → ℝ)
    (F G : (V → Bool) → ℝ) :
    gibbsMean K (fun _ => 0) (fun σ => F σ + G σ) =
      gibbsMean K (fun _ => 0) F + gibbsMean K (fun _ => 0) G := by
  simp only [gibbsMean, mul_add, Finset.sum_add_distrib, add_div]

private theorem cluster_mean_sub (K : V → V → ℝ)
    (F G : (V → Bool) → ℝ) :
    gibbsMean K (fun _ => 0) (fun σ => F σ - G σ) =
      gibbsMean K (fun _ => 0) F - gibbsMean K (fun _ => 0) G := by
  simp only [gibbsMean, mul_sub, Finset.sum_sub_distrib, sub_div]

private theorem cluster_mean_scale (K : V → V → ℝ) (c : ℝ)
    (F : (V → Bool) → ℝ) :
    gibbsMean K (fun _ => 0) (fun σ => c * F σ) =
      c * gibbsMean K (fun _ => 0) F := by
  unfold gibbsMean
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  ring

private theorem cluster_mean_one (K : V → V → ℝ) :
    gibbsMean K (fun _ => 0) (fun _ => 1) = 1 := by
  simp only [gibbsMean, mul_one]
  exact div_self (ne_of_gt (partitionFn_pos K (fun _ => 0)))

private theorem cluster_poly_mean_nonneg {F : (V → Bool) → ℝ}
    (hF : ClusterSpinPolynomial F) (K : V → V → ℝ)
    (hK : ∀ u v, 0 ≤ K u v) :
    0 ≤ gibbsMean K (fun _ => 0) F := by
  induction hF with
  | monomial e =>
      exact gibbsMean_spinProd_nonneg K hK (fun _ => 0)
        (fun _ => le_rfl) e
  | add h₁ h₂ ih₁ ih₂ =>
      rw [cluster_mean_add]
      exact add_nonneg ih₁ ih₂
  | scale c hc h ih =>
      rw [cluster_mean_scale]
      exact mul_nonneg hc ih

private theorem cluster_poly_mean_mono {F : (V → Bool) → ℝ}
    (hF : ClusterSpinPolynomial F) (K K' : V → V → ℝ)
    (hK : ∀ u v, 0 ≤ K u v) (hKK' : ∀ u v, K u v ≤ K' u v) :
    gibbsMean K (fun _ => 0) F ≤ gibbsMean K' (fun _ => 0) F := by
  induction hF with
  | monomial e =>
      exact gibbsMean_spinProd_mono K K' hK hKK'
        (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) e
  | add h₁ h₂ ih₁ ih₂ =>
      simp only [cluster_mean_add]
      exact add_le_add ih₁ ih₂
  | scale c hc h ih =>
      simp only [cluster_mean_scale]
      exact mul_le_mul_of_nonneg_left ih hc

private theorem cluster_poly_exp_monomial {c : ℝ} (hc : 0 ≤ c)
    (e : V → ℕ) :
    ClusterSpinPolynomial (fun σ => Real.exp (c * spinProd e σ)) ∧
      ClusterSpinPolynomial (fun σ => Real.exp (c * spinProd e σ) - 1) := by
  let a : ℝ := (Real.exp c + Real.exp (-c)) / 2
  let b : ℝ := (Real.exp c - Real.exp (-c)) / 2
  have ha₁ : 0 ≤ a - 1 := by
    have h₁ := Real.add_one_le_exp c
    have h₂ := Real.add_one_le_exp (-c)
    dsimp [a]
    linarith
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by
    have h := Real.exp_le_exp.mpr (show -c ≤ c by linarith)
    dsimp [b]
    linarith
  have heq :
      (fun σ => Real.exp (c * spinProd e σ)) =
        (fun σ => a * (1 : ℝ) + b * spinProd e σ) := by
    funext σ
    rcases spinProd_eq_or e σ with h | h
    · rw [h]
      dsimp [a, b]
      simp only [mul_one]
      ring
    · rw [h]
      dsimp [a, b]
      simp only [mul_one, mul_neg_one]
      ring
  constructor
  · rw [heq]
    exact ClusterSpinPolynomial.add
      (ClusterSpinPolynomial.scale a ha cluster_poly_one)
      (ClusterSpinPolynomial.scale b hb (ClusterSpinPolynomial.monomial e))
  · have heq' :
        (fun σ => Real.exp (c * spinProd e σ) - 1) =
          (fun σ => (a - 1) * (1 : ℝ) + b * spinProd e σ) := by
      funext σ
      have h := congrFun heq σ
      rw [h]
      ring
    rw [heq']
    exact ClusterSpinPolynomial.add
      (ClusterSpinPolynomial.scale (a - 1) ha₁ cluster_poly_one)
      (ClusterSpinPolynomial.scale b hb (ClusterSpinPolynomial.monomial e))

private theorem cluster_poly_exp_sum {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ t, 0 ≤ c t) (e : ι → V → ℕ) :
    ClusterSpinPolynomial
        (fun σ => Real.exp (∑ t ∈ s, c t * spinProd (e t) σ)) ∧
      ClusterSpinPolynomial
        (fun σ => Real.exp (∑ t ∈ s, c t * spinProd (e t) σ) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      constructor
      · simpa only [Finset.sum_empty, Real.exp_zero] using
          (cluster_poly_one (V := V))
      · simpa only [Finset.sum_empty, Real.exp_zero, sub_self, zero_mul] using
          (ClusterSpinPolynomial.scale (0 : ℝ) (by norm_num)
            (cluster_poly_one (V := V)))
  | @insert t s ht ih =>
      have hterm := cluster_poly_exp_monomial (hc t) (e t)
      constructor
      · simpa only [Finset.sum_insert ht, Real.exp_add] using
          (cluster_poly_mul hterm.1 ih.1)
      · have hp := ClusterSpinPolynomial.add
          (cluster_poly_mul hterm.2 ih.1) ih.2
        convert hp using 1
        funext σ
        simp only [Finset.sum_insert ht, Real.exp_add]
        ring

private theorem cluster_poly_weight (K : V → V → ℝ)
    (hK : ∀ u v, 0 ≤ K u v) :
    ClusterSpinPolynomial (weight K (fun _ => 0)) ∧
      ClusterSpinPolynomial (fun σ => weight K (fun _ => 0) σ - 1) := by
  let c : (V × V) ⊕ V → ℝ :=
    Sum.elim (fun p => K p.1 p.2 / 2) (fun _ => 0)
  let e : (V × V) ⊕ V → V → ℕ :=
    Sum.elim (fun p => Pi.single p.1 1 + Pi.single p.2 1)
      (fun v => Pi.single v 1)
  have hc : ∀ t, 0 ≤ c t := by
    intro t
    cases t with
    | inl p =>
        exact div_nonneg (hK p.1 p.2) (by norm_num)
    | inr v =>
        exact le_rfl
  have heq :
      weight K (fun _ => 0) =
        (fun σ => Real.exp (∑ t : (V × V) ⊕ V, c t * spinProd (e t) σ)) := by
    funext σ
    exact weight_eq_exp_sum K (fun _ => 0) σ
  have hp := cluster_poly_exp_sum (V := V) Finset.univ c hc e
  simpa only [heq] using hp

/-! Partition functions with the independent-spin normalization. -/

private noncomputable def cluster_zeroPartition (K : V → V → ℝ) : ℝ :=
  spinAvg (weight K (fun _ => 0))

private theorem cluster_zeroPartition_pos (K : V → V → ℝ) :
    0 < cluster_zeroPartition K := by
  change 0 < partitionFn K (fun _ => 0) / (Fintype.card (V → Bool) : ℝ)
  exact div_pos (partitionFn_pos K (fun _ => 0)) (by positivity)

private theorem cluster_weight_add (K L : V → V → ℝ) (σ : V → Bool) :
    weight (fun u v => K u v + L u v) (fun _ => 0) σ =
      weight K (fun _ => 0) σ * weight L (fun _ => 0) σ := by
  unfold weight interaction
  simp only [add_mul, Finset.sum_add_distrib, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [← Real.exp_add]
  congr 1
  ring

private theorem cluster_mean_weight (K L : V → V → ℝ) :
    gibbsMean K (fun _ => 0) (weight L (fun _ => 0)) =
      cluster_zeroPartition (fun u v => K u v + L u v) /
        cluster_zeroPartition K := by
  have hN : (Fintype.card (V → Bool) : ℝ) ≠ 0 := by positivity
  have hZ : (∑ σ : V → Bool, weight K (fun _ => 0) σ) ≠ 0 :=
    ne_of_gt (partitionFn_pos K (fun _ => 0))
  unfold gibbsMean cluster_zeroPartition spinAvg partitionFn
  simp_rw [cluster_weight_add]
  field_simp [hN, hZ] <;> ring

private theorem cluster_zeroPartition_mono (K K' : V → V → ℝ)
    (hK : ∀ u v, 0 ≤ K u v) (hKK' : ∀ u v, K u v ≤ K' u v) :
    cluster_zeroPartition K ≤ cluster_zeroPartition K' := by
  let D : V → V → ℝ := fun u v => K' u v - K u v
  have hD : ∀ u v, 0 ≤ D u v := fun u v => sub_nonneg.mpr (hKK' u v)
  have hadd : (fun u v => K u v + D u v) = K' := by
    funext u v
    dsimp [D]
    ring
  have hm := cluster_poly_mean_nonneg (cluster_poly_weight D hD).2 K hK
  simp only [cluster_mean_sub, cluster_mean_one, cluster_mean_weight] at hm
  rw [hadd] at hm
  have hratio : (1 : ℝ) ≤ cluster_zeroPartition K' / cluster_zeroPartition K := by
    linarith
  have h := (le_div_iff₀ (cluster_zeroPartition_pos K)).mp hratio
  simpa only [one_mul] using h

private theorem cluster_zeroPartition_add_mul_le
    (A K L : V → V → ℝ)
    (hA : ∀ u v, 0 ≤ A u v) (hK : ∀ u v, 0 ≤ K u v)
    (hL : ∀ u v, 0 ≤ L u v) :
    cluster_zeroPartition (fun u v => A u v + K u v) *
        cluster_zeroPartition (fun u v => A u v + L u v) ≤
      cluster_zeroPartition A *
        cluster_zeroPartition (fun u v => A u v + K u v + L u v) := by
  have hm := cluster_poly_mean_mono (cluster_poly_weight K hK).1
    A (fun u v => A u v + L u v) hA
    (fun u v => le_add_of_nonneg_right (hL u v))
  simp only [cluster_mean_weight] at hm
  have hx := (div_le_div_iff₀ (cluster_zeroPartition_pos A)
    (cluster_zeroPartition_pos (fun u v => A u v + L u v))).mp hm
  have heq :
      (fun u v => (A u v + L u v) + K u v) =
        (fun u v => A u v + K u v + L u v) := by
    funext u v
    ring
  calc
    cluster_zeroPartition (fun u v => A u v + K u v) *
        cluster_zeroPartition (fun u v => A u v + L u v) ≤
        cluster_zeroPartition (fun u v => (A u v + L u v) + K u v) *
          cluster_zeroPartition A := hx
    _ = cluster_zeroPartition A *
        cluster_zeroPartition (fun u v => A u v + K u v + L u v) := by
      rw [heq, mul_comm]

private noncomputable def cluster_restrict (J : V → V → ℝ)
    (S : Finset V) (u v : V) : ℝ :=
  if u ∈ S ∧ v ∈ S then J u v else 0

private theorem cluster_restrict_nonneg (J : V → V → ℝ)
    (hJ : ∀ u v, 0 ≤ J u v) (S : Finset V) :
    ∀ u v, 0 ≤ cluster_restrict J S u v := by
  intro u v
  unfold cluster_restrict
  split_ifs
  · exact hJ u v
  · exact le_rfl

private theorem cluster_restrict_mono (J : V → V → ℝ)
    (hJ : ∀ u v, 0 ≤ J u v) {S T : Finset V} (hST : S ⊆ T)
    (u v : V) :
    cluster_restrict J S u v ≤ cluster_restrict J T u v := by
  by_cases hS : u ∈ S ∧ v ∈ S
  · have hT : u ∈ T ∧ v ∈ T := ⟨hST hS.1, hST hS.2⟩
    simp only [cluster_restrict, if_pos hS, if_pos hT, le_refl]
  · by_cases hT : u ∈ T ∧ v ∈ T
    · simpa only [cluster_restrict, if_neg hS, if_pos hT] using hJ u v
    · simp only [cluster_restrict, if_neg hS, if_neg hT, le_refl]

private theorem cluster_weight_restrict (J : V → V → ℝ)
    (S : Finset V) (σ : V → Bool) :
    weight (cluster_restrict J S) (fun _ => 0) σ = regionWeight J S σ := by
  have hsum :
      (∑ u : V, ∑ v : V,
        cluster_restrict J S u v * (spin (σ u) * spin (σ v))) =
      ∑ u ∈ S, ∑ v ∈ S, J u v * (spin (σ u) * spin (σ v)) := by
    calc
      (∑ u : V, ∑ v : V,
          cluster_restrict J S u v * (spin (σ u) * spin (σ v))) =
          ∑ u ∈ S, ∑ v : V,
            cluster_restrict J S u v * (spin (σ u) * spin (σ v)) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ S)
        intro u _ hu
        apply Finset.sum_eq_zero
        intro v _
        simp [cluster_restrict, hu]
      _ = ∑ u ∈ S, ∑ v ∈ S,
          J u v * (spin (σ u) * spin (σ v)) := by
        apply Finset.sum_congr rfl
        intro u hu
        calc
          (∑ v : V, cluster_restrict J S u v *
              (spin (σ u) * spin (σ v))) =
              ∑ v ∈ S, cluster_restrict J S u v *
                (spin (σ u) * spin (σ v)) := by
            symm
            apply Finset.sum_subset (Finset.subset_univ S)
            intro v _ hv
            simp [cluster_restrict, hv]
          _ = ∑ v ∈ S, J u v * (spin (σ u) * spin (σ v)) := by
            apply Finset.sum_congr rfl
            intro v hv
            simp [cluster_restrict, hu, hv]
  simp only [weight, interaction, regionWeight, zero_mul,
    Finset.sum_const_zero, add_zero, hsum]

private theorem cluster_zeroPartition_restrict (J : V → V → ℝ)
    (S : Finset V) :
    cluster_zeroPartition (cluster_restrict J S) = regionSum J S := by
  unfold cluster_zeroPartition regionSum
  congr 1
  funext σ
  exact cluster_weight_restrict J S σ

private theorem cluster_zeroPartition_univ (J : V → V → ℝ) :
    cluster_zeroPartition J = regionSum J univ := by
  have hR : cluster_restrict J (univ : Finset V) = J := by
    funext u v
    simp [cluster_restrict]
  simpa only [hR] using
    (cluster_zeroPartition_restrict J (univ : Finset V))

/-! Unnormalized moments and the algebra of two independent copies. -/

private theorem cluster_spinAvg_add (F G : (V → Bool) → ℝ) :
    spinAvg (fun σ => F σ + G σ) = spinAvg F + spinAvg G := by
  simp only [spinAvg, Finset.sum_add_distrib, add_div]

private theorem cluster_spinAvg_sub (F G : (V → Bool) → ℝ) :
    spinAvg (fun σ => F σ - G σ) = spinAvg F - spinAvg G := by
  simp only [spinAvg, Finset.sum_sub_distrib, sub_div]

private theorem cluster_spinAvg_scale (c : ℝ) (F : (V → Bool) → ℝ) :
    spinAvg (fun σ => c * F σ) = c * spinAvg F := by
  unfold spinAvg
  rw [← Finset.mul_sum]
  ring

private theorem cluster_spinAvg_mul_right (F : (V → Bool) → ℝ) (c : ℝ) :
    spinAvg (fun σ => F σ * c) = spinAvg F * c := by
  unfold spinAvg
  rw [← Finset.sum_mul]
  ring

private def cluster_flip (σ : V → Bool) : V → Bool := fun v => !σ v

private theorem cluster_spinAvg_flip (F : (V → Bool) → ℝ) :
    spinAvg (fun σ => F (cluster_flip σ)) = spinAvg F := by
  let e : (V → Bool) ≃ (V → Bool) :=
    { toFun := cluster_flip
      invFun := cluster_flip
      left_inv := by
        intro σ
        funext v
        simp [cluster_flip]
      right_inv := by
        intro σ
        funext v
        simp [cluster_flip] }
  unfold spinAvg
  congr 1
  exact e.sum_comp F

private theorem cluster_regionWeight_flip (J : V → V → ℝ)
    (S : Finset V) (σ : V → Bool) :
    regionWeight J S (cluster_flip σ) = regionWeight J S σ := by
  simp only [regionWeight, cluster_flip, spin_not, neg_mul_neg]

private noncomputable def cluster_regionMoment (J : V → V → ℝ)
    (S : Finset V) (F : (V → Bool) → ℝ) : ℝ :=
  spinAvg (fun σ => F σ * regionWeight J S σ)

private noncomputable def cluster_twoMoment (J : V → V → ℝ)
    (S : Finset V) (F : (V → Bool) → (V → Bool) → ℝ) : ℝ :=
  spinAvg (fun σ => spinAvg (fun τ =>
    F σ τ * regionWeight J S σ * regionWeight J S τ))

private theorem cluster_regionMoment_one (J : V → V → ℝ) (S : Finset V) :
    cluster_regionMoment J S (fun _ => 1) = regionSum J S := by
  simp only [cluster_regionMoment, one_mul, regionSum]

private theorem cluster_twoMoment_add (J : V → V → ℝ) (S : Finset V)
    (F G : (V → Bool) → (V → Bool) → ℝ) :
    cluster_twoMoment J S (fun σ τ => F σ τ + G σ τ) =
      cluster_twoMoment J S F + cluster_twoMoment J S G := by
  simp only [cluster_twoMoment, add_mul, cluster_spinAvg_add]

private theorem cluster_twoMoment_sub (J : V → V → ℝ) (S : Finset V)
    (F G : (V → Bool) → (V → Bool) → ℝ) :
    cluster_twoMoment J S (fun σ τ => F σ τ - G σ τ) =
      cluster_twoMoment J S F - cluster_twoMoment J S G := by
  simp only [cluster_twoMoment, sub_mul, cluster_spinAvg_sub]

private theorem cluster_twoMoment_scale (J : V → V → ℝ) (S : Finset V)
    (c : ℝ) (F : (V → Bool) → (V → Bool) → ℝ) :
    cluster_twoMoment J S (fun σ τ => c * F σ τ) =
      c * cluster_twoMoment J S F := by
  simp only [cluster_twoMoment, mul_assoc, cluster_spinAvg_scale]

private theorem cluster_twoMoment_tensor (J : V → V → ℝ) (S : Finset V)
    (F G : (V → Bool) → ℝ) :
    cluster_twoMoment J S (fun σ τ => F σ * G τ) =
      cluster_regionMoment J S F * cluster_regionMoment J S G := by
  calc
    _ = spinAvg (fun σ => spinAvg (fun τ =>
        (F σ * regionWeight J S σ) * (G τ * regionWeight J S τ))) := by
      unfold cluster_twoMoment
      congr 1
      funext σ
      congr 1
      funext τ
      ring
    _ = _ := by
      simp only [cluster_spinAvg_scale, cluster_spinAvg_mul_right,
        cluster_regionMoment]

private theorem cluster_twoMoment_one (J : V → V → ℝ) (S : Finset V) :
    cluster_twoMoment J S (fun _ _ => 1) = regionSum J S ^ 2 := by
  simpa only [one_mul, cluster_regionMoment_one, pow_two] using
    (cluster_twoMoment_tensor J S (fun _ => 1) (fun _ => 1))

private theorem cluster_twoMoment_zero (J : V → V → ℝ) (S : Finset V) :
    cluster_twoMoment J S (fun _ _ => 0) = 0 := by
  simp [cluster_twoMoment, spinAvg]

private theorem cluster_twoMoment_flip (J : V → V → ℝ) (S : Finset V)
    (F : (V → Bool) → (V → Bool) → ℝ) :
    cluster_twoMoment J S (fun σ τ => F (cluster_flip σ) τ) =
      cluster_twoMoment J S F := by
  calc
    _ = spinAvg (fun σ => spinAvg (fun τ =>
        F (cluster_flip σ) τ * regionWeight J S (cluster_flip σ) *
          regionWeight J S τ)) := by
      simp only [cluster_twoMoment, cluster_regionWeight_flip]
    _ = _ := cluster_spinAvg_flip (fun σ => spinAvg (fun τ =>
      F σ τ * regionWeight J S σ * regionWeight J S τ))

private theorem cluster_twoMoment_even (J : V → V → ℝ) (S : Finset V)
    (F G : (V → Bool) → (V → Bool) → ℝ)
    (h : ∀ σ τ, F σ τ + F (cluster_flip σ) τ = 2 * G σ τ) :
    cluster_twoMoment J S F = cluster_twoMoment J S G := by
  have heq :
      cluster_twoMoment J S (fun σ τ => F σ τ + F (cluster_flip σ) τ) =
        cluster_twoMoment J S (fun σ τ => 2 * G σ τ) := by
    congr 1
    funext σ τ
    exact h σ τ
  rw [cluster_twoMoment_add, cluster_twoMoment_flip,
    cluster_twoMoment_scale] at heq
  linarith

private theorem cluster_twoMoment_pair_sign (J : V → V → ℝ)
    (S : Finset V) (i j : V) (ε : ℝ) :
    cluster_twoMoment J S (fun σ τ =>
      (spin (σ i) + ε * spin (τ i)) * (spin (σ j) + ε * spin (τ j))) =
      (1 + ε ^ 2) * regionSum J S *
        cluster_regionMoment J S (fun σ => spin (σ i) * spin (σ j)) := by
  let p : (V → Bool) → ℝ := fun σ => spin (σ i) * spin (σ j)
  calc
    _ = cluster_twoMoment J S (fun σ τ => p σ * 1 + ε ^ 2 * (1 * p τ)) := by
      apply cluster_twoMoment_even
      intro σ τ
      dsimp only [p]
      simp only [cluster_flip, spin_not]
      ring
    _ = _ := by
      rw [cluster_twoMoment_add, cluster_twoMoment_scale]
      simp only [cluster_twoMoment_tensor, cluster_regionMoment_one]
      dsimp only [p]
      ring

private theorem cluster_twoMoment_pair_plus (J : V → V → ℝ)
    (S : Finset V) (i j : V) :
    cluster_twoMoment J S (fun σ τ =>
      (spin (σ i) + spin (τ i)) * (spin (σ j) + spin (τ j))) =
      2 * regionSum J S *
        cluster_regionMoment J S (fun σ => spin (σ i) * spin (σ j)) := by
  have h := cluster_twoMoment_pair_sign J S i j (1 : ℝ)
  norm_num only [one_mul] at h
  exact h

private theorem cluster_twoMoment_pair_minus (J : V → V → ℝ)
    (S : Finset V) (i j : V) :
    cluster_twoMoment J S (fun σ τ =>
      (spin (σ i) - spin (τ i)) * (spin (σ j) - spin (τ j))) =
      2 * regionSum J S *
        cluster_regionMoment J S (fun σ => spin (σ i) * spin (σ j)) := by
  have h := cluster_twoMoment_pair_sign J S i j (-1 : ℝ)
  norm_num only [neg_one_mul, ← sub_eq_add_neg] at h
  exact h

private theorem cluster_twoMoment_four (J : V → V → ℝ)
    (S : Finset V) (i j k l : V) :
    cluster_twoMoment J S (fun σ τ =>
      (spin (σ i) + spin (τ i)) * (spin (σ j) + spin (τ j)) *
        ((spin (σ k) - spin (τ k)) * (spin (σ l) - spin (τ l)))) =
      2 * (regionSum J S *
          cluster_regionMoment J S
            (fun σ => spin (σ i) * spin (σ j) * spin (σ k) * spin (σ l)) +
        cluster_regionMoment J S (fun σ => spin (σ i) * spin (σ j)) *
          cluster_regionMoment J S (fun σ => spin (σ k) * spin (σ l)) -
        cluster_regionMoment J S (fun σ => spin (σ i) * spin (σ k)) *
          cluster_regionMoment J S (fun σ => spin (σ j) * spin (σ l)) -
        cluster_regionMoment J S (fun σ => spin (σ i) * spin (σ l)) *
          cluster_regionMoment J S (fun σ => spin (σ j) * spin (σ k))) := by
  let p : V → V → (V → Bool) → ℝ :=
    fun a b σ => spin (σ a) * spin (σ b)
  let q : (V → Bool) → ℝ :=
    fun σ => spin (σ i) * spin (σ j) * spin (σ k) * spin (σ l)
  let G : (V → Bool) → (V → Bool) → ℝ := fun σ τ =>
    q σ * 1 + 1 * q τ +
      p i j σ * p k l τ + p k l σ * p i j τ -
      p i k σ * p j l τ - p j l σ * p i k τ -
      p i l σ * p j k τ - p j k σ * p i l τ
  calc
    _ = cluster_twoMoment J S G := by
      apply cluster_twoMoment_even
      intro σ τ
      dsimp only [G, p, q]
      simp only [cluster_flip, spin_not]
      ring
    _ = _ := by
      dsimp only [G]
      simp only [cluster_twoMoment_add, cluster_twoMoment_sub,
        cluster_twoMoment_tensor, cluster_regionMoment_one]
      dsimp only [p, q]
      ring

private theorem cluster_regionMoment_pair (J : V → V → ℝ)
    {S : Finset V} {i j : V} (hi : i ∈ S) (hj : j ∈ S) :
    cluster_regionMoment J S (fun σ => spin (σ i) * spin (σ j)) =
      regionSum J S * regionPair J S i j := by
  rw [regionPair, if_pos ⟨hi, hj⟩]
  unfold cluster_regionMoment
  field_simp [ne_of_gt (regionSum_pos J S)] <;> ring

private theorem cluster_regionMoment_four (J : V → V → ℝ) (i j k l : V) :
    cluster_regionMoment J univ
        (fun σ => spin (σ i) * spin (σ j) * spin (σ k) * spin (σ l)) =
      regionSum J univ * fourMean J i j k l := by
  unfold cluster_regionMoment fourMean
  field_simp [ne_of_gt (regionSum_pos J univ)] <;> ring

private theorem cluster_twoMoment_masked_pair (J : V → V → ℝ)
    (C : Finset V) (k l : V) :
    cluster_twoMoment J Cᶜ (fun σ τ =>
      (if k ∈ C then 0 else spin (σ k) - spin (τ k)) *
        (if l ∈ C then 0 else spin (σ l) - spin (τ l))) =
      2 * regionSum J Cᶜ ^ 2 * regionPair J Cᶜ k l := by
  by_cases hk : k ∈ C
  · simp [hk, regionPair, cluster_twoMoment_zero]
  by_cases hl : l ∈ C
  · simp [hl, regionPair, cluster_twoMoment_zero]
  simp only [if_neg hk, if_neg hl]
  rw [cluster_twoMoment_pair_minus,
    cluster_regionMoment_pair J (Finset.mem_compl.mpr hk) (Finset.mem_compl.mpr hl)]
  ring

/-! Reindexing the second configuration by its agreement set with the first. -/

private def cluster_partner (A : Finset V) (σ : V → Bool) : V → Bool :=
  fun v => if v ∈ A then σ v else !σ v

private def cluster_agreeEquiv (σ : V → Bool) : Finset V ≃ (V → Bool) where
  toFun := fun A => cluster_partner A σ
  invFun := fun τ => univ.filter (fun v => σ v = τ v)
  left_inv := by
    intro A
    ext v
    by_cases hv : v ∈ A <;> cases hs : σ v <;>
      simp [cluster_partner, hv, hs]
  right_inv := by
    intro τ
    funext v
    cases hs : σ v <;> cases ht : τ v <;>
      simp [cluster_partner, hs, ht]

private theorem cluster_partner_diff (A : Finset V) (σ : V → Bool) (v : V) :
    spin (σ v) - spin (cluster_partner A σ v) =
      if v ∈ A then 0 else 2 * spin (σ v) := by
  by_cases hv : v ∈ A <;> simp [cluster_partner, hv, spin_not] <;> ring

private theorem cluster_partner_sum_pair (A : Finset V)
    (σ : V → Bool) (i j : V) :
    (spin (σ i) + spin (cluster_partner A σ i)) *
        (spin (σ j) + spin (cluster_partner A σ j)) =
      4 * (if i ∈ A ∧ j ∈ A then spin (σ i) * spin (σ j) else 0) := by
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
    simp [cluster_partner, hi, hj, spin_not] <;> ring

private theorem cluster_sum_mem (S A : Finset V) (f : V → ℝ) :
    (∑ u ∈ S, if u ∈ A then f u else 0) = ∑ u ∈ S ∩ A, f u := by
  have hfilter : S.filter (fun u => u ∈ A) = S ∩ A := by
    ext u
    simp
  rw [← hfilter, Finset.sum_filter]

private theorem cluster_sum_not_mem (S A : Finset V) (f : V → ℝ) :
    (∑ u ∈ S, if u ∉ A then f u else 0) = ∑ u ∈ S \ A, f u := by
  have hfilter : S.filter (fun u => u ∉ A) = S \ A := by
    ext u
    simp
  rw [← hfilter, Finset.sum_filter]

private theorem cluster_partner_weight (J : V → V → ℝ)
    (S A : Finset V) (σ : V → Bool) :
    regionWeight J S σ * regionWeight J S (cluster_partner A σ) =
      regionWeight (fun u v => 2 * J u v) (S ∩ A) σ *
        regionWeight (fun u v => 2 * J u v) (S \ A) σ := by
  let H : V → V → ℝ :=
    fun u v => (2 * J u v) * (spin (σ u) * spin (σ v))
  have hterm (u v : V) :
      J u v * (spin (σ u) * spin (σ v)) +
          J u v * (spin (cluster_partner A σ u) * spin (cluster_partner A σ v)) =
        (if u ∈ A then if v ∈ A then H u v else 0 else 0) +
          (if u ∉ A then if v ∉ A then H u v else 0 else 0) := by
    dsimp [H]
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;>
      simp [cluster_partner, hu, hv, spin_not] <;> ring
  have hAA :
      (∑ u ∈ S, ∑ v ∈ S,
        if u ∈ A then if v ∈ A then H u v else 0 else 0) =
        ∑ u ∈ S ∩ A, ∑ v ∈ S ∩ A, H u v := by
    calc
      _ = ∑ u ∈ S, if u ∈ A then (∑ v ∈ S ∩ A, H u v) else 0 := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases hu : u ∈ A
        · simp only [if_pos hu]
          exact cluster_sum_mem S A (H u)
        · simp [hu]
      _ = _ := cluster_sum_mem S A _
  have hBB :
      (∑ u ∈ S, ∑ v ∈ S,
        if u ∉ A then if v ∉ A then H u v else 0 else 0) =
        ∑ u ∈ S \ A, ∑ v ∈ S \ A, H u v := by
    calc
      _ = ∑ u ∈ S, if u ∉ A then (∑ v ∈ S \ A, H u v) else 0 := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases hu : u ∉ A
        · simp only [if_pos hu]
          exact cluster_sum_not_mem S A (H u)
        · simp [hu]
      _ = _ := cluster_sum_not_mem S A _
  have hsum :
      (∑ u ∈ S, ∑ v ∈ S, J u v * (spin (σ u) * spin (σ v))) +
          (∑ u ∈ S, ∑ v ∈ S,
            J u v * (spin (cluster_partner A σ u) * spin (cluster_partner A σ v))) =
        (∑ u ∈ S ∩ A, ∑ v ∈ S ∩ A, H u v) +
          (∑ u ∈ S \ A, ∑ v ∈ S \ A, H u v) := by
    calc
      _ = ∑ u ∈ S, ∑ v ∈ S,
          (J u v * (spin (σ u) * spin (σ v)) +
            J u v * (spin (cluster_partner A σ u) * spin (cluster_partner A σ v))) := by
        simp only [Finset.sum_add_distrib]
      _ = _ := by
        simp_rw [hterm]
        simp only [Finset.sum_add_distrib]
        rw [hAA, hBB]
  dsimp [H] at hsum
  simp only [regionWeight, ← Real.exp_add]
  congr 1
  linarith only [hsum]

/-- Sum over agreement sets, retaining the independent-spin average over the first copy. -/
private noncomputable def cluster_agreementSum (K : V → V → ℝ)
    (S : Finset V) (F : (V → Bool) → Finset V → ℝ) : ℝ :=
  ∑ A : Finset V, spinAvg (fun σ =>
    F σ A * regionWeight K (S ∩ A) σ * regionWeight K (S \ A) σ)

private theorem cluster_agreementSum_scale (K : V → V → ℝ) (S : Finset V)
    (c : ℝ) (F : (V → Bool) → Finset V → ℝ) :
    cluster_agreementSum K S (fun σ A => c * F σ A) =
      c * cluster_agreementSum K S F := by
  unfold cluster_agreementSum
  simp only [mul_assoc, cluster_spinAvg_scale]
  rw [Finset.mul_sum]

private theorem cluster_twoMoment_agreement (J : V → V → ℝ)
    (S : Finset V) (F : (V → Bool) → (V → Bool) → ℝ) :
    cluster_twoMoment J S F =
      cluster_agreementSum (fun u v => 2 * J u v) S
          (fun σ A => F σ (cluster_partner A σ)) /
        (Fintype.card (V → Bool) : ℝ) := by
  have hreindex (σ : V → Bool) :
      spinAvg (fun τ => F σ τ * regionWeight J S σ * regionWeight J S τ) =
        (∑ A : Finset V,
          F σ (cluster_partner A σ) *
            regionWeight (fun u v => 2 * J u v) (S ∩ A) σ *
            regionWeight (fun u v => 2 * J u v) (S \ A) σ) /
          (Fintype.card (V → Bool) : ℝ) := by
    unfold spinAvg
    congr 1
    calc
      _ = ∑ A : Finset V,
          F σ (cluster_partner A σ) * regionWeight J S σ *
            regionWeight J S (cluster_partner A σ) := by
        exact ((cluster_agreeEquiv σ).sum_comp
          (fun τ => F σ τ * regionWeight J S σ * regionWeight J S τ)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro A _
        calc
          _ = F σ (cluster_partner A σ) *
              (regionWeight J S σ * regionWeight J S (cluster_partner A σ)) := by
            ring
          _ = _ := by
            rw [cluster_partner_weight]
            ring
  unfold cluster_twoMoment
  simp_rw [hreindex]
  unfold cluster_agreementSum spinAvg
  simp only [Finset.sum_div]
  rw [Finset.sum_comm]

/-! Independence of functions of complementary sets of fair spins. -/

private theorem cluster_spinAvg_const (c : ℝ) :
    spinAvg (fun _ : V → Bool => c) = c := by
  have hN : (Fintype.card (V → Bool) : ℝ) ≠ 0 := by positivity
  simp only [spinAvg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hN] <;> ring

private theorem cluster_spinAvg_factor (A : Finset V)
    (F G : (V → Bool) → ℝ)
    (hF : ∀ σ τ, (∀ v ∈ A, σ v = τ v) → F σ = F τ)
    (hG : ∀ σ τ, (∀ v, v ∉ A → σ v = τ v) → G σ = G τ) :
    spinAvg (fun σ => F σ * G σ) = spinAvg F * spinAvg G := by
  let mix : (V → Bool) → (V → Bool) → (V → Bool) :=
    fun σ τ v => if v ∈ A then σ v else τ v
  let e : ((V → Bool) × (V → Bool)) ≃ ((V → Bool) × (V → Bool)) :=
    { toFun := fun p => (mix p.1 p.2, mix p.2 p.1)
      invFun := fun p => (mix p.1 p.2, mix p.2 p.1)
      left_inv := by
        intro p
        apply Prod.ext <;> funext v <;>
          by_cases hv : v ∈ A <;> simp [mix, hv]
      right_inv := by
        intro p
        apply Prod.ext <;> funext v <;>
          by_cases hv : v ∈ A <;> simp [mix, hv] }
  have hmF (σ τ : V → Bool) : F (mix σ τ) = F σ := by
    apply hF
    intro v hv
    simp [mix, hv]
  have hmG (σ τ : V → Bool) : G (mix τ σ) = G σ := by
    apply hG
    intro v hv
    simp [mix, hv]
  have hshuffle :
      (∑ σ : V → Bool, ∑ τ : V → Bool, F σ * G σ) =
        ∑ σ : V → Bool, ∑ τ : V → Bool, F σ * G τ := by
    calc
      _ = ∑ p : (V → Bool) × (V → Bool), F (e p).1 * G (e p).2 := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro σ _
        apply Finset.sum_congr rfl
        intro τ _
        change F σ * G σ = F (mix σ τ) * G (mix τ σ)
        rw [hmF, hmG]
      _ = ∑ p : (V → Bool) × (V → Bool), F p.1 * G p.2 :=
        e.sum_comp (fun p => F p.1 * G p.2)
      _ = _ := by rw [Fintype.sum_prod_type]
  have hnested :
      spinAvg (fun σ => spinAvg (fun _ : V → Bool => F σ * G σ)) =
        spinAvg (fun σ => spinAvg (fun τ => F σ * G τ)) := by
    unfold spinAvg
    simp only [← Finset.sum_div]
    rw [hshuffle]
  simpa only [cluster_spinAvg_const, cluster_spinAvg_scale,
    cluster_spinAvg_mul_right] using hnested

private theorem cluster_regionWeight_congr (K : V → V → ℝ)
    (S : Finset V) (σ τ : V → Bool)
    (h : ∀ v ∈ S, σ v = τ v) :
    regionWeight K S σ = regionWeight K S τ := by
  unfold regionWeight
  apply congrArg Real.exp
  apply congrArg (fun x : ℝ => (1 / 2) * x)
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  rw [h u hu, h v hv]

private theorem cluster_split_moment (K : V → V → ℝ)
    (S A : Finset V) (P Q : (V → Bool) → ℝ)
    (hP : ∀ σ τ, (∀ v ∈ A, σ v = τ v) → P σ = P τ)
    (hQ : ∀ σ τ, (∀ v, v ∉ A → σ v = τ v) → Q σ = Q τ) :
    spinAvg (fun σ => P σ * Q σ *
        regionWeight K (S ∩ A) σ * regionWeight K (S \ A) σ) =
      spinAvg (fun σ => P σ * regionWeight K (S ∩ A) σ) *
        spinAvg (fun σ => Q σ * regionWeight K (S \ A) σ) := by
  calc
    _ = spinAvg (fun σ =>
        (P σ * regionWeight K (S ∩ A) σ) *
          (Q σ * regionWeight K (S \ A) σ)) := by
      congr 1
      funext σ
      ring
    _ = _ := by
      apply cluster_spinAvg_factor A
      · intro σ τ h
        rw [hP σ τ h,
          cluster_regionWeight_congr K (S ∩ A) σ τ
            (fun v hv => h v (Finset.mem_inter.mp hv).2)]
      · intro σ τ h
        rw [hQ σ τ h,
          cluster_regionWeight_congr K (S \ A) σ τ
            (fun v hv => h v (Finset.mem_sdiff.mp hv).2)]

private def cluster_zeroMask (A : Finset V) (σ : V → Bool) : V → ℝ :=
  fun v => if v ∈ A then 0 else 2 * spin (σ v)

private theorem cluster_zeroMask_congr (A : Finset V) (σ τ : V → Bool)
    (h : ∀ v, v ∉ A → σ v = τ v) :
    cluster_zeroMask A σ = cluster_zeroMask A τ := by
  funext v
  by_cases hv : v ∈ A
  · simp [cluster_zeroMask, hv]
  · simp [cluster_zeroMask, hv, h v hv]

/--
A function insensitive to the bits of `C` has the same average when those bits are forced to one.
-/
private theorem cluster_superset_sum (C : Finset V) (H : Finset V → ℝ)
    (hH : ∀ A, H (A ∪ C) = H A) :
    (∑ A with C ⊆ A, H A) =
      (1 / 2 : ℝ) ^ C.card * ∑ A : Finset V, H A := by
  classical
  have hcount :
      (∑ A : Finset V, H A) =
        (2 : ℝ) ^ C.card * ∑ A with C ⊆ A, H A := by
    calc
      (∑ A : Finset V, H A) =
          ∑ p ∈ (univ.filter fun A : Finset V => C ⊆ A) ×ˢ C.powerset,
            H p.1 := by
        apply Finset.sum_bij (fun A _ => (A ∪ C, A ∩ C))
        · intro A _
          apply Finset.mem_product.mpr
          constructor
          · apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_univ _, ?_⟩
            intro v hv
            exact Finset.mem_union.mpr (Or.inr hv)
          · apply Finset.mem_powerset.mpr
            intro v hv
            exact (Finset.mem_inter.mp hv).2
        · intro A _ B _ hAB
          have h₁ : A ∪ C = B ∪ C := congrArg Prod.fst hAB
          have h₂ : A ∩ C = B ∩ C := congrArg Prod.snd hAB
          apply Finset.ext
          intro v
          have hu := Finset.ext_iff.mp h₁ v
          have hi := Finset.ext_iff.mp h₂ v
          simp only [Finset.mem_union] at hu
          simp only [Finset.mem_inter] at hi
          tauto
        · intro p hp
          rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
          have hC : C ⊆ p.1 := (Finset.mem_filter.mp hp₁).2
          have hB : p.2 ⊆ C := Finset.mem_powerset.mp hp₂
          refine ⟨(p.1 \ C) ∪ p.2, Finset.mem_univ _, ?_⟩
          apply Prod.ext
          · apply Finset.ext
            intro v
            have hc : v ∈ C → v ∈ p.1 := fun hv => hC hv
            have hb : v ∈ p.2 → v ∈ C := fun hv => hB hv
            simp only [Finset.mem_union, Finset.mem_sdiff]
            tauto
          · apply Finset.ext
            intro v
            have hb : v ∈ p.2 → v ∈ C := fun hv => hB hv
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
            tauto
        · intro A _
          exact (hH A).symm
      _ = ∑ A ∈ (univ.filter fun A : Finset V => C ⊆ A),
          ∑ B ∈ C.powerset, H A := by
        apply Finset.sum_product
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat]
        rw [Finset.mul_sum]
  rw [hcount, ← mul_assoc, ← mul_pow]
  norm_num

private theorem cluster_agreement_sum_exchange (S : Finset V)
    (T : Finset V → ℝ) (H : Finset V → Finset V → ℝ)
    (hH : ∀ C A, H C (A ∪ C) = H C A) :
    (∑ A : Finset V, ∑ C ∈ (S ∩ A).powerset, T C * H C A) =
      ∑ C ∈ S.powerset,
        (1 / 2 : ℝ) ^ C.card * T C * ∑ A : Finset V, H C A := by
  classical
  have hfilter (A : Finset V) :
      S.powerset.filter (fun C => C ⊆ A) = (S ∩ A).powerset := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hS, hA⟩ x hx
      exact Finset.mem_inter.mpr ⟨hS hx, hA hx⟩
    · intro h
      constructor
      · intro x hx
        exact (Finset.mem_inter.mp (h hx)).1
      · intro x hx
        exact (Finset.mem_inter.mp (h hx)).2
  have hind (A : Finset V) :
      (∑ C ∈ (S ∩ A).powerset, T C * H C A) =
        ∑ C ∈ S.powerset, if C ⊆ A then T C * H C A else 0 := by
    rw [← hfilter A, Finset.sum_filter]
  simp_rw [hind]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro C _
  calc
    (∑ A : Finset V, if C ⊆ A then T C * H C A else 0) =
        T C * (∑ A with C ⊆ A, H C A) := by
      rw [Finset.mul_sum]
      simp only [Finset.sum_filter]
    _ = _ := by
      rw [cluster_superset_sum C (H C) (hH C)]
      ring

/--
For each agreement set, factor the averages over its two complementary sets of spins.
Apply the cluster expansion to the first factor, exchange the two finite sums, and force
the agreement bits on the cluster.
-/
private theorem cluster_agreement_expand {K : V → V → ℝ} {i j : V}
    {T : Finset V → ℝ} (hT : IsClusterWeight K i j T)
    {S : Finset V} (hi : i ∈ S) (hj : j ∈ S) (F : (V → ℝ) → ℝ) :
    cluster_agreementSum K S (fun σ A =>
      (if i ∈ A ∧ j ∈ A then spin (σ i) * spin (σ j) else 0) *
        F (fun v => if v ∈ A then 0 else 2 * spin (σ v))) =
      ∑ C ∈ S.powerset, (1 / 2) ^ C.card * T C *
        cluster_agreementSum K (S \ C) (fun σ A =>
          F (fun v => if v ∈ C then 0 else if v ∈ A then 0 else 2 * spin (σ v))) := by
  classical
  let H : Finset V → Finset V → ℝ := fun C A =>
    regionSum K ((S \ C) ∩ A) *
      spinAvg (fun σ =>
        F (cluster_zeroMask (A ∪ C) σ) * regionWeight K ((S \ C) \ A) σ)
  have hmask (C A : Finset V) (σ : V → Bool) :
      (fun v => if v ∈ C then (0 : ℝ) else
        if v ∈ A then 0 else 2 * spin (σ v)) =
        cluster_zeroMask (A ∪ C) σ := by
    funext v
    by_cases hvC : v ∈ C <;> by_cases hvA : v ∈ A <;>
      simp [cluster_zeroMask, hvC, hvA]
  have hleft (A : Finset V) :
      spinAvg (fun σ =>
        (if i ∈ A ∧ j ∈ A then spin (σ i) * spin (σ j) else 0) *
          F (cluster_zeroMask A σ) *
          regionWeight K (S ∩ A) σ * regionWeight K (S \ A) σ) =
        ∑ C ∈ (S ∩ A).powerset, T C * H C A := by
    by_cases hij : i ∈ A ∧ j ∈ A
    · simp only [if_pos hij]
      have hfac := cluster_split_moment K S A
        (fun σ => spin (σ i) * spin (σ j))
        (fun σ => F (cluster_zeroMask A σ))
        (by
          intro σ τ h
          rw [h i hij.1, h j hij.2])
        (by
          intro σ τ h
          rw [cluster_zeroMask_congr A σ τ h])
      rw [hfac, hT.expand (S ∩ A)
        (Finset.mem_inter.mpr ⟨hi, hij.1⟩)
        (Finset.mem_inter.mpr ⟨hj, hij.2⟩)]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro C hC
      have hCA : C ⊆ A := by
        intro v hv
        exact (Finset.mem_inter.mp ((Finset.mem_powerset.mp hC) hv)).2
      have hset₁ : (S ∩ A) \ C = (S \ C) ∩ A := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        tauto
      have hset₂ : (S \ C) \ A = S \ A := by
        ext v
        simp only [Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨hs, _⟩, ha⟩
          exact ⟨hs, ha⟩
        · rintro ⟨hs, ha⟩
          exact ⟨⟨hs, fun hc => ha (hCA hc)⟩, ha⟩
      have hunion : A ∪ C = A := by
        ext v
        simp only [Finset.mem_union]
        constructor
        · rintro (hv | hv)
          · exact hv
          · exact hCA hv
        · exact Or.inl
      dsimp only [H]
      rw [hset₁, hset₂, hunion]
      ring
    · have hzsum :
          (∑ C ∈ (S ∩ A).powerset, T C * H C A) = 0 := by
        apply Finset.sum_eq_zero
        intro C hC
        have hz : T C = 0 := by
          by_contra hn
          have hm := hT.mem C hn
          have hCA : C ⊆ A := by
            intro v hv
            exact (Finset.mem_inter.mp ((Finset.mem_powerset.mp hC) hv)).2
          exact hij ⟨hCA hm.1, hCA hm.2⟩
        rw [hz, zero_mul]
      rw [hzsum]
      simp [hij, spinAvg]
  have hright (C A : Finset V) :
      spinAvg (fun σ =>
        F (cluster_zeroMask (A ∪ C) σ) *
          regionWeight K ((S \ C) ∩ A) σ * regionWeight K ((S \ C) \ A) σ) =
        H C A := by
    have hfac := cluster_split_moment K (S \ C) A
      (fun _ => (1 : ℝ)) (fun σ => F (cluster_zeroMask (A ∪ C) σ))
      (by intro σ τ h; rfl)
      (by
        intro σ τ h
        apply congrArg F
        apply cluster_zeroMask_congr
        intro v hv
        apply h v
        intro hvA
        exact hv (Finset.mem_union.mpr (Or.inl hvA)))
    simpa only [one_mul, H, regionSum] using hfac
  have hforce (C A : Finset V) : H C (A ∪ C) = H C A := by
    have hset₁ : (S \ C) ∩ (A ∪ C) = (S \ C) ∩ A := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      tauto
    have hset₂ : (S \ C) \ (A ∪ C) = (S \ C) \ A := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    dsimp only [H]
    rw [hset₁, hset₂, Finset.union_assoc, Finset.union_self]
  calc
    _ = ∑ A : Finset V, ∑ C ∈ (S ∩ A).powerset, T C * H C A := by
      unfold cluster_agreementSum
      apply Finset.sum_congr rfl
      intro A _
      exact hleft A
    _ = ∑ C ∈ S.powerset,
        (1 / 2 : ℝ) ^ C.card * T C * ∑ A : Finset V, H C A :=
      cluster_agreement_sum_exchange S T H hforce
    _ = _ := by
      apply Finset.sum_congr rfl
      intro C _
      apply congrArg (fun x : ℝ => (1 / 2 : ℝ) ^ C.card * T C * x)
      unfold cluster_agreementSum
      apply Finset.sum_congr rfl
      intro A _
      simpa only [hmask] using (hright C A).symm

section Law

variable {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (hsymm : ∀ u v, J u v = J v u) (hdiag : ∀ v, J v v = 0)

include hJ hsymm hdiag

theorem isClusterWeight_pair (i j : V) : IsClusterWeight (fun u v => 2 * J u v) i j (pairClusterWeight J i j) := by
  classical
  have hex : ∃ T, IsClusterWeight (fun u v => 2 * J u v) i j T :=
    exists_clusterWeight
      (fun u v => mul_nonneg (by norm_num) (hJ u v))
      (fun u v => by rw [hsymm u v])
      (fun v => by rw [hdiag v, mul_zero]) i j
  unfold pairClusterWeight
  rw [dif_pos hex]
  exact hex.choose_spec

theorem clusterLaw_nonneg (i j : V) (C : Finset V) : 0 ≤ clusterLaw J i j C := by
  unfold clusterLaw
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
      ((isClusterWeight_pair hJ hsymm hdiag i j).nonneg C))
    (sq_nonneg _)

theorem clusterLaw_mem {i j : V} {C : Finset V} (h : clusterLaw J i j C ≠ 0) : i ∈ C ∧ j ∈ C := by
  apply (isClusterWeight_pair hJ hsymm hdiag i j).mem C
  intro hzero
  apply h
  simp [clusterLaw, hzero]

/--
The remaining switching identity, tested against an arbitrary function of the difference spins.

Reindex the copies by their agreement set `A`, apply `IsClusterWeight.expand` on `A`,
and then reindex `C ⊆ A ⊆ S` by `C ⊆ S` and `A \ C ⊆ S \ C`.
The difference spins vanish on `C`, so the test function passes through the cluster expansion.
The use of unscaled sums and differences accounts for the factor `4`.
-/
private theorem cluster_twoMoment_cluster {S : Finset V} {i j : V}
    (hi : i ∈ S) (hj : j ∈ S) (F : (V → ℝ) → ℝ) :
    cluster_twoMoment J S (fun σ τ =>
      (spin (σ i) + spin (τ i)) * (spin (σ j) + spin (τ j)) *
        F (fun v => spin (σ v) - spin (τ v))) =
      ∑ C ∈ S.powerset,
        4 * (1 / 2) ^ C.card * pairClusterWeight J i j C *
          cluster_twoMoment J (S \ C) (fun σ τ =>
            F (fun v => if v ∈ C then 0 else spin (σ v) - spin (τ v))) := by
  let G : (V → Bool) → Finset V → ℝ := fun σ A =>
    (if i ∈ A ∧ j ∈ A then spin (σ i) * spin (σ j) else 0) *
      F (fun v => if v ∈ A then 0 else 2 * spin (σ v))
  have hobs :
      (fun (σ : V → Bool) (A : Finset V) =>
        (spin (σ i) + spin (cluster_partner A σ i)) *
          (spin (σ j) + spin (cluster_partner A σ j)) *
          F (fun v => spin (σ v) - spin (cluster_partner A σ v))) =
        (fun σ A => 4 * G σ A) := by
    funext σ A
    rw [cluster_partner_sum_pair]
    simp_rw [cluster_partner_diff]
    dsimp [G]
    ring
  calc
    _ = 4 * cluster_agreementSum (fun u v => 2 * J u v) S G /
        (Fintype.card (V → Bool) : ℝ) := by
      rw [cluster_twoMoment_agreement, hobs, cluster_agreementSum_scale]
    _ = ∑ C ∈ S.powerset,
        4 * (1 / 2) ^ C.card * pairClusterWeight J i j C *
          (cluster_agreementSum (fun u v => 2 * J u v) (S \ C) (fun σ A =>
            F (fun v => if v ∈ C then 0 else if v ∈ A then 0 else 2 * spin (σ v))) /
              (Fintype.card (V → Bool) : ℝ)) := by
      dsimp [G]
      rw [cluster_agreement_expand (isClusterWeight_pair hJ hsymm hdiag i j) hi hj F]
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro C _
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro C _
      have hmask :
          (fun (σ : V → Bool) (A : Finset V) =>
            F (fun v => if v ∈ C then 0 else if v ∈ A then 0 else 2 * spin (σ v))) =
          (fun σ A =>
            F (fun v => if v ∈ C then 0 else
              spin (σ v) - spin (cluster_partner A σ v))) := by
        funext σ A
        simp_rw [cluster_partner_diff]
      rw [cluster_twoMoment_agreement, ← hmask]

/-- The two copies in a region `S`: the first identity is `Z_S² ⟨σ_i σ_j⟩_S`, the second the mean of
`U_i U_j W_k W_l`. -/
theorem sum_regions_pair {S : Finset V} {i j : V} (hi : i ∈ S) (hj : j ∈ S) :
    ∑ C ∈ S.powerset, 2 * (1 / 2) ^ C.card * pairClusterWeight J i j C * regionSum J (S \ C) ^ 2
      = regionSum J S ^ 2 * regionPair J S i j := by
  have hswitch := cluster_twoMoment_cluster hJ hsymm hdiag hi hj (fun _ => 1)
  simp only [mul_one, cluster_twoMoment_one] at hswitch
  rw [cluster_twoMoment_pair_plus, cluster_regionMoment_pair J hi hj] at hswitch
  have hscale :
      (∑ C ∈ S.powerset,
        4 * (1 / 2) ^ C.card * pairClusterWeight J i j C * regionSum J (S \ C) ^ 2) =
      2 * (∑ C ∈ S.powerset,
        2 * (1 / 2) ^ C.card * pairClusterWeight J i j C * regionSum J (S \ C) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro C _
    ring
  rw [hscale] at hswitch
  nlinarith only [hswitch]

theorem sum_clusterLaw (i j : V) : ∑ C, clusterLaw J i j C = regionPair J univ i j := by
  classical
  have hZ : regionSum J (univ : Finset V) ≠ 0 :=
    ne_of_gt (regionSum_pos J univ)
  have hcompl (C : Finset V) : (univ : Finset V) \ C = Cᶜ := by
    ext v
    simp
  have hsum :
      (∑ C : Finset V, 2 * (1 / 2) ^ C.card * pairClusterWeight J i j C *
        regionSum J Cᶜ ^ 2) =
        regionSum J univ ^ 2 * regionPair J univ i j := by
    simpa only [Finset.powerset_univ, hcompl] using
      (sum_regions_pair hJ hsymm hdiag
        (S := (univ : Finset V)) (i := i) (j := j) (mem_univ i) (mem_univ j))
  calc
    ∑ C, clusterLaw J i j C =
        (∑ C : Finset V, 2 * (1 / 2) ^ C.card * pairClusterWeight J i j C *
          regionSum J Cᶜ ^ 2) / regionSum J univ ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro C _
      simp only [clusterLaw, div_pow, mul_div_assoc]
    _ = (regionSum J univ ^ 2 * regionPair J univ i j) / regionSum J univ ^ 2 := by
      rw [hsum]
    _ = regionPair J univ i j := by
      field_simp [hZ]

theorem sum_clusterLaw_mul_regionPair (i j k l : V) :
    ∑ C, clusterLaw J i j C * regionPair J Cᶜ k l
      = 1 / 2 * (fourMean J i j k l + regionPair J univ i j * regionPair J univ k l
        - regionPair J univ i k * regionPair J univ j l - regionPair J univ i l * regionPair J univ j k) := by
  classical
  have hZ : regionSum J (univ : Finset V) ≠ 0 :=
    ne_of_gt (regionSum_pos J univ)
  have hcompl (C : Finset V) : (univ : Finset V) \ C = Cᶜ := by
    ext v
    simp
  have hpair (a b : V) :
      cluster_regionMoment J univ (fun σ => spin (σ a) * spin (σ b)) =
        regionSum J univ * regionPair J univ a b :=
    cluster_regionMoment_pair J (mem_univ a) (mem_univ b)
  have hfour :
      cluster_regionMoment J univ
          (fun σ => spin (σ i) * spin (σ j) * spin (σ k) * spin (σ l)) =
        regionSum J univ * fourMean J i j k l :=
    cluster_regionMoment_four J i j k l
  have hswitch := cluster_twoMoment_cluster hJ hsymm hdiag
    (S := (univ : Finset V)) (i := i) (j := j)
    (mem_univ i) (mem_univ j) (fun w => w k * w l)
  simp only [Finset.powerset_univ, hcompl,
    cluster_twoMoment_masked_pair] at hswitch
  simp only [cluster_twoMoment_four, hpair, hfour] at hswitch
  have hscale :
      (∑ C : Finset V,
        4 * (1 / 2) ^ C.card * pairClusterWeight J i j C *
          (2 * regionSum J Cᶜ ^ 2 * regionPair J Cᶜ k l)) =
      4 * regionSum J univ ^ 2 *
        (∑ C : Finset V, clusterLaw J i j C * regionPair J Cᶜ k l) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro C _
    unfold clusterLaw
    field_simp [hZ] <;> ring
  rw [hscale] at hswitch
  apply (mul_left_cancel₀
    (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero 2 hZ)))
  linear_combination -hswitch

/-- The partition-function comparison needed when two removed regions are disjoint. -/
private theorem regionSum_compl_mul_le (C D : Finset V) (hCD : Disjoint C D) :
    regionSum J Dᶜ * regionSum J Cᶜ ≤
      regionSum J univ * regionSum J (Cᶜ \ D) := by
  classical
  let S : Finset V := (C ∪ D)ᶜ
  let A : V → V → ℝ := cluster_restrict J S
  let B : V → V → ℝ := cluster_restrict J Dᶜ
  let E : V → V → ℝ := cluster_restrict J Cᶜ
  let K : V → V → ℝ := fun u v => B u v - A u v
  let L : V → V → ℝ := fun u v => E u v - A u v
  have hSD : S ⊆ Dᶜ := by
    intro x hx
    simp only [S, Finset.mem_compl, Finset.mem_union, not_or] at hx
    exact Finset.mem_compl.mpr hx.2
  have hSC : S ⊆ Cᶜ := by
    intro x hx
    simp only [S, Finset.mem_compl, Finset.mem_union, not_or] at hx
    exact Finset.mem_compl.mpr hx.1
  have hA : ∀ u v, 0 ≤ A u v :=
    cluster_restrict_nonneg J hJ S
  have hK : ∀ u v, 0 ≤ K u v := by
    intro u v
    exact sub_nonneg.mpr (cluster_restrict_mono J hJ hSD u v)
  have hL : ∀ u v, 0 ≤ L u v := by
    intro u v
    exact sub_nonneg.mpr (cluster_restrict_mono J hJ hSC u v)
  have hAK : (fun u v => A u v + K u v) = B := by
    funext u v
    dsimp [K]
    ring
  have hAL : (fun u v => A u v + L u v) = E := by
    funext u v
    dsimp [L]
    ring
  have hupper (u v : V) : A u v + K u v + L u v ≤ J u v := by
    have hu : ¬ (u ∈ C ∧ u ∈ D) :=
      fun h => (Finset.disjoint_left.mp hCD) h.1 h.2
    have hv : ¬ (v ∈ C ∧ v ∈ D) :=
      fun h => (Finset.disjoint_left.mp hCD) h.1 h.2
    dsimp [A, K, L, B, E, S]
    by_cases huC : u ∈ C <;> by_cases huD : u ∈ D <;>
      by_cases hvC : v ∈ C <;> by_cases hvD : v ∈ D <;>
      simp [cluster_restrict, huC, huD, hvC, hvD] at hu hv ⊢ <;>
      linarith [hJ u v]
  have hsuper := cluster_zeroPartition_add_mul_le A K L hA hK hL
  rw [hAK, hAL] at hsuper
  have hmono :
      cluster_zeroPartition (fun u v => A u v + K u v + L u v) ≤
        cluster_zeroPartition J :=
    cluster_zeroPartition_mono _ _
      (fun u v => add_nonneg (add_nonneg (hA u v) (hK u v)) (hL u v))
      hupper
  have hfinal :
      cluster_zeroPartition B * cluster_zeroPartition E ≤
        cluster_zeroPartition A * cluster_zeroPartition J :=
    hsuper.trans
      (mul_le_mul_of_nonneg_left hmono (le_of_lt (cluster_zeroPartition_pos A)))
  have hS : S = Cᶜ \ D := by
    ext x
    simp [S, not_or, and_comm, and_left_comm]
  change
    cluster_zeroPartition (cluster_restrict J Dᶜ) *
        cluster_zeroPartition (cluster_restrict J Cᶜ) ≤
      cluster_zeroPartition (cluster_restrict J S) * cluster_zeroPartition J at hfinal
  rw [cluster_zeroPartition_restrict J Dᶜ,
    cluster_zeroPartition_restrict J Cᶜ,
    cluster_zeroPartition_restrict J S,
    cluster_zeroPartition_univ J, hS] at hfinal
  calc
    regionSum J Dᶜ * regionSum J Cᶜ ≤
        regionSum J (Cᶜ \ D) * regionSum J univ := hfinal
    _ = regionSum J univ * regionSum J (Cᶜ \ D) := mul_comm _ _

/-- The clusters that avoid `C` have at most the mass of the pair function without `C`. -/
theorem sum_clusterLaw_disjoint_le (k l : V) (C : Finset V) :
    ∑ D with Disjoint C D, clusterLaw J k l D ≤ regionPair J Cᶜ k l := by
  classical
  have hsubset (D : Finset V) : Disjoint C D ↔ D ⊆ Cᶜ := by
    constructor
    · intro h x hx
      exact Finset.mem_compl.mpr fun hxC => (Finset.disjoint_left.mp h) hxC hx
    · intro h
      apply Finset.disjoint_left.mpr
      intro x hxC hxD
      exact (Finset.mem_compl.mp (h hxD)) hxC
  have hindex :
      (Finset.univ.filter fun D : Finset V => Disjoint C D) = (Cᶜ).powerset := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
    exact hsubset D
  rw [hindex]
  by_cases hkl : k ∈ Cᶜ ∧ l ∈ Cᶜ
  · have hZ : regionSum J Cᶜ ≠ 0 := ne_of_gt (regionSum_pos J Cᶜ)
    have hnormalized :
        (∑ D ∈ (Cᶜ).powerset,
          2 * (1 / 2) ^ D.card * pairClusterWeight J k l D *
            (regionSum J (Cᶜ \ D) / regionSum J Cᶜ) ^ 2) =
          regionPair J Cᶜ k l := by
      calc
        (∑ D ∈ (Cᶜ).powerset,
            2 * (1 / 2) ^ D.card * pairClusterWeight J k l D *
              (regionSum J (Cᶜ \ D) / regionSum J Cᶜ) ^ 2) =
            (∑ D ∈ (Cᶜ).powerset,
              2 * (1 / 2) ^ D.card * pairClusterWeight J k l D *
                regionSum J (Cᶜ \ D) ^ 2) / regionSum J Cᶜ ^ 2 := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro D _
          simp only [div_pow, mul_div_assoc]
        _ = regionPair J Cᶜ k l := by
          rw [sum_regions_pair hJ hsymm hdiag (S := Cᶜ) hkl.1 hkl.2]
          field_simp [hZ]
    rw [← hnormalized]
    apply Finset.sum_le_sum
    intro D hD
    have hDC : D ⊆ Cᶜ := Finset.mem_powerset.mp hD
    have hCD : Disjoint C D := (hsubset D).2 hDC
    have hratio :
        regionSum J Dᶜ / regionSum J univ ≤
          regionSum J (Cᶜ \ D) / regionSum J Cᶜ := by
      apply (div_le_div_iff₀ (regionSum_pos J univ) (regionSum_pos J Cᶜ)).2
      calc
        regionSum J Dᶜ * regionSum J Cᶜ ≤
            regionSum J univ * regionSum J (Cᶜ \ D) :=
          regionSum_compl_mul_le hJ hsymm hdiag C D hCD
        _ = regionSum J (Cᶜ \ D) * regionSum J univ := mul_comm _ _
    have hratio_nonneg : 0 ≤ regionSum J Dᶜ / regionSum J univ :=
      div_nonneg (le_of_lt (regionSum_pos J Dᶜ)) (le_of_lt (regionSum_pos J univ))
    have hratio'_nonneg : 0 ≤ regionSum J (Cᶜ \ D) / regionSum J Cᶜ :=
      div_nonneg (le_of_lt (regionSum_pos J (Cᶜ \ D))) (le_of_lt (regionSum_pos J Cᶜ))
    have hsq :
        (regionSum J Dᶜ / regionSum J univ) ^ 2 ≤
          (regionSum J (Cᶜ \ D) / regionSum J Cᶜ) ^ 2 := by
      simpa only [pow_two] using
        (mul_le_mul hratio hratio hratio_nonneg hratio'_nonneg)
    have hcoeff :
        0 ≤ 2 * (1 / 2 : ℝ) ^ D.card * pairClusterWeight J k l D :=
      mul_nonneg
        (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
        ((isClusterWeight_pair hJ hsymm hdiag k l).nonneg D)
    unfold clusterLaw
    exact mul_le_mul_of_nonneg_left hsq hcoeff
  · rw [regionPair, if_neg hkl]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro D hD
    have hDC : D ⊆ Cᶜ := Finset.mem_powerset.mp hD
    by_contra hDzero
    have hmem := clusterLaw_mem hJ hsymm hdiag hDzero
    exact hkl ⟨hDC hmem.1, hDC hmem.2⟩

/-- The covariance of two pairs of spins from the clusters that do not meet. -/
theorem fourMean_sub_ge (i j k l : V) :
    regionPair J univ i j * regionPair J univ k l
        - ∑ C, clusterLaw J i j C * ∑ D with ¬ Disjoint C D, clusterLaw J k l D
      ≤ 1 / 2 * (fourMean J i j k l + regionPair J univ i j * regionPair J univ k l
        - regionPair J univ i k * regionPair J univ j l - regionPair J univ i l * regionPair J univ j k) := by
  classical
  have hsplit (C : Finset V) :
      (∑ D with Disjoint C D, clusterLaw J k l D) +
        (∑ D with ¬ Disjoint C D, clusterLaw J k l D) =
          regionPair J univ k l := by
    rw [← sum_clusterLaw hJ hsymm hdiag k l]
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro D _
    by_cases hCD : Disjoint C D <;> simp [hCD]
  have hpoint (C : Finset V) :
      clusterLaw J i j C *
          (regionPair J univ k l -
            ∑ D with ¬ Disjoint C D, clusterLaw J k l D)
        ≤ clusterLaw J i j C * regionPair J Cᶜ k l := by
    apply mul_le_mul_of_nonneg_left ?_ (clusterLaw_nonneg hJ hsymm hdiag i j C)
    have hd := sum_clusterLaw_disjoint_le hJ hsymm hdiag k l C
    have hs := hsplit C
    linarith
  calc
    regionPair J univ i j * regionPair J univ k l
        - ∑ C, clusterLaw J i j C * ∑ D with ¬ Disjoint C D, clusterLaw J k l D =
        ∑ C, clusterLaw J i j C *
          (regionPair J univ k l -
            ∑ D with ¬ Disjoint C D, clusterLaw J k l D) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_clusterLaw hJ hsymm hdiag i j]
    _ ≤ ∑ C, clusterLaw J i j C * regionPair J Cᶜ k l :=
      Finset.sum_le_sum fun C _ => hpoint C
    _ = 1 / 2 * (fourMean J i j k l + regionPair J univ i j * regionPair J univ k l
        - regionPair J univ i k * regionPair J univ j l
        - regionPair J univ i l * regionPair J univ j k) :=
      sum_clusterLaw_mul_regionPair hJ hsymm hdiag i j k l

end Law

end IsingMag
