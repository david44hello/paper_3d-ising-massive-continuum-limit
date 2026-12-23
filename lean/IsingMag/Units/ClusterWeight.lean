-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Griffiths

/-!
# The cluster of a pair in a finite ferromagnet

For a set `S` of sites let `regionWeight K S` be the Gibbs weight of the couplings inside `S`.  The mean of
`σ_i σ_j` with this weight is a sum over the clusters `C` that contain `i` and `j`, with a nonnegative
weight that depends only on the couplings inside `C`, times the partition function of `S \ C`.
-/

@[expose] public section

open Finset

namespace IsingMag

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The mean over independent fair spins. -/
noncomputable def spinAvg (F : (V → Bool) → ℝ) : ℝ := (∑ σ, F σ) / Fintype.card (V → Bool)

/-- The Gibbs weight of the couplings between the sites of `S`. -/
noncomputable def regionWeight (K : V → V → ℝ) (S : Finset V) (σ : V → Bool) : ℝ :=
  Real.exp (1 / 2 * ∑ u ∈ S, ∑ v ∈ S, K u v * (spin (σ u) * spin (σ v)))

/-- The partition function of the couplings between the sites of `S`. -/
noncomputable def regionSum (K : V → V → ℝ) (S : Finset V) : ℝ := spinAvg (regionWeight K S)

/-- `T` is a cluster weight for the pair `i`, `j`. -/
structure IsClusterWeight (K : V → V → ℝ) (i j : V) (T : Finset V → ℝ) : Prop where
  nonneg : ∀ C, 0 ≤ T C
  mem : ∀ C, T C ≠ 0 → i ∈ C ∧ j ∈ C
  expand : ∀ S, i ∈ S → j ∈ S → spinAvg (fun σ => spin (σ i) * spin (σ j) * regionWeight K S σ)
    = ∑ C ∈ S.powerset, T C * regionSum K (S \ C)

theorem regionSum_pos (K : V → V → ℝ) (S : Finset V) : 0 < regionSum K S := by
  unfold regionSum spinAvg
  apply div_pos
  · apply Finset.sum_pos
    · intro σ _
      exact Real.exp_pos _
    · exact Finset.univ_nonempty
  · exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (V → Bool))

theorem regionSum_empty (K : V → V → ℝ) : regionSum K ∅ = 1 := by
  have hc : (Fintype.card (V → Bool) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (V → Bool) ≠ 0)
  simp [regionSum, spinAvg, regionWeight, hc]

private theorem regionWeight_spinPositive (K : V → V → ℝ)
    (hK : ∀ u v, 0 ≤ K u v) (S : Finset V) :
    SpinPositive (regionWeight K S) := by
  have hw :
      regionWeight K S = fun σ : V → Bool =>
        Real.exp (∑ p ∈ S.product S, (K p.1 p.2 / 2) *
          spinProd (Pi.single p.1 1 + Pi.single p.2 1) σ) := by
    funext σ
    unfold regionWeight
    apply congrArg Real.exp
    have hprod :
        (∑ p ∈ S.product S, (K p.1 p.2 / 2) *
          spinProd (Pi.single p.1 1 + Pi.single p.2 1) σ) =
        ∑ u ∈ S, ∑ v ∈ S, (K u v / 2) *
          spinProd (Pi.single u 1 + Pi.single v 1) σ := by
      first
      | exact Finset.sum_product _ _ _
      | exact (Finset.sum_product _ _ _).symm
    rw [hprod, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [spinProd_add, spinProd_single, spinProd_single]
    ring
  rw [hw]
  exact spinPositive_exp_sum (S.product S)
    (fun p : V × V => K p.1 p.2 / 2)
    (fun p => div_nonneg (hK p.1 p.2) (by norm_num))
    (fun p => Pi.single p.1 1 + Pi.single p.2 1)

private theorem spinAvg_pair_regionWeight_nonneg {K : V → V → ℝ}
    (hK : ∀ u v, 0 ≤ K u v) (S : Finset V) (i j : V) :
    0 ≤ spinAvg (fun σ => spin (σ i) * spin (σ j) * regionWeight K S σ) := by
  unfold spinAvg
  apply div_nonneg
  · have hp := (regionWeight_spinPositive K hK S)
      (Pi.single i 1 + Pi.single j 1)
    simpa only [spinProd_add, spinProd_single, mul_comm] using hp
  · positivity

private theorem regionSum_ge_one {K : V → V → ℝ}
    (hK : ∀ u v, 0 ≤ K u v) (S : Finset V) :
    1 ≤ regionSum K S := by
  have hquad :
      0 ≤ ∑ σ : V → Bool,
        (1 / 2 : ℝ) *
          ∑ u ∈ S, ∑ v ∈ S, K u v * (spin (σ u) * spin (σ v)) := by
    have hswap :
        (∑ σ : V → Bool,
          (1 / 2 : ℝ) *
            ∑ u ∈ S, ∑ v ∈ S, K u v * (spin (σ u) * spin (σ v))) =
          (1 / 2 : ℝ) *
            ∑ u ∈ S, ∑ v ∈ S, K u v *
              ∑ σ : V → Bool, spin (σ u) * spin (σ v) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.sum_comm]
    rw [hswap]
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro u hu
    apply Finset.sum_nonneg
    intro v hv
    apply mul_nonneg (hK u v)
    calc
      0 ≤ ∑ σ : V → Bool,
          spinProd (Pi.single u 1 + Pi.single v 1) σ :=
        sum_spinProd_nonneg (Pi.single u 1 + Pi.single v 1)
      _ = ∑ σ : V → Bool, spin (σ u) * spin (σ v) := by
        apply Finset.sum_congr rfl
        intro σ hσ
        calc
          spinProd (Pi.single u 1 + Pi.single v 1) σ =
              spinProd (Pi.single u 1) σ * spinProd (Pi.single v 1) σ :=
            spinProd_add (Pi.single u 1) (Pi.single v 1) σ
          _ = spin (σ u) * spin (σ v) :=
            congrArg₂ (fun a b : ℝ => a * b)
              (spinProd_single u σ) (spinProd_single v σ)
  have hexp :
      (Fintype.card (V → Bool) : ℝ) ≤ ∑ σ, regionWeight K S σ := by
    calc
      (Fintype.card (V → Bool) : ℝ) ≤
          ∑ σ : V → Bool,
            (((1 / 2 : ℝ) *
              ∑ u ∈ S, ∑ v ∈ S, K u v * (spin (σ u) * spin (σ v))) + 1) := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        linarith only [hquad]
      _ ≤ ∑ σ, regionWeight K S σ := by
        apply Finset.sum_le_sum
        intro σ hσ
        exact Real.add_one_le_exp _
  have hc : (0 : ℝ) < Fintype.card (V → Bool) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (V → Bool))
  unfold regionSum spinAvg
  exact (le_div_iff₀ hc).2 (by simpa only [one_mul] using hexp)

private theorem regionSum_singleton_of_diag {K : V → V → ℝ}
    (hdiag : ∀ v, K v v = 0) (i : V) :
    regionSum K {i} = 1 := by
  have hc : (Fintype.card (V → Bool) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (V → Bool) ≠ 0)
  simp [regionSum, spinAvg, regionWeight, hdiag, hc]

private theorem clusterCoefficient_ssubset {C D : Finset V}
    (hD : D ∈ C.powerset.erase C) : D ⊂ C := by
  rcases Finset.mem_erase.mp hD with ⟨hne, hmem⟩
  have hDC : D ⊆ C := Finset.mem_powerset.mp hmem
  exact lt_of_le_of_ne hDC (by aesop)

/-- The coefficient obtained by solving the cluster expansion triangularly. -/
private noncomputable def clusterCoefficient (K : V → V → ℝ) (i j : V)
    (C : Finset V) : ℝ :=
  if i ∈ C ∧ j ∈ C then
    spinAvg (fun σ => spin (σ i) * spin (σ j) * regionWeight K C σ) -
      ∑ D ∈ (C.powerset.erase C).attach,
        clusterCoefficient K i j D.1 * regionSum K (C \ D.1)
  else 0
termination_by C.card
decreasing_by
  apply Finset.card_lt_card
  rcases Finset.mem_erase.mp D.2 with ⟨hne, hmem⟩
  exact lt_of_le_of_ne (Finset.mem_powerset.mp hmem) (by aesop)

private theorem clusterCoefficient_eq (K : V → V → ℝ) (i j : V)
    (C : Finset V) (hij : i ∈ C ∧ j ∈ C) :
    clusterCoefficient K i j C =
      spinAvg (fun σ => spin (σ i) * spin (σ j) * regionWeight K C σ) -
        ∑ D ∈ C.powerset.erase C,
          clusterCoefficient K i j D * regionSum K (C \ D) := by
  rw [clusterCoefficient, if_pos hij]
  apply congrArg (fun x : ℝ =>
    spinAvg (fun σ => spin (σ i) * spin (σ j) * regionWeight K C σ) - x)
  refine Finset.sum_bij (fun D _ => D.1) ?_ ?_ ?_ ?_
  · intro D _
    exact D.2
  · intro D hD E hE hDE
    exact Subtype.ext hDE
  · intro D hD
    refine ⟨⟨D, hD⟩, ?_, rfl⟩
    exact Finset.mem_attach _ _
  · intro D _
    rfl

private theorem clusterCoefficient_eq_zero (K : V → V → ℝ) (i j : V)
    (C : Finset V) (hij : ¬ (i ∈ C ∧ j ∈ C)) :
    clusterCoefficient K i j C = 0 := by
  rw [clusterCoefficient, if_neg hij]

private theorem clusterCoefficient_mem (K : V → V → ℝ) (i j : V)
    (C : Finset V) (hC : clusterCoefficient K i j C ≠ 0) :
    i ∈ C ∧ j ∈ C := by
  by_contra hij
  exact hC (clusterCoefficient_eq_zero K i j C hij)

private theorem clusterCoefficient_expand (K : V → V → ℝ) (i j : V)
    (S : Finset V) (hi : i ∈ S) (hj : j ∈ S) :
    spinAvg (fun σ => spin (σ i) * spin (σ j) * regionWeight K S σ) =
      ∑ C ∈ S.powerset, clusterCoefficient K i j C * regionSum K (S \ C) := by
  have hrec := clusterCoefficient_eq K i j S ⟨hi, hj⟩
  have hmem : S ∈ S.powerset := by simp
  rw [← Finset.sum_erase_add _ _ hmem]
  simp only [Finset.sdiff_self, regionSum_empty, mul_one]
  linarith only [hrec]

private theorem clusterCoefficient_singleton (K : V → V → ℝ) (i : V) :
    clusterCoefficient K i i {i} = regionSum K {i} := by
  have hrec := clusterCoefficient_eq K i i {i} (by simp)
  have hrest :
      (∑ D ∈ ({i} : Finset V).powerset.erase {i},
        clusterCoefficient K i i D * regionSum K ({i} \ D)) = 0 := by
    apply Finset.sum_eq_zero
    intro D hD
    have hDC : D ⊆ {i} :=
      Finset.mem_powerset.mp (Finset.mem_erase.mp hD).2
    have hnot : ¬ (i ∈ D ∧ i ∈ D) := by
      intro hi
      have hEq : D = {i} := by
        apply Finset.Subset.antisymm hDC
        intro v hv
        have hv' : v = i := Finset.mem_singleton.mp hv
        subst v
        exact hi.1
      exact (Finset.mem_erase.mp hD).1 hEq
    rw [clusterCoefficient_eq_zero K i i D hnot, zero_mul]
  calc
    clusterCoefficient K i i {i} =
        spinAvg (fun σ => spin (σ i) * spin (σ i) * regionWeight K {i} σ) := by
      simpa only [hrest, sub_zero] using hrec
    _ = regionSum K {i} := by
      unfold regionSum
      apply congrArg spinAvg
      funext σ
      rw [spin_mul_self, one_mul]

private theorem clusterCoefficient_pair (K : V → V → ℝ) (i j : V) :
    clusterCoefficient K i j {i, j} =
      spinAvg (fun σ => spin (σ i) * spin (σ j) * regionWeight K {i, j} σ) := by
  have hrec := clusterCoefficient_eq K i j {i, j} (by simp)
  have hrest :
      (∑ D ∈ ({i, j} : Finset V).powerset.erase {i, j},
        clusterCoefficient K i j D * regionSum K ({i, j} \ D)) = 0 := by
    apply Finset.sum_eq_zero
    intro D hD
    have hnot : ¬ (i ∈ D ∧ j ∈ D) := by
      intro hij
      have hDC : D ⊆ {i, j} :=
        Finset.mem_powerset.mp (Finset.mem_erase.mp hD).2
      have hCD : ({i, j} : Finset V) ⊆ D := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hij.1
        · exact hij.2
      exact (Finset.mem_erase.mp hD).1 (Finset.Subset.antisymm hDC hCD)
    rw [clusterCoefficient_eq_zero K i j D hnot, zero_mul]
  simpa only [hrest, sub_zero] using hrec

private theorem clusterCoefficient_self_pair_nonneg {K : V → V → ℝ}
    (hK : ∀ u v, 0 ≤ K u v) (hdiag : ∀ v, K v v = 0)
    (i v : V) (hvi : v ≠ i) :
    0 ≤ clusterCoefficient K i i {i, v} := by
  have hdiff : ({i, v} : Finset V) \ {i} = {v} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hsingle :
      ({i} : Finset V) ∈ ({i, v} : Finset V).powerset.erase {i, v} := by
    apply Finset.mem_erase.mpr
    constructor
    · intro heq
      have hv : v ∈ ({i} : Finset V) := by
        rw [heq]
        simp
      exact hvi (Finset.mem_singleton.mp hv)
    · apply Finset.mem_powerset.mpr
      intro x hx
      have hxi : x = i := Finset.mem_singleton.mp hx
      subst x
      simp
  have hrest :
      (∑ D ∈ ({i, v} : Finset V).powerset.erase {i, v},
        clusterCoefficient K i i D * regionSum K ({i, v} \ D)) = 1 := by
    calc
      _ = clusterCoefficient K i i {i} * regionSum K ({i, v} \ {i}) := by
        refine Finset.sum_eq_single
          (s := ({i, v} : Finset V).powerset.erase {i, v})
          (f := fun D : Finset V =>
            clusterCoefficient K i i D * regionSum K (({i, v} : Finset V) \ D))
          ({i} : Finset V) ?_ ?_
        · intro D hD hne
          have hnot : ¬ (i ∈ D ∧ i ∈ D) := by
            intro hi
            have hDC : D ⊆ {i, v} :=
              Finset.mem_powerset.mp (Finset.mem_erase.mp hD).2
            have hvnot : v ∉ D := by
              intro hv
              have hCD : ({i, v} : Finset V) ⊆ D := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact hi.1
                · exact hv
              exact (Finset.mem_erase.mp hD).1
                (Finset.Subset.antisymm hDC hCD)
            apply hne
            apply Finset.Subset.antisymm
            · intro x hx
              have hxp := hDC hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
              rcases hxp with rfl | rfl
              · simp
              · exact (hvnot hx).elim
            · intro x hx
              have hxi : x = i := Finset.mem_singleton.mp hx
              subst x
              exact hi.1
          rw [clusterCoefficient_eq_zero K i i D hnot, zero_mul]
        · intro hn
          exact (hn hsingle).elim
      _ = 1 := by
        rw [clusterCoefficient_singleton, hdiff,
          regionSum_singleton_of_diag hdiag i,
          regionSum_singleton_of_diag hdiag v]
        norm_num
  have hrec := clusterCoefficient_eq K i i {i, v} (by simp)
  have havg :
      spinAvg (fun σ => spin (σ i) * spin (σ i) * regionWeight K {i, v} σ) =
        regionSum K {i, v} := by
    unfold regionSum
    apply congrArg spinAvg
    funext σ
    rw [spin_mul_self, one_mul]
  rw [havg, hrest] at hrec
  rw [hrec]
  exact sub_nonneg.mpr (regionSum_ge_one hK {i, v})

/-!
For the edge expansion we retain ordered pairs and put half the coupling on each pair.
This avoids choosing an ordering on `V`. Connectivity ignores the orientation.
-/

private noncomputable def clusterEdgeFactor (K : V → V → ℝ) (p : V × V)
    (σ : V → Bool) : ℝ :=
  Real.exp ((K p.1 p.2 / 2) * (spin (σ p.1) * spin (σ p.2))) - 1

private theorem spinPositive_mul_affine
    {F : (V → Bool) → ℝ} (hF : SpinPositive F)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : V → ℕ) :
    SpinPositive (fun σ => F σ * (a + b * spinProd e σ)) := by
  intro d
  calc
    0 ≤ a * (∑ σ, F σ * spinProd d σ) +
        b * (∑ σ, F σ * spinProd (e + d) σ) :=
      add_nonneg (mul_nonneg ha (hF d)) (mul_nonneg hb (hF (e + d)))
    _ = ∑ σ, (F σ * (a + b * spinProd e σ)) * spinProd d σ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [spinProd_add]
      ring

/-- Subtracting `1` from a ferromagnetic edge exponential still preserves spin positivity. -/
private theorem spinPositive_mul_exp_sub_one
    {F : (V → Bool) → ℝ} (hF : SpinPositive F)
    {c : ℝ} (hc : 0 ≤ c) (e : V → ℕ) :
    SpinPositive (fun σ => F σ * (Real.exp (c * spinProd e σ) - 1)) := by
  have ha : 0 ≤ (Real.exp c + Real.exp (-c)) / 2 - 1 := by
    have h₁ := Real.add_one_le_exp c
    have h₂ := Real.add_one_le_exp (-c)
    linarith
  have hb : 0 ≤ (Real.exp c - Real.exp (-c)) / 2 := by
    apply div_nonneg
    · apply sub_nonneg.mpr
      apply Real.exp_le_exp.mpr
      linarith
    · norm_num
  have hid (σ : V → Bool) :
      Real.exp (c * spinProd e σ) - 1 =
        ((Real.exp c + Real.exp (-c)) / 2 - 1) +
          ((Real.exp c - Real.exp (-c)) / 2) * spinProd e σ := by
    rcases spinProd_eq_or e σ with h | h
    · rw [h]
      simp only [mul_one]
      ring
    · rw [h]
      simp only [mul_neg_one]
      ring
  have heq :
      (fun σ : V → Bool => F σ * (Real.exp (c * spinProd e σ) - 1)) =
        (fun σ : V → Bool =>
          F σ * (((Real.exp c + Real.exp (-c)) / 2 - 1) +
            ((Real.exp c - Real.exp (-c)) / 2) * spinProd e σ)) := by
    funext σ
    rw [hid σ]
  rw [heq]
  exact spinPositive_mul_affine hF ha hb e

private theorem spinAvg_nonneg_of_spinPositive
    {F : (V → Bool) → ℝ} (hF : SpinPositive F) :
    0 ≤ spinAvg F := by
  unfold spinAvg
  apply div_nonneg
  · have hp := hF 0
    simpa [spinProd] using hp
  · positivity

private theorem spinPositive_pair_mul_edgeProduct (K : V → V → ℝ)
    (hK : ∀ u v, 0 ≤ K u v) (i j : V) (E : Finset (V × V)) :
    SpinPositive (fun σ => spin (σ i) * spin (σ j) *
      ∏ p ∈ E, clusterEdgeFactor K p σ) := by
  classical
  have hbase : SpinPositive (fun σ : V → Bool => spin (σ i) * spin (σ j)) := by
    intro e
    have hp := sum_spinProd_nonneg (Pi.single i 1 + Pi.single j 1 + e)
    simpa only [spinProd_add, spinProd_single] using hp
  induction E using Finset.induction_on with
  | empty =>
      simpa only [Finset.prod_empty, mul_one] using hbase
  | @insert p E hp ih =>
      have hhalf : 0 ≤ K p.1 p.2 / 2 :=
        div_nonneg (hK p.1 p.2) (by norm_num)
      have hstep :
          SpinPositive (fun σ : V → Bool =>
            (spin (σ i) * spin (σ j) * ∏ q ∈ E, clusterEdgeFactor K q σ) *
              clusterEdgeFactor K p σ) := by
        have heq :
            (fun σ : V → Bool =>
              (spin (σ i) * spin (σ j) * ∏ q ∈ E, clusterEdgeFactor K q σ) *
                (Real.exp ((K p.1 p.2 / 2) *
                  spinProd (Pi.single p.1 1 + Pi.single p.2 1) σ) - 1)) =
            (fun σ : V → Bool =>
              (spin (σ i) * spin (σ j) * ∏ q ∈ E, clusterEdgeFactor K q σ) *
                clusterEdgeFactor K p σ) := by
          funext σ
          rw [spinProd_add, spinProd_single, spinProd_single]
          rfl
        rw [← heq]
        exact spinPositive_mul_exp_sub_one ih hhalf
          (Pi.single p.1 1 + Pi.single p.2 1)
      have hfun :
          (fun σ : V → Bool =>
            spin (σ i) * spin (σ j) *
              ∏ q ∈ insert p E, clusterEdgeFactor K q σ) =
          (fun σ : V → Bool =>
            (spin (σ i) * spin (σ j) * ∏ q ∈ E, clusterEdgeFactor K q σ) *
              clusterEdgeFactor K p σ) := by
        funext σ
        rw [Finset.prod_insert hp]
        ring
      rw [hfun]
      exact hstep

private theorem regionWeight_eq_edgeProduct (K : V → V → ℝ)
    (S : Finset V) (σ : V → Bool) :
    regionWeight K S σ =
      ∏ p ∈ S.product S, (1 + clusterEdgeFactor K p σ) := by
  have hexp (E : Finset (V × V)) :
      Real.exp (∑ p ∈ E,
        (K p.1 p.2 / 2) * (spin (σ p.1) * spin (σ p.2))) =
      ∏ p ∈ E, (1 + clusterEdgeFactor K p σ) := by
    induction E using Finset.induction_on with
    | empty =>
        simp
    | @insert p E hp ih =>
        rw [Finset.sum_insert hp, Real.exp_add, Finset.prod_insert hp, ih]
        simp only [clusterEdgeFactor]
        ring
  have hquad :
      (1 / 2 : ℝ) *
          (∑ u ∈ S, ∑ v ∈ S, K u v * (spin (σ u) * spin (σ v))) =
        ∑ p ∈ S.product S,
          (K p.1 p.2 / 2) * (spin (σ p.1) * spin (σ p.2)) := by
    have hprod :
        (∑ p ∈ S.product S,
          (K p.1 p.2 / 2) * (spin (σ p.1) * spin (σ p.2))) =
        ∑ u ∈ S, ∑ v ∈ S,
          (K u v / 2) * (spin (σ u) * spin (σ v)) := by
      first
      | exact Finset.sum_product _ _ _
      | exact (Finset.sum_product _ _ _).symm
    rw [hprod, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    ring
  unfold regionWeight
  rw [hquad]
  exact hexp (S.product S)

/-- Expanding the product gives a sum indexed by all ordered-edge subsets. -/
private theorem regionWeight_eq_edgeSum (K : V → V → ℝ)
    (S : Finset V) (σ : V → Bool) :
    regionWeight K S σ =
      ∑ E ∈ (S.product S).powerset, ∏ p ∈ E, clusterEdgeFactor K p σ := by
  rw [regionWeight_eq_edgeProduct]
  exact Finset.prod_one_add (f := fun p : V × V => clusterEdgeFactor K p σ)
    (S.product S)

/-- The finite edge expansion can be averaged term by term against any observable. -/
private theorem spinAvg_mul_regionWeight_eq_edgeSum (K : V → V → ℝ)
    (S : Finset V) (F : (V → Bool) → ℝ) :
    spinAvg (fun σ => F σ * regionWeight K S σ) =
      ∑ E ∈ (S.product S).powerset,
        spinAvg (fun σ => F σ * ∏ p ∈ E, clusterEdgeFactor K p σ) := by
  unfold spinAvg
  simp_rw [regionWeight_eq_edgeSum, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]

/-- The ordered-edge expansion restricted to edge sets connecting every site to `i`. -/
private noncomputable def connectedEdgeSum (K : V → V → ℝ)
    (i j : V) (C : Finset V) : ℝ := by
  classical
  exact ∑ E ∈ (C.product C).powerset,
    if (∀ v ∈ C, Relation.ReflTransGen
        (fun u v : V => (u, v) ∈ E ∨ (v, u) ∈ E) i v) then
      spinAvg (fun σ => spin (σ i) * spin (σ j) *
        ∏ p ∈ E, clusterEdgeFactor K p σ)
    else 0

private theorem connectedEdgeSum_nonneg (K : V → V → ℝ)
    (hK : ∀ u v, 0 ≤ K u v) (i j : V) (C : Finset V) :
    0 ≤ connectedEdgeSum K i j C := by
  classical
  unfold connectedEdgeSum
  apply Finset.sum_nonneg
  intro E hE
  split_ifs with hconn
  · exact spinAvg_nonneg_of_spinPositive
      (spinPositive_pair_mul_edgeProduct K hK i j E)
  · exact le_refl 0

/-! ### Components and cancellation outside the component -/

private noncomputable def edgeComponent (E : Finset (V × V)) (i : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v =>
    Relation.ReflTransGen (fun u v : V => (u, v) ∈ E ∨ (v, u) ∈ E) i v

private theorem mem_edgeComponent {E : Finset (V × V)} {i v : V} :
    v ∈ edgeComponent E i ↔
      Relation.ReflTransGen (fun u v : V => (u, v) ∈ E ∨ (v, u) ∈ E) i v := by
  classical
  simp [edgeComponent]

private theorem edgeComponent_self (E : Finset (V × V)) (i : V) :
    i ∈ edgeComponent E i := by
  exact mem_edgeComponent.mpr Relation.ReflTransGen.refl

private theorem edgeComponent_subset {S : Finset V} {E : Finset (V × V)} {i : V}
    (hE : E ⊆ S.product S) (hi : i ∈ S) :
    edgeComponent E i ⊆ S := by
  intro v hv
  have hpath := mem_edgeComponent.mp hv
  induction hpath with
  | refl =>
      exact hi
  | tail hpath hstep ih =>
      rcases hstep with hp | hp
      · exact (Finset.mem_product.mp (hE hp)).2
      · exact (Finset.mem_product.mp (hE hp)).1

private theorem edgeComponent_edge (E : Finset (V × V)) (i : V)
    {p : V × V} (hp : p ∈ E) :
    p.1 ∈ edgeComponent E i ↔ p.2 ∈ edgeComponent E i := by
  constructor
  · intro hu
    apply mem_edgeComponent.mpr
    exact Relation.ReflTransGen.tail (mem_edgeComponent.mp hu) (Or.inl hp)
  · intro hv
    apply mem_edgeComponent.mpr
    exact Relation.ReflTransGen.tail (mem_edgeComponent.mp hv) (Or.inr hp)

/-- Every edge lies entirely in the component or entirely in its complement. -/
private theorem edgeComponent_edge_split {S : Finset V} {E : Finset (V × V)}
    (i : V) (hE : E ⊆ S.product S) :
    E = (E ∩ (edgeComponent E i).product (edgeComponent E i)) ∪
      (E ∩ (S \ edgeComponent E i).product (S \ edgeComponent E i)) := by
  ext p
  constructor
  · intro hp
    have hpS := Finset.mem_product.mp (hE hp)
    by_cases hu : p.1 ∈ edgeComponent E i
    · apply Finset.mem_union.mpr
      left
      exact Finset.mem_inter.mpr
        ⟨hp, Finset.mem_product.mpr ⟨hu, (edgeComponent_edge E i hp).mp hu⟩⟩
    · have hv : p.2 ∉ edgeComponent E i := by
        intro hv
        exact hu ((edgeComponent_edge E i hp).mpr hv)
      apply Finset.mem_union.mpr
      right
      exact Finset.mem_inter.mpr
        ⟨hp, Finset.mem_product.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hpS.1, hu⟩,
            Finset.mem_sdiff.mpr ⟨hpS.2, hv⟩⟩⟩
  · intro hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (Finset.mem_inter.mp hp).1
    · exact (Finset.mem_inter.mp hp).1

/-- Restricting the edges to the component preserves each path from its root. -/
private theorem edgeComponent_restrict_reach {E : Finset (V × V)} {i v : V}
    (hv : v ∈ edgeComponent E i) :
    Relation.ReflTransGen
      (fun u v : V =>
        (u, v) ∈ E ∩ (edgeComponent E i).product (edgeComponent E i) ∨
        (v, u) ∈ E ∩ (edgeComponent E i).product (edgeComponent E i)) i v := by
  have hpath := mem_edgeComponent.mp hv
  induction hpath with
  | refl =>
      exact Relation.ReflTransGen.refl
  | @tail u v hpath hstep ih =>
      have hu : u ∈ edgeComponent E i := mem_edgeComponent.mpr hpath
      have hv : v ∈ edgeComponent E i :=
        mem_edgeComponent.mpr (Relation.ReflTransGen.tail hpath hstep)
      apply Relation.ReflTransGen.tail (ih hu)
      rcases hstep with hp | hp
      · exact Or.inl
          (Finset.mem_inter.mpr ⟨hp, Finset.mem_product.mpr ⟨hu, hv⟩⟩)
      · exact Or.inr
          (Finset.mem_inter.mpr ⟨hp, Finset.mem_product.mpr ⟨hv, hu⟩⟩)

private def clusterFlip (C : Finset V) (σ : V → Bool) (v : V) : Bool :=
  if v ∈ C then !(σ v) else σ v

private theorem clusterFlip_involutive (C : Finset V) (σ : V → Bool) :
    clusterFlip C (clusterFlip C σ) = σ := by
  funext v
  by_cases hv : v ∈ C <;> simp [clusterFlip, hv]

private theorem spinAvg_clusterFlip (C : Finset V) (F : (V → Bool) → ℝ) :
    spinAvg (fun σ => F (clusterFlip C σ)) = spinAvg F := by
  unfold spinAvg
  apply congrArg (fun x : ℝ => x / (Fintype.card (V → Bool) : ℝ))
  refine Finset.sum_bij (fun σ _ => clusterFlip C σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    exact Finset.mem_univ _
  · intro σ hσ τ hτ heq
    have hh := congrArg (clusterFlip C) heq
    simpa only [clusterFlip_involutive] using hh
  · intro τ hτ
    exact ⟨clusterFlip C τ, Finset.mem_univ _, clusterFlip_involutive C τ⟩
  · intro σ hσ
    rfl

private theorem clusterEdgeFactor_flip (K : V → V → ℝ) (C : Finset V)
    (p : V × V) (hp : p.1 ∈ C ↔ p.2 ∈ C) (σ : V → Bool) :
    clusterEdgeFactor K p (clusterFlip C σ) = clusterEdgeFactor K p σ := by
  unfold clusterEdgeFactor
  by_cases hu : p.1 ∈ C
  · have hv : p.2 ∈ C := hp.mp hu
    simp [clusterFlip, hu, hv, spin_not]
  · have hv : p.2 ∉ C := by
      intro hv
      exact hu (hp.mpr hv)
    simp [clusterFlip, hu, hv]

/-- The pair contribution vanishes when the two marked sites are in different components. -/
private theorem spinAvg_pair_edgeProduct_eq_zero {K : V → V → ℝ}
    {E : Finset (V × V)} {i j : V} (hj : j ∉ edgeComponent E i) :
    spinAvg (fun σ => spin (σ i) * spin (σ j) *
      ∏ p ∈ E, clusterEdgeFactor K p σ) = 0 := by
  let C := edgeComponent E i
  have hi : i ∈ C := edgeComponent_self E i
  have hj' : j ∉ C := hj
  let F : (V → Bool) → ℝ := fun σ =>
    spin (σ i) * spin (σ j) * ∏ p ∈ E, clusterEdgeFactor K p σ
  change spinAvg F = 0
  have hodd (σ : V → Bool) : F (clusterFlip C σ) = -F σ := by
    have hprod :
        (∏ p ∈ E, clusterEdgeFactor K p (clusterFlip C σ)) =
          ∏ p ∈ E, clusterEdgeFactor K p σ := by
      apply Finset.prod_congr rfl
      intro p hp
      exact clusterEdgeFactor_flip K C p (edgeComponent_edge E i hp) σ
    dsimp only [F]
    rw [hprod]
    simp [clusterFlip, hi, hj', spin_not]
  have hneg : spinAvg F = -spinAvg F := by
    calc
      spinAvg F = spinAvg (fun σ => F (clusterFlip C σ)) :=
        (spinAvg_clusterFlip C F).symm
      _ = spinAvg (fun σ => -F σ) := by
        apply congrArg spinAvg
        funext σ
        exact hodd σ
      _ = -spinAvg F := by
        simp only [spinAvg, Finset.sum_neg_distrib, neg_div]
  linarith only [hneg]

/-- Group any edge-set sum by the component of its marked site. -/
private theorem edgeSum_group_component (S : Finset V) (i : V) (hi : i ∈ S)
    (f : Finset (V × V) → ℝ) :
    (∑ E ∈ (S.product S).powerset, f E) =
      ∑ C ∈ S.powerset, ∑ E ∈ (S.product S).powerset,
        if edgeComponent E i = C then f E else 0 := by
  classical
  calc
    (∑ E ∈ (S.product S).powerset, f E) =
        ∑ E ∈ (S.product S).powerset, ∑ C ∈ S.powerset,
          if edgeComponent E i = C then f E else 0 := by
      apply Finset.sum_congr rfl
      intro E hE
      have hcomp : edgeComponent E i ∈ S.powerset :=
        Finset.mem_powerset.mpr
          (edgeComponent_subset (Finset.mem_powerset.mp hE) hi)
      symm
      calc
        (∑ C ∈ S.powerset, if edgeComponent E i = C then f E else 0) =
            (if edgeComponent E i = edgeComponent E i then f E else 0) := by
          apply Finset.sum_eq_single
          · intro C hC hne
            exact if_neg (Ne.symm hne)
          · intro hn
            exact (hn hcomp).elim
        _ = f E := if_pos rfl
    _ = _ := Finset.sum_comm

private theorem edgeSum_component_eq_zero {K : V → V → ℝ}
    {S C : Finset V} {i j : V} (hij : ¬ (i ∈ C ∧ j ∈ C)) :
    (∑ E ∈ (S.product S).powerset,
      if edgeComponent E i = C then
        spinAvg (fun σ => spin (σ i) * spin (σ j) *
          ∏ p ∈ E, clusterEdgeFactor K p σ)
      else 0) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro E hE
  by_cases hc : edgeComponent E i = C
  · rw [if_pos hc]
    have hi : i ∈ C := hc ▸ edgeComponent_self E i
    have hj : j ∉ edgeComponent E i := by
      intro hj
      exact hij ⟨hi, hc ▸ hj⟩
    exact spinAvg_pair_edgeProduct_eq_zero hj
  · exact if_neg hc

/-- Independence of functions depending on complementary sets of fair spins. -/
private theorem spinAvg_mul_of_separated (C : Finset V)
    (F G : (V → Bool) → ℝ)
    (hF : ∀ σ τ, (∀ v ∈ C, σ v = τ v) → F σ = F τ)
    (hG : ∀ σ τ, (∀ v, v ∉ C → σ v = τ v) → G σ = G τ) :
    spinAvg (fun σ => F σ * G σ) = spinAvg F * spinAvg G := by
  classical
  let mix : (V → Bool) → (V → Bool) → V → Bool :=
    fun σ τ v => if v ∈ C then σ v else τ v
  let swap : (V → Bool) × (V → Bool) → (V → Bool) × (V → Bool) :=
    fun p => (mix p.1 p.2, mix p.2 p.1)
  have hswap (p : (V → Bool) × (V → Bool)) : swap (swap p) = p := by
    apply Prod.ext <;> funext v <;>
      by_cases hv : v ∈ C <;> simp [swap, mix, hv]
  have hpair :
      (∑ p : (V → Bool) × (V → Bool), F p.1 * G p.2) =
        ∑ p : (V → Bool) × (V → Bool), F p.1 * G p.1 := by
    refine Finset.sum_bij (fun p _ => swap p) ?_ ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_univ _
    · intro p hp q hq heq
      have hh := congrArg swap heq
      simpa only [hswap] using hh
    · intro q hq
      exact ⟨swap q, Finset.mem_univ _, hswap q⟩
    · intro p hp
      change F p.1 * G p.2 = F (mix p.1 p.2) * G (mix p.1 p.2)
      have hf : F p.1 = F (mix p.1 p.2) := by
        apply hF
        intro v hv
        simp [mix, hv]
      have hg : G p.2 = G (mix p.1 p.2) := by
        apply hG
        intro v hv
        simp [mix, hv]
      rw [hf, hg]
  have hdouble :
      (∑ σ : V → Bool, F σ) * (∑ τ : V → Bool, G τ) =
        (Fintype.card (V → Bool) : ℝ) *
          ∑ σ : V → Bool, F σ * G σ := by
    calc
      (∑ σ : V → Bool, F σ) * (∑ τ : V → Bool, G τ) =
          ∑ σ : V → Bool, ∑ τ : V → Bool, F σ * G τ := by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
      _ = ∑ σ : V → Bool, ∑ τ : V → Bool, F σ * G σ := by
        simpa only [Fintype.sum_prod_type] using hpair
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [Finset.mul_sum]
  have hc : (Fintype.card (V → Bool) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (V → Bool) ≠ 0)
  unfold spinAvg
  calc
    (∑ σ : V → Bool, F σ * G σ) / (Fintype.card (V → Bool) : ℝ) =
        ((Fintype.card (V → Bool) : ℝ) * ∑ σ : V → Bool, F σ * G σ) /
          ((Fintype.card (V → Bool) : ℝ) * Fintype.card (V → Bool)) := by
      field_simp [hc] <;> ring
    _ = ((∑ σ : V → Bool, F σ) * (∑ τ : V → Bool, G τ)) /
          ((Fintype.card (V → Bool) : ℝ) * Fintype.card (V → Bool)) := by
      rw [← hdouble]
    _ = _ := by
      rw [div_mul_div_comm]

/-- Factor an edge-product average across the component and its complement. -/
private theorem spinAvg_pair_edgeProduct_union
    {K : V → V → ℝ} {S C : Finset V} {i j : V}
    {A B : Finset (V × V)}
    (hij : i ∈ C ∧ j ∈ C)
    (hA : A ⊆ C.product C)
    (hB : B ⊆ (S \ C).product (S \ C)) :
    spinAvg (fun σ => spin (σ i) * spin (σ j) *
      ∏ p ∈ A ∪ B, clusterEdgeFactor K p σ) =
      spinAvg (fun σ => spin (σ i) * spin (σ j) *
        ∏ p ∈ A, clusterEdgeFactor K p σ) *
      spinAvg (fun σ => ∏ p ∈ B, clusterEdgeFactor K p σ) := by
  have hdisj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Finset.mem_sdiff.mp (Finset.mem_product.mp (hB hq)).1).2
      (Finset.mem_product.mp (hA hp)).1
  have hfun :
      (fun σ : V → Bool => spin (σ i) * spin (σ j) *
        ∏ p ∈ A ∪ B, clusterEdgeFactor K p σ) =
      (fun σ : V → Bool =>
        (spin (σ i) * spin (σ j) * ∏ p ∈ A, clusterEdgeFactor K p σ) *
          ∏ p ∈ B, clusterEdgeFactor K p σ) := by
    funext σ
    rw [Finset.prod_union hdisj]
    ring
  rw [hfun]
  apply spinAvg_mul_of_separated C
  · intro σ τ heq
    have hprod :
        (∏ p ∈ A, clusterEdgeFactor K p σ) =
          ∏ p ∈ A, clusterEdgeFactor K p τ := by
      apply Finset.prod_congr rfl
      intro p hp
      have hpC := Finset.mem_product.mp (hA hp)
      simp only [clusterEdgeFactor, heq p.1 hpC.1, heq p.2 hpC.2]
    rw [heq i hij.1, heq j hij.2, hprod]
  · intro σ τ heq
    apply Finset.prod_congr rfl
    intro p hp
    have hpD := Finset.mem_product.mp (hB hp)
    have h₁ := heq p.1 (Finset.mem_sdiff.mp hpD.1).2
    have h₂ := heq p.2 (Finset.mem_sdiff.mp hpD.2).2
    simp only [clusterEdgeFactor, h₁, h₂]

private theorem edgeComponent_union_of_connected
    {S C : Finset V} {i : V} {A B : Finset (V × V)}
    (hi : i ∈ C)
    (hA : A ⊆ C.product C)
    (hB : B ⊆ (S \ C).product (S \ C))
    (hconn : ∀ v ∈ C, Relation.ReflTransGen
      (fun u v : V => (u, v) ∈ A ∨ (v, u) ∈ A) i v) :
    edgeComponent (A ∪ B) i = C := by
  have hstay : ∀ v, Relation.ReflTransGen
      (fun u v : V => (u, v) ∈ A ∪ B ∨ (v, u) ∈ A ∪ B) i v → v ∈ C := by
    intro v hpath
    induction hpath with
    | refl =>
        exact hi
    | @tail u v hpath hstep ih =>
        rcases hstep with hp | hp
        · rcases Finset.mem_union.mp hp with hp | hp
          · exact (Finset.mem_product.mp (hA hp)).2
          · exact ((Finset.mem_sdiff.mp
              (Finset.mem_product.mp (hB hp)).1).2 ih).elim
        · rcases Finset.mem_union.mp hp with hp | hp
          · exact (Finset.mem_product.mp (hA hp)).1
          · exact ((Finset.mem_sdiff.mp
              (Finset.mem_product.mp (hB hp)).2).2 ih).elim
  have hlift : ∀ v, Relation.ReflTransGen
      (fun u v : V => (u, v) ∈ A ∨ (v, u) ∈ A) i v →
      Relation.ReflTransGen
        (fun u v : V => (u, v) ∈ A ∪ B ∨ (v, u) ∈ A ∪ B) i v := by
    intro v hpath
    induction hpath with
    | refl =>
        exact Relation.ReflTransGen.refl
    | tail hpath hstep ih =>
        apply Relation.ReflTransGen.tail ih
        rcases hstep with hp | hp
        · exact Or.inl (Finset.mem_union.mpr (Or.inl hp))
        · exact Or.inr (Finset.mem_union.mpr (Or.inl hp))
  apply Finset.Subset.antisymm
  · intro v hv
    exact hstay v (mem_edgeComponent.mp hv)
  · intro v hv
    exact mem_edgeComponent.mpr (hlift v (hconn v hv))

attribute [local instance] Classical.propDecidable

/--
The purely combinatorial reindexing of a fixed-component fiber by its internal
connected edge set and its arbitrary external edge set.
-/
private theorem edgeSum_component_reindex
    {S C : Finset V} {i : V} (hC : C ⊆ S) (hi : i ∈ C)
    (f : Finset (V × V) → ℝ) :
    (∑ E ∈ (S.product S).powerset,
      if edgeComponent E i = C then f E else 0) =
      ∑ A ∈ (C.product C).powerset,
        if (∀ v ∈ C, Relation.ReflTransGen
            (fun u v : V => (u, v) ∈ A ∨ (v, u) ∈ A) i v) then
          ∑ B ∈ ((S \ C).product (S \ C)).powerset, f (A ∪ B)
        else 0 := by
  classical
  let P : Finset (Finset (V × V)) :=
    (C.product C).powerset.filter fun A =>
      ∀ v ∈ C, Relation.ReflTransGen
        (fun u v : V => (u, v) ∈ A ∨ (v, u) ∈ A) i v
  let Q : Finset (Finset (V × V)) :=
    ((S \ C).product (S \ C)).powerset
  have hleft (A B : Finset (V × V))
      (hA : A ⊆ C.product C)
      (hB : B ⊆ (S \ C).product (S \ C)) :
      (A ∪ B) ∩ C.product C = A := by
    ext p
    constructor
    · intro hp
      rcases Finset.mem_inter.mp hp with ⟨hp, hpC⟩
      rcases Finset.mem_union.mp hp with hp | hp
      · exact hp
      · exact ((Finset.mem_sdiff.mp
          (Finset.mem_product.mp (hB hp)).1).2
            (Finset.mem_product.mp hpC).1).elim
    · intro hp
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_union.mpr (Or.inl hp), hA hp⟩
  have hright (A B : Finset (V × V))
      (hA : A ⊆ C.product C)
      (hB : B ⊆ (S \ C).product (S \ C)) :
      (A ∪ B) ∩ (S \ C).product (S \ C) = B := by
    ext p
    constructor
    · intro hp
      rcases Finset.mem_inter.mp hp with ⟨hp, hpD⟩
      rcases Finset.mem_union.mp hp with hp | hp
      · exact ((Finset.mem_sdiff.mp
          (Finset.mem_product.mp hpD).1).2
            (Finset.mem_product.mp (hA hp)).1).elim
      · exact hp
    · intro hp
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_union.mpr (Or.inr hp), hB hp⟩
  have hmain :
      (∑ p ∈ P.product Q, f (p.1 ∪ p.2)) =
        ∑ E ∈ ((S.product S).powerset.filter fun E => edgeComponent E i = C),
          f E := by
    refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      have hpA := Finset.mem_filter.mp (Finset.mem_product.mp hp).1
      have hA : p.1 ⊆ C.product C := Finset.mem_powerset.mp hpA.1
      have hB : p.2 ⊆ (S \ C).product (S \ C) :=
        Finset.mem_powerset.mp (Finset.mem_product.mp hp).2
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_powerset.mpr
        intro e he
        rcases Finset.mem_union.mp he with he | he
        · have heC := Finset.mem_product.mp (hA he)
          exact Finset.mem_product.mpr ⟨hC heC.1, hC heC.2⟩
        · have heD := Finset.mem_product.mp (hB he)
          exact Finset.mem_product.mpr
            ⟨(Finset.mem_sdiff.mp heD.1).1, (Finset.mem_sdiff.mp heD.2).1⟩
      · exact edgeComponent_union_of_connected hi hA hB hpA.2
    · intro p hp q hq heq
      have hpA := Finset.mem_filter.mp (Finset.mem_product.mp hp).1
      have hqA := Finset.mem_filter.mp (Finset.mem_product.mp hq).1
      have hAp : p.1 ⊆ C.product C := Finset.mem_powerset.mp hpA.1
      have hAq : q.1 ⊆ C.product C := Finset.mem_powerset.mp hqA.1
      have hBp : p.2 ⊆ (S \ C).product (S \ C) :=
        Finset.mem_powerset.mp (Finset.mem_product.mp hp).2
      have hBq : q.2 ⊆ (S \ C).product (S \ C) :=
        Finset.mem_powerset.mp (Finset.mem_product.mp hq).2
      apply Prod.ext
      · calc
          p.1 = (p.1 ∪ p.2) ∩ C.product C := (hleft _ _ hAp hBp).symm
          _ = (q.1 ∪ q.2) ∩ C.product C :=
            congrArg (fun E : Finset (V × V) => E ∩ C.product C) heq
          _ = q.1 := hleft _ _ hAq hBq
      · calc
          p.2 = (p.1 ∪ p.2) ∩ (S \ C).product (S \ C) :=
            (hright _ _ hAp hBp).symm
          _ = (q.1 ∪ q.2) ∩ (S \ C).product (S \ C) :=
            congrArg (fun E : Finset (V × V) =>
              E ∩ (S \ C).product (S \ C)) heq
          _ = q.2 := hright _ _ hAq hBq
    · intro E hE
      rcases Finset.mem_filter.mp hE with ⟨hES, hcomp⟩
      let A := E ∩ C.product C
      let B := E ∩ (S \ C).product (S \ C)
      have hA : A ⊆ C.product C := by
        intro p hp
        exact (Finset.mem_inter.mp hp).2
      have hB : B ⊆ (S \ C).product (S \ C) := by
        intro p hp
        exact (Finset.mem_inter.mp hp).2
      have hconn : ∀ v ∈ C, Relation.ReflTransGen
          (fun u v : V => (u, v) ∈ A ∨ (v, u) ∈ A) i v := by
        intro v hv
        have hvE : v ∈ edgeComponent E i := by
          rw [hcomp]
          exact hv
        have hpath := edgeComponent_restrict_reach hvE
        simpa only [hcomp, A] using hpath
      refine ⟨(A, B), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hconn⟩
      · exact Finset.mem_powerset.mpr hB
      · have hsplit := edgeComponent_edge_split i (Finset.mem_powerset.mp hES)
        simpa only [hcomp, A, B] using hsplit.symm
    · intro p hp
      rfl
  calc
    (∑ E ∈ (S.product S).powerset,
        if edgeComponent E i = C then f E else 0) =
        ∑ E ∈ ((S.product S).powerset.filter fun E => edgeComponent E i = C),
          f E := by
      rw [Finset.sum_filter]
    _ = ∑ p ∈ P.product Q, f (p.1 ∪ p.2) := hmain.symm
    _ = ∑ A ∈ P, ∑ B ∈ Q, f (A ∪ B) := by
      first
      | exact Finset.sum_product _ _ _
      | exact (Finset.sum_product _ _ _).symm
    _ = _ := by
      simp only [P, Q, Finset.sum_filter]

/--
For a fixed component containing both marked sites, split an edge set into its internal
and external edges, and factor the average over the two disjoint sets of spins.
-/
private theorem edgeSum_component_factorization {K : V → V → ℝ}
    {S C : Finset V} {i j : V} (hC : C ⊆ S) (hij : i ∈ C ∧ j ∈ C) :
    (∑ E ∈ (S.product S).powerset,
      if edgeComponent E i = C then
        spinAvg (fun σ => spin (σ i) * spin (σ j) *
          ∏ p ∈ E, clusterEdgeFactor K p σ)
      else 0) =
      connectedEdgeSum K i j C * regionSum K (S \ C) := by
  classical
  rw [edgeSum_component_reindex hC hij.1]
  unfold connectedEdgeSum
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro A hA
  by_cases hconn : ∀ v ∈ C, Relation.ReflTransGen
      (fun u v : V => (u, v) ∈ A ∨ (v, u) ∈ A) i v
  · simp only [if_pos hconn]
    calc
      (∑ B ∈ ((S \ C).product (S \ C)).powerset,
          spinAvg (fun σ => spin (σ i) * spin (σ j) *
            ∏ p ∈ A ∪ B, clusterEdgeFactor K p σ)) =
          ∑ B ∈ ((S \ C).product (S \ C)).powerset,
            spinAvg (fun σ => spin (σ i) * spin (σ j) *
              ∏ p ∈ A, clusterEdgeFactor K p σ) *
            spinAvg (fun σ => ∏ p ∈ B, clusterEdgeFactor K p σ) := by
        apply Finset.sum_congr rfl
        intro B hB
        exact spinAvg_pair_edgeProduct_union hij
          (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB)
      _ = spinAvg (fun σ => spin (σ i) * spin (σ j) *
            ∏ p ∈ A, clusterEdgeFactor K p σ) *
          ∑ B ∈ ((S \ C).product (S \ C)).powerset,
            spinAvg (fun σ => ∏ p ∈ B, clusterEdgeFactor K p σ) := by
        rw [Finset.mul_sum]
      _ = _ := by
        have houter := spinAvg_mul_regionWeight_eq_edgeSum K (S \ C)
          (fun _ => 1)
        simp only [one_mul] at houter
        change regionSum K (S \ C) = _ at houter
        rw [← houter]
  · simp only [if_neg hconn, zero_mul]

private theorem connectedEdgeSum_expand (K : V → V → ℝ) (i j : V)
    (S : Finset V) (hi : i ∈ S) (hj : j ∈ S) :
    spinAvg (fun σ => spin (σ i) * spin (σ j) * regionWeight K S σ) =
      ∑ C ∈ S.powerset,
        (if i ∈ C ∧ j ∈ C then connectedEdgeSum K i j C else 0) *
          regionSum K (S \ C) := by
  classical
  calc
    spinAvg (fun σ => spin (σ i) * spin (σ j) * regionWeight K S σ) =
        ∑ E ∈ (S.product S).powerset,
          spinAvg (fun σ => spin (σ i) * spin (σ j) *
            ∏ p ∈ E, clusterEdgeFactor K p σ) :=
      spinAvg_mul_regionWeight_eq_edgeSum K S (fun σ => spin (σ i) * spin (σ j))
    _ = ∑ C ∈ S.powerset, ∑ E ∈ (S.product S).powerset,
          if edgeComponent E i = C then
            spinAvg (fun σ => spin (σ i) * spin (σ j) *
              ∏ p ∈ E, clusterEdgeFactor K p σ)
          else 0 :=
      edgeSum_group_component S i hi _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro C hC
      by_cases hij : i ∈ C ∧ j ∈ C
      · rw [if_pos hij]
        exact edgeSum_component_factorization (Finset.mem_powerset.mp hC) hij
      · rw [if_neg hij, zero_mul]
        exact edgeSum_component_eq_zero hij

/-- Triangular uniqueness identifies the coefficients, with no restrictions on their size. -/
private theorem clusterCoefficient_eq_connectedEdgeSum_of_mem
    (K : V → V → ℝ) (i j : V) (C : Finset V)
    (hij : i ∈ C ∧ j ∈ C) :
    clusterCoefficient K i j C = connectedEdgeSum K i j C := by
  classical
  revert hij
  refine Finset.strongInductionOn C ?_
  intro C ih hij
  have hrec := clusterCoefficient_eq K i j C hij
  have hexp := connectedEdgeSum_expand K i j C hij.1 hij.2
  have hrest :
      (∑ D ∈ C.powerset.erase C,
        clusterCoefficient K i j D * regionSum K (C \ D)) =
      ∑ D ∈ C.powerset.erase C,
        (if i ∈ D ∧ j ∈ D then connectedEdgeSum K i j D else 0) *
          regionSum K (C \ D) := by
    apply Finset.sum_congr rfl
    intro D hD
    by_cases hDij : i ∈ D ∧ j ∈ D
    · rw [if_pos hDij, ih D (clusterCoefficient_ssubset hD) hDij]
    · rw [if_neg hDij, clusterCoefficient_eq_zero K i j D hDij]
  have hmem : C ∈ C.powerset := by simp
  rw [← Finset.sum_erase_add _ _ hmem] at hexp
  simp only [Finset.sdiff_self, regionSum_empty, mul_one, if_pos hij] at hexp
  rw [← hrest] at hexp
  linarith only [hrec, hexp]

/--
The remaining combinatorial identification: grouping the full edge expansion by the
component of `i` gives the triangularly defined coefficient.
-/
private theorem clusterCoefficient_eq_connectedEdgeSum {K : V → V → ℝ}
    (hK : ∀ u v, 0 ≤ K u v) (hsymm : ∀ u v, K u v = K v u)
    (hdiag : ∀ v, K v v = 0) (i j : V) (C : Finset V)
    (hij : i ∈ C ∧ j ∈ C) (hcard : 2 < C.card) :
    clusterCoefficient K i j C = connectedEdgeSum K i j C := by
  exact clusterCoefficient_eq_connectedEdgeSum_of_mem K i j C hij

/-- The remaining positivity assertion is restricted to clusters of at least three sites. -/
private theorem clusterCoefficient_nonneg_of_card_gt_two {K : V → V → ℝ}
    (hK : ∀ u v, 0 ≤ K u v) (hsymm : ∀ u v, K u v = K v u)
    (hdiag : ∀ v, K v v = 0) (i j : V) (C : Finset V)
    (hij : i ∈ C ∧ j ∈ C) (hcard : 2 < C.card) :
    0 ≤ clusterCoefficient K i j C := by
  rw [clusterCoefficient_eq_connectedEdgeSum hK hsymm hdiag i j C hij hcard]
  exact connectedEdgeSum_nonneg K hK i j C

/-- The remaining positivity assertion for the triangularly defined coefficients. -/
private theorem clusterCoefficient_nonneg_of_not_singleton {K : V → V → ℝ}
    (hK : ∀ u v, 0 ≤ K u v) (hsymm : ∀ u v, K u v = K v u)
    (hdiag : ∀ v, K v v = 0) (i j : V) (C : Finset V)
    (hij : i ∈ C ∧ j ∈ C) (hC : C ≠ {i}) :
    0 ≤ clusterCoefficient K i j C := by
  by_cases hlarge : 2 < C.card
  · exact clusterCoefficient_nonneg_of_card_gt_two
      hK hsymm hdiag i j C hij hlarge
  · have hcard : C.card ≤ 2 := by omega
    by_cases heq : i = j
    · subst j
      have hex : ∃ v, v ∈ C ∧ v ≠ i := by
        by_contra hn
        apply hC
        apply Finset.Subset.antisymm
        · intro v hv
          apply Finset.mem_singleton.mpr
          by_contra hvi
          exact hn ⟨v, hv, hvi⟩
        · intro v hv
          have hvi : v = i := Finset.mem_singleton.mp hv
          subst v
          exact hij.1
      obtain ⟨v, hv, hvi⟩ := hex
      have hsub : ({i, v} : Finset V) ⊆ C := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hij.1
        · exact hv
      have hpaircard : ({i, v} : Finset V).card = 2 := by
        simp [hvi, Ne.symm hvi]
      have hpair : C = {i, v} :=
        (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      rw [hpair]
      exact clusterCoefficient_self_pair_nonneg hK hdiag i v hvi
    · have hsub : ({i, j} : Finset V) ⊆ C := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hij.1
        · exact hij.2
      have hpaircard : ({i, j} : Finset V).card = 2 := by
        simp [heq]
      have hpair : C = {i, j} :=
        (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      rw [hpair, clusterCoefficient_pair]
      exact spinAvg_pair_regionWeight_nonneg hK {i, j} i j

private theorem clusterCoefficient_nonneg {K : V → V → ℝ}
    (hK : ∀ u v, 0 ≤ K u v) (hsymm : ∀ u v, K u v = K v u)
    (hdiag : ∀ v, K v v = 0) (i j : V) (C : Finset V) :
    0 ≤ clusterCoefficient K i j C := by
  by_cases hij : i ∈ C ∧ j ∈ C
  · by_cases hsingleton : C = {i}
    · have hji : j = i := by
        simpa only [hsingleton, Finset.mem_singleton] using hij.2
      subst j
      rw [hsingleton, clusterCoefficient_singleton]
      exact (regionSum_pos K {i}).le
    · exact clusterCoefficient_nonneg_of_not_singleton
        hK hsymm hdiag i j C hij hsingleton
  · simp [clusterCoefficient_eq_zero K i j C hij]

theorem exists_clusterWeight {K : V → V → ℝ} (hK : ∀ u v, 0 ≤ K u v) (hsymm : ∀ u v, K u v = K v u)
    (hdiag : ∀ v, K v v = 0) (i j : V) : ∃ T, IsClusterWeight K i j T := by
  refine ⟨clusterCoefficient K i j, ?_⟩
  exact {
    nonneg := clusterCoefficient_nonneg hK hsymm hdiag i j
    mem := clusterCoefficient_mem K i j
    expand := clusterCoefficient_expand K i j
  }

/-- The weight of `C` depends only on the couplings inside `C`. -/
theorem IsClusterWeight.congr {K K' : V → V → ℝ} {i j : V} {T T' : Finset V → ℝ} (h : IsClusterWeight K i j T)
    (h' : IsClusterWeight K' i j T') {C : Finset V} (hC : ∀ u ∈ C, ∀ v ∈ C, K u v = K' u v) : T C = T' C := by
  classical
  revert hC
  refine Finset.strongInductionOn C ?_
  intro C ih hC
  by_cases hij : i ∈ C ∧ j ∈ C
  · have hweight (D : Finset V) (hD : D ⊆ C) :
        regionWeight K D = regionWeight K' D := by
      funext σ
      unfold regionWeight
      apply congrArg Real.exp
      apply congrArg (fun x : ℝ => 1 / 2 * x)
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro v hv
      rw [hC u (hD hu) v (hD hv)]
    have hsum (D : Finset V) (hD : D ⊆ C) :
        regionSum K D = regionSum K' D := by
      unfold regionSum
      rw [hweight D hD]
    have heq :
        (∑ D ∈ C.powerset, T D * regionSum K (C \ D)) =
          ∑ D ∈ C.powerset, T' D * regionSum K' (C \ D) := by
      calc
        _ = spinAvg (fun σ =>
            spin (σ i) * spin (σ j) * regionWeight K C σ) :=
          (h.expand C hij.1 hij.2).symm
        _ = spinAvg (fun σ =>
            spin (σ i) * spin (σ j) * regionWeight K' C σ) := by
          rw [hweight C (by intro v hv; exact hv)]
        _ = _ := h'.expand C hij.1 hij.2
    have hrest :
        (∑ D ∈ C.powerset.erase C, T D * regionSum K (C \ D)) =
          ∑ D ∈ C.powerset.erase C, T' D * regionSum K' (C \ D) := by
      apply Finset.sum_congr rfl
      intro D hD
      rcases Finset.mem_erase.mp hD with ⟨hne, hmem⟩
      have hDC : D ⊆ C := Finset.mem_powerset.mp hmem
      have hproper : D ⊂ C := lt_of_le_of_ne hDC (by aesop)
      have hlocal : ∀ u ∈ D, ∀ v ∈ D, K u v = K' u v := by
        intro u hu v hv
        exact hC u (hDC hu) v (hDC hv)
      have hdiff : C \ D ⊆ C := by
        intro v hv
        exact (Finset.mem_sdiff.mp hv).1
      rw [ih D hproper hlocal, hsum (C \ D) hdiff]
    have hmem : C ∈ C.powerset := by simp
    rw [← Finset.sum_erase_add _ _ hmem,
      ← Finset.sum_erase_add _ _ hmem] at heq
    simp only [Finset.sdiff_self, regionSum_empty, mul_one] at heq
    rw [hrest] at heq
    exact add_left_cancel heq
  · have hz : T C = 0 := by
      by_contra hne
      exact hij (h.mem C hne)
    have hz' : T' C = 0 := by
      by_contra hne
      exact hij (h'.mem C hne)
    rw [hz, hz']

end IsingMag
