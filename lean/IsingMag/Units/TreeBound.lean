-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.ClusterLaw
public import IsingMag.Lattice.Pinned

/-!
# Aizenman's tree bound with blocks

The cluster of a pair `i`, `j` meets a set `P` with weight at most `m(i | P) m(j | P)`, where `m(i | P)` is the
mean of the spin at `i` given plus spins on `P`.  So for a partition of the sites into blocks the
covariance of two pairs of spins is at least the product of pair functions minus a sum over the blocks.
-/

@[expose] public section

open Finset

namespace IsingMag

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The mean of the spin at `i` given plus spins on `P`. -/
noncomputable def plusOn (J : V → V → ℝ) (P : Finset V) (i : V) : ℝ :=
  pinMean (regionWeight J univ) (P : Set V) (fun _ => true) fun σ => spin (σ i)

private theorem plusOn_empty (K : V → V → ℝ) (i : V) :
    plusOn K ∅ i = 0 := by
  classical
  have hmean : plusOn K ∅ i = spinMean K (fun _ => 0) i := by
    simp [plusOn, pinMean, pinWeight, spinMean, gibbsMean,
      partitionFn, regionWeight, weight, interaction]
  have hflip :
      spinMean K (fun _ => (0 : ℝ)) i =
        -spinMean K (fun _ => (0 : ℝ)) i := by
    simpa only [neg_zero] using
      (spinMean_neg K (fun _ => (0 : ℝ)) i)
  rw [hmean]
  linarith only [hflip]

private theorem regionPair_swap (K : V → V → ℝ) (S : Finset V) (i j : V) :
    regionPair K S i j = regionPair K S j i := by
  have hfun :
      (fun σ : V → Bool => spin (σ i) * spin (σ j) * regionWeight K S σ) =
        (fun σ : V → Bool => spin (σ j) * spin (σ i) * regionWeight K S σ) := by
    funext σ
    ring
  unfold regionPair
  rw [hfun]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

private theorem tree_sum_flip (F : (V → Bool) → ℝ) :
    (∑ σ : V → Bool, F (fun v => !σ v)) = ∑ σ : V → Bool, F σ := by
  classical
  refine Finset.sum_bij (fun (σ : V → Bool) _ => fun v => !σ v) ?_ ?_ ?_ ?_
  · intro σ _
    exact Finset.mem_univ _
  · intro σ _ τ _ h
    funext v
    have hv := congrArg (fun f : V → Bool => !(f v)) h
    simpa using hv
  · intro τ _
    refine ⟨(fun v => !τ v), Finset.mem_univ _, ?_⟩
    funext v
    simp
  · intro σ _
    rfl

private theorem tree_regionWeight_flip (K : V → V → ℝ) (S : Finset V)
    (σ : V → Bool) :
    regionWeight K S (fun v => !σ v) = regionWeight K S σ := by
  simp only [regionWeight, spin_not, neg_mul_neg]

private theorem tree_sum_regionWeight_spin (K : V → V → ℝ) (i : V) :
    (∑ σ, regionWeight K univ σ * spin (σ i)) = 0 := by
  have h := tree_sum_flip
    (fun σ : V → Bool => regionWeight K univ σ * spin (σ i))
  simp only [tree_regionWeight_flip, spin_not, mul_neg,
    Finset.sum_neg_distrib] at h
  linarith only [h]

private theorem plusOn_singleton_eq_regionPair (K : V → V → ℝ) (p i : V) :
    plusOn K {p} i = regionPair K univ i p := by
  classical
  have hpin (σ : V → Bool) :
      pinWeight (regionWeight K univ) ({p} : Finset V) (fun _ => true) σ =
        (regionWeight K univ σ + spin (σ p) * regionWeight K univ σ) / 2 := by
    cases hσ : σ p <;> simp [pinWeight, hσ, spin] <;> ring
  have hz :
      (∑ σ, spin (σ p) * regionWeight K univ σ) = 0 := by
    simpa only [mul_comm] using tree_sum_regionWeight_spin K p
  have hden :
      (∑ σ, pinWeight (regionWeight K univ) ({p} : Finset V)
        (fun _ => true) σ) = (∑ σ, regionWeight K univ σ) / 2 := by
    simp_rw [hpin]
    rw [← Finset.sum_div, Finset.sum_add_distrib, hz, add_zero]
  have hnum :
      (∑ σ, pinWeight (regionWeight K univ) ({p} : Finset V)
        (fun _ => true) σ * spin (σ i)) =
        (∑ σ, spin (σ i) * spin (σ p) * regionWeight K univ σ) / 2 := by
    simp_rw [hpin]
    calc
      (∑ σ, (regionWeight K univ σ +
          spin (σ p) * regionWeight K univ σ) / 2 * spin (σ i)) =
          ∑ σ, (regionWeight K univ σ * spin (σ i) +
            spin (σ i) * spin (σ p) * regionWeight K univ σ) / 2 := by
        apply Finset.sum_congr rfl
        intro σ _
        ring
      _ = ((∑ σ, regionWeight K univ σ * spin (σ i)) +
          ∑ σ, spin (σ i) * spin (σ p) * regionWeight K univ σ) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = (∑ σ, spin (σ i) * spin (σ p) * regionWeight K univ σ) / 2 := by
        rw [tree_sum_regionWeight_spin K i, zero_add]
  have hZ : (∑ σ : V → Bool, regionWeight K univ σ) ≠ 0 := by
    apply ne_of_gt
    apply Finset.sum_pos
    · intro σ _
      exact Real.exp_pos _
    · exact ⟨fun _ => true, Finset.mem_univ _⟩
  have hcard : (Fintype.card (V → Bool) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (V → Bool) ≠ 0)
  unfold plusOn pinMean
  rw [hnum, hden]
  simp only [regionPair, Finset.mem_univ, and_self, ↓reduceIte,
    regionSum, spinAvg]
  field_simp [hZ, hcard] <;> ring

private theorem tree_regionPair_self (K : V → V → ℝ) (S : Finset V) (p : V) :
    regionPair K S p p = if p ∈ S then 1 else 0 := by
  classical
  by_cases hp : p ∈ S
  · simp only [regionPair, hp, and_self, ↓reduceIte, spin_mul_self, one_mul]
    exact div_self (ne_of_gt (regionSum_pos K S))
  · simp [regionPair, hp]

private theorem tree_fourMean_repeat (K : V → V → ℝ) (i j p : V) :
    fourMean K i j p p = regionPair K univ i j := by
  simp only [fourMean, regionPair, Finset.mem_univ, and_self, ↓reduceIte]
  apply congrArg (fun F : (V → Bool) → ℝ => spinAvg F / regionSum K univ)
  funext σ
  calc
    spin (σ i) * spin (σ j) * spin (σ p) * spin (σ p) *
        regionWeight K univ σ =
        spin (σ i) * spin (σ j) * (spin (σ p) * spin (σ p)) *
          regionWeight K univ σ := by ring
    _ = spin (σ i) * spin (σ j) * regionWeight K univ σ := by
      rw [spin_mul_self, mul_one]

private theorem tree_sum_erase_of_zero (S : Finset V) (p : V)
    (f : V → ℝ) (hf : f p = 0) :
    (∑ x ∈ S.erase p, f x) = ∑ x ∈ S, f x := by
  classical
  apply Finset.sum_subset (Finset.erase_subset p S)
  intro x hx hxnot
  have hxp : x = p := by
    by_contra hxp
    exact hxnot (Finset.mem_erase.mpr ⟨hxp, hx⟩)
  simpa only [hxp] using hf

private theorem tree_regionWeight_erase_isolated
    (K : V → V → ℝ) (p : V)
    (hrow : ∀ v, K p v = 0) (hcol : ∀ v, K v p = 0)
    (S : Finset V) (σ : V → Bool) :
    regionWeight K (S.erase p) σ = regionWeight K S σ := by
  classical
  unfold regionWeight
  apply congrArg Real.exp
  apply congrArg (fun t : ℝ => 1 / 2 * t)
  calc
    (∑ u ∈ S.erase p, ∑ v ∈ S.erase p,
        K u v * (spin (σ u) * spin (σ v))) =
        ∑ u ∈ S.erase p, ∑ v ∈ S,
          K u v * (spin (σ u) * spin (σ v)) := by
      apply Finset.sum_congr rfl
      intro u _
      apply tree_sum_erase_of_zero
      simp [hcol]
    _ = ∑ u ∈ S, ∑ v ∈ S,
        K u v * (spin (σ u) * spin (σ v)) := by
      apply tree_sum_erase_of_zero
      simp [hrow]

private theorem tree_regionSum_erase_isolated
    (K : V → V → ℝ) (p : V)
    (hrow : ∀ v, K p v = 0) (hcol : ∀ v, K v p = 0)
    (S : Finset V) :
    regionSum K (S.erase p) = regionSum K S := by
  have hw : regionWeight K (S.erase p) = regionWeight K S := by
    funext σ
    exact tree_regionWeight_erase_isolated K p hrow hcol S σ
  unfold regionSum
  rw [hw]

/-- A cluster cannot contain an isolated site other than its two marked sites. -/
private theorem tree_clusterWeight_isolated
    {K : V → V → ℝ} {i j : V} {T : Finset V → ℝ}
    (hT : IsClusterWeight K i j T) (p : V)
    (hrow : ∀ v, K p v = 0) (hcol : ∀ v, K v p = 0)
    (hi : i ≠ p) (hj : j ≠ p) (C : Finset V) (hp : p ∈ C) :
    T C = 0 := by
  classical
  by_contra hn
  obtain ⟨hiC, hjC⟩ := hT.mem C hn
  have hiE : i ∈ C.erase p := Finset.mem_erase.mpr ⟨hi, hiC⟩
  have hjE : j ∈ C.erase p := Finset.mem_erase.mpr ⟨hj, hjC⟩
  let f : Finset V → ℝ := fun A => T A * regionSum K (C \ A)
  have hsmall :
      (∑ A ∈ (C.erase p).powerset, f A) =
        ∑ A ∈ C.powerset, f A := by
    calc
      (∑ A ∈ (C.erase p).powerset, f A) =
          ∑ A ∈ (C.erase p).powerset,
            T A * regionSum K ((C.erase p) \ A) := by
        apply Finset.sum_congr rfl
        intro A _
        change T A * regionSum K (C \ A) =
          T A * regionSum K ((C.erase p) \ A)
        have he : (C.erase p) \ A = (C \ A).erase p := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_erase]
          tauto
        rw [he, tree_regionSum_erase_isolated K p hrow hcol]
      _ = spinAvg (fun σ =>
          spin (σ i) * spin (σ j) * regionWeight K (C.erase p) σ) :=
        (hT.expand (C.erase p) hiE hjE).symm
      _ = spinAvg (fun σ =>
          spin (σ i) * spin (σ j) * regionWeight K C σ) := by
        simp_rw [tree_regionWeight_erase_isolated K p hrow hcol]
      _ = ∑ A ∈ C.powerset, f A := hT.expand C hiC hjC
  have hnot : C ∉ (C.erase p).powerset := by
    intro h
    have hpE : p ∈ C.erase p := (Finset.mem_powerset.mp h) hp
    simpa using hpE
  have hsub : insert C (C.erase p).powerset ⊆ C.powerset := by
    intro A hA
    rcases Finset.mem_insert.mp hA with hAC | hA
    · subst A
      exact Finset.mem_powerset.mpr (fun x hx => hx)
    · exact Finset.mem_powerset.mpr
        ((Finset.mem_powerset.mp hA).trans (Finset.erase_subset p C))
  have hle :
      (∑ A ∈ insert C (C.erase p).powerset, f A) ≤
        ∑ A ∈ C.powerset, f A := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro A _ _
    exact mul_nonneg (hT.nonneg A) (regionSum_pos K (C \ A)).le
  rw [Finset.sum_insert hnot, hsmall] at hle
  have hfC : f C = T C := by
    simp [f, regionSum_empty]
  rw [hfC] at hle
  apply hn
  apply le_antisymm
  · linarith only [hle]
  · exact hT.nonneg C

private theorem tree_clusterLaw_isolated
    {K : V → V → ℝ}
    (hK : ∀ u v, 0 ≤ K u v)
    (hsymmK : ∀ u v, K u v = K v u)
    (hdiagK : ∀ v, K v v = 0)
    (i j p : V)
    (hrow : ∀ v, K p v = 0) (hcol : ∀ v, K v p = 0)
    (hi : i ≠ p) (hj : j ≠ p) (C : Finset V) (hp : p ∈ C) :
    clusterLaw K i j C = 0 := by
  have hz : pairClusterWeight K i j C = 0 := by
    apply tree_clusterWeight_isolated
      (isClusterWeight_pair hK hsymmK hdiagK i j) p
      (fun v => by rw [hrow v]; ring)
      (fun v => by rw [hcol v]; ring) hi hj C hp
  simp only [clusterLaw, hz, mul_zero, zero_mul]

private theorem tree_sum_hit_add_avoid (a : Finset V → ℝ) (P : Finset V) :
    (∑ C with ¬ Disjoint C P, a C) +
        (∑ C with Disjoint C P, a C) = ∑ C, a C := by
  classical
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro C _
  by_cases hd : Disjoint C P <;> simp [hd]

/-- A common site supplies a block met by both sets. -/
private theorem sum_meet_le_sum_block
    {W : Type*} [Fintype W] [DecidableEq W]
    (block : V → W) (a b : Finset V → ℝ)
    (ha : ∀ C, 0 ≤ a C) (hb : ∀ D, 0 ≤ b D) :
    (∑ C, a C * ∑ D with ¬ Disjoint C D, b D) ≤
      ∑ w, (∑ C with ¬ Disjoint C ({v | block v = w} : Finset V), a C) *
        (∑ D with ¬ Disjoint D ({v | block v = w} : Finset V), b D) := by
  classical
  let B : W → Finset V := fun w => {v | block v = w}
  let f : Finset V → Finset V → W → ℝ := fun C D w =>
    (if ¬ Disjoint C (B w) then a C else 0) *
      (if ¬ Disjoint D (B w) then b D else 0)
  change (∑ C, a C * ∑ D with ¬ Disjoint C D, b D) ≤
    ∑ w, (∑ C with ¬ Disjoint C (B w), a C) *
      (∑ D with ¬ Disjoint D (B w), b D)
  calc
    (∑ C, a C * ∑ D with ¬ Disjoint C D, b D) =
        ∑ C, ∑ D, if ¬ Disjoint C D then a C * b D else 0 := by
      simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
    _ ≤ ∑ C, ∑ D, ∑ w, f C D w := by
      apply Finset.sum_le_sum
      intro C _
      apply Finset.sum_le_sum
      intro D _
      have hf (w : W) : 0 ≤ f C D w := by
        dsimp [f]
        apply mul_nonneg
        · by_cases hC : Disjoint C (B w) <;> simp [hC, ha C]
        · by_cases hD : Disjoint D (B w) <;> simp [hD, hb D]
      by_cases hCD : ¬ Disjoint C D
      · rw [if_pos hCD]
        have hcommon : ∃ v, v ∈ C ∧ v ∈ D := by
          by_contra hnone
          apply hCD
          apply Finset.disjoint_left.mpr
          intro v hvC hvD
          exact hnone ⟨v, hvC, hvD⟩
        obtain ⟨v, hvC, hvD⟩ := hcommon
        have hC : ¬ Disjoint C (B (block v)) := by
          intro hd
          exact (Finset.disjoint_left.mp hd) hvC (by simp [B])
        have hD : ¬ Disjoint D (B (block v)) := by
          intro hd
          exact (Finset.disjoint_left.mp hd) hvD (by simp [B])
        calc
          a C * b D = f C D (block v) := by
            simp only [f, if_pos hC, if_pos hD]
          _ ≤ ∑ w, f C D w :=
            Finset.single_le_sum (fun w _ => hf w) (Finset.mem_univ _)
      · rw [if_neg hCD]
        exact Finset.sum_nonneg (fun w _ => hf w)
    _ = ∑ C, ∑ w, ∑ D, f C D w := by
      apply Finset.sum_congr rfl
      intro C _
      rw [Finset.sum_comm]
    _ = ∑ w, ∑ C, ∑ D, f C D w := by
      rw [Finset.sum_comm]
    _ = ∑ w, (∑ C with ¬ Disjoint C (B w), a C) *
        (∑ D with ¬ Disjoint D (B w), b D) := by
      apply Finset.sum_congr rfl
      intro w _
      simp only [Finset.sum_filter]
      rw [Finset.sum_mul]
      simp only [f, Finset.mul_sum]

/-- A pinned spin has mean one, without any condition on the couplings. -/
private theorem tree_plusOn_of_mem
    (K : V → V → ℝ) (P : Finset V) (x : V) (hx : x ∈ P) :
    plusOn K P x = 1 := by
  classical
  have hn (σ : V → Bool) :
      0 ≤ pinWeight (regionWeight K univ) (P : Set V) (fun _ => true) σ := by
    unfold pinWeight
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hp :
      0 < pinWeight (regionWeight K univ) (P : Set V)
        (fun _ => true) (fun _ => true) := by
    have ha :
        ∀ y ∈ (P : Set V),
          (fun _ : V => true) y = (fun _ : V => true) y := by
      intro y _
      rfl
    rw [pinWeight_of_agree (regionWeight K univ) ha]
    exact Real.exp_pos _
  have hd :
      0 < ∑ σ : V → Bool,
        pinWeight (regionWeight K univ) (P : Set V) (fun _ => true) σ := by
    exact lt_of_lt_of_le hp
      (Finset.single_le_sum (fun σ _ => hn σ) (Finset.mem_univ _))
  have hnum :
      (∑ σ : V → Bool,
        pinWeight (regionWeight K univ) (P : Set V) (fun _ => true) σ *
          spin (σ x)) =
        ∑ σ : V → Bool,
          pinWeight (regionWeight K univ) (P : Set V) (fun _ => true) σ := by
    apply Finset.sum_congr rfl
    intro σ _
    by_cases hσ : ∀ y ∈ (P : Set V), σ y = true
    · rw [pinWeight_of_agree (regionWeight K univ) hσ, hσ x hx]
      simp [spin]
    · rw [pinWeight_of_not (regionWeight K univ) hσ, zero_mul]
  unfold plusOn pinMean
  rw [hnum]
  exact div_self (ne_of_gt hd)

/-- The zero-field ferromagnetic weight satisfies the FKG lattice condition. -/
private theorem tree_isSpinWeight_regionWeight
    (K : V → V → ℝ) (hK : ∀ u v, 0 ≤ K u v) :
    IsSpinWeight (regionWeight K univ) := by
  have hw (σ : V → Bool) :
      regionWeight K univ σ = weight K (fun _ => 0) σ := by
    simp [regionWeight, weight, interaction]
  constructor
  · intro σ
    exact Real.exp_pos _
  · intro a b
    rw [hw a, hw b, hw (a ⊓ b), hw (a ⊔ b)]
    simp only [weight, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (interaction_add_le K hK (fun _ => 0) a b)

/-- Enlarging the set of plus pins increases each spin mean. -/
private theorem tree_plusOn_mono
    (K : V → V → ℝ) (hK : ∀ u v, 0 ≤ K u v)
    (P Q : Finset V) (hPQ : P ⊆ Q) (x : V) :
    plusOn K P x ≤ plusOn K Q x := by
  classical
  have h := pinMean_le_top (tree_isSpinWeight_regionWeight K hK)
    (P := (∅ : Set V)) (B := (Q : Set V))
    (η := fun _ => true) (σ := fun _ => true)
    (Q := (P : Set V))
    (F := fun σ : V → Bool => spin (σ x))
    (by simp)
    (by simp)
    (by
      intro v hv
      exact Or.inr (hPQ hv))
    (by
      intro a b hab
      exact spin_mono (hab x))
  have htop :
      setOn (Q : Set V) true (fun _ : V => true) =
        (fun _ : V => true) := by
    funext v
    by_cases hv : v ∈ (Q : Set V)
    · exact setOn_of_mem hv
    · exact setOn_of_notMem hv
  simpa only [Set.empty_union, htop, plusOn] using h

/-- If one marked site is pinned, FKG already gives the required comparison. -/
private theorem tree_regionPair_le_plusOn_of_mem
    (K : V → V → ℝ) (hK : ∀ u v, 0 ≤ K u v)
    (P : Finset V) (p y : V) (hp : p ∈ P) :
    regionPair K univ p y ≤ plusOn K P y := by
  rw [regionPair_swap K univ p y, ← plusOn_singleton_eq_regionPair K p y]
  apply tree_plusOn_mono K hK {p} P ?_ y
  intro v hv
  have hvp : v = p := Finset.mem_singleton.mp hv
  simpa only [hvp] using hp

/-- Merge all vertices of `P` at `s`, leaving `P \ {s}` isolated. -/
private noncomputable def tree_mergedCoupling
    (J : V → V → ℝ) (P : Finset V) (s : V) (u v : V) : ℝ :=
  if u ∈ P then
    if u = s ∧ v ∉ P then ∑ p ∈ P, J p v else 0
  else
    if v ∈ P then
      if v = s then ∑ p ∈ P, J u p else 0
    else J u v

private theorem tree_pinSum_pos
    (w : (V → Bool) → ℝ) (hw : ∀ σ, 0 < w σ) (P : Finset V) :
    0 < ∑ σ, pinWeight w (P : Set V) (fun _ => true) σ := by
  classical
  have hn (σ : V → Bool) :
      0 ≤ pinWeight w (P : Set V) (fun _ => true) σ := by
    unfold pinWeight
    split_ifs
    · exact (hw σ).le
    · exact le_rfl
  have hp :
      0 < pinWeight w (P : Set V) (fun _ => true) (fun _ => true) := by
    rw [pinWeight_of_agree w (by intro v hv; rfl)]
    exact hw _
  exact lt_of_lt_of_le hp
    (Finset.single_le_sum (fun σ _ => hn σ) (Finset.mem_univ _))

/-- Keep the first configuration on `P` and the second one off `P`. -/
private def tree_splice (P : Finset V) (σ τ : V → Bool) (v : V) : Bool :=
  if v ∈ P then σ v else τ v

/--
A two-copy exchange proves equality of pinned means from a pointwise
proportionality of weights. No counting of the free, isolated spins is needed.
-/
private theorem tree_pinMean_of_splice
    (w z : (V → Bool) → ℝ)
    (hw : ∀ σ, 0 < w σ) (hz : ∀ σ, 0 < z σ)
    (P : Finset V) (s : V) (hs : s ∈ P)
    (x : V) (hx : x ∉ P) (c : ℝ)
    (hweight : ∀ σ τ : V → Bool,
      (∀ p ∈ P, σ p = true) → τ s = true →
      (∀ v, v ∉ P → σ v = τ v) → w σ = c * z τ) :
    pinMean w (P : Set V) (fun _ => true) (fun σ => spin (σ x)) =
      pinMean z (({s} : Finset V) : Set V) (fun _ => true)
        (fun σ => spin (σ x)) := by
  classical
  let A : (V → Bool) → ℝ :=
    fun σ => pinWeight w (P : Set V) (fun _ => true) σ
  let B : (V → Bool) → ℝ :=
    fun σ => pinWeight z (({s} : Finset V) : Set V) (fun _ => true) σ
  let e : ((V → Bool) × (V → Bool)) → ((V → Bool) × (V → Bool)) :=
    fun t => (tree_splice P t.1 t.2, tree_splice P t.2 t.1)
  have he (t : (V → Bool) × (V → Bool)) : e (e t) = t := by
    apply Prod.ext <;> funext v <;>
      by_cases hv : v ∈ P <;> simp [e, tree_splice, hv]
  have hA (σ : V → Bool) :
      A σ = if ∀ v ∈ P, σ v = true then w σ else 0 := by
    simp [A, pinWeight]
  have hB (σ : V → Bool) :
      B σ = if σ s = true then z σ else 0 := by
    simp [B, pinWeight]
  have hAs (σ τ : V → Bool) :
      A (tree_splice P σ τ) =
        if ∀ v ∈ P, σ v = true then w (tree_splice P σ τ) else 0 := by
    have hc :
        (∀ v ∈ P, tree_splice P σ τ v = true) ↔
          (∀ v ∈ P, σ v = true) := by
      constructor
      · intro h v hv
        simpa only [tree_splice, if_pos hv] using h v hv
      · intro h v hv
        simpa only [tree_splice, if_pos hv] using h v hv
    simp only [hA, hc]
  have hBs (σ τ : V → Bool) :
      B (tree_splice P σ τ) =
        if σ s = true then z (tree_splice P σ τ) else 0 := by
    rw [hB]
    simp only [tree_splice, if_pos hs]
  have hAB (σ τ : V → Bool) :
      A σ * B τ =
        A (tree_splice P σ τ) * B (tree_splice P τ σ) := by
    rw [hA σ, hB τ, hAs σ τ, hBs τ σ]
    by_cases hp : ∀ v ∈ P, σ v = true
    · by_cases ht : τ s = true
      · simp only [if_pos hp, if_pos ht]
        have hw₁ : w σ = c * z (tree_splice P τ σ) := by
          apply hweight σ (tree_splice P τ σ) hp
          · simpa only [tree_splice, if_pos hs] using ht
          · intro v hv
            simp only [tree_splice, if_neg hv]
        have hw₂ : w (tree_splice P σ τ) = c * z τ := by
          apply hweight (tree_splice P σ τ) τ
          · intro v hv
            simpa only [tree_splice, if_pos hv] using hp v hv
          · exact ht
          · intro v hv
            simp only [tree_splice, if_neg hv]
        rw [hw₁, hw₂]
        ring
      · simp only [if_neg ht, mul_zero]
    · simp only [if_neg hp, zero_mul]
  have hsum :
      (∑ σ, A σ * spin (σ x)) * (∑ τ, B τ) =
        (∑ σ, A σ) * (∑ τ, B τ * spin (τ x)) := by
    calc
      (∑ σ, A σ * spin (σ x)) * (∑ τ, B τ) =
          ∑ t : (V → Bool) × (V → Bool),
            A t.1 * B t.2 * spin (t.1 x) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro σ _
        apply Finset.sum_congr rfl
        intro τ _
        ring
      _ = ∑ t : (V → Bool) × (V → Bool),
            A t.1 * B t.2 * spin (t.2 x) := by
        refine Finset.sum_bij
          (fun (t : (V → Bool) × (V → Bool)) _ => e t) ?_ ?_ ?_ ?_
        · intro t _
          exact Finset.mem_univ _
        · intro t _ u _ h
          have hh := congrArg e h
          simpa only [he] using hh
        · intro t _
          exact ⟨e t, Finset.mem_univ _, he t⟩
        · intro t _
          change A t.1 * B t.2 * spin (t.1 x) =
            A (tree_splice P t.1 t.2) * B (tree_splice P t.2 t.1) *
              spin (tree_splice P t.2 t.1 x)
          rw [← hAB t.1 t.2]
          simp only [tree_splice, if_neg hx]
      _ = (∑ σ, A σ) * (∑ τ, B τ * spin (τ x)) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro σ _
        apply Finset.sum_congr rfl
        intro τ _
        ring
  unfold pinMean
  apply (div_eq_div_iff
    (ne_of_gt (tree_pinSum_pos w hw P))
    (ne_of_gt (tree_pinSum_pos z hz {s}))).mpr
  change (∑ σ, A σ * spin (σ x)) * (∑ τ, B τ) =
    (∑ τ, B τ * spin (τ x)) * (∑ σ, A σ)
  calc
    _ = (∑ σ, A σ) * (∑ τ, B τ * spin (τ x)) := hsum
    _ = _ := mul_comm _ _

private theorem tree_double_sum_split (P : Finset V) (f : V → V → ℝ) :
    (∑ u, ∑ v, f u v) =
      (∑ u ∈ P, ∑ v ∈ P, f u v) +
      (∑ u ∈ P, ∑ v ∈ Pᶜ, f u v) +
      (∑ u ∈ Pᶜ, ∑ v ∈ P, f u v) +
      (∑ u ∈ Pᶜ, ∑ v ∈ Pᶜ, f u v) := by
  classical
  have hi (u : V) :
      (∑ v, f u v) =
        (∑ v ∈ P, f u v) + (∑ v ∈ Pᶜ, f u v) :=
    (Finset.sum_add_sum_compl P (f u)).symm
  calc
    (∑ u, ∑ v, f u v) =
        (∑ u ∈ P, ∑ v, f u v) +
          (∑ u ∈ Pᶜ, ∑ v, f u v) :=
      (Finset.sum_add_sum_compl P (fun u => ∑ v, f u v)).symm
    _ = _ := by
      simp_rw [hi]
      simp only [Finset.sum_add_distrib]
      ring

/--
Once the pinned spins are plus, merging changes the weight by just the
constant contribution of the interactions internal to `P`.
-/
private theorem tree_merged_weight_of_plus
    (J : V → V → ℝ) (P : Finset V) (s : V) (hs : s ∈ P)
    (σ τ : V → Bool)
    (hσ : ∀ p ∈ P, σ p = true) (hτ : τ s = true)
    (hout : ∀ v, v ∉ P → σ v = τ v) :
    regionWeight J univ σ =
      Real.exp (1 / 2 * ∑ u ∈ P, ∑ v ∈ P, J u v) *
        regionWeight (tree_mergedCoupling J P s) univ τ := by
  classical
  let K := tree_mergedCoupling J P s
  have htspin : spin (τ s) = (1 : ℝ) := by
    rw [hτ]
    rfl
  have hPP :
      (∑ u ∈ P, ∑ v ∈ P, J u v * (spin (σ u) * spin (σ v))) =
        ∑ u ∈ P, ∑ v ∈ P, J u v := by
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    rw [hσ u hu, hσ v hv]
    norm_num [spin]
  have hKPP :
      (∑ u ∈ P, ∑ v ∈ P, K u v * (spin (τ u) * spin (τ v))) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    apply Finset.sum_eq_zero
    intro v hv
    simp [K, tree_mergedCoupling, hu, hv]
  have hcross₁ :
      (∑ u ∈ P, ∑ v ∈ Pᶜ, K u v * (spin (τ u) * spin (τ v))) =
        ∑ u ∈ P, ∑ v ∈ Pᶜ, J u v * (spin (σ u) * spin (σ v)) := by
    calc
      (∑ u ∈ P, ∑ v ∈ Pᶜ, K u v * (spin (τ u) * spin (τ v))) =
          ∑ v ∈ Pᶜ, ∑ u ∈ P, K u v * (spin (τ u) * spin (τ v)) :=
        Finset.sum_comm
      _ = ∑ v ∈ Pᶜ, ∑ u ∈ P, J u v * (spin (σ u) * spin (σ v)) := by
        apply Finset.sum_congr rfl
        intro v hv
        have hvP : v ∉ P := Finset.mem_compl.mp hv
        have hvs : spin (τ v) = spin (σ v) :=
          congrArg spin (hout v hvP).symm
        calc
          (∑ u ∈ P, K u v * (spin (τ u) * spin (τ v))) =
              K s v * (spin (τ s) * spin (τ v)) := by
            apply Finset.sum_eq_single s
            · intro u hu hus
              simp [K, tree_mergedCoupling, hu, hus]
            · intro hn
              exact (hn hs).elim
          _ = (∑ u ∈ P, J u v) * spin (σ v) := by
            simp [K, tree_mergedCoupling, hs, hvP, htspin, hvs]
          _ = ∑ u ∈ P, J u v * (spin (σ u) * spin (σ v)) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro u hu
            have huSpin : spin (σ u) = (1 : ℝ) := by
              rw [hσ u hu]
              rfl
            rw [huSpin, one_mul]
      _ = ∑ u ∈ P, ∑ v ∈ Pᶜ, J u v * (spin (σ u) * spin (σ v)) :=
        Finset.sum_comm
  have hcross₂ :
      (∑ u ∈ Pᶜ, ∑ v ∈ P, K u v * (spin (τ u) * spin (τ v))) =
        ∑ u ∈ Pᶜ, ∑ v ∈ P, J u v * (spin (σ u) * spin (σ v)) := by
    apply Finset.sum_congr rfl
    intro u hu
    have huP : u ∉ P := Finset.mem_compl.mp hu
    have hus : spin (τ u) = spin (σ u) :=
      congrArg spin (hout u huP).symm
    calc
      (∑ v ∈ P, K u v * (spin (τ u) * spin (τ v))) =
          K u s * (spin (τ u) * spin (τ s)) := by
        apply Finset.sum_eq_single s
        · intro v hv hvs
          simp [K, tree_mergedCoupling, huP, hv, hvs]
        · intro hn
          exact (hn hs).elim
      _ = (∑ v ∈ P, J u v) * spin (σ u) := by
        simp [K, tree_mergedCoupling, huP, hs, htspin, hus]
      _ = ∑ v ∈ P, J u v * (spin (σ u) * spin (σ v)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro v hv
        have hvSpin : spin (σ v) = (1 : ℝ) := by
          rw [hσ v hv]
          rfl
        rw [hvSpin, mul_one]
  have hoff :
      (∑ u ∈ Pᶜ, ∑ v ∈ Pᶜ, K u v * (spin (τ u) * spin (τ v))) =
        ∑ u ∈ Pᶜ, ∑ v ∈ Pᶜ, J u v * (spin (σ u) * spin (σ v)) := by
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    have huP : u ∉ P := Finset.mem_compl.mp hu
    have hvP : v ∉ P := Finset.mem_compl.mp hv
    simp [K, tree_mergedCoupling, huP, hvP, hout u huP, hout v hvP]
  have hsplitJ :=
    tree_double_sum_split P
      (fun u v => J u v * (spin (σ u) * spin (σ v)))
  have hsplitK :=
    tree_double_sum_split P
      (fun u v => K u v * (spin (τ u) * spin (τ v)))
  rw [hPP] at hsplitJ
  rw [hKPP, hcross₁, hcross₂, hoff] at hsplitK
  have hquad :
      (∑ u, ∑ v, J u v * (spin (σ u) * spin (σ v))) =
        (∑ u ∈ P, ∑ v ∈ P, J u v) +
          (∑ u, ∑ v, K u v * (spin (τ u) * spin (τ v))) := by
    linarith only [hsplitJ, hsplitK]
  change
    Real.exp (1 / 2 * ∑ u, ∑ v, J u v * (spin (σ u) * spin (σ v))) =
      Real.exp (1 / 2 * ∑ u ∈ P, ∑ v ∈ P, J u v) *
        Real.exp (1 / 2 * ∑ u, ∑ v, K u v * (spin (τ u) * spin (τ v)))
  rw [hquad, mul_add, Real.exp_add]

private theorem tree_mergedCoupling_mean
    (J : V → V → ℝ) (P : Finset V) (s : V) (hs : s ∈ P)
    (x : V) (hx : x ∉ P) :
    plusOn J P x = regionPair (tree_mergedCoupling J P s) univ x s := by
  rw [← plusOn_singleton_eq_regionPair (tree_mergedCoupling J P s) s x]
  unfold plusOn
  apply tree_pinMean_of_splice
    (regionWeight J univ) (regionWeight (tree_mergedCoupling J P s) univ)
    (fun σ => Real.exp_pos _) (fun σ => Real.exp_pos _)
    P s hs x hx (Real.exp (1 / 2 * ∑ u ∈ P, ∑ v ∈ P, J u v))
  intro σ τ hσ hτ hout
  exact tree_merged_weight_of_plus J P s hs σ τ hσ hτ hout

private theorem tree_sum_beq (σ : V → Bool) (F : (V → Bool) → ℝ) :
    (∑ τ : V → Bool, F (fun v => σ v == τ v)) =
      ∑ τ : V → Bool, F τ := by
  classical
  have hinv :
      Function.Involutive (fun (τ : V → Bool) v => σ v == τ v) := by
    intro τ
    funext v
    change (σ v == (σ v == τ v)) = τ v
    cases σ v <;> cases τ v <;> rfl
  refine Finset.sum_bij
    (fun (τ : V → Bool) _ => fun v => σ v == τ v) ?_ ?_ ?_ ?_
  · intro τ _
    exact Finset.mem_univ _
  · intro τ _ ρ _ h
    exact hinv.injective h
  · intro τ _
    exact ⟨(fun v => σ v == τ v), Finset.mem_univ _, hinv τ⟩
  · intro τ _
    rfl

/-- The numerator form of the second Griffiths inequality. -/
private theorem tree_griffiths_cov_numerator
    (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v)
    (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) (a b : V → ℕ) :
    (∑ σ, weight J g σ * spinProd a σ) *
        (∑ σ, weight J g σ * spinProd b σ) ≤
      (∑ σ, weight J g σ * spinProd (a + b) σ) * partitionFn J g := by
  classical
  let K : (V → Bool) → V → V → ℝ :=
    fun τ u v => J u v + J u v * (spin (τ u) * spin (τ v))
  let G : (V → Bool) → V → ℝ :=
    fun τ v => g v + g v * spin (τ v)
  have hK (τ : V → Bool) (u v : V) : 0 ≤ K τ u v := by
    have ht : 0 ≤ 1 + spin (τ u) * spin (τ v) := by
      cases hu : τ u <;> cases hv : τ v <;> norm_num [spin, hu, hv]
    have hh := mul_nonneg (hJ u v) ht
    dsimp only [K]
    nlinarith only [hh]
  have hG (τ : V → Bool) (v : V) : 0 ≤ G τ v := by
    have ht : 0 ≤ 1 + spin (τ v) := by
      have hs := neg_one_le_spin (τ v)
      linarith only [hs]
    have hh := mul_nonneg (hg v) ht
    dsimp only [G]
    nlinarith only [hh]
  have hchange (σ : V → Bool) :
      (∑ ρ, weight J g σ * weight J g ρ *
        ((spinProd a σ - spinProd a ρ) *
          (spinProd b σ - spinProd b ρ))) =
      ∑ τ : V → Bool, (1 - spinProd a τ) * (1 - spinProd b τ) *
        (weight (K τ) (G τ) σ * spinProd (a + b) σ) := by
    calc
      (∑ ρ, weight J g σ * weight J g ρ *
          ((spinProd a σ - spinProd a ρ) *
            (spinProd b σ - spinProd b ρ))) =
          ∑ τ : V → Bool,
            weight J g σ * weight J g (fun v => σ v == τ v) *
              ((spinProd a σ - spinProd a (fun v => σ v == τ v)) *
                (spinProd b σ - spinProd b (fun v => σ v == τ v))) :=
        (tree_sum_beq σ (fun ρ =>
          weight J g σ * weight J g ρ *
            ((spinProd a σ - spinProd a ρ) *
              (spinProd b σ - spinProd b ρ)))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro τ _
        dsimp only [K, G]
        simp only [weight_mul_weight_beq, spinProd_beq, spinProd_add]
        ring
  have hkey :
      0 ≤ ∑ σ, ∑ ρ, weight J g σ * weight J g ρ *
        ((spinProd a σ - spinProd a ρ) *
          (spinProd b σ - spinProd b ρ)) := by
    simp_rw [hchange]
    rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro τ _
    rw [← Finset.mul_sum]
    apply mul_nonneg
    · exact mul_nonneg
        (sub_nonneg.mpr (spinProd_le_one a τ))
        (sub_nonneg.mpr (spinProd_le_one b τ))
    · exact sum_weight_mul_spinProd_nonneg
        (K τ) (hK τ) (G τ) (hG τ) (a + b)
  have hid :
      (∑ σ, ∑ ρ, weight J g σ * weight J g ρ *
        ((spinProd a σ - spinProd a ρ) *
          (spinProd b σ - spinProd b ρ))) =
      2 * ((∑ σ, weight J g σ * spinProd (a + b) σ) * partitionFn J g -
        (∑ σ, weight J g σ * spinProd a σ) *
          (∑ σ, weight J g σ * spinProd b σ)) := by
    calc
      (∑ σ, ∑ ρ, weight J g σ * weight J g ρ *
          ((spinProd a σ - spinProd a ρ) *
            (spinProd b σ - spinProd b ρ))) =
          ∑ σ, ∑ ρ,
            ((weight J g σ * spinProd (a + b) σ) * weight J g ρ -
              (weight J g σ * spinProd a σ) *
                (weight J g ρ * spinProd b ρ) -
              (weight J g σ * spinProd b σ) *
                (weight J g ρ * spinProd a ρ) +
              weight J g σ * (weight J g ρ * spinProd (a + b) ρ)) := by
        apply Finset.sum_congr rfl
        intro σ _
        apply Finset.sum_congr rfl
        intro ρ _
        simp only [spinProd_add]
        ring
      _ = _ := by
        simp only [partitionFn, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
  rw [hid] at hkey
  linarith only [hkey]

private theorem tree_gibbsMean_add
    (J : V → V → ℝ) (g : V → ℝ) (F G : (V → Bool) → ℝ) :
    gibbsMean J g (fun σ => F σ + G σ) =
      gibbsMean J g F + gibbsMean J g G := by
  simp only [gibbsMean, mul_add, Finset.sum_add_distrib, add_div]

private theorem tree_gibbs_cov_spinProd
    (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v)
    (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) (a b : V → ℕ) :
    gibbsMean J g (spinProd a) * gibbsMean J g (spinProd b) ≤
      gibbsMean J g (spinProd (a + b)) := by
  have h := tree_griffiths_cov_numerator J hJ g hg a b
  have hh :
      0 ≤ ((∑ σ, weight J g σ * spinProd (a + b) σ) * partitionFn J g -
        (∑ σ, weight J g σ * spinProd a σ) *
          (∑ σ, weight J g σ * spinProd b σ)) / partitionFn J g ^ 2 :=
    div_nonneg (sub_nonneg.mpr h) (sq_nonneg _)
  have hid :
      gibbsMean J g (spinProd (a + b)) -
        gibbsMean J g (spinProd a) * gibbsMean J g (spinProd b) =
      ((∑ σ, weight J g σ * spinProd (a + b) σ) * partitionFn J g -
        (∑ σ, weight J g σ * spinProd a σ) *
          (∑ σ, weight J g σ * spinProd b σ)) / partitionFn J g ^ 2 := by
    unfold gibbsMean
    field_simp [ne_of_gt (partitionFn_pos J g)] <;> ring
  rw [← hid] at hh
  exact sub_nonneg.mp hh

/--
Comparison on spin monomials extends to products of factors `1 + spinProd`.
The auxiliary monomial makes the induction close without an explicit powerset expansion.
-/
private theorem tree_spinFactor_comparison
    {ι : Type*} [DecidableEq ι]
    (L M : ((V → Bool) → ℝ) → ℝ)
    (hL : ∀ F G, L (fun σ => F σ + G σ) = L F + L G)
    (hM : ∀ F G, M (fun σ => F σ + G σ) = M F + M G)
    (hbase : ∀ e, L (spinProd e) ≤ M (spinProd e))
    (S : Finset ι) (a : ι → V → ℕ) (b : V → ℕ) :
    L (fun σ => spinProd b σ * ∏ p ∈ S, (1 + spinProd (a p) σ)) ≤
      M (fun σ => spinProd b σ * ∏ p ∈ S, (1 + spinProd (a p) σ)) := by
  classical
  induction S using Finset.induction_on generalizing b with
  | empty =>
      simpa only [Finset.prod_empty, mul_one] using hbase b
  | @insert p S hp ih =>
      have hf :
          (fun σ : V → Bool =>
            spinProd b σ * ∏ q ∈ insert p S, (1 + spinProd (a q) σ)) =
          (fun σ : V → Bool =>
            spinProd b σ * ∏ q ∈ S, (1 + spinProd (a q) σ) +
              spinProd (b + a p) σ * ∏ q ∈ S, (1 + spinProd (a q) σ)) := by
        funext σ
        rw [Finset.prod_insert hp, spinProd_add]
        ring
      rw [hf, hL, hM]
      exact add_le_add (ih b) (ih (b + a p))

/-- A positive multiple of the indicator that all spins of `P` agree with `s`. -/
private noncomputable def tree_pinFactor
    (P : Finset V) (s : V) (σ : V → Bool) : ℝ :=
  ∏ p ∈ P, (1 + spin (σ p) * spin (σ s))

private theorem tree_pinFactor_comparison
    (L M : ((V → Bool) → ℝ) → ℝ)
    (hL : ∀ F G, L (fun σ => F σ + G σ) = L F + L G)
    (hM : ∀ F G, M (fun σ => F σ + G σ) = M F + M G)
    (hbase : ∀ e, L (spinProd e) ≤ M (spinProd e))
    (P : Finset V) (s : V) :
    L (tree_pinFactor P s) ≤ M (tree_pinFactor P s) := by
  have hzero (σ : V → Bool) : spinProd (fun _ : V => 0) σ = 1 := by
    simp [spinProd]
  have h := tree_spinFactor_comparison L M hL hM hbase P
    (fun p => Pi.single p 1 + Pi.single s 1) (fun _ => 0)
  change
    L (fun σ : V → Bool => ∏ p ∈ P, (1 + spin (σ p) * spin (σ s))) ≤
      M (fun σ : V → Bool => ∏ p ∈ P, (1 + spin (σ p) * spin (σ s)))
  simpa only [hzero, spinProd_add, spinProd_single, one_mul] using h

private theorem tree_pinFactor_cov
    (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v)
    (g : V → ℝ) (hg : ∀ v, 0 ≤ g v)
    (P : Finset V) (s : V) (e : V → ℕ) :
    gibbsMean J g (spinProd e) * gibbsMean J g (tree_pinFactor P s) ≤
      gibbsMean J g (fun σ => spinProd e σ * tree_pinFactor P s σ) := by
  refine tree_pinFactor_comparison
    (fun F => gibbsMean J g (spinProd e) * gibbsMean J g F)
    (fun F => gibbsMean J g (fun σ => spinProd e σ * F σ))
    ?_ ?_ ?_ P s
  · intro F G
    simp only [tree_gibbsMean_add, mul_add]
  · intro F G
    simp only [mul_add, tree_gibbsMean_add]
  · intro b
    have hfun :
        spinProd (e + b) =
          (fun σ : V → Bool => spinProd e σ * spinProd b σ) := by
      funext σ
      exact spinProd_add e b σ
    simpa only [hfun] using tree_gibbs_cov_spinProd J hJ g hg e b

private theorem tree_pinFactor_mean_pos
    (J : V → V → ℝ) (P : Finset V) (s : V) :
    0 < gibbsMean J (fun _ => 0) (tree_pinFactor P s) := by
  classical
  change 0 < (∑ σ, weight J (fun _ => 0) σ * tree_pinFactor P s σ) /
    partitionFn J (fun _ => 0)
  apply div_pos ?_ (partitionFn_pos J (fun _ => 0))
  have hn (σ : V → Bool) :
      0 ≤ weight J (fun _ => 0) σ * tree_pinFactor P s σ := by
    apply mul_nonneg (weight_pos J (fun _ => 0) σ).le
    unfold tree_pinFactor
    apply Finset.prod_nonneg
    intro p _
    cases hp : σ p <;> cases hs : σ s <;> norm_num [spin, hp, hs]
  have hp :
      0 < weight J (fun _ => 0) (fun _ => true) *
        tree_pinFactor P s (fun _ => true) := by
    apply mul_pos (weight_pos J (fun _ => 0) (fun _ => true))
    unfold tree_pinFactor
    apply Finset.prod_pos
    intro p _
    norm_num [spin]
  exact lt_of_lt_of_le hp
    (Finset.single_le_sum (fun σ _ => hn σ) (Finset.mem_univ _))

private noncomputable def tree_regionCoupling
    (J : V → V → ℝ) (Q : Finset V) (u v : V) : ℝ :=
  if u ∈ Q then if v ∈ Q then J u v else 0 else 0

private theorem tree_pinFactor_mean_mono
    (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v)
    (Q P : Finset V) (s : V) :
    gibbsMean (tree_regionCoupling J Q) (fun _ => 0) (tree_pinFactor P s) ≤
      gibbsMean J (fun _ => 0) (tree_pinFactor P s) := by
  classical
  have hK : ∀ u v, 0 ≤ tree_regionCoupling J Q u v := by
    intro u v
    by_cases hu : u ∈ Q <;> by_cases hv : v ∈ Q <;>
      simp [tree_regionCoupling, hu, hv, hJ u v]
  have hKJ : ∀ u v, tree_regionCoupling J Q u v ≤ J u v := by
    intro u v
    by_cases hu : u ∈ Q <;> by_cases hv : v ∈ Q <;>
      simp [tree_regionCoupling, hu, hv, hJ u v]
  refine tree_pinFactor_comparison
    (fun F => gibbsMean (tree_regionCoupling J Q) (fun _ => 0) F)
    (fun F => gibbsMean J (fun _ => 0) F)
    ?_ ?_ ?_ P s
  · intro F G
    exact tree_gibbsMean_add _ _ F G
  · intro F G
    exact tree_gibbsMean_add _ _ F G
  · intro e
    exact gibbsMean_spinProd_mono
      (tree_regionCoupling J Q) J hK hKJ
      (fun _ => 0) (fun _ => 0)
      (fun _ => le_rfl) (fun _ => le_rfl) e

private theorem tree_regionPair_univ_eq_gibbsMean
    (J : V → V → ℝ) (x y : V) :
    regionPair J univ x y =
      gibbsMean J (fun _ => 0) (fun σ => spin (σ x) * spin (σ y)) := by
  classical
  have hw (σ : V → Bool) :
      regionWeight J univ σ = weight J (fun _ => 0) σ := by
    simp [regionWeight, weight, interaction]
  have hcard : (Fintype.card (V → Bool) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (V → Bool) ≠ 0)
  have hZ : (∑ σ : V → Bool, weight J (fun _ => 0) σ) ≠ 0 :=
    ne_of_gt (partitionFn_pos J (fun _ => 0))
  have hnum :
      (∑ σ, spin (σ x) * spin (σ y) * weight J (fun _ => 0) σ) =
        ∑ σ, weight J (fun _ => 0) σ * (spin (σ x) * spin (σ y)) := by
    apply Finset.sum_congr rfl
    intro σ _
    ring
  simp only [regionPair, Finset.mem_univ, and_self, ↓reduceIte,
    regionSum, spinAvg, gibbsMean, partitionFn]
  simp_rw [hw]
  rw [hnum]
  field_simp [hcard, hZ] <;> ring

/-- The weight of a region is the full weight of the couplings inside the region. -/
private theorem tree_regionWeight_coupling (J : V → V → ℝ) (Q : Finset V) (σ : V → Bool) :
    regionWeight J Q σ = regionWeight (tree_regionCoupling J Q) univ σ := by
  classical
  unfold regionWeight
  congr 2
  have hrow (u : V) : ∑ v, tree_regionCoupling J Q u v * (spin (σ u) * spin (σ v))
      = if u ∈ Q then ∑ v ∈ Q, J u v * (spin (σ u) * spin (σ v)) else 0 := by
    by_cases hu : u ∈ Q
    · simp [tree_regionCoupling, hu, ite_mul, Finset.sum_ite_mem]
    · simp [tree_regionCoupling, hu]
  simp only [hrow, Finset.sum_ite_mem, Finset.univ_inter]

/-- Merging commutes with the restriction to a region that contains the merged set. -/
private theorem tree_merged_region (J : V → V → ℝ) (P Q : Finset V) (s : V) (hs : s ∈ P) (hPQ : P ⊆ Q) :
    tree_mergedCoupling (tree_regionCoupling J Q) P s = tree_regionCoupling (tree_mergedCoupling J P s) Q := by
  classical
  funext u v
  have hrow (w : V) (hw : w ∈ Q) : ∑ p ∈ P, tree_regionCoupling J Q p w = ∑ p ∈ P, J p w :=
    Finset.sum_congr rfl fun p hp => by simp [tree_regionCoupling, hPQ hp, hw]
  have hcol (w : V) (hw : w ∈ Q) : ∑ p ∈ P, tree_regionCoupling J Q w p = ∑ p ∈ P, J w p :=
    Finset.sum_congr rfl fun p hp => by simp [tree_regionCoupling, hPQ hp, hw]
  have hrow' (w : V) (hw : w ∉ Q) : ∑ p ∈ P, tree_regionCoupling J Q p w = 0 :=
    Finset.sum_eq_zero fun p _ => by simp [tree_regionCoupling, hw]
  have hcol' (w : V) (hw : w ∉ Q) : ∑ p ∈ P, tree_regionCoupling J Q w p = 0 :=
    Finset.sum_eq_zero fun p _ => by simp [tree_regionCoupling, hw]
  by_cases hu : u ∈ Q <;> by_cases hv : v ∈ Q
  · simp only [tree_mergedCoupling, hrow v hv, hcol u hu]
    simp [tree_regionCoupling, tree_mergedCoupling, hu, hv]
  · have hvP : v ∉ P := fun h => hv (hPQ h)
    simp only [tree_mergedCoupling, hrow' v hv]
    simp [tree_regionCoupling, hv, hvP]
  · have huP : u ∉ P := fun h => hu (hPQ h)
    simp only [tree_mergedCoupling, hcol' u hu]
    simp [tree_regionCoupling, hu, huP]
  · have hvP : v ∉ P := fun h => hv (hPQ h)
    have huP : u ∉ P := fun h => hu (hPQ h)
    simp [tree_mergedCoupling, tree_regionCoupling, hu, huP, hvP]

/-- On configurations that are constant on `P` merging costs a constant factor. -/
private theorem tree_merged_weight_of_const (J : V → V → ℝ) (P : Finset V) (s : V) (hs : s ∈ P)
    (σ : V → Bool) (hσ : ∀ p ∈ P, σ p = σ s) :
    regionWeight J univ σ = Real.exp (1 / 2 * ∑ u ∈ P, ∑ v ∈ P, J u v)
      * regionWeight (tree_mergedCoupling J P s) univ σ := by
  classical
  cases h : σ s with
  | true =>
    exact tree_merged_weight_of_plus J P s hs σ σ (fun p hp => (hσ p hp).trans h) h fun _ _ => rfl
  | false =>
    have h1 := tree_merged_weight_of_plus J P s hs (fun v => !σ v) (fun v => !σ v)
      (fun p hp => by simp [hσ p hp, h]) (by simp [h]) fun _ _ => rfl
    rwa [tree_regionWeight_flip, tree_regionWeight_flip] at h1

/-- The merged weight does not see the isolated spins. -/
private theorem tree_merged_weight_update (J : V → V → ℝ) (P : Finset V) (s p : V) (hp : p ∈ P.erase s)
    (σ : V → Bool) (b : Bool) :
    regionWeight (tree_mergedCoupling J P s) univ (Function.update σ p b)
      = regionWeight (tree_mergedCoupling J P s) univ σ := by
  classical
  obtain ⟨hps, hpP⟩ := Finset.mem_erase.mp hp
  unfold regionWeight
  congr 2
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases hu : u = p
  · subst hu
    simp [tree_mergedCoupling, hpP, hps]
  by_cases hv : v = p
  · subst hv
    simp [tree_mergedCoupling, hpP, hps]
  rw [Function.update_of_ne hu, Function.update_of_ne hv]

/-- Summing over spins that the summand does not see. -/
private theorem tree_sum_pinned (s : V) (H : (V → Bool) → ℝ) (S : Finset V) (hsS : s ∉ S)
    (hH : ∀ p ∈ S, ∀ (σ : V → Bool) (b : Bool), H (Function.update σ p b) = H σ) :
    ∑ σ : V → Bool, (∏ p ∈ S, (1 + spin (σ p) * spin (σ s))) * H σ = ∑ σ : V → Bool, H σ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hps : s ≠ p := fun h => hsS (h ▸ Finset.mem_insert_self _ _)
    have hsS' : s ∉ S := fun h => hsS (Finset.mem_insert_of_mem h)
    have h0 : ∑ σ : V → Bool, spin (σ p) * spin (σ s)
        * ((∏ q ∈ S, (1 + spin (σ q) * spin (σ s))) * H σ) = 0 := by
      refine Finset.sum_involution (fun σ _ => Function.update σ p (!σ p)) ?_ ?_ ?_ ?_
      · intro σ _
        have hprod : ∏ q ∈ S, (1 + spin (Function.update σ p (!σ p) q) * spin (Function.update σ p (!σ p) s))
            = ∏ q ∈ S, (1 + spin (σ q) * spin (σ s)) :=
          Finset.prod_congr rfl fun q hq => by
            rw [Function.update_of_ne (show q ≠ p by rintro rfl; exact hp hq), Function.update_of_ne hps]
        rw [hprod, hH p (Finset.mem_insert_self _ _), Function.update_self, Function.update_of_ne hps]
        rw [spin_not]
        ring
      · intro σ _ _ h
        have := congrFun h p
        simp at this
      · intro σ _
        exact Finset.mem_univ _
      · intro σ _
        simp
    calc ∑ σ : V → Bool, (∏ q ∈ insert p S, (1 + spin (σ q) * spin (σ s))) * H σ
        = ∑ σ : V → Bool, ((∏ q ∈ S, (1 + spin (σ q) * spin (σ s))) * H σ
          + spin (σ p) * spin (σ s) * ((∏ q ∈ S, (1 + spin (σ q) * spin (σ s))) * H σ)) :=
          Finset.sum_congr rfl fun σ _ => by rw [Finset.prod_insert hp]; ring
      _ = ∑ σ : V → Bool, H σ := by
          rw [Finset.sum_add_distrib, h0, add_zero]
          exact ih hsS' fun q hq => hH q (Finset.mem_insert_of_mem hq)

/-- The sum with the pin factor is a constant times the sum over the merged weight. -/
private theorem tree_sum_pinFactor (J : V → V → ℝ) (P : Finset V) (s : V) (hs : s ∈ P)
    (G : (V → Bool) → ℝ) (hG : ∀ p ∈ P.erase s, ∀ (σ : V → Bool) (b : Bool), G (Function.update σ p b) = G σ) :
    ∑ σ : V → Bool, regionWeight J univ σ * (G σ * tree_pinFactor P s σ)
      = 2 * Real.exp (1 / 2 * ∑ u ∈ P, ∑ v ∈ P, J u v)
        * ∑ σ : V → Bool, regionWeight (tree_mergedCoupling J P s) univ σ * G σ := by
  classical
  have hfac (σ : V → Bool) : tree_pinFactor P s σ
      = 2 * ∏ p ∈ P.erase s, (1 + spin (σ p) * spin (σ s)) := by
    unfold tree_pinFactor
    rw [← Finset.mul_prod_erase P _ hs]
    congr 1
    cases σ s <;> norm_num [spin]
  have hpoint (σ : V → Bool) : regionWeight J univ σ * tree_pinFactor P s σ
      = Real.exp (1 / 2 * ∑ u ∈ P, ∑ v ∈ P, J u v)
        * regionWeight (tree_mergedCoupling J P s) univ σ * tree_pinFactor P s σ := by
    by_cases hσ : ∀ p ∈ P, σ p = σ s
    · rw [← tree_merged_weight_of_const J P s hs σ hσ]
    · push_neg at hσ
      obtain ⟨p, hp, hne⟩ := hσ
      have hz : tree_pinFactor P s σ = 0 := by
        unfold tree_pinFactor
        refine Finset.prod_eq_zero hp ?_
        cases h1 : σ p <;> cases h2 : σ s <;> simp_all [spin]
      rw [hz, mul_zero, mul_zero]
  have hsum := tree_sum_pinned s (fun σ => regionWeight (tree_mergedCoupling J P s) univ σ * G σ)
    (P.erase s) (Finset.notMem_erase s P) fun p hp σ b => by
      rw [tree_merged_weight_update J P s p hp, hG p hp]
  rw [← hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  calc regionWeight J univ σ * (G σ * tree_pinFactor P s σ)
      = (regionWeight J univ σ * tree_pinFactor P s σ) * G σ := by ring
    _ = _ := by rw [hpoint, hfac]; ring

/--
The exact finite-sum identities for merging.

The first identifies the pair function with conditioning on constant spins in `P`.
In the second the constant counting and internal-energy factors cancel between `Q`
and `univ`. Neither identity requires ferromagnetic inequalities.
-/
private theorem tree_mergedCoupling_factor_identities
    (J : V → V → ℝ) (P : Finset V) (s : V) (hs : s ∈ P) :
    (∀ x y, x ∉ P → y ∉ P →
      regionPair (tree_mergedCoupling J P s) univ x y =
        gibbsMean J (fun _ => 0)
          (fun σ => spin (σ x) * spin (σ y) * tree_pinFactor P s σ) /
          gibbsMean J (fun _ => 0) (tree_pinFactor P s)) ∧
    (∀ Q : Finset V, P ⊆ Q →
      regionSum (tree_mergedCoupling J P s) Q /
          regionSum (tree_mergedCoupling J P s) univ =
        (regionSum J Q / regionSum J univ) *
          (gibbsMean (tree_regionCoupling J Q) (fun _ => 0)
              (tree_pinFactor P s) /
            gibbsMean J (fun _ => 0) (tree_pinFactor P s))) := by
  classical
  have hw (K : V → V → ℝ) (σ : V → Bool) : weight K (fun _ => 0) σ = regionWeight K univ σ := by
    simp [regionWeight, weight, interaction]
  have hpos (K : V → V → ℝ) : 0 < ∑ σ : V → Bool, regionWeight K univ σ :=
    Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
  have hone (K : V → V → ℝ) : ∑ σ : V → Bool, regionWeight K univ σ * tree_pinFactor P s σ
      = 2 * Real.exp (1 / 2 * ∑ u ∈ P, ∑ v ∈ P, K u v)
        * ∑ σ : V → Bool, regionWeight (tree_mergedCoupling K P s) univ σ := by
    simpa only [one_mul, mul_one] using tree_sum_pinFactor K P s hs (fun _ => 1) fun _ _ _ _ => rfl
  have hcard : (Fintype.card (V → Bool) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (V → Bool) ≠ 0)
  have hE (K : V → V → ℝ) : Real.exp (1 / 2 * ∑ u ∈ P, ∑ v ∈ P, K u v) ≠ 0 := Real.exp_ne_zero _
  constructor
  · intro x y hx hy
    have hG : ∀ p ∈ P.erase s, ∀ (σ : V → Bool) (b : Bool),
        spin (Function.update σ p b x) * spin (Function.update σ p b y) = spin (σ x) * spin (σ y) := by
      intro p hp σ b
      have hpP := Finset.mem_of_mem_erase hp
      rw [Function.update_of_ne (show x ≠ p by rintro rfl; exact hx hpP),
        Function.update_of_ne (show y ≠ p by rintro rfl; exact hy hpP)]
    have h1 := tree_sum_pinFactor J P s hs (fun σ => spin (σ x) * spin (σ y)) hG
    have h2 := hone J
    rw [tree_regionPair_univ_eq_gibbsMean]
    simp only [gibbsMean, partitionFn, hw]
    rw [h1, h2, div_div_div_cancel_right₀ (hpos J).ne', mul_div_mul_left _ _ (mul_ne_zero two_ne_zero (hE J))]
  · intro Q hPQ
    have hc : ∑ u ∈ P, ∑ v ∈ P, tree_regionCoupling J Q u v = ∑ u ∈ P, ∑ v ∈ P, J u v :=
      Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by
        simp [tree_regionCoupling, hPQ hu, hPQ hv]
    have h1 := hone (tree_regionCoupling J Q)
    rw [hc, tree_merged_region J P Q s hs hPQ] at h1
    have h2 := hone J
    have hsumQ (K : V → V → ℝ) : regionSum K Q
        = (∑ σ : V → Bool, regionWeight (tree_regionCoupling K Q) univ σ) / Fintype.card (V → Bool) := by
      simp only [regionSum, spinAvg, tree_regionWeight_coupling K Q]
    have hsumU (K : V → V → ℝ) : regionSum K univ
        = (∑ σ : V → Bool, regionWeight K univ σ) / Fintype.card (V → Bool) := rfl
    simp only [gibbsMean, partitionFn, hw]
    rw [hsumQ, hsumQ, hsumU, hsumU, h1, h2, div_div_div_cancel_right₀ hcard, div_div_div_cancel_right₀ hcard]
    have a1 := (hpos J).ne'
    have a2 := (hpos (tree_regionCoupling J Q)).ne'
    have a3 := (hpos (tree_mergedCoupling J P s)).ne'
    have a4 := hE J
    field_simp

variable {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (hsymm : ∀ u v, J u v = J v u) (hdiag : ∀ v, J v v = 0)

include hJ hsymm hdiag

/-- For a singleton the hitting bound is an equality. -/
private theorem sum_clusterLaw_meet_singleton_eq (p i j : V) :
    (∑ C with ¬ Disjoint C ({p} : Finset V), clusterLaw J i j C) =
      regionPair J univ i p * regionPair J univ j p := by
  classical
  have havoid :
      (∑ C, clusterLaw J i j C * regionPair J Cᶜ p p) =
        ∑ C with p ∉ C, clusterLaw J i j C := by
    simp only [tree_regionPair_self, Finset.mem_compl,
      Finset.sum_filter, mul_ite, mul_one, mul_zero]
  have he := sum_clusterLaw_mul_regionPair hJ hsymm hdiag i j p p
  rw [havoid, tree_fourMean_repeat, tree_regionPair_self] at he
  simp only [Finset.mem_univ, ↓reduceIte, mul_one] at he
  have htotal :
      (∑ C with p ∈ C, clusterLaw J i j C) +
          (∑ C with p ∉ C, clusterLaw J i j C) =
        regionPair J univ i j := by
    calc
      (∑ C with p ∈ C, clusterLaw J i j C) +
          (∑ C with p ∉ C, clusterLaw J i j C) =
          ∑ C, ((if p ∈ C then clusterLaw J i j C else 0) +
            (if p ∉ C then clusterLaw J i j C else 0)) := by
        simp only [Finset.sum_filter, Finset.sum_add_distrib]
      _ = ∑ C, clusterLaw J i j C := by
        apply Finset.sum_congr rfl
        intro C _
        by_cases hp : p ∈ C <;> simp [hp]
      _ = regionPair J univ i j := sum_clusterLaw hJ hsymm hdiag i j
  simp only [Finset.disjoint_singleton_right, not_not]
  linarith only [he, htotal]

/--
The remaining Griffiths input is only needed for distinct, unpinned marked
sites, and for the normalized partition functions of regions containing `P`.
Pinned marked sites are handled directly by FKG.
-/
private theorem tree_mergedCoupling_unpinned_analytic
    (P : Finset V) (s : V) (hs : s ∈ P) :
    (∀ x y, x ∉ P → y ∉ P → x ≠ y →
      regionPair J univ x y ≤
        regionPair (tree_mergedCoupling J P s) univ x y) ∧
    (∀ Q : Finset V, P ⊆ Q →
      regionSum (tree_mergedCoupling J P s) Q /
          regionSum (tree_mergedCoupling J P s) univ ≤
        regionSum J Q / regionSum J univ) := by
  classical
  obtain ⟨hpair, hratio⟩ :=
    tree_mergedCoupling_factor_identities J P s hs
  have hpos := tree_pinFactor_mean_pos J P s
  constructor
  · intro x y hx hy _hxy
    rw [hpair x y hx hy, tree_regionPair_univ_eq_gibbsMean]
    apply (le_div_iff₀ hpos).mpr
    have hc := tree_pinFactor_cov J hJ (fun _ => 0)
      (fun _ => le_rfl) P s (Pi.single x 1 + Pi.single y 1)
    have hfun :
        spinProd (Pi.single x 1 + Pi.single y 1) =
          (fun σ : V → Bool => spin (σ x) * spin (σ y)) := by
      funext σ
      rw [spinProd_add, spinProd_single, spinProd_single]
    simpa only [hfun] using hc
  · intro Q hPQ
    rw [hratio Q hPQ]
    have hm := tree_pinFactor_mean_mono J hJ Q P s
    have hf :
        gibbsMean (tree_regionCoupling J Q) (fun _ => 0) (tree_pinFactor P s) /
            gibbsMean J (fun _ => 0) (tree_pinFactor P s) ≤ 1 :=
      (div_le_one hpos).mpr hm
    calc
      (regionSum J Q / regionSum J univ) *
          (gibbsMean (tree_regionCoupling J Q) (fun _ => 0)
              (tree_pinFactor P s) /
            gibbsMean J (fun _ => 0) (tree_pinFactor P s)) ≤
          (regionSum J Q / regionSum J univ) * 1 :=
        mul_le_mul_of_nonneg_left hf
          (div_pos (regionSum_pos J Q) (regionSum_pos J univ)).le
      _ = regionSum J Q / regionSum J univ := mul_one _

/--
The analytic claims for the explicit merged coupling.

Only unpinned sites need a mean identity: pinned sites are handled separately.
The other two claims express Griffiths comparison under merging and the
normalized partition-function comparison.
-/
private theorem tree_mergedCoupling_analytic
    (P : Finset V) (s : V) (hs : s ∈ P) :
    (∀ x, x ∉ P → plusOn J P x =
      regionPair (tree_mergedCoupling J P s) univ x s) ∧
    (∀ x y, regionPair J univ x y ≤
      regionPair (tree_mergedCoupling J P s) univ
        (if x ∈ P then s else x) (if y ∈ P then s else y)) ∧
    (∀ Q : Finset V, P ⊆ Q →
      regionSum (tree_mergedCoupling J P s) Q /
          regionSum (tree_mergedCoupling J P s) univ ≤
        regionSum J Q / regionSum J univ) := by
  classical
  obtain ⟨hpair, hratio⟩ :=
    tree_mergedCoupling_unpinned_analytic hJ hsymm hdiag P s hs
  have hmean (x : V) :
      plusOn J P x =
        regionPair (tree_mergedCoupling J P s) univ
          (if x ∈ P then s else x) s := by
    by_cases hx : x ∈ P
    · rw [tree_plusOn_of_mem J P x hx, if_pos hx, tree_regionPair_self]
      simp
    · simpa only [if_neg hx] using tree_mergedCoupling_mean J P s hs x hx
  refine ⟨?_, ?_, hratio⟩
  · intro x hx
    exact tree_mergedCoupling_mean J P s hs x hx
  · intro x y
    by_cases hxy : x = y
    · subst y
      simp [tree_regionPair_self]
    by_cases hx : x ∈ P
    · calc
        regionPair J univ x y ≤ plusOn J P y :=
          tree_regionPair_le_plusOn_of_mem J hJ P x y hx
        _ = regionPair (tree_mergedCoupling J P s) univ
            (if x ∈ P then s else x) (if y ∈ P then s else y) := by
          rw [hmean y, if_pos hx]
          exact regionPair_swap (tree_mergedCoupling J P s) univ
            (if y ∈ P then s else y) s
    by_cases hy : y ∈ P
    · calc
        regionPair J univ x y = regionPair J univ y x :=
          regionPair_swap J univ x y
        _ ≤ plusOn J P x :=
          tree_regionPair_le_plusOn_of_mem J hJ P y x hy
        _ = regionPair (tree_mergedCoupling J P s) univ
            (if x ∈ P then s else x) (if y ∈ P then s else y) := by
          rw [hmean x, if_pos hy]
    · simpa only [if_neg hx, if_neg hy] using hpair x y hx hy hxy

/--
The remaining analytic input: merge the spins of `P` at `s`.

The marked site associated with a pinned vertex is `s`, rather than the now-isolated
original vertex. The last inequality is the normalized partition-function comparison
for regions containing all of `P`. No cluster weights occur in this statement.
-/
private theorem tree_merge_pinning_comparison
    (P : Finset V) (s : V) (hs : s ∈ P) :
    ∃ K : V → V → ℝ,
      (∀ u v, 0 ≤ K u v) ∧
      (∀ u v, K u v = K v u) ∧
      (∀ v, K v v = 0) ∧
      (∀ u, u ∉ P → ∀ v, v ∉ P → J u v = K u v) ∧
      (∀ p, p ∈ P → p ≠ s → ∀ v, K p v = 0 ∧ K v p = 0) ∧
      (∀ x, plusOn J P x =
        regionPair K univ (if x ∈ P then s else x) s) ∧
      (∀ x y, regionPair J univ x y ≤
        regionPair K univ (if x ∈ P then s else x)
          (if y ∈ P then s else y)) ∧
      (∀ Q : Finset V, P ⊆ Q →
        regionSum K Q / regionSum K univ ≤
          regionSum J Q / regionSum J univ) := by
  classical
  let K := tree_mergedCoupling J P s
  obtain ⟨hmean, hmono, hratio⟩ :=
    tree_mergedCoupling_analytic hJ hsymm hdiag P s hs
  refine ⟨K, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    change 0 ≤ tree_mergedCoupling J P s u v
    unfold tree_mergedCoupling
    split_ifs <;>
      first
      | exact Finset.sum_nonneg (fun p _ => hJ _ _)
      | exact hJ _ _
      | exact le_rfl
  · intro u v
    have hsum (a : V) :
        (∑ p ∈ P, J p a) = ∑ p ∈ P, J a p := by
      apply Finset.sum_congr rfl
      intro p _
      exact hsymm p a
    by_cases hu : u ∈ P <;> by_cases hv : v ∈ P
    · simp [K, tree_mergedCoupling, hu, hv]
    · by_cases hus : u = s <;>
        simp [K, tree_mergedCoupling, hu, hv, hus, hs, hsum v]
    · by_cases hvs : v = s <;>
        simp [K, tree_mergedCoupling, hu, hv, hvs, hs, hsum u]
    · simpa [K, tree_mergedCoupling, hu, hv] using hsymm u v
  · intro v
    by_cases hv : v ∈ P <;>
      simp [K, tree_mergedCoupling, hv, hdiag v]
  · intro u hu v hv
    simp [K, tree_mergedCoupling, hu, hv]
  · intro p hp hps v
    constructor <;> simp [K, tree_mergedCoupling, hp, hps]
  · intro x
    by_cases hx : x ∈ P
    · rw [tree_plusOn_of_mem J P x hx, if_pos hx, tree_regionPair_self]
      simp
    · simpa only [if_neg hx] using hmean x hx
  · exact hmono
  · exact hratio

/-- The remaining hitting estimate, after removing empty sets and singletons. -/
private theorem sum_clusterLaw_meet_card_ge_two_le
    (P : Finset V) (hP : 2 ≤ P.card) (i j : V) :
    ∑ C with ¬ Disjoint C P, clusterLaw J i j C ≤
      plusOn J P i * plusOn J P j := by
  classical
  have hpos : 0 < P.card := by omega
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
  obtain ⟨K, hK, hsymmK, hdiagK, hoff, hisolated, hmean, hmono, hratio⟩ :=
    tree_merge_pinning_comparison hJ hsymm hdiag P s hs
  have hpin (x : V) (hx : x ∈ P) : plusOn J P x = 1 := by
    rw [hmean x, if_pos hx, tree_regionPair_self]
    simp
  have htotal :=
    tree_sum_hit_add_avoid (clusterLaw J i j) P
  rw [sum_clusterLaw hJ hsymm hdiag i j] at htotal
  have hhit_le :
      (∑ C with ¬ Disjoint C P, clusterLaw J i j C) ≤
        regionPair J univ i j := by
    have hn :
        0 ≤ ∑ C with Disjoint C P, clusterLaw J i j C :=
      Finset.sum_nonneg
        (fun C _ => clusterLaw_nonneg hJ hsymm hdiag i j C)
    linarith only [htotal, hn]
  by_cases hi : i ∈ P
  · rw [hpin i hi, one_mul]
    apply hhit_le.trans
    calc
      regionPair J univ i j ≤
          regionPair K univ s (if j ∈ P then s else j) := by
        simpa only [if_pos hi] using hmono i j
      _ = regionPair K univ (if j ∈ P then s else j) s :=
        regionPair_swap K univ s (if j ∈ P then s else j)
      _ = plusOn J P j := (hmean j).symm
  by_cases hj : j ∈ P
  · rw [hpin j hj, mul_one]
    apply hhit_le.trans
    calc
      regionPair J univ i j ≤
          regionPair K univ (if i ∈ P then s else i) s := by
        simpa only [if_pos hj] using hmono i j
      _ = plusOn J P i := (hmean i).symm
  have havoid_le :
      (∑ C with Disjoint C P, clusterLaw K i j C) ≤
        ∑ C with Disjoint C P, clusterLaw J i j C := by
    apply Finset.sum_le_sum
    intro C hC
    have hd : Disjoint C P := (Finset.mem_filter.mp hC).2
    have hPsub : P ⊆ Cᶜ := by
      intro p hp
      apply Finset.mem_compl.mpr
      intro hpC
      exact (Finset.disjoint_left.mp hd) hpC hp
    have hr := hratio Cᶜ hPsub
    have hw : pairClusterWeight J i j C = pairClusterWeight K i j C := by
      apply IsClusterWeight.congr
        (isClusterWeight_pair hJ hsymm hdiag i j)
        (isClusterWeight_pair hK hsymmK hdiagK i j)
      intro u hu v hv
      have huP : u ∉ P := fun hup =>
        (Finset.disjoint_left.mp hd) hu hup
      have hvP : v ∉ P := fun hvp =>
        (Finset.disjoint_left.mp hd) hv hvp
      rw [hoff u huP v hvP]
    have hposK :
        0 ≤ regionSum K Cᶜ / regionSum K univ :=
      (div_pos (regionSum_pos K Cᶜ) (regionSum_pos K univ)).le
    have hposJ :
        0 ≤ regionSum J Cᶜ / regionSum J univ :=
      (div_pos (regionSum_pos J Cᶜ) (regionSum_pos J univ)).le
    have hsq :
        (regionSum K Cᶜ / regionSum K univ) ^ 2 ≤
          (regionSum J Cᶜ / regionSum J univ) ^ 2 := by
      have hm := mul_nonneg (sub_nonneg.mpr hr) (add_nonneg hposJ hposK)
      nlinarith only [hm]
    unfold clusterLaw
    rw [← hw]
    apply mul_le_mul_of_nonneg_left hsq
    exact mul_nonneg (by positivity)
      ((isClusterWeight_pair hJ hsymm hdiag i j).nonneg C)
  have havoid_eq :
      (∑ C with Disjoint C P, clusterLaw K i j C) =
        ∑ C with Disjoint C ({s} : Finset V), clusterLaw K i j C := by
    simp only [Finset.sum_filter, Finset.disjoint_singleton_right]
    apply Finset.sum_congr rfl
    intro C _
    by_cases hd : Disjoint C P
    · have hsnot : s ∉ C := by
        intro hsC
        exact (Finset.disjoint_left.mp hd) hsC hs
      simp [hd, hsnot]
    · by_cases hsC : s ∈ C
      · simp [hd, hsC]
      · have hcommon : ∃ p, p ∈ C ∧ p ∈ P := by
          by_contra hn
          apply hd
          apply Finset.disjoint_left.mpr
          intro p hpC hpP
          exact hn ⟨p, hpC, hpP⟩
        obtain ⟨p, hpC, hpP⟩ := hcommon
        have hps : p ≠ s := by
          intro h
          subst p
          exact hsC hpC
        have hip : i ≠ p := by
          intro h
          apply hi
          simpa only [h] using hpP
        have hjp : j ≠ p := by
          intro h
          apply hj
          simpa only [h] using hpP
        have hz : clusterLaw K i j C = 0 :=
          tree_clusterLaw_isolated hK hsymmK hdiagK i j p
            (fun v => (hisolated p hpP hps v).1)
            (fun v => (hisolated p hpP hps v).2)
            hip hjp C hpC
        simp [hd, hsC, hz]
  have hmeanI : plusOn J P i = regionPair K univ i s := by
    simpa only [if_neg hi] using hmean i
  have hmeanJ : plusOn J P j = regionPair K univ j s := by
    simpa only [if_neg hj] using hmean j
  have hsplit :=
    tree_sum_hit_add_avoid (clusterLaw K i j) ({s} : Finset V)
  rw [sum_clusterLaw_meet_singleton_eq hK hsymmK hdiagK s i j,
    sum_clusterLaw hK hsymmK hdiagK i j] at hsplit
  rw [← havoid_eq, ← hmeanI, ← hmeanJ] at hsplit
  have hmonoij : regionPair J univ i j ≤ regionPair K univ i j := by
    simpa only [if_neg hi, if_neg hj] using hmono i j
  linarith only [htotal, havoid_le, hsplit, hmonoij]

private theorem sum_clusterLaw_meet_nonempty_le
    (P : Finset V) (hP : P.Nonempty) (i j : V) :
    ∑ C with ¬ Disjoint C P, clusterLaw J i j C ≤
      plusOn J P i * plusOn J P j := by
  classical
  by_cases hcard : 2 ≤ P.card
  · exact sum_clusterLaw_meet_card_ge_two_le hJ hsymm hdiag P hcard i j
  · have hone : P.card = 1 := by
      have hpos := Finset.card_pos.mpr hP
      omega
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hone
    simp only [plusOn_singleton_eq_regionPair]
    exact le_of_eq (sum_clusterLaw_meet_singleton_eq hJ hsymm hdiag p i j)

/-- The weight of the clusters that meet `P`. -/
theorem sum_clusterLaw_meet_le (P : Finset V) (i j : V) :
    ∑ C with ¬ Disjoint C P, clusterLaw J i j C ≤ plusOn J P i * plusOn J P j := by
  classical
  by_cases hP : P = ∅
  · subst P
    simp [plusOn_empty]
  · exact sum_clusterLaw_meet_nonempty_le hJ hsymm hdiag P
      (Finset.nonempty_iff_ne_empty.mpr hP) i j

private theorem clusterLaw_overlap_le_blocks
    {W : Type*} [Fintype W] [DecidableEq W]
    (block : V → W) (i j k l : V) :
    (∑ C, clusterLaw J i j C *
      ∑ D with ¬ Disjoint C D, clusterLaw J k l D) ≤
      ∑ w,
        min (regionPair J univ i j)
            (plusOn J {v | block v = w} i * plusOn J {v | block v = w} j) *
          min (regionPair J univ k l)
            (plusOn J {v | block v = w} k * plusOn J {v | block v = w} l) := by
  classical
  have hhit (a b : V) (P : Finset V) :
      0 ≤ (∑ C with ¬ Disjoint C P, clusterLaw J a b C) ∧
        (∑ C with ¬ Disjoint C P, clusterLaw J a b C) ≤
          min (regionPair J univ a b) (plusOn J P a * plusOn J P b) := by
    constructor
    · exact Finset.sum_nonneg
        (fun C _ => clusterLaw_nonneg hJ hsymm hdiag a b C)
    · apply le_min
      · calc
          (∑ C with ¬ Disjoint C P, clusterLaw J a b C) ≤
              ∑ C, clusterLaw J a b C := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _)
            intro C _ _
            exact clusterLaw_nonneg hJ hsymm hdiag a b C
          _ = regionPair J univ a b := sum_clusterLaw hJ hsymm hdiag a b
      · exact sum_clusterLaw_meet_le hJ hsymm hdiag P a b
  calc
    (∑ C, clusterLaw J i j C *
        ∑ D with ¬ Disjoint C D, clusterLaw J k l D) ≤
        ∑ w,
          (∑ C with ¬ Disjoint C ({v | block v = w} : Finset V),
            clusterLaw J i j C) *
            (∑ D with ¬ Disjoint D ({v | block v = w} : Finset V),
              clusterLaw J k l D) :=
      sum_meet_le_sum_block block (clusterLaw J i j) (clusterLaw J k l)
        (clusterLaw_nonneg hJ hsymm hdiag i j)
        (clusterLaw_nonneg hJ hsymm hdiag k l)
    _ ≤ ∑ w,
        min (regionPair J univ i j)
            (plusOn J {v | block v = w} i * plusOn J {v | block v = w} j) *
          min (regionPair J univ k l)
            (plusOn J {v | block v = w} k * plusOn J {v | block v = w} l) := by
      apply Finset.sum_le_sum
      intro w _
      have hi := hhit i j {v | block v = w}
      have hk := hhit k l {v | block v = w}
      exact mul_le_mul hi.2 hk.2 hk.1 (hi.1.trans hi.2)

/-- **The tree bound with blocks.** -/
theorem block_tree_bound {W : Type*} [Fintype W] [DecidableEq W] (block : V → W) (i j k l : V) :
    regionPair J univ i j * regionPair J univ k l + regionPair J univ i l * regionPair J univ k j
      - ∑ w, (min (regionPair J univ i j) (plusOn J {v | block v = w} i * plusOn J {v | block v = w} j)
            * min (regionPair J univ k l) (plusOn J {v | block v = w} k * plusOn J {v | block v = w} l)
          + min (regionPair J univ i l) (plusOn J {v | block v = w} i * plusOn J {v | block v = w} l)
            * min (regionPair J univ k j) (plusOn J {v | block v = w} k * plusOn J {v | block v = w} j))
      ≤ fourMean J i k j l - regionPair J univ i k * regionPair J univ j l := by
  classical
  have h₁ := fourMean_sub_ge hJ hsymm hdiag i j k l
  have h₂ := fourMean_sub_ge hJ hsymm hdiag i l k j
  have hb₁ := clusterLaw_overlap_le_blocks hJ hsymm hdiag block i j k l
  have hb₂ := clusterLaw_overlap_le_blocks hJ hsymm hdiag block i l k j
  have hf₁ : fourMean J i j k l = fourMean J i k j l := by
    unfold fourMean
    apply congrArg (fun F : (V → Bool) → ℝ => spinAvg F / regionSum J univ)
    funext σ
    ring
  have hf₂ : fourMean J i l k j = fourMean J i k j l := by
    unfold fourMean
    apply congrArg (fun F : (V → Bool) → ℝ => spinAvg F / regionSum J univ)
    funext σ
    ring
  rw [hf₁, regionPair_swap J univ j k] at h₁
  rw [hf₂, regionPair_swap J univ l j, regionPair_swap J univ l k] at h₂
  simp only [Finset.sum_add_distrib]
  linarith only [h₁, h₂, hb₁, hb₂]

end IsingMag
