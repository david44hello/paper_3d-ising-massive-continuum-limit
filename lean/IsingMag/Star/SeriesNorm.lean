-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Star.SetSeries

/-!
# Weighted norms of square-free series

For a weight `Ω ≥ 0` on finite sets, `weightedNorm Ω f = ∑ S, ‖f S‖ * Ω S`.

* Products: `weightedNorm_mul_le_of_disjoint` for three weights, `weightedNorm_mul_le_mul` and
  `weightedNorm_prod_one_add_le` for a submultiplicative weight.
* `TwoWeight.prod_bounds`: the product of the factors `1 + f i` minus `1`, and minus its linear part.
* `TwoWeight.step_bounds`: one step of the induction over the scales.
* `TwoWeight.quotient_bound`: the quotient by the part without the variables of `D`.
-/

@[expose] public section

open Finset

namespace IsingMag

namespace SetSeries

variable {A K : Type*} [Fintype A] [DecidableEq A] [NormedCommRing K]
variable {Ω Ω' Ω₁ Ω₂ Ω₃ : Finset A → ℝ}

omit [DecidableEq A] in
theorem weightedNorm_nonneg (hΩ : ∀ S, 0 ≤ Ω S) (f : SetSeries A K) : 0 ≤ weightedNorm Ω f := by
  unfold weightedNorm
  exact Finset.sum_nonneg fun S _ => mul_nonneg (norm_nonneg _) (hΩ S)

omit [DecidableEq A] in
theorem weightedNorm_mono (hΩ : ∀ S, 0 ≤ Ω S) {f g : SetSeries A K} (h : ∀ S, ‖f S‖ ≤ ‖g S‖) :
    weightedNorm Ω f ≤ weightedNorm Ω g := by
  unfold weightedNorm
  exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (h S) (hΩ S)

theorem weightedNorm_add_le (hΩ : ∀ S, 0 ≤ Ω S) (f g : SetSeries A K) :
    weightedNorm Ω (f + g) ≤ weightedNorm Ω f + weightedNorm Ω g := by
  unfold weightedNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S _
  calc
    ‖(f + g) S‖ * Ω S ≤ (‖f S‖ + ‖g S‖) * Ω S := by
      rw [add_apply]
      exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (hΩ S)
    _ = ‖f S‖ * Ω S + ‖g S‖ * Ω S := by ring

theorem weightedNorm_sub_le (hΩ : ∀ S, 0 ≤ Ω S) (f g : SetSeries A K) :
    weightedNorm Ω (f - g) ≤ weightedNorm Ω f + weightedNorm Ω g := by
  unfold weightedNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S _
  calc
    ‖(f - g) S‖ * Ω S ≤ (‖f S‖ + ‖g S‖) * Ω S := by
      rw [sub_apply]
      exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (hΩ S)
    _ = ‖f S‖ * Ω S + ‖g S‖ * Ω S := by ring

theorem weightedNorm_sum_le (hΩ : ∀ S, 0 ≤ Ω S) {ι : Type*} (s : Finset ι)
    (f : ι → SetSeries A K) :
    weightedNorm Ω (∑ i ∈ s, f i) ≤ ∑ i ∈ s, weightedNorm Ω (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [weightedNorm]
  | @insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using
        (weightedNorm_add_le hΩ (f i) (∑ j ∈ s, f j)).trans
          (add_le_add (le_refl (weightedNorm Ω (f i))) ih)

omit [DecidableEq A] in
/-- A series without constant term sees only the nonempty sets. -/
theorem weightedNorm_le_of_weight_le {c : ℝ} (h : ∀ S : Finset A, S.Nonempty → Ω S ≤ c * Ω' S)
    {f : SetSeries A K} (hf : f ∅ = 0) : weightedNorm Ω f ≤ c * weightedNorm Ω' f := by
  classical
  unfold weightedNorm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  by_cases hS : S = ∅
  · simp [hS, hf]
  · calc
      ‖f S‖ * Ω S ≤ ‖f S‖ * (c * Ω' S) :=
        mul_le_mul_of_nonneg_left
          (h S (Finset.nonempty_iff_ne_empty.mpr hS)) (norm_nonneg _)
      _ = c * (‖f S‖ * Ω' S) := by ring

private theorem subset_union_sdiff_eq {S T : Finset A} (hTS : T ⊆ S) :
    T ∪ (S \ T) = S := by
  ext a
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · intro ha
    rcases ha with ha | ⟨ha, _⟩
    · exact hTS ha
    · exact ha
  · intro ha
    by_cases ht : a ∈ T
    · exact Or.inl ht
    · exact Or.inr ⟨ha, ht⟩

private theorem right_sdiff_disjoint (S T : Finset A) :
    Disjoint T (S \ T) := by
  apply Finset.disjoint_left.mpr
  intro a haT haDiff
  exact (Finset.mem_sdiff.mp haDiff).2 haT

/-- Nonnegative convolution sums are bounded by the sum over all pairs. -/
private theorem sum_convolution_le (F G : Finset A → ℝ)
    (hF : ∀ S, 0 ≤ F S) (hG : ∀ S, 0 ≤ G S) :
    (∑ S : Finset A, ∑ T ∈ S.powerset, F T * G (S \ T)) ≤
      (∑ T : Finset A, F T) * ∑ U : Finset A, G U := by
  classical
  have hfilter (S : Finset A) :
      (∑ T ∈ S.powerset, F T * G (S \ T)) =
        ∑ T : Finset A, if T ⊆ S then F T * G (S \ T) else 0 := by
    calc
      (∑ T ∈ S.powerset, F T * G (S \ T)) =
          ∑ T ∈ S.powerset, if T ⊆ S then F T * G (S \ T) else 0 := by
        apply Finset.sum_congr rfl
        intro T hT
        rw [if_pos (Finset.mem_powerset.mp hT)]
      _ = ∑ T : Finset A, if T ⊆ S then F T * G (S \ T) else 0 := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro T _ hT
        exact if_neg (fun hTS => hT (Finset.mem_powerset.mpr hTS))
  have hinner (T : Finset A) :
      (∑ S : Finset A, if T ⊆ S then F T * G (S \ T) else 0) ≤
        F T * ∑ U : Finset A, G U := by
    calc
      (∑ S : Finset A, if T ⊆ S then F T * G (S \ T) else 0) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset A => T ⊆ S),
            F T * G (S \ T) := by
        rw [Finset.sum_filter]
      _ = ∑ U ∈ Finset.univ.filter (fun U : Finset A => Disjoint T U),
            F T * G U := by
        apply Finset.sum_bij (fun S _ => S \ T)
        · intro S hS
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, right_sdiff_disjoint S T⟩
        · intro S hS S' hS' hEq
          have hTS : T ⊆ S := (Finset.mem_filter.mp hS).2
          have hTS' : T ⊆ S' := (Finset.mem_filter.mp hS').2
          calc
            S = T ∪ (S \ T) := (subset_union_sdiff_eq hTS).symm
            _ = T ∪ (S' \ T) := by rw [hEq]
            _ = S' := subset_union_sdiff_eq hTS'
        · intro U hU
          have hd : Disjoint T U := (Finset.mem_filter.mp hU).2
          refine ⟨T ∪ U, ?_, ?_⟩
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Finset.subset_union_left⟩
          · ext a
            simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨ha, hnot⟩
              exact ha.resolve_left hnot
            · intro ha
              exact ⟨Or.inr ha, fun hat => (Finset.disjoint_left.mp hd) hat ha⟩
        · intro S _
          rfl
      _ ≤ ∑ U : Finset A, F T * G U := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro U _ _
        exact mul_nonneg (hF T) (hG U)
      _ = F T * ∑ U : Finset A, G U := by
        rw [Finset.mul_sum]
  calc
    (∑ S : Finset A, ∑ T ∈ S.powerset, F T * G (S \ T)) =
        ∑ S : Finset A, ∑ T : Finset A,
          if T ⊆ S then F T * G (S \ T) else 0 := by
      apply Finset.sum_congr rfl
      intro S _
      exact hfilter S
    _ = ∑ T : Finset A, ∑ S : Finset A,
          if T ⊆ S then F T * G (S \ T) else 0 := by
      rw [Finset.sum_comm]
    _ ≤ ∑ T : Finset A, F T * ∑ U : Finset A, G U := by
      apply Finset.sum_le_sum
      intro T _
      exact hinner T
    _ = (∑ T : Finset A, F T) * ∑ U : Finset A, G U := by
      rw [Finset.sum_mul]

private theorem mul_coefficient_weight_le (f g : SetSeries A K) (S : Finset A)
    {w : ℝ} (hw : 0 ≤ w) :
    ‖(f * g) S‖ * w ≤
      ∑ T ∈ S.powerset, (‖f T‖ * ‖g (S \ T)‖) * w := by
  calc
    ‖(f * g) S‖ * w ≤
        (∑ T ∈ S.powerset, ‖f T * g (S \ T)‖) * w := by
      apply mul_le_mul_of_nonneg_right _ hw
      rw [mul_apply]
      exact norm_sum_le _ _
    _ ≤ (∑ T ∈ S.powerset, ‖f T‖ * ‖g (S \ T)‖) * w := by
      apply mul_le_mul_of_nonneg_right _ hw
      exact Finset.sum_le_sum fun T _ => norm_mul_le _ _
    _ = ∑ T ∈ S.powerset, (‖f T‖ * ‖g (S \ T)‖) * w := by
      rw [Finset.sum_mul]

/-- The product of two series without constant term. -/
theorem weightedNorm_mul_le_of_disjoint {B : ℝ} (hB : 0 ≤ B) (h₁ : ∀ S, 0 ≤ Ω₁ S)
    (h₂ : ∀ S, 0 ≤ Ω₂ S)
    (h : ∀ S T : Finset A, S.Nonempty → T.Nonempty → Disjoint S T →
      Ω₃ (S ∪ T) ≤ B * (Ω₁ S * Ω₂ T))
    {f g : SetSeries A K} (hf : f ∅ = 0) (hg : g ∅ = 0) :
    weightedNorm Ω₃ (f * g) ≤ B * (weightedNorm Ω₁ f * weightedNorm Ω₂ g) := by
  have hpoint (S : Finset A) :
      ‖(f * g) S‖ * Ω₃ S ≤
        B * ∑ T ∈ S.powerset, (‖f T‖ * Ω₁ T) * (‖g (S \ T)‖ * Ω₂ (S \ T)) := by
    by_cases hS : 0 ≤ Ω₃ S
    · calc
        ‖(f * g) S‖ * Ω₃ S ≤
            ∑ T ∈ S.powerset, (‖f T‖ * ‖g (S \ T)‖) * Ω₃ S :=
          mul_coefficient_weight_le f g S hS
        _ ≤ ∑ T ∈ S.powerset,
              B * ((‖f T‖ * Ω₁ T) * (‖g (S \ T)‖ * Ω₂ (S \ T))) := by
          apply Finset.sum_le_sum
          intro T hT
          by_cases ht : T = ∅
          · simp [ht, hf]
          by_cases hu : S \ T = ∅
          · simp [hu, hg]
          have hw : Ω₃ S ≤ B * (Ω₁ T * Ω₂ (S \ T)) := by
            simpa only [subset_union_sdiff_eq (Finset.mem_powerset.mp hT)] using
              h T (S \ T) (Finset.nonempty_iff_ne_empty.mpr ht)
                (Finset.nonempty_iff_ne_empty.mpr hu) (right_sdiff_disjoint S T)
          calc
            (‖f T‖ * ‖g (S \ T)‖) * Ω₃ S ≤
                (‖f T‖ * ‖g (S \ T)‖) * (B * (Ω₁ T * Ω₂ (S \ T))) :=
              mul_le_mul_of_nonneg_left hw
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = B * ((‖f T‖ * Ω₁ T) * (‖g (S \ T)‖ * Ω₂ (S \ T))) := by ring
        _ = B * ∑ T ∈ S.powerset,
              (‖f T‖ * Ω₁ T) * (‖g (S \ T)‖ * Ω₂ (S \ T)) := by
          rw [Finset.mul_sum]
    · apply le_trans
        (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (le_of_not_ge hS))
      apply mul_nonneg hB
      exact Finset.sum_nonneg fun T _ =>
        mul_nonneg (mul_nonneg (norm_nonneg _) (h₁ T))
          (mul_nonneg (norm_nonneg _) (h₂ (S \ T)))
  calc
    weightedNorm Ω₃ (f * g) ≤
        ∑ S : Finset A, B * ∑ T ∈ S.powerset,
          (‖f T‖ * Ω₁ T) * (‖g (S \ T)‖ * Ω₂ (S \ T)) := by
      unfold weightedNorm
      exact Finset.sum_le_sum fun S _ => hpoint S
    _ = B * (∑ S : Finset A, ∑ T ∈ S.powerset,
          (‖f T‖ * Ω₁ T) * (‖g (S \ T)‖ * Ω₂ (S \ T))) := by
      rw [Finset.mul_sum]
    _ ≤ B * (weightedNorm Ω₁ f * weightedNorm Ω₂ g) := by
      simpa only [weightedNorm] using
        mul_le_mul_of_nonneg_left
          (sum_convolution_le (fun T => ‖f T‖ * Ω₁ T) (fun U => ‖g U‖ * Ω₂ U)
            (fun T => mul_nonneg (norm_nonneg _) (h₁ T))
            (fun U => mul_nonneg (norm_nonneg _) (h₂ U))) hB

/-- A submultiplicative weight. -/
theorem weightedNorm_mul_le_mul (hΩ : ∀ S, 0 ≤ Ω S)
    (h : ∀ S T : Finset A, Disjoint S T → Ω (S ∪ T) ≤ Ω S * Ω T) (f g : SetSeries A K) :
    weightedNorm Ω (f * g) ≤ weightedNorm Ω f * weightedNorm Ω g := by
  calc
    weightedNorm Ω (f * g) ≤
        ∑ S : Finset A, ∑ T ∈ S.powerset,
          (‖f T‖ * Ω T) * (‖g (S \ T)‖ * Ω (S \ T)) := by
      unfold weightedNorm
      apply Finset.sum_le_sum
      intro S _
      calc
        ‖(f * g) S‖ * Ω S ≤
            ∑ T ∈ S.powerset, (‖f T‖ * ‖g (S \ T)‖) * Ω S :=
          mul_coefficient_weight_le f g S (hΩ S)
        _ ≤ ∑ T ∈ S.powerset,
              (‖f T‖ * Ω T) * (‖g (S \ T)‖ * Ω (S \ T)) := by
          apply Finset.sum_le_sum
          intro T hT
          have hw : Ω S ≤ Ω T * Ω (S \ T) := by
            simpa only [subset_union_sdiff_eq (Finset.mem_powerset.mp hT)] using
              h T (S \ T) (right_sdiff_disjoint S T)
          calc
            (‖f T‖ * ‖g (S \ T)‖) * Ω S ≤
                (‖f T‖ * ‖g (S \ T)‖) * (Ω T * Ω (S \ T)) :=
              mul_le_mul_of_nonneg_left hw
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = (‖f T‖ * Ω T) * (‖g (S \ T)‖ * Ω (S \ T)) := by ring
    _ ≤ weightedNorm Ω f * weightedNorm Ω g := by
      simpa only [weightedNorm] using
        sum_convolution_le (fun T => ‖f T‖ * Ω T) (fun U => ‖g U‖ * Ω U)
          (fun T => mul_nonneg (norm_nonneg _) (hΩ T))
          (fun U => mul_nonneg (norm_nonneg _) (hΩ U))

private theorem weightedNorm_one_aux [NormOneClass K] :
    weightedNorm Ω (1 : SetSeries A K) = Ω ∅ := by
  classical
  calc
    weightedNorm Ω (1 : SetSeries A K) =
        ‖(1 : SetSeries A K) ∅‖ * Ω ∅ := by
      unfold weightedNorm
      apply Finset.sum_eq_single ∅
      · intro S _ hS
        simp [one_apply, hS]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    _ = Ω ∅ := by simp

theorem weightedNorm_prod_one_add_le [NormOneClass K] (hΩ : ∀ S, 0 ≤ Ω S) (hone : Ω ∅ = 1)
    (h : ∀ S T : Finset A, Disjoint S T → Ω (S ∪ T) ≤ Ω S * Ω T) {ι : Type*} (s : Finset ι)
    (g : ι → SetSeries A K) :
    weightedNorm Ω (∏ i ∈ s, (1 + g i)) ≤ Real.exp (∑ i ∈ s, weightedNorm Ω (g i)) := by
  classical
  have honeNorm : weightedNorm Ω (1 : SetSeries A K) = 1 := by
    rw [weightedNorm_one_aux, hone]
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.prod_empty, Finset.sum_empty, Real.exp_zero, honeNorm] using
        (le_refl (1 : ℝ))
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Real.exp_add]
      have hfactor :
          weightedNorm Ω (1 + g i) ≤ Real.exp (weightedNorm Ω (g i)) := by
        calc
          weightedNorm Ω (1 + g i) ≤
              weightedNorm Ω (1 : SetSeries A K) + weightedNorm Ω (g i) :=
            weightedNorm_add_le hΩ _ _
          _ = weightedNorm Ω (g i) + 1 := by rw [honeNorm, add_comm]
          _ ≤ Real.exp (weightedNorm Ω (g i)) := Real.add_one_le_exp _
      exact (weightedNorm_mul_le_mul hΩ h _ _).trans
        (mul_le_mul hfactor ih (weightedNorm_nonneg hΩ _)
          (le_of_lt (Real.exp_pos _)))

namespace TwoWeight

variable {B : ℝ}

theorem norm_le (h : TwoWeight Ω Ω' B) {f : SetSeries A K} (hf : f ∅ = 0) :
    weightedNorm Ω f ≤ B * weightedNorm Ω' f := by
  exact weightedNorm_le_of_weight_le h.le hf

theorem norm_mul_le' (h : TwoWeight Ω Ω' B) {f g : SetSeries A K} (hf : f ∅ = 0) (hg : g ∅ = 0) :
    weightedNorm Ω' (f * g) ≤ B * (weightedNorm Ω f * weightedNorm Ω g) := by
  exact weightedNorm_mul_le_of_disjoint (le_trans zero_le_one h.one_le)
    h.nonneg h.nonneg h.mul_le hf hg

theorem norm_mul_le (h : TwoWeight Ω Ω' B) {f g : SetSeries A K} (hf : f ∅ = 0) (hg : g ∅ = 0) :
    weightedNorm Ω (f * g) ≤ B ^ 2 * (weightedNorm Ω f * weightedNorm Ω g) := by
  calc
    weightedNorm Ω (f * g) ≤ B * weightedNorm Ω' (f * g) :=
      h.norm_le (by rw [mul_empty, hf, zero_mul])
    _ ≤ B * (B * (weightedNorm Ω f * weightedNorm Ω g)) :=
      mul_le_mul_of_nonneg_left (h.norm_mul_le' hf hg)
        (le_trans zero_le_one h.one_le)
    _ = B ^ 2 * (weightedNorm Ω f * weightedNorm Ω g) := by ring

private theorem prod_one_add_empty_aux {ι : Type*} (s : Finset ι)
    (f : ι → SetSeries A K) (hf : ∀ i ∈ s, f i ∅ = 0) :
    (∏ i ∈ s, (1 + f i)) ∅ = 1 := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
      intro hf
      simp
  | @insert i s hi ih =>
      intro hf
      rw [Finset.prod_insert hi, mul_empty, add_apply, one_empty,
        hf i (Finset.mem_insert_self i s), add_zero, one_mul]
      exact ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- The product of the factors `1 + f i`, without the constant term and without the linear part. -/
theorem prod_bounds (h : TwoWeight Ω Ω' B) {ι : Type*} (s : Finset ι) (f : ι → SetSeries A K)
    (hf : ∀ i ∈ s, f i ∅ = 0) (hx : 8 * B ^ 2 * ∑ i ∈ s, weightedNorm Ω (f i) ≤ 1) :
    weightedNorm Ω (∏ i ∈ s, (1 + f i) - 1) ≤ 2 * ∑ i ∈ s, weightedNorm Ω (f i) ∧
      weightedNorm Ω' (∏ i ∈ s, (1 + f i) - 1 - ∑ i ∈ s, f i)
        ≤ B * (∑ i ∈ s, weightedNorm Ω (f i)) ^ 2 := by
  classical
  have hB0 : 0 ≤ B := le_trans zero_le_one h.one_le
  revert hf hx
  induction s using Finset.induction_on with
  | empty =>
      intro hf hx
      simp [weightedNorm]
  | @insert i s hi ih =>
      intro hf hx
      let x : ℝ := ∑ j ∈ s, weightedNorm Ω (f j)
      let y : ℝ := weightedNorm Ω (f i)
      let X : SetSeries A K := ∏ j ∈ s, (1 + f j) - 1
      have hx0 : 0 ≤ x := by
        exact Finset.sum_nonneg fun j _ => weightedNorm_nonneg h.nonneg (f j)
      have hy0 : 0 ≤ y := weightedNorm_nonneg h.nonneg (f i)
      have hfi : f i ∅ = 0 := hf i (Finset.mem_insert_self i s)
      have hfs : ∀ j ∈ s, f j ∅ = 0 :=
        fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hxins : 8 * B ^ 2 * (y + x) ≤ 1 := by
        simpa only [Finset.sum_insert hi] using hx
      have hxs : 8 * B ^ 2 * x ≤ 1 := by
        nlinarith only [hxins, mul_nonneg (sq_nonneg B) hy0]
      obtain ⟨hX, hY⟩ := ih hfs hxs
      change weightedNorm Ω X ≤ 2 * x at hX
      change weightedNorm Ω' (X - ∑ j ∈ s, f j) ≤ B * x ^ 2 at hY
      have hX0 : X ∅ = 0 := by
        dsimp only [X]
        rw [sub_apply, prod_one_add_empty_aux s f hfs, one_empty, sub_self]
      have hcross :
          weightedNorm Ω (X * f i) ≤ B ^ 2 * ((2 * x) * y) := by
        calc
          weightedNorm Ω (X * f i) ≤
              B ^ 2 * (weightedNorm Ω X * weightedNorm Ω (f i)) :=
            h.norm_mul_le hX0 hfi
          _ ≤ B ^ 2 * ((2 * x) * y) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hX hy0) (sq_nonneg B)
      have hcross_small : B ^ 2 * ((2 * x) * y) ≤ y := by
        have ht := mul_le_mul_of_nonneg_right hxs hy0
        nlinarith only [ht, hy0]
      have hfirst :
          weightedNorm Ω ((X + f i) + X * f i) ≤ 2 * (y + x) := by
        calc
          weightedNorm Ω ((X + f i) + X * f i) ≤
              weightedNorm Ω (X + f i) + weightedNorm Ω (X * f i) :=
            weightedNorm_add_le h.nonneg _ _
          _ ≤ (2 * x + y) + y :=
            add_le_add
              ((weightedNorm_add_le h.nonneg X (f i)).trans
                (add_le_add hX (le_refl y)))
              (hcross.trans hcross_small)
          _ = 2 * (y + x) := by ring
      have hcross' :
          weightedNorm Ω' (X * f i) ≤ B * ((2 * x) * y) := by
        calc
          weightedNorm Ω' (X * f i) ≤
              B * (weightedNorm Ω X * weightedNorm Ω (f i)) :=
            h.norm_mul_le' hX0 hfi
          _ ≤ B * ((2 * x) * y) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hX hy0) hB0
      have hsecond :
          weightedNorm Ω' ((X - ∑ j ∈ s, f j) + X * f i) ≤ B * (y + x) ^ 2 := by
        calc
          weightedNorm Ω' ((X - ∑ j ∈ s, f j) + X * f i) ≤
              weightedNorm Ω' (X - ∑ j ∈ s, f j) + weightedNorm Ω' (X * f i) :=
            weightedNorm_add_le h.nonneg' _ _
          _ ≤ B * x ^ 2 + B * ((2 * x) * y) := add_le_add hY hcross'
          _ ≤ B * (y + x) ^ 2 := by
            nlinarith only [mul_nonneg hB0 (sq_nonneg y)]
      have hnew :
          (1 + f i) * (∏ j ∈ s, (1 + f j)) - 1 = (X + f i) + X * f i := by
        dsimp only [X]
        ring
      have hrem :
          (1 + f i) * (∏ j ∈ s, (1 + f j)) - 1 - (f i + ∑ j ∈ s, f j) =
            (X - ∑ j ∈ s, f j) + X * f i := by
        dsimp only [X]
        ring
      constructor
      · simpa only [Finset.prod_insert hi, Finset.sum_insert hi, hnew] using hfirst
      · simpa only [Finset.prod_insert hi, Finset.sum_insert hi, hrem] using hsecond

/-- One step of the induction: `E` is the average over the spins of a cell, `E₀` the full average. -/
theorem step_bounds (h : TwoWeight Ω Ω' B) {ι : Type*} (s : Finset ι) (f : ι → SetSeries A K)
    (hf : ∀ i ∈ s, f i ∅ = 0) (hx : 8 * B ^ 2 * ∑ i ∈ s, weightedNorm Ω (f i) ≤ 1)
    (E E₀ : SetSeries A K →+ SetSeries A K) (hE : ∀ g S, ‖E g S‖ ≤ ‖g S‖)
    (hE₀ : ∀ g S, ‖E₀ g S‖ ≤ ‖g S‖) (hzero : E₀ (∑ i ∈ s, f i) = 0) {u : SetSeries A K}
    (hu : u ∅ = 0)
    (hstep : (1 + u) * (1 + E₀ (∏ i ∈ s, (1 + f i) - 1)) = 1 + E (∏ i ∈ s, (1 + f i) - 1)) :
    weightedNorm Ω u ≤ 5 * ∑ i ∈ s, weightedNorm Ω (f i) ∧
      weightedNorm Ω' (u - E (∑ i ∈ s, f i))
        ≤ 3 * B * (∑ i ∈ s, weightedNorm Ω (f i)) ^ 2 := by
  classical
  let x : ℝ := ∑ i ∈ s, weightedNorm Ω (f i)
  let X : SetSeries A K := ∏ i ∈ s, (1 + f i) - 1
  let L : SetSeries A K := ∑ i ∈ s, f i
  let Y : SetSeries A K := X - L
  let y : SetSeries A K := E₀ X
  have hB0 : 0 ≤ B := le_trans zero_le_one h.one_le
  have hx0 : 0 ≤ x := by
    exact Finset.sum_nonneg fun i _ => weightedNorm_nonneg h.nonneg (f i)
  have hx' : 8 * B ^ 2 * x ≤ 1 := hx
  have hprod := h.prod_bounds s f hf hx
  change weightedNorm Ω X ≤ 2 * x ∧ weightedNorm Ω' Y ≤ B * x ^ 2 at hprod
  have hX0 : X ∅ = 0 := by
    dsimp only [X]
    rw [sub_apply, prod_one_add_empty_aux s f hf, one_empty, sub_self]
  have hy0 : y ∅ = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm
    · calc
        ‖y ∅‖ ≤ ‖X ∅‖ := hE₀ X ∅
        _ = 0 := by rw [hX0, norm_zero]
    · exact norm_nonneg _
  have hyEq : y = E₀ Y := by
    change E₀ X = E₀ (X - L)
    rw [map_sub E₀ X L, show E₀ L = 0 from hzero, sub_zero]
  have hybound : weightedNorm Ω' y ≤ B * x ^ 2 := by
    rw [hyEq]
    exact (weightedNorm_mono h.nonneg' (hE₀ Y)).trans hprod.2
  have hyN : weightedNorm Ω y ≤ B ^ 2 * x ^ 2 := by
    calc
      weightedNorm Ω y ≤ B * weightedNorm Ω' y := h.norm_le hy0
      _ ≤ B * (B * x ^ 2) := mul_le_mul_of_nonneg_left hybound hB0
      _ = B ^ 2 * x ^ 2 := by ring
  have hyNx : weightedNorm Ω y ≤ x / 8 := by
    have ht := mul_le_mul_of_nonneg_right hx' hx0
    nlinarith only [hyN, ht]
  have hEX : weightedNorm Ω (E X) ≤ 2 * x :=
    (weightedNorm_mono h.nonneg (hE X)).trans hprod.1
  have hEY : weightedNorm Ω' (E Y) ≤ B * x ^ 2 :=
    (weightedNorm_mono h.nonneg' (hE Y)).trans hprod.2
  have ht0 : 0 ≤ 8 * B ^ 2 * x :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg B)) hx0
  have hsquare :
      (8 * B ^ 2 * x) * (8 * B ^ 2 * x) ≤ (1 : ℝ) * 1 :=
    mul_le_mul hx' hx' ht0 (by norm_num)
  have hsmall : B ^ 4 * x ^ 2 ≤ 1 / 64 := by
    nlinarith only [hsquare]
  have hsmallu :
      B ^ 4 * x ^ 2 * weightedNorm Ω u ≤ (1 / 64) * weightedNorm Ω u :=
    mul_le_mul_of_nonneg_right hsmall (weightedNorm_nonneg h.nonneg u)
  have hUy :
      weightedNorm Ω (u * y) ≤ B ^ 4 * x ^ 2 * weightedNorm Ω u := by
    calc
      weightedNorm Ω (u * y) ≤
          B ^ 2 * (weightedNorm Ω u * weightedNorm Ω y) :=
        h.norm_mul_le hu hy0
      _ ≤ B ^ 2 * (weightedNorm Ω u * (B ^ 2 * x ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hyN (weightedNorm_nonneg h.nonneg u))
          (sq_nonneg B)
      _ = B ^ 4 * x ^ 2 * weightedNorm Ω u := by ring
  have hstep' : (1 + u) * (1 + y) = 1 + E X := hstep
  have hrel : u = E X - y - u * y := by
    linear_combination hstep'
  have huineq :
      weightedNorm Ω u ≤ 2 * x + x / 8 + (1 / 64) * weightedNorm Ω u := by
    calc
      weightedNorm Ω u = weightedNorm Ω (E X - y - u * y) :=
        congrArg (weightedNorm Ω) hrel
      _ ≤ weightedNorm Ω (E X - y) + weightedNorm Ω (u * y) :=
        weightedNorm_sub_le h.nonneg _ _
      _ ≤ (weightedNorm Ω (E X) + weightedNorm Ω y) + weightedNorm Ω (u * y) :=
        add_le_add (weightedNorm_sub_le h.nonneg _ _) (le_refl _)
      _ ≤ 2 * x + x / 8 + (1 / 64) * weightedNorm Ω u :=
        add_le_add (add_le_add hEX hyNx) (hUy.trans hsmallu)
  have huBound : weightedNorm Ω u ≤ 5 * x := by
    linarith only [huineq, hx0]
  have hsecondRel : u - E L = E Y - y - u * y := by
    have hEYeq : E Y = E X - E L := by
      dsimp only [Y]
      exact map_sub E X L
    rw [hEYeq]
    linear_combination hrel
  have hsmall5 : 5 * B ^ 2 * x ≤ 1 := by
    nlinarith only [hx']
  have hUy' : weightedNorm Ω' (u * y) ≤ B * x ^ 2 := by
    calc
      weightedNorm Ω' (u * y) ≤ B * (weightedNorm Ω u * weightedNorm Ω y) :=
        h.norm_mul_le' hu hy0
      _ ≤ B * ((5 * x) * (B ^ 2 * x ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul huBound hyN (weightedNorm_nonneg h.nonneg y)
            (mul_nonneg (by norm_num) hx0)) hB0
      _ = (5 * B ^ 2 * x) * (B * x ^ 2) := by ring
      _ ≤ 1 * (B * x ^ 2) :=
        mul_le_mul_of_nonneg_right hsmall5 (mul_nonneg hB0 (sq_nonneg x))
      _ = B * x ^ 2 := one_mul _
  constructor
  · exact huBound
  · calc
      weightedNorm Ω' (u - E (∑ i ∈ s, f i)) =
          weightedNorm Ω' (E Y - y - u * y) :=
        congrArg (weightedNorm Ω') hsecondRel
      _ ≤ weightedNorm Ω' (E Y - y) + weightedNorm Ω' (u * y) :=
        weightedNorm_sub_le h.nonneg' _ _
      _ ≤ (weightedNorm Ω' (E Y) + weightedNorm Ω' y) + weightedNorm Ω' (u * y) :=
        add_le_add (weightedNorm_sub_le h.nonneg' _ _) (le_refl _)
      _ ≤ (B * x ^ 2 + B * x ^ 2) + B * x ^ 2 :=
        add_le_add (add_le_add hEY hybound) hUy'
      _ = 3 * B * (∑ i ∈ s, weightedNorm Ω (f i)) ^ 2 := by
        change (B * x ^ 2 + B * x ^ 2) + B * x ^ 2 = 3 * B * x ^ 2
        ring

/-- The quotient of `1 + y` by its part without the variables of `D`. -/
theorem quotient_bound (h : TwoWeight Ω Ω' B) (D : Finset A) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : 8 * B ^ 2 * x ≤ 1) {y g : SetSeries A K} (hy0 : y ∅ = 0) (hg0 : g ∅ = 0)
    (hy : weightedNorm Ω' y ≤ B * x ^ 2)
    (hg : g * (1 + awayFrom D y) = y - awayFrom D y) :
    weightedNorm Ω' g ≤ 2 * B * x ^ 2 := by
  have hB0 : 0 ≤ B := le_trans zero_le_one h.one_le
  have hyAway0 : awayFrom D y ∅ = 0 := by
    simp [awayFrom_apply, hy0]
  have hyAway : weightedNorm Ω' (awayFrom D y) ≤ weightedNorm Ω' y := by
    apply weightedNorm_mono h.nonneg'
    intro S
    rw [awayFrom_apply]
    split_ifs
    · exact le_rfl
    · simpa only [norm_zero] using norm_nonneg (y S)
  have hyDiff : weightedNorm Ω' (y - awayFrom D y) ≤ weightedNorm Ω' y := by
    apply weightedNorm_mono h.nonneg'
    intro S
    rw [sub_apply, awayFrom_apply]
    split_ifs
    · simpa only [sub_self, norm_zero] using norm_nonneg (y S)
    · simpa only [sub_zero] using (le_rfl : ‖y S‖ ≤ ‖y S‖)
  have hAwayN : weightedNorm Ω (awayFrom D y) ≤ B * (B * x ^ 2) :=
    (h.norm_le hyAway0).trans
      (mul_le_mul_of_nonneg_left (hyAway.trans hy) hB0)
  have hprod :
      weightedNorm Ω g * weightedNorm Ω (awayFrom D y) ≤
        (B * weightedNorm Ω' g) * (B * (B * x ^ 2)) :=
    mul_le_mul (h.norm_le hg0) hAwayN
      (weightedNorm_nonneg h.nonneg (awayFrom D y))
      (mul_nonneg hB0 (weightedNorm_nonneg h.nonneg' g))
  have hrel : g = (y - awayFrom D y) - g * awayFrom D y := by
    apply (eq_sub_iff_add_eq).2
    simpa only [mul_add, mul_one] using hg
  have hineq :
      weightedNorm Ω' g ≤
        B * x ^ 2 + B * ((B * weightedNorm Ω' g) * (B * (B * x ^ 2))) := by
    calc
      weightedNorm Ω' g =
          weightedNorm Ω' ((y - awayFrom D y) - g * awayFrom D y) :=
        congrArg (weightedNorm Ω') hrel
      _ ≤ weightedNorm Ω' (y - awayFrom D y) +
          weightedNorm Ω' (g * awayFrom D y) :=
        weightedNorm_sub_le h.nonneg' _ _
      _ ≤ B * x ^ 2 +
          B * (weightedNorm Ω g * weightedNorm Ω (awayFrom D y)) :=
        add_le_add (hyDiff.trans hy) (h.norm_mul_le' hg0 hyAway0)
      _ ≤ B * x ^ 2 +
          B * ((B * weightedNorm Ω' g) * (B * (B * x ^ 2))) :=
        add_le_add (le_refl (B * x ^ 2))
          (mul_le_mul_of_nonneg_left hprod hB0)
  have ht0 : 0 ≤ 8 * B ^ 2 * x :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg B)) hx0
  have hsquare :
      (8 * B ^ 2 * x) * (8 * B ^ 2 * x) ≤ (1 : ℝ) * 1 :=
    mul_le_mul hx hx ht0 (by norm_num)
  have hsmall : 64 * (B ^ 4 * x ^ 2) ≤ 1 := by
    nlinarith only [hsquare]
  have hsmallg :
      64 * (B ^ 4 * x ^ 2) * weightedNorm Ω' g ≤ weightedNorm Ω' g := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hsmall (weightedNorm_nonneg h.nonneg' g)
  nlinarith only [hineq, hsmallg, mul_nonneg hB0 (sq_nonneg x)]

end TwoWeight

end SetSeries

end IsingMag
