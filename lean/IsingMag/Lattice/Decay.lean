-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.ShellBound
public import IsingMag.Lattice.Response
public import IsingMag.Lattice.Patches

/-!
# Iteration of the contraction

* `stateRange_signedAgree_le`: such a bound for the indicator of a constant assignment.
* `abs_mean_agree_sub_le`: the correlation of two constant assignments against a range.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β ε K : ℝ}

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (hA : AvgBounds β ε K)

include hβ hplus

/-- The indicator of a constant assignment with the sign that makes it increasing. -/
noncomputable def signedAgree (U : Finset Site) (e : Bool) (σ : Site → Bool) : ℝ :=
  (if e then 1 else -1) * agreeOn U (fun _ => e) σ

omit hβ hplus in
theorem signedAgree_mono (U : Finset Site) (e : Bool) : Monotone (signedAgree U e) := by
  intro σ τ h
  cases e with
  | true => simpa [signedAgree] using agreeOn_true_mono (U : Set Site) h
  | false => simpa [signedAgree] using agreeOn_false_anti (U : Set Site) h

omit hβ hplus in
theorem dependsOn_signedAgree (U : Finset Site) (e : Bool) :
    DependsOn (signedAgree U e) (U : Set Site) := by
  intro σ τ h
  have h1 : (∀ x ∈ (U : Set Site), σ x = e) ↔ ∀ x ∈ (U : Set Site), τ x = e :=
    forall₂_congr fun x hx => by rw [h x hx]
  by_cases hh : ∀ x ∈ (U : Set Site), σ x = e
  · simp only [signedAgree, agreeOn_of_agree hh, agreeOn_of_agree (h1.mp hh)]
  · simp only [signedAgree, agreeOn_of_not hh, agreeOn_of_not fun h' => hh (h1.mpr h')]

/-- The range of a constant assignment of `U` over the assignments of `Q`, from a bound for the
odds. -/
theorem stateRange_signedAgree_le (g : Site → ℝ) {U Q : Finset Site} (hUQ : Disjoint U Q) {b : ℝ}
    (hb : OddsBound β U Q b) (e : Bool) :
    stateRange β g Q (signedAgree U e)
      ≤ 2 * (Real.exp b * (Real.exp b - 1)) * stateExpect β g (agreeOn U fun _ => e) := by
  have hloc : IsLocal (signedAgree U e) := isLocal_of_dependsOn (dependsOn_signedAgree U e)
  have hagree : Continuous (agreeOn (U : Set Site) fun _ => e) := by
    have : (agreeOn (U : Set Site) fun _ => e)
        = fun σ => (if e then 1 else -1) * signedAgree U e σ := by
      funext σ; cases e <;> simp [signedAgree]
    rw [this]
    exact continuous_const.mul hloc.continuous
  refine le_of_tendsto_of_tendsto (tendsto_boxRange_cube hβ hplus g Q hloc.continuous)
    ((tendsto_boxExpect_cube hβ hplus g hagree).const_mul _) ?_
  obtain ⟨N, hN⟩ := exists_cube_superset (U ∪ Q)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hU : U ⊆ cube n := fun y hy => hN n hn (mem_union_left _ hy)
  have hQ : Q ⊆ cube n := fun y hy => hN n hn (mem_union_right _ hy)
  set m := boxExpect β (cube n) g (agreeOn U fun _ => e) with hm
  have hm0 : 0 < m := boxExpect_agreeOn_pos _ _ _ hU _
  have hone : ∀ e' : Bool, |boxPin β (cube n) g Q (fun _ => e') (agreeOn U fun _ => e) - m|
      ≤ Real.exp b * (Real.exp b - 1) * m := by
    intro e'
    have h1 := abs_step_le hβ hQ (T := Q) Subset.rfl hU hUQ hb hb g (fun _ => e') (fun _ => e)
      (P := ∅) (empty_subset Q)
    rw [coe_empty, Set.empty_union] at h1
    have hdiv : ∀ P : Set Site, boxPin β (cube n) g P (fun _ => e')
        (fun σ => agreeOn U (fun _ => e) σ / m)
        = boxPin β (cube n) g P (fun _ => e') (agreeOn U fun _ => e) / m := fun P => by
      simp only [boxPin, pinMean, div_eq_mul_inv]
      rw [mul_right_comm]
      congr 1
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ => by ring
    have hempty : boxPin β (cube n) g ∅ (fun _ => e') (agreeOn U fun _ => e) = m := by
      rw [boxPin, Set.preimage_empty, pinMean_empty]; rfl
    rw [← hm, hdiv, hdiv, hempty, div_self hm0.ne', div_sub_one hm0.ne', abs_div,
      abs_of_pos hm0, div_le_iff₀ hm0] at h1
    exact h1
  have hsigned : ∀ e' : Bool, boxPin β (cube n) g Q (fun _ => e') (signedAgree U e)
      = (if e then 1 else -1) * boxPin β (cube n) g Q (fun _ => e') (agreeOn U fun _ => e) := by
    intro e'
    simp only [boxPin, pinMean, signedAgree]
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => by ring
  have ht := abs_le.mp (hone true)
  have hf := abs_le.mp (hone false)
  rw [boxRange, hsigned, hsigned]
  cases e with
  | true => simp only [if_true]; linarith [ht.2, hf.1]
  | false => simp only [Bool.false_eq_true, if_false]; linarith [ht.1, hf.2]

/-- The correlation of an increasing function with a constant assignment is at most its range. -/
theorem abs_mean_agree_sub_le (g : Site → ℝ) (V : Finset Site) (e : Bool) {F : (Site → Bool) → ℝ}
    (hF : Continuous F) (hmono : Monotone F) :
    |stateExpect β g (fun σ => agreeOn V (fun _ => e) σ * F σ)
        - stateExpect β g (agreeOn V fun _ => e) * stateExpect β g F|
      ≤ stateRange β g V F * stateExpect β g (agreeOn V fun _ => e) := by
  have hlocal : ∀ e, IsLocal (signedAgree V e) := fun e =>
    isLocal_of_dependsOn (dependsOn_signedAgree V e)
  have hagree : ∀ e, Continuous (agreeOn (V : Set Site) fun _ => e) := fun e => by
    have : (agreeOn (V : Set Site) fun _ => e)
        = fun σ => (if e then 1 else -1) * signedAgree V e σ := by
      funext σ; cases e <;> simp [signedAgree]
    rw [this]
    exact continuous_const.mul (hlocal e).continuous
  have hpos : ∀ e, 0 < stateExpect β g (agreeOn V fun _ => e) := fun e =>
    stateExpect_agreeOn_pos (β := β) hβ hplus g
      (l := atTop) (Λ := fun n : ℕ => cube n) (G := fun _ => g)
      (fun m => eventually_cube_subset m) (fun _ => Eventually.of_forall fun _ _ _ => rfl) V e
  have hrange : stateRange β g V F
      = stateExpect β g (fun σ => agreeOn V (fun _ => true) σ * F σ)
          / stateExpect β g (agreeOn V fun _ => true)
        - stateExpect β g (fun σ => agreeOn V (fun _ => false) σ * F σ)
          / stateExpect β g (agreeOn V fun _ => false) := by
    rw [stateRange, pinnedRange, setIntegral_agree, setIntegral_agree]; rfl
  have hcovT : 0 ≤ stateExpect β g (fun σ => agreeOn V (fun _ => true) σ * F σ)
      - stateExpect β g (agreeOn V fun _ => true) * stateExpect β g F := by
    rw [← covar_eq β g (hagree true) hF]
    exact covar_nonneg hβ hplus g (hagree true) hF (agreeOn_true_mono _) hmono
  have hcovF : stateExpect β g (fun σ => agreeOn V (fun _ => false) σ * F σ)
      - stateExpect β g (agreeOn V fun _ => false) * stateExpect β g F ≤ 0 := by
    have h1 := covar_nonneg hβ hplus g (hlocal false).continuous hF (signedAgree_mono V false) hmono
    rw [covar_eq β g (hlocal false).continuous hF] at h1
    have e1 : (fun σ => signedAgree V false σ * F σ)
        = fun σ => -(agreeOn V (fun _ => false) σ * F σ) := by
      funext σ; simp [signedAgree]
    have e2 : signedAgree V false = fun σ => -agreeOn V (fun _ => false) σ := by
      funext σ; simp [signedAgree]
    rw [e1, e2] at h1
    simp only [stateExpect, integral_neg] at h1 ⊢
    linarith
  set pT := stateExpect β g (agreeOn V fun _ => true)
  set pF := stateExpect β g (agreeOn V fun _ => false)
  set m := stateExpect β g F
  have hT := hpos true
  have hFp := hpos false
  have h1 : m ≤ stateExpect β g (fun σ => agreeOn V (fun _ => true) σ * F σ) / pT := by
    rw [le_div_iff₀ hT]; linarith
  have h2 : stateExpect β g (fun σ => agreeOn V (fun _ => false) σ * F σ) / pF ≤ m := by
    rw [div_le_iff₀ hFp]; linarith
  cases e with
  | true =>
    have h3 : stateExpect β g (fun σ => agreeOn V (fun _ => true) σ * F σ)
        = stateExpect β g (fun σ => agreeOn V (fun _ => true) σ * F σ) / pT * pT :=
      (div_mul_cancel₀ _ hT.ne').symm
    rw [abs_of_nonneg hcovT, hrange]
    have h4 := mul_le_mul_of_nonneg_right h2 hT.le
    linarith
  | false =>
    have h3 : stateExpect β g (fun σ => agreeOn V (fun _ => false) σ * F σ)
        = stateExpect β g (fun σ => agreeOn V (fun _ => false) σ * F σ) / pF * pF :=
      (div_mul_cancel₀ _ hFp.ne').symm
    rw [abs_of_nonpos hcovF, hrange]
    have h4 := mul_le_mul_of_nonneg_right h1 hFp.le
    linarith

end State

end IsingMag
