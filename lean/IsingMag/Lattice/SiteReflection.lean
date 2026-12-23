-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Interpolate

/-!
# Reflections through sites

A finite Ising model with an involution `θ` of its sites that keeps couplings and fields.  A set `S`
of fixed sites separates a side `L` from its mirror image.  Given the spins in `S`, the two sides are
independent mirror images.  This gives reflection positivity, the inequality of Cauchy and Schwarz
for the reflected product, and a comparison of a pair with its reflected pair.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace IsingMag

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The data of a reflection. -/
structure IsReflection (J : V → V → ℝ) (g : V → ℝ) (θ : V → V) (S L : Set V) : Prop where
  nonneg : ∀ u v, 0 ≤ J u v
  symm : ∀ u v, J u v = J v u
  involutive : Function.Involutive θ
  coupling : ∀ u v, J (θ u) (θ v) = J u v
  field : ∀ v, g (θ v) = g v
  fixed : ∀ v ∈ S, θ v = v
  mirror : ∀ v ∈ L, θ v ∉ L ∧ θ v ∉ S
  cover : ∀ v, v ∈ L ∨ v ∈ S ∨ θ v ∈ L
  separated : ∀ u ∈ L, ∀ v, v ∉ L → v ∉ S → J u v = 0

/-- `F` depends only on the spins of the side `L` and of the plane `S`. -/
def OnSide (S L : Set V) (F : (V → Bool) → ℝ) : Prop :=
  ∀ σ τ : V → Bool, (∀ x, x ∈ L ∨ x ∈ S → σ x = τ x) → F σ = F τ

variable {J : V → V → ℝ} {g : V → ℝ} {θ : V → V} {S L : Set V}

theorem weight_reflect (h : IsReflection J g θ S L) (σ : V → Bool) :
    weight J g (fun v => σ (θ v)) = weight J g σ := by
  classical
  let e : V ≃ V :=
    { toFun := θ
      invFun := θ
      left_inv := h.involutive
      right_inv := h.involutive }
  have hsum (f : V → ℝ) : (∑ v, f (θ v)) = ∑ v, f v :=
    Equiv.sum_comp e f
  have hquad :
      (∑ u, ∑ v, J u v * (spin (σ (θ u)) * spin (σ (θ v)))) =
        ∑ u, ∑ v, J u v * (spin (σ u) * spin (σ v)) := by
    calc
      _ = ∑ u, ∑ v, J (θ u) (θ v) *
          (spin (σ (θ u)) * spin (σ (θ v))) := by
        simp only [h.coupling]
      _ = ∑ u, ∑ v, J (θ u) v * (spin (σ (θ u)) * spin (σ v)) := by
        refine Finset.sum_congr rfl ?_
        intro u _
        exact hsum (fun v => J (θ u) v * (spin (σ (θ u)) * spin (σ v)))
      _ = _ := hsum (fun u => ∑ v, J u v * (spin (σ u) * spin (σ v)))
  have hlin :
      (∑ u, g u * spin (σ (θ u))) = ∑ u, g u * spin (σ u) := by
    simpa only [h.field] using (hsum (fun u => g u * spin (σ u)))
  unfold weight interaction
  rw [hquad, hlin]

/-- Given the spins in the plane, a function and its mirror image have the same mean. -/
theorem pinMean_reflect (h : IsReflection J g θ S L) (η : V → Bool) (F : (V → Bool) → ℝ) :
    pinMean (weight J g) S η (fun σ => F fun v => σ (θ v)) = pinMean (weight J g) S η F := by
  classical
  let R : (V → Bool) → (V → Bool) := fun σ v => σ (θ v)
  have hR : Function.Involutive R := by
    intro σ
    funext v
    exact congrArg σ (h.involutive v)
  let e : (V → Bool) ≃ (V → Bool) :=
    { toFun := R
      invFun := R
      left_inv := hR
      right_inv := hR }
  have hpw (σ : V → Bool) :
      pinWeight (weight J g) S η (R σ) = pinWeight (weight J g) S η σ := by
    have ha :
        (∀ x ∈ S, R σ x = η x) ↔ (∀ x ∈ S, σ x = η x) := by
      constructor
      · intro hs x hx
        simpa only [R, h.fixed x hx] using hs x hx
      · intro hs x hx
        simpa only [R, h.fixed x hx] using hs x hx
    have hwσ : weight J g (R σ) = weight J g σ := weight_reflect h σ
    unfold pinWeight
    rw [ha, hwσ]
  change
    (∑ σ, pinWeight (weight J g) S η σ * F (R σ)) /
        (∑ σ, pinWeight (weight J g) S η σ) =
      (∑ σ, pinWeight (weight J g) S η σ * F σ) /
        (∑ σ, pinWeight (weight J g) S η σ)
  apply congrArg (fun t : ℝ => t / (∑ σ, pinWeight (weight J g) S η σ))
  calc
    _ = ∑ σ, pinWeight (weight J g) S η (R σ) * F (R (R σ)) :=
      (Equiv.sum_comp e
        (fun σ => pinWeight (weight J g) S η σ * F (R σ))).symm
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro σ _
      rw [hpw σ, hR σ]

/-- The mean of a reflected product is the mean of the product of the conditional means. -/
theorem gibbsMean_reflect_mul (h : IsReflection J g θ S L) {F G : (V → Bool) → ℝ}
    (hF : OnSide S L F) (hG : OnSide S L G) :
    gibbsMean J g (fun σ => F (fun v => σ (θ v)) * G σ)
      = gibbsMean J g fun σ => pinMean (weight J g) S σ F * pinMean (weight J g) S σ G := by
  classical
  have hSL : ∀ x ∈ S, x ∉ L := by
    intro x hxS hxL
    have hx := (h.mirror x hxL).2
    rw [h.fixed x hxS] at hx
    exact hx hxS
  have hFR :
      ∀ σ τ : V → Bool, (∀ x, x ∉ L → σ x = τ x) →
        F (fun v => σ (θ v)) = F (fun v => τ (θ v)) := by
    intro σ τ hag
    apply hF
    intro x hx
    apply hag (θ x)
    rcases hx with hxL | hxS
    · exact (h.mirror x hxL).1
    · rw [h.fixed x hxS]
      exact hSL x hxS
  have hcond (σ : V → Bool) :
      pinMean (weight J g) S σ (fun τ => F (fun v => τ (θ v)) * G τ) =
        pinMean (weight J g) S σ F * pinMean (weight J g) S σ G := by
    have hz := pinCov_eq_zero J h.nonneg h.symm g h.separated hFR hG σ
    unfold pinCov at hz
    rw [pinMean_reflect h σ F] at hz
    exact sub_eq_zero.mp hz
  have ht := pinMean_tower (isSpinWeight_weight J h.nonneg g)
    (P := (∅ : Set V)) (Q := S) (Set.empty_subset S) (fun _ => false)
    (fun σ => F (fun v => σ (θ v)) * G σ)
  simpa only [hcond, pinMean_empty] using ht.symm

/-- Reflection positivity. -/
theorem gibbsMean_reflect_nonneg (h : IsReflection J g θ S L) {F : (V → Bool) → ℝ}
    (hF : OnSide S L F) : 0 ≤ gibbsMean J g fun σ => F (fun v => σ (θ v)) * F σ := by
  rw [gibbsMean_reflect_mul h hF hF]
  calc
    0 = gibbsMean J g (fun _ => 0) := (gibbsMean_const J g 0).symm
    _ ≤ _ := gibbsMean_mono J g
      (fun σ => mul_self_nonneg (pinMean (weight J g) S σ F))

/-- The inequality of Cauchy and Schwarz for the reflected product. -/
theorem gibbsMean_reflect_sq_le (h : IsReflection J g θ S L) {F G : (V → Bool) → ℝ}
    (hF : OnSide S L F) (hG : OnSide S L G) :
    (gibbsMean J g fun σ => F (fun v => σ (θ v)) * G σ) ^ 2
      ≤ (gibbsMean J g fun σ => F (fun v => σ (θ v)) * F σ)
        * gibbsMean J g fun σ => G (fun v => σ (θ v)) * G σ := by
  classical
  rw [gibbsMean_reflect_mul h hF hG, gibbsMean_reflect_mul h hF hF,
    gibbsMean_reflect_mul h hG hG]
  let X : (V → Bool) → ℝ := fun σ => pinMean (weight J g) S σ F
  let Y : (V → Bool) → ℝ := fun σ => pinMean (weight J g) S σ G
  change
    (gibbsMean J g (fun σ => X σ * Y σ)) ^ 2 ≤
      gibbsMean J g (fun σ => X σ * X σ) *
        gibbsMean J g (fun σ => Y σ * Y σ)
  let η : V → Bool := fun _ => false
  have hw := isSpinWeight_weight J h.nonneg g
  have hX : 0 ≤ pinMean (weight J g) ∅ η (fun σ => X σ ^ 2) :=
    pinMean_nonneg hw ∅ η (fun σ => sq_nonneg (X σ))
  have hY : 0 ≤ pinMean (weight J g) ∅ η (fun σ => Y σ ^ 2) :=
    pinMean_nonneg hw ∅ η (fun σ => sq_nonneg (Y σ))
  have hbound :
      |pinMean (weight J g) ∅ η (fun σ => X σ * Y σ)| ≤
        √(pinMean (weight J g) ∅ η (fun σ => X σ ^ 2)) *
          √(pinMean (weight J g) ∅ η (fun σ => Y σ ^ 2)) :=
    (abs_pinMean_le hw ∅ η (fun σ => X σ * Y σ)).trans
      (pinMean_abs_mul_le hw ∅ η X Y)
  have hsquare :
      |pinMean (weight J g) ∅ η (fun σ => X σ * Y σ)| ^ 2 ≤
        (√(pinMean (weight J g) ∅ η (fun σ => X σ ^ 2)) *
          √(pinMean (weight J g) ∅ η (fun σ => Y σ ^ 2))) ^ 2 := by
    simpa only [pow_two] using
      (mul_le_mul hbound hbound (abs_nonneg _) ((abs_nonneg _).trans hbound))
  rw [sq_abs, mul_pow, Real.sq_sqrt hX, Real.sq_sqrt hY] at hsquare
  simpa only [pinMean_empty, pow_two] using hsquare

/-- Two increasing functions on the same side are at least as strongly correlated as one of them
with the mirror image of the other. -/
theorem gibbsMean_reflect_le (h : IsReflection J g θ S L) {F G : (V → Bool) → ℝ}
    (hF : OnSide S L F) (hG : OnSide S L G) (hFm : Monotone F) (hGm : Monotone G) :
    gibbsMean J g (fun σ => F (fun v => σ (θ v)) * G σ) ≤ gibbsMean J g fun σ => F σ * G σ := by
  classical
  rw [gibbsMean_reflect_mul h hF hG]
  have hw := isSpinWeight_weight J h.nonneg g
  have hc (σ : V → Bool) :
      pinMean (weight J g) S σ F * pinMean (weight J g) S σ G ≤
        pinMean (weight J g) S σ (fun τ => F τ * G τ) := by
    have hz := pinCov_nonneg hw S σ hFm hGm
    exact sub_nonneg.mp hz
  calc
    _ ≤ gibbsMean J g
        (fun σ => pinMean (weight J g) S σ (fun τ => F τ * G τ)) :=
      gibbsMean_mono J g hc
    _ = _ := by
      have ht := pinMean_tower hw
        (P := (∅ : Set V)) (Q := S) (Set.empty_subset S) (fun _ => false)
        (fun σ => F σ * G σ)
      simpa only [pinMean_empty] using ht

end IsingMag
