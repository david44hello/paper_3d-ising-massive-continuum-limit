-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.OverlapNonneg
public import IsingMag.Radial.OverlapSeparated

/-!
# Existence of the overlap field

The limits in mean square of the mollified overlaps satisfy all clauses of `IsOverlapField`: they are
approximated by sums of products of one smeared spin of each copy, they are covariant under inversion,
scalings and rotations, positive between differences of products of nonnegative smears, and products of
them in disjoint balls are limits of polynomials.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ENNReal

namespace IsingMag

variable {Δ : ℝ}

/-- A sum of products in the sense of `IsPairSum` is a polynomial `pairPoly`. -/
theorem IsPairSum.exists_pairPoly {U : Set Space} {p : FieldPoly (Fin 2)} (hp : IsPairSum U p) :
    ∃ (N : ℕ) (a : Fin N → ℝ) (f g : Fin N → OffTest),
      (∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ U ∧ tsupport ((g i).1 : Space → ℝ) ⊆ U) ∧
        p = pairPoly a f g := hp

section Exchange

/-- Exchange of the two copies. -/
noncomputable def exchangeCopies : FieldPoly (Fin 2) →ₐ[ℝ] FieldPoly (Fin 2) :=
  MvPolynomial.rename fun x => (Equiv.swap 0 1 x.1, x.2)

theorem fieldEval_exchangeCopies (p : FieldPoly (Fin 2)) (ω : Fin 2 → TemperedField) :
    fieldEval (exchangeCopies p) ω = fieldEval p fun i => ω (Equiv.swap 0 1 i) := by
  rw [fieldEval, exchangeCopies, MvPolynomial.eval_rename]
  rfl

theorem measurePreserving_exchange :
    MeasurePreserving (fun (ω : Fin 2 → TemperedField) (i : Fin 2) => ω (Equiv.swap 0 1 i))
      (copiesLaw (Fin 2)) (copiesLaw (Fin 2)) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin 2 => criticalFieldLaw)
    (Equiv.swap (0 : Fin 2) 1).symm
  unfold copiesLaw
  convert h using 1
  funext ω i
  have h2 := Equiv.piCongrLeft_apply_apply (fun _ : Fin 2 => TemperedField)
    (Equiv.swap (0 : Fin 2) 1).symm ω (Equiv.swap (0 : Fin 2) 1 i)
  rw [Equiv.symm_apply_apply] at h2
  exact h2.symm

theorem fieldMean_exchangeCopies (hin : CriticalInputs Δ) (p : FieldPoly (Fin 2)) :
    fieldMean (exchangeCopies p) = fieldMean p := by
  have hp : Measurable (fieldEval p) := (poly_integrable hin 2 p).1
  have h := measurePreserving_exchange
  calc fieldMean (exchangeCopies p)
      = ∫ ω, fieldEval p (fun i => ω (Equiv.swap 0 1 i)) ∂copiesLaw (Fin 2) := by
        simp only [fieldMean, fieldEval_exchangeCopies]
    _ = ∫ ω, fieldEval p ω ∂(copiesLaw (Fin 2)).map
          fun (ω : Fin 2 → TemperedField) (i : Fin 2) => ω (Equiv.swap 0 1 i) :=
        (integral_map h.measurable.aemeasurable hp.aestronglyMeasurable).symm
    _ = fieldMean p := by rw [h.map_eq, fieldMean]

theorem exchangeCopies_pairPoly {N : ℕ} (a : Fin N → ℝ) (f g : Fin N → OffTest) :
    exchangeCopies (pairPoly a f g) = pairPoly a g f := by
  simp only [exchangeCopies, pairPoly, map_sum, map_mul, MvPolynomial.rename_C,
    MvPolynomial.rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The mean square distance does not change if the two copies are exchanged. -/
theorem overlapError_exchange (hin : CriticalInputs Δ) (c : ℝ) (φ : Space → ℝ) {N : ℕ}
    (a : Fin N → ℝ) (f g : Fin N → OffTest) :
    overlapError Δ c φ a g f = overlapError Δ c φ a f g := by
  have h : fieldMean (pairPoly a g f * pairPoly a g f) = fieldMean (pairPoly a f g * pairPoly a f g) := by
    rw [← exchangeCopies_pairPoly a f g, ← map_mul, fieldMean_exchangeCopies hin]
  rw [overlapError, overlapError, h]
  congr 3
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

end Exchange

section Covariance

variable (hin : CriticalInputs Δ) {c : ℝ} (hc : IsPairConstant Δ c)

include hin hc

/-- Conformal covariance of the overlap field. -/
theorem overlap_conformal {T : Space → Space} {l : Space → ℝ} (h : IsConformal T l)
    {θ : OffTest → OffTest}
    (hθ : ∀ f : OffTest, ∀ y, y ≠ 0 → (θ f).1 y = l y ^ (3 - 2 * Δ / 2) * f.1 (T y))
    (hmean : ∀ p : FieldPoly (Fin 2), fieldMean (mapTests θ p) = fieldMean p) {φ φ' : OffTest}
    (hφ : ∀ y, y ≠ 0 → φ'.1 y = l y ^ (3 - 2 * Δ) * φ.1 (T y))
    {q q' : (Fin 2 → TemperedField) → ℝ} (hq : IsOverlapLimit φ q) (hq' : IsOverlapLimit φ' q')
    {p : FieldPoly (Fin 2)} (hp : IsPairSum univ p) :
    ∫ ω, (q' ω - fieldEval (mapTests θ p) ω) ^ 2 ∂copiesLaw (Fin 2)
      = ∫ ω, (q ω - fieldEval p ω) ^ 2 ∂copiesLaw (Fin 2) := by
  obtain ⟨N, a, f, g, -, rfl⟩ := hp.exists_pairPoly
  rw [mapTests_pairPoly, overlap_limit_formula hin hc hq', overlap_limit_formula hin hc hq]
  exact overlapError_conformal h c hθ hmean hφ a f g

end Covariance

theorem inv_sq_rpow (x : Space) (s : ℝ) : ((‖x‖ ^ 2)⁻¹) ^ s = ‖x‖ ^ (-(2 * s)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  push_cast
  ring

theorem inv_rpow_eq {s : ℝ} (hs : 0 < s) (t : ℝ) : (s⁻¹) ^ t = s ^ (-t) := by
  rw [Real.inv_rpow hs.le, Real.rpow_neg hs.le]

/-- **The overlap field of two independent copies of the critical field exists.** -/
theorem exists_overlap_field (hin : CriticalInputs Δ) (hcorr : CriticalCorrelations Δ)
    (hmix : SeparatedMixing) : ∃ Q, IsOverlapField Δ Q ∧ ∀ φ, IsOverlapLimit φ (Q φ) := by
  obtain ⟨c, hc⟩ := exists_pairConstant hin
  choose Q hQ using exists_overlap_limit hin hc
  have hinv := poly_invariance hin hcorr 2
  have hlim : ∀ φ, IsOverlapLimit φ (Q φ) := hQ
  refine ⟨Q, ?_, hlim⟩
  refine
    { memLp := fun φ => (hlim φ).1
      approx := fun φ U hU hφU ε hε => ?_
      inverted := fun θ hθ φ φ' hφ p hp => ?_
      scaled := fun s hs θ hθ φ φ' hφ p hp => ?_
      rotated := fun g θ hθ φ φ' hφ p hp => ?_
      exchanged := fun φ p hp => ?_
      nonneg := fun m k l φ Θ f g hΘ hΘ0 hb hf hg => ?_
      filter := fun m φ Θ U hU hφU hΘ hb => ?_
      separated := fun m x r φ hr hdisj hφ => ?_ }
  · obtain ⟨N, a, f, g, hfg, h⟩ := overlap_limit_near hin (hlim φ) hU hφU hε
    exact ⟨pairPoly a f g, ⟨N, a, f, g, hfg, rfl⟩, h⟩
  · refine overlap_conformal hin hc isConformal_inversion (fun f y hy => ?_)
      (fun p => (hinv θ (Or.inl hθ) p).1) (fun y hy => ?_) (hlim φ) (hlim φ') hp
    · rw [hθ f y hy, inv_sq_rpow]
      congr 2
      ring
    · rw [hφ y hy, inv_sq_rpow]
      congr 2
      ring
  · refine overlap_conformal hin hc (isConformal_scaling hs) (fun f y _ => ?_)
      (fun p => (hinv θ (Or.inr (Or.inl ⟨s, hs, hθ⟩)) p).1) (fun y _ => ?_) (hlim φ) (hlim φ') hp
    · rw [hθ f y, inv_rpow_eq hs]
      congr 2
      ring
    · rw [hφ y, inv_rpow_eq hs]
      congr 2
      ring
  · refine overlap_conformal hin hc (isConformal_isometry g) (fun f y _ => ?_)
      (fun p => (hinv θ (Or.inr (Or.inr ⟨g, hθ⟩)) p).1) (fun y _ => ?_) (hlim φ) (hlim φ') hp
    · rw [hθ f y, Real.one_rpow, one_mul]
    · rw [hφ y, Real.one_rpow, one_mul]
  · obtain ⟨N, a, f, g, -, rfl⟩ := hp.exists_pairPoly
    change ∫ ω, (Q φ ω - fieldEval (exchangeCopies (pairPoly a f g)) ω) ^ 2 ∂copiesLaw (Fin 2) = _
    rw [exchangeCopies_pairPoly, overlap_limit_formula hin hc (hlim φ),
      overlap_limit_formula hin hc (hlim φ)]
    exact overlapError_exchange hin c _ a f g
  · obtain ⟨C, hC⟩ := hb
    exact overlap_nonneg hin hc (fun j => hlim (φ j)) f g hf hg hΘ hΘ0 hC
  · obtain ⟨C, hC⟩ := hb
    exact overlap_filter hin (fun j => hlim (φ j)) hU hφU hΘ hC
  · have hsub : ∀ j, Metric.closedBall (x j) r ⊆ Metric.closedBall (x j) (2 * r) := fun j =>
      Metric.closedBall_subset_closedBall (by linarith)
    obtain ⟨C, -, hC⟩ := hmix 2 m x r hr fun i j hij => (hdisj i j hij).mono (hsub i) (hsub j)
    have hball : BallMixing x r C := hC
    refine ⟨overlap_product_closure hin hball (fun j => hlim (φ j)) hφ, ?_⟩
    intro G₀ G₁ s₀ s₁ _ _ h₀ h₁
    exact overlap_product_insertion hin hball (fun j => hlim (φ j)) hφ h₀ h₁

theorem overlap_field_exists (hin : CriticalInputs Δ) (hcorr : CriticalCorrelations Δ)
    (hmix : SeparatedMixing) : OverlapFieldExists Δ := by
  obtain ⟨Q, hQ, -⟩ := exists_overlap_field hin hcorr hmix
  exact ⟨Q, hQ⟩

end IsingMag
