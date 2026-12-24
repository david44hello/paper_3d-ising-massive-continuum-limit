-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.OverlapInsertion

/-!
# Positivity of the even correlation functions

The correlation of the spins of two lists is at least the product of the correlations of the lists.  So
the correlation function of an even number of distinct points is at least a product of pair functions,
which is positive.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

section Setup

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

namespace RadialSetup

omit [CompleteSpace H] in
/-- The mean of a function of one copy. -/
theorem integral_copy {F : TemperedField → ℝ} (hF : Measurable F) (i : Fin 2) :
    ∫ ω, F (ω i) ∂copiesLaw (Fin 2) = ∫ ω, F ω ∂criticalFieldLaw := by
  have h1 := measurePreserving_eval (fun _ : Fin 2 => criticalFieldLaw) i
  rw [copiesLaw]
  conv_rhs => rw [← h1.map_eq]
  rw [integral_map h1.measurable.aemeasurable hF.aestronglyMeasurable]

omit [CompleteSpace H] in
/-- The mean of a product of functions of the two copies. -/
theorem integral_copies (F G : TemperedField → ℝ) : ∫ ω, F (ω 0) * G (ω 1) ∂copiesLaw (Fin 2)
    = (∫ ω, F ω ∂criticalFieldLaw) * ∫ ω, G ω ∂criticalFieldLaw := by
  have h1 := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : Fin 2 => criticalFieldLaw)
    (f := ![F, G])
  rw [Fin.prod_univ_two] at h1
  rw [copiesLaw]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_)) h1
  change F (ω 0) * G (ω 1) = ∏ i, (![F, G] : Fin 2 → TemperedField → ℝ) i (ω i)
  rw [Fin.prod_univ_two]
  rfl

omit [CompleteSpace H] in
theorem moment_append_ge (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {k l : ℕ} {f : Fin k → OffTest}
    {g : Fin l → OffTest} (hf : ∀ i x, 0 ≤ (f i).1 x) (hg : ∀ i x, 0 ≤ (g i).1 x) :
    criticalMoment (fun i => (f i).1) * criticalMoment (fun i => (g i).1)
      ≤ criticalMoment fun i => (Fin.append f g i).1 := by
  let A : TemperedField → ℝ := fun ω => ∏ i, ω (f i).1
  let B : TemperedField → ℝ := fun ω => ∏ i, ω (g i).1
  have hA0 : ∀ i : Fin 2, (fun ω : Fin 2 → TemperedField => A (ω i))
      = fieldEval (copyPoly i (spinProduct f)) := fun i => funext fun ω => by
    rw [fieldEval_copyPoly, spinProduct, point_fieldEval_prod]
    simp only [point_fieldEval_X, A]
  have hB0 : ∀ i : Fin 2, (fun ω : Fin 2 → TemperedField => B (ω i))
      = fieldEval (copyPoly i (spinProduct g)) := fun i => funext fun ω => by
    rw [fieldEval_copyPoly, spinProduct, point_fieldEval_prod]
    simp only [point_fieldEval_X, B]
  have hint : ∀ i j : Fin 2, Integrable (fun ω : Fin 2 → TemperedField => A (ω i) * B (ω j))
      (copiesLaw (Fin 2)) := fun i j => by
    refine (point_integrable_fieldEval h.integrable
      (copyPoly i (spinProduct f) * copyPoly j (spinProduct g))).congr
      (Eventually.of_forall fun ω => ?_)
    rw [point_fieldEval_mul, ← hA0, ← hB0]
  have hmeas : ∀ {n : ℕ} (e : Fin n → OffTest), Measurable fun ω : TemperedField => ∏ i, ω (e i).1 :=
    fun e => Finset.measurable_fun_prod _ fun i _ => (continuous_eval (e i).1).measurable
  have hAB : ∀ ω, A ω * B ω = ∏ i, ω (Fin.append f g i).1 := fun ω => by
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, A, B]
  have h1 := h.overlap.nonneg 0 k l Fin.elim0 (fun _ => 1) f g continuous_const (fun _ => zero_le_one)
    ⟨1, fun _ => le_rfl⟩ hf hg
  have h2 : ∫ ω, (∏ i, ω 0 (f i).1 - ∏ i, ω 1 (f i).1) * (1 : ℝ)
      * (∏ i, ω 0 (g i).1 - ∏ i, ω 1 (g i).1) ∂copiesLaw (Fin 2)
      = 2 * (criticalMoment (fun i => (Fin.append f g i).1)
        - criticalMoment (fun i => (f i).1) * criticalMoment (fun i => (g i).1)) := by
    have h3 : ∀ ω : Fin 2 → TemperedField, (∏ i, ω 0 (f i).1 - ∏ i, ω 1 (f i).1) * (1 : ℝ)
        * (∏ i, ω 0 (g i).1 - ∏ i, ω 1 (g i).1)
        = (A (ω 0) * B (ω 0) + A (ω 1) * B (ω 1)) - (A (ω 0) * B (ω 1) + A (ω 1) * B (ω 0)) :=
      fun ω => by
        simp only [A, B]
        ring
    have h4 : ∀ i : Fin 2, ∫ ω, A (ω i) * B (ω i) ∂copiesLaw (Fin 2)
        = criticalMoment fun i => (Fin.append f g i).1 := fun i => by
      rw [criticalMoment_eq_integral h.inputs, integral_copy (F := fun ω => A ω * B ω)
        ((hmeas f).mul (hmeas g)) i]
      exact integral_congr_ae (Eventually.of_forall hAB)
    have h5 : ∫ ω, A (ω 0) * B (ω 1) ∂copiesLaw (Fin 2)
        = criticalMoment (fun i => (f i).1) * criticalMoment (fun i => (g i).1) := by
      rw [integral_copies, criticalMoment_eq_integral h.inputs, criticalMoment_eq_integral h.inputs]
    have h6 : ∫ ω, A (ω 1) * B (ω 0) ∂copiesLaw (Fin 2)
        = criticalMoment (fun i => (f i).1) * criticalMoment (fun i => (g i).1) := by
      have h7 : ∀ ω : Fin 2 → TemperedField, A (ω 1) * B (ω 0) = B (ω 0) * A (ω 1) := fun ω =>
        mul_comm _ _
      simp only [h7]
      rw [integral_copies, criticalMoment_eq_integral h.inputs, criticalMoment_eq_integral h.inputs,
        mul_comm]
    have h8 := (integral_sub ((hint 0 0).add (hint 1 1)) ((hint 0 1).add (hint 1 0))).trans
      (congrArg₂ (· - ·) (integral_add (hint 0 0) (hint 1 1)) (integral_add (hint 0 1) (hint 1 0)))
    rw [h4, h4, h5, h6] at h8
    refine (integral_congr_ae (Eventually.of_forall h3)).trans (h8.trans ?_)
    ring
  rw [h2] at h1
  linarith

/-- The pairing of the vacuum with points is the correlation function. -/
theorem inner_vacuum_pointVector (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {k : ℕ} {X : Fin k → Space}
    (hX : X ∈ pointSet k) : ⟪Ψ 1, pointVector Ψ X⟫_ℝ = pointCorr Δ k X := by
  have hconc := concentrates_pointBumps hX
  have h1 := (tendsto_const_nhds (x := Ψ 1)).inner (𝕜 := ℝ)
    (tendsto_pointBumps h.inputs h.correlations h.maps h.one hX)
  have h2 := hconc.tendsto_integral (Γ := pointCorr Δ k)
    (pointCorr_analytic h.correlations X hX.1).continuousAt
    (Eventually.of_forall fun n => (pointCorr_spec h.correlations _).1)
  rw [Finset.prod_const_one, one_mul] at h2
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [hconc.eventually_subset isOpen_puncturedBall hX.2] with n hn
  rw [inner_realization h.maps h.one InRegion.one
    (inRegion_spinProduct fun i => (hn i).trans fun x hx => hx.2), map_one, one_mul,
    fieldMean_spinProduct h.inputs, (pointCorr_spec h.correlations _).2]

omit [CompleteSpace H] in
theorem pointCorr_append_ge (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {k l : ℕ} {X : Fin k → Space}
    {Y : Fin l → Space} (hXY : Fin.append X Y ∈ pointSet (k + l)) :
    pointCorr Δ k X * pointCorr Δ l Y ≤ pointCorr Δ (k + l) (Fin.append X Y) := by
  have hX : X ∈ pointSet k := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have h1 := hXY.1 (a₁ := Fin.castAdd l i) (a₂ := Fin.castAdd l j) (by
        rw [Fin.append_left, Fin.append_left, hij])
      exact Fin.castAdd_injective _ _ h1
    · have h1 := hXY.2 (Fin.castAdd l i)
      rwa [Fin.append_left] at h1
  have hY : Y ∈ pointSet l := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have h1 := hXY.1 (a₁ := Fin.natAdd k i) (a₂ := Fin.natAdd k j) (by
        rw [Fin.append_right, Fin.append_right, hij])
      exact Fin.natAdd_injective _ _ h1
    · have h1 := hXY.2 (Fin.natAdd k i)
      rwa [Fin.append_right] at h1
  have hlim : ∀ {n : ℕ} {Z : Fin n → Space} {f : ℕ → Fin n → OffTest} {c : Fin n → ℝ},
      Z ∈ pointSet n → Concentrates atTop f Z c →
        Tendsto (fun m => criticalMoment fun i => (f m i).1) atTop (𝓝 ((∏ i, c i) * pointCorr Δ n Z)) :=
    fun hZ hf => (hf.tendsto_integral (pointCorr_analytic h.correlations _ hZ.1).continuousAt
      (Eventually.of_forall fun m => (pointCorr_spec h.correlations _).1)).congr
        fun m => (pointCorr_spec h.correlations _).2.symm
  have hcX := concentrates_pointBumps hX
  have hcY := concentrates_pointBumps hY
  have h1 := (hlim hX hcX).mul (hlim hY hcY)
  have h2 := hlim hXY (hcX.append hcY)
  have h3 : ∏ i, Fin.append (fun _ : Fin k => (1 : ℝ)) (fun _ : Fin l => 1) i = 1 := by
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, Finset.prod_const_one, one_mul]
  rw [h3, one_mul] at h2
  rw [Finset.prod_const_one, Finset.prod_const_one, one_mul, one_mul] at h1
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [hcX.nonneg, hcY.nonneg] with m hm1 hm2
  exact h.moment_append_ge hm1 hm2

omit [CompleteSpace H] in
/-- The correlation function of an even number of distinct points is positive. -/
theorem pointCorr_even_pos (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (M : ℕ) :
    ∀ X ∈ pointSet (2 * M), 0 < pointCorr Δ (2 * M) X := by
  induction M with
  | zero =>
    intro X hX
    have h1 := (pointCorr_spec h.correlations (Fin.elim0 : Fin 0 → OffTest)).2
    rw [← fieldMean_spinProduct h.inputs, spinProduct, Fin.prod_univ_zero, fieldMean] at h1
    simp only [point_fieldEval_one, Fin.prod_univ_zero, one_mul] at h1
    let X' : Fin 0 → Space := X
    rw [integral_const, probReal_univ, one_smul, Measure.volume_pi_eq_dirac X', integral_dirac] at h1
    exact one_pos.trans_eq h1
  | succ M ih =>
    intro X hX
    let X₁ : Fin (2 * M) → Space := fun i => X (Fin.castAdd 2 i)
    let X₂ : Fin 2 → Space := fun i => X (Fin.natAdd (2 * M) i)
    have h1 : Fin.append X₁ X₂ = X := Fin.append_castAdd_natAdd
    have hX₁ : X₁ ∈ pointSet (2 * M) :=
      ⟨fun i j hij => Fin.castAdd_injective _ _ (hX.1 hij), fun i => hX.2 _⟩
    have hX₂i : Function.Injective X₂ := fun i j hij => Fin.natAdd_injective _ _ (hX.1 hij)
    have h2 : 0 < pointCorr Δ 2 X₂ := by
      rw [pointCorr_two h.inputs h.correlations hX₂i fun i => (hX.2 _).1]
      have h3 : 0 < ‖X₂ 0 - X₂ 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h0 =>
        absurd (hX₂i h0) (by decide))
      exact mul_pos (pairConst_pos Δ) (Real.rpow_pos_of_pos h3 _)
    have h3 := h.pointCorr_append_ge (X := X₁) (Y := X₂) (by rw [h1]; exact hX)
    rw [h1] at h3
    exact (mul_pos (ih X₁ hX₁) h2).trans_le h3

end RadialSetup

end Setup

end IsingMag
