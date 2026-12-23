-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.PairMeans
public import IsingMag.Radial.OverlapTransport

/-!
# A return family seen from one point

The functions of a return family, shifted so that the point is the origin.  The means of polynomials of two copies
against `G(σ) - G(τ)` converge to the inner products with the vector `w ∧ Ω` of two copies.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

/-! ### Polynomials of two copies as sums of products -/

/-- A property of the products of a polynomial of the first copy and one of the second copy that is closed under
sums and multiples holds for all polynomials of two copies. -/
theorem pair_induction {U : Set Space} {motive : FieldPoly (Fin 2) → Prop}
    (hprod : ∀ p q : FieldPoly (Fin 1), InRegion U p → InRegion U q → motive (ofCopy 0 p * ofCopy 1 q))
    (hadd : ∀ Z W, motive Z → motive W → motive (Z + W)) (hsmul : ∀ (c : ℝ) (Z), motive Z → motive (c • Z))
    {Z : FieldPoly (Fin 2)} (hZ : InRegion U Z) : motive Z := by
  let M : Submonoid (FieldPoly (Fin 2)) :=
    { carrier := {Z | ∃ p q : FieldPoly (Fin 1), InRegion U p ∧ InRegion U q ∧ ofCopy 0 p * ofCopy 1 q = Z}
      one_mem' := ⟨1, 1, InRegion.one, InRegion.one, by rw [map_one, map_one, one_mul]⟩
      mul_mem' := by
        rintro _ _ ⟨p, q, hp, hq, rfl⟩ ⟨p', q', hp', hq', rfl⟩
        exact ⟨p * p', q * q', hp.mul hp', hq.mul hq', by simp only [map_mul]; ring⟩ }
  have hgen : (MvPolynomial.X '' {x : Fin 2 × OffTest | tsupport (x.2.1 : Space → ℝ) ⊆ U}
      : Set (FieldPoly (Fin 2))) ⊆ M := by
    rintro _ ⟨⟨i, f⟩, hf, rfl⟩
    have hf' : InRegion U (MvPolynomial.X ((0 : Fin 1), f) : FieldPoly (Fin 1)) := InRegion.X hf
    fin_cases i
    · exact ⟨MvPolynomial.X ((0 : Fin 1), f), 1, hf', InRegion.one, by simp [ofCopy]⟩
    · exact ⟨1, MvPolynomial.X ((0 : Fin 1), f), InRegion.one, hf', by simp [ofCopy]⟩
  have hle : (MvPolynomial.supported ℝ {x : Fin 2 × OffTest | tsupport (x.2.1 : Space → ℝ) ⊆ U}).toSubmodule
      ≤ Submodule.span ℝ (M : Set (FieldPoly (Fin 2))) := by
    change (Algebra.adjoin ℝ (MvPolynomial.X '' {x : Fin 2 × OffTest | tsupport (x.2.1 : Space → ℝ) ⊆ U})).toSubmodule ≤ _
    rw [Algebra.adjoin_eq_span]
    exact Submodule.span_mono (Submonoid.closure_le.mpr hgen)
  refine Submodule.span_induction (p := fun Z _ => motive Z) ?_ ?_ ?_ ?_ (hle hZ)
  · rintro _ ⟨p, q, hp, hq, rfl⟩
    exact hprod p q hp hq
  · have h1 := hsmul 0 _ (hprod 1 1 InRegion.one InRegion.one)
    rwa [zero_smul] at h1
  · exact fun x y _ _ hx hy => hadd x y hx hy
  · exact fun c x _ hx => hsmul c x hx

theorem ofCopy_eq (i : Fin 2) (p : FieldPoly (Fin 1)) : ofCopy i p = copyPoly i p := rfl

/-- The mean of a function of one copy times a function of the other copy. -/
theorem integral_pairLaw_mul {β : ℝ} (A B : (Site → Bool) → ℝ) :
    ∫ σ, A (σ 0) * B (σ 1) ∂pairLaw β = couplingMean (coupling β) A * couplingMean (coupling β) B := by
  rw [pairLaw_eq]
  exact integral_two_copies _ A B

theorem fieldMean_pair (p q : FieldPoly (Fin 1)) :
    fieldMean (ofCopy 0 p * ofCopy 1 q) = fieldMean p * fieldMean q := by
  have hone : ∀ r : FieldPoly (Fin 1), fieldMean r = ∫ φ, fieldEval r (fun _ => φ) ∂criticalFieldLaw := fun r => by
    rw [← limitMean_toTest, limitMean]
    simp only [polyField_toTest]
  have h1 := integral_two_copies criticalFieldLaw (fun φ => fieldEval p fun _ => φ) fun φ => fieldEval q fun _ => φ
  rw [hone p, hone q, ← h1, fieldMean, copiesLaw]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change fieldEval (ofCopy 0 p * ofCopy 1 q) ω = _
  rw [point_fieldEval_mul, ofCopy_eq, ofCopy_eq, fieldEval_copyPoly, fieldEval_copyPoly]

/-! ### The family about the origin -/

/-- The functions of a return family about one point, with this point moved to the origin.  The unit of length
is `R i`. -/
structure OriginFamily {ι : Type} (l : Filter ι) (β R : ι → ℝ) (C₁ : ℝ) (G : ι → (Site → Bool) → ℝ) : Prop where
  cold : ColdFamily l β R
  const_pos : 0 < C₁
  bound : ∀ᶠ i in l, ∀ σ, |G i σ| ≤ C₁
  loc : ∀ᶠ i in l, IsLocal (G i)
  far : ∀ᶠ i in l, DependsOn (G i) {y : Site | R i ≤ ‖y‖}
  mean : ∀ᶠ i in l, couplingMean (coupling (β i)) (G i) = 0
  bond : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
    (couplingMean (coupling (β i)) fun σ => bondSpin 0 (axisPoint 1) σ * G i σ) ≤ ε * critNorm (R i / 4)
  overlap : ∀ᶠ i in l, ∀ f : (Site → Bool) → ℝ, (∀ ω, 0 ≤ f ω) → DependsOn f {y : Site | ‖y‖ ≤ 2 * R i} →
    0 ≤ ∫ σ, f (fun v => σ 0 v == σ 1 v) * ((bondSpin 0 (axisPoint 1) (σ 0) - bondSpin 0 (axisPoint 1) (σ 1))
      * (G i (σ 0) - G i (σ 1))) ∂pairLaw (β i)

/-- The mean of a polynomial of two copies against the difference of the values of `G`. -/
noncomputable def bracket (β r : ℝ) (G : (Site → Bool) → ℝ) (Z : FieldPoly (Fin 2)) : ℝ :=
  ∫ σ, pairAt r Z σ * (G (σ 0) - G (σ 1)) ∂pairLaw β

theorem pairLaw_integral_add {β : ℝ} {F K : (Fin 2 → Site → Bool) → ℝ} (hF : Continuous F) (hK : Continuous K) :
    ∫ σ, (F σ + K σ) ∂pairLaw β = ∫ σ, F σ ∂pairLaw β + ∫ σ, K σ ∂pairLaw β :=
  integral_add (integrable_pairLaw hF) (integrable_pairLaw hK)

theorem pairLaw_integral_sub {β : ℝ} {F K : (Fin 2 → Site → Bool) → ℝ} (hF : Continuous F) (hK : Continuous K) :
    ∫ σ, (F σ - K σ) ∂pairLaw β = ∫ σ, F σ ∂pairLaw β - ∫ σ, K σ ∂pairLaw β :=
  integral_sub (integrable_pairLaw hF) (integrable_pairLaw hK)

section Bracket

variable {β r : ℝ} {G : (Site → Bool) → ℝ}

theorem continuous_diff (hG : Continuous G) : Continuous fun σ : Fin 2 → Site → Bool => G (σ 0) - G (σ 1) :=
  (hG.comp (continuous_apply 0)).sub (hG.comp (continuous_apply 1))

theorem pairAt_add (r : ℝ) (Z W : FieldPoly (Fin 2)) (σ : Fin 2 → Site → Bool) :
    pairAt r (Z + W) σ = pairAt r Z σ + pairAt r W σ := map_add _ Z W

theorem pairAt_smul (r c : ℝ) (Z : FieldPoly (Fin 2)) (σ : Fin 2 → Site → Bool) :
    pairAt r (c • Z) σ = c * pairAt r Z σ := by
  rw [MvPolynomial.smul_eq_C_mul, pairAt_mul]
  congr 1
  exact MvPolynomial.eval_C _

theorem bracket_add (hr : 0 < r) (hG : Continuous G) (Z W : FieldPoly (Fin 2)) :
    bracket β r G (Z + W) = bracket β r G Z + bracket β r G W := by
  refine (integral_congr_ae (Eventually.of_forall fun σ => ?_)).trans
    (pairLaw_integral_add (F := fun σ => pairAt r Z σ * (G (σ 0) - G (σ 1)))
      (K := fun σ => pairAt r W σ * (G (σ 0) - G (σ 1)))
      ((continuous_pairAt hr Z).mul (continuous_diff hG)) ((continuous_pairAt hr W).mul (continuous_diff hG)))
  change pairAt r (Z + W) σ * _ = _
  rw [pairAt_add]
  ring

theorem bracket_smul (c : ℝ) (Z : FieldPoly (Fin 2)) : bracket β r G (c • Z) = c * bracket β r G Z := by
  rw [bracket, bracket, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  change pairAt r (c • Z) σ * _ = _
  rw [pairAt_smul]
  ring

theorem bracket_product (hr : 0 < r) (hG : Continuous G) (p q : FieldPoly (Fin 1)) :
    bracket β r G (ofCopy 0 p * ofCopy 1 q)
      = (couplingMean (coupling β) fun σ => polyAt r 0 (toTest p) σ * G σ) * couplingMean (coupling β) (polyAt r 0 (toTest q))
        - couplingMean (coupling β) (polyAt r 0 (toTest p)) * couplingMean (coupling β) fun σ => polyAt r 0 (toTest q) σ * G σ := by
  have hc : ∀ p : FieldPoly (Fin 1), Continuous (polyAt r 0 (toTest p)) := fun p => (isLocal_polyAt hr 0 _).continuous
  have h0 : Continuous fun σ : Fin 2 → Site → Bool => σ 0 := continuous_apply 0
  have h1 : Continuous fun σ : Fin 2 → Site → Bool => σ 1 := continuous_apply 1
  rw [← integral_pairLaw_mul, ← integral_pairLaw_mul]
  refine (integral_congr_ae (Eventually.of_forall fun σ => ?_)).trans
    (pairLaw_integral_sub (F := fun σ => polyAt r 0 (toTest p) (σ 0) * G (σ 0) * polyAt r 0 (toTest q) (σ 1))
      (K := fun σ => polyAt r 0 (toTest p) (σ 0) * (polyAt r 0 (toTest q) (σ 1) * G (σ 1)))
      ((((hc p).comp h0).mul (hG.comp h0)).mul ((hc q).comp h1))
      (((hc p).comp h0).mul (((hc q).comp h1).mul (hG.comp h1))))
  change pairAt r (ofCopy 0 p * ofCopy 1 q) σ * _ = _
  rw [pairAt_mul, pairAt_ofCopy, pairAt_ofCopy]
  ring

end Bracket

variable {Δ E : ℝ} {ι : Type} {l : Filter ι} {β R : ι → ℝ} {C₁ : ℝ} {G : ι → (Site → Bool) → ℝ}

theorem ColdFamily.tendsto_mean (h : ColdFamily l β R) (hin : ThermalInputs Δ E) (p : FieldPoly (Fin 1)) :
    Tendsto (fun i => couplingMean (coupling (β i)) (polyAt (R i) 0 (toTest p))) l (𝓝 (fieldMean p)) := by
  rw [← limitMean_toTest]
  exact (h.near hin).limit.tendsto_polyAt hin.critical (toTest p)

/-- The means of polynomials of two copies converge. -/
theorem ColdFamily.tendsto_pairMean (h : ColdFamily l β R) (hin : ThermalInputs Δ E) (hi : PolyIntegrable)
    {U : Set Space} {Z : FieldPoly (Fin 2)} (hZ : InRegion U Z) :
    Tendsto (fun i => ∫ σ, pairAt (R i) Z σ ∂pairLaw (β i)) l (𝓝 (fieldMean Z)) := by
  have hint : ∀ Z : FieldPoly (Fin 2), Integrable (fieldEval Z) (copiesLaw (Fin 2)) := fun Z =>
    memLp_one_iff_integrable.mp ((hi 2 Z).2 1 ENNReal.one_ne_top)
  refine pair_induction (motive := fun Z => Tendsto (fun i => ∫ σ, pairAt (R i) Z σ ∂pairLaw (β i)) l (𝓝 (fieldMean Z)))
    (fun p q _ _ => ?_) (fun Z W hZ hW => ?_) (fun c Z hZ => ?_) hZ
  · beta_reduce
    rw [fieldMean_pair]
    refine ((h.tendsto_mean hin p).mul (h.tendsto_mean hin q)).congr fun i => ?_
    rw [← integral_pairLaw_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    change _ = pairAt (R i) (ofCopy 0 p * ofCopy 1 q) σ
    rw [pairAt_mul, pairAt_ofCopy, pairAt_ofCopy]
  · have h1 : fieldMean (Z + W) = fieldMean Z + fieldMean W := by
      rw [fieldMean, fieldMean, fieldMean, ← integral_add (hint Z) (hint W)]
      exact integral_congr_ae (Eventually.of_forall fun ω => map_add _ Z W)
    rw [h1]
    refine (hZ.add hW).congr' ?_
    filter_upwards [h.scale.eventually_gt_atTop 0] with i hi
    refine (pairLaw_integral_add (continuous_pairAt hi Z) (continuous_pairAt hi W)).symm.trans ?_
    exact integral_congr_ae (Eventually.of_forall fun σ => (pairAt_add _ Z W σ).symm)
  · have h1 : fieldMean (c • Z) = c * fieldMean Z := by
      rw [fieldMean, fieldMean, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      change fieldEval (c • Z) ω = c * fieldEval Z ω
      rw [MvPolynomial.smul_eq_C_mul, point_fieldEval_mul]
      congr 1
      exact MvPolynomial.eval_C _
    rw [h1]
    refine (hZ.const_mul c).congr fun i => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun σ => (pairAt_smul _ c Z σ).symm)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

omit [CompleteSpace H] in
theorem RadialSetup.inner_one (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {p : FieldPoly (Fin 1)} (hp : InRegion unitBall p) :
    ⟪Ψ 1, Ψ p⟫_ℝ = fieldMean p := by
  rw [h.one.inner_eq _ (isInversionMap_invTest h.maps) 1 p InRegion.one hp, map_one, one_mul]

omit [CompleteSpace H] in
theorem RadialSetup.two_pair (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (p q : FieldPoly (Fin 1)) :
    Ψ₂ (ofCopy 0 p * ofCopy 1 q) = pairVec (Ψ p) (Ψ q) := h.two_apply p q

/-- The brackets of polynomials of two copies converge to the inner products with `w ∧ Ω`. -/
theorem OriginFamily.tendsto_bracket (h : OriginFamily l β R C₁ G) (hin : ThermalInputs Δ E)
    (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) {w : H} (hw : ∀ U : FieldPoly (Fin 1), InRegion unitBall U →
      Tendsto (fun i => couplingMean (coupling (β i)) fun σ => polyAt (R i) 0 (toTest U) σ * G i σ) l (𝓝 ⟪w, Ψ U⟫_ℝ))
    {Z : FieldPoly (Fin 2)} (hZ : InRegion unitBall Z) :
    Tendsto (fun i => bracket (β i) (R i) (G i) Z) l (𝓝 ⟪wedgeVacuum vec w, Ψ₂ Z⟫_ℝ) := by
  refine pair_induction (motive := fun Z => Tendsto (fun i => bracket (β i) (R i) (G i) Z) l
    (𝓝 ⟪wedgeVacuum vec w, Ψ₂ Z⟫_ℝ)) (fun p q hp hq => ?_) (fun Z W hZ hW => ?_) (fun c Z hZ => ?_) hZ
  · beta_reduce
    rw [hS.wedgeVacuum_eq, hS.two_pair, inner_sub_left, inner_pairVec, inner_pairVec, hS.inner_one hp, hS.inner_one hq]
    refine (((hw p hp).mul (h.cold.tendsto_mean hin q)).sub ((h.cold.tendsto_mean hin p).mul (hw q hq))).congr' ?_
    filter_upwards [h.cold.scale.eventually_gt_atTop 0, h.loc] with i hi hG
    exact (bracket_product hi hG.continuous p q).symm
  · rw [map_add, inner_add_right]
    refine (hZ.add hW).congr' ?_
    filter_upwards [h.cold.scale.eventually_gt_atTop 0, h.loc] with i hi hG
    exact (bracket_add hi hG.continuous Z W).symm
  · rw [map_smul, real_inner_smul_right]
    exact (hZ.const_mul c).congr fun i => (bracket_smul c Z).symm

end IsingMag
