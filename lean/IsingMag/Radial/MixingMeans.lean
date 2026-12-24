-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.PolynomialLaw
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-!
# Means of polynomials in independent copies as limits of lattice means

`latticeCopies n R` is the law of `n` independent copies of the lattice field `X_R` of the critical
model at zero field.  All moments of a polynomial in smeared spins stay bounded under these laws as
`R → ∞`, so the means of `Φ (p)` converge for every polynomial `p` and every continuous function `Φ`
with `|Φ x| ≤ |x|`, in particular the means and the absolute means of all polynomials.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ENNReal

namespace IsingMag

variable {Δ : ℝ}

/-! ### Independent copies on the lattice -/

/-- The law of `n` independent copies of the lattice field `X_R` at zero field. -/
noncomputable def latticeCopies (n : ℕ) (R : ℝ) : Measure (Fin n → TemperedField) :=
  Measure.pi fun _ => (magneticLaw R 0 : Measure TemperedField)

instance (n : ℕ) (R : ℝ) : IsProbabilityMeasure (latticeCopies n R) := by
  unfold latticeCopies; infer_instance

/-- The fields of `n` spin configurations. -/
noncomputable def copyFields {n : ℕ} (R : ℝ) (σ : Fin n → Site → Bool) : Fin n → TemperedField :=
  fun i => blockField (criticalScale R) R (σ i)

theorem measurable_copyFields {n : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    Measurable (copyFields (n := n) R) :=
  Measurable.of_eval fun i =>
    (continuous_blockField hR).measurable.comp (measurable_pi_apply i)

theorem continuous_copyFields {n : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    Continuous (copyFields (n := n) R) :=
  continuous_pi fun i => (continuous_blockField hR).comp (continuous_apply i)

/-- The law of the copies is the image of the law of independent spin configurations. -/
theorem latticeCopies_eq (n : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    latticeCopies n R = (Measure.pi fun _ : Fin n => scaleState R 0).map (copyFields R) := by
  have h := Measure.pi_map_pi (μ := fun _ : Fin n => scaleState R 0)
    (f := fun _ : Fin n => blockField (criticalScale R) R)
    (hμ := fun _ => by
      rw [← magneticLaw_eq R 0]
      infer_instance)
    fun _ => (continuous_blockField hR).measurable.aemeasurable
  exact h.symm

theorem continuous_fieldEval {ι : Type} (p : FieldPoly ι) : Continuous (fieldEval p) := by
  change Continuous fun ω : ι → TemperedField =>
    MvPolynomial.eval (fun x : ι × OffTest => ω x.1 x.2.1) p
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p x hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul ((continuous_field_apply x.2.1).comp (continuous_apply x.1))

/-- Continuous measurable functions of the lattice fields are bounded, so they are integrable. -/
theorem integrable_latticeCopies {n : ℕ} {R : ℝ} (hR : 1 ≤ R) {F : (Fin n → TemperedField) → ℝ}
    (hF : Continuous F) (hFm : Measurable F) : Integrable F (latticeCopies n R) := by
  rw [latticeCopies_eq n hR, integrable_map_measure hFm.aestronglyMeasurable
    (measurable_copyFields hR).aemeasurable]
  exact (hF.comp (continuous_copyFields hR)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- A mean over the copies of the fields as a mean over independent spin configurations. -/
theorem lintegral_latticeCopies {n : ℕ} {R : ℝ} (hR : 1 ≤ R) {F : (Fin n → TemperedField) → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ ω, F ω ∂latticeCopies n R
      = ∫⁻ σ, F (copyFields R σ) ∂Measure.pi fun _ : Fin n => scaleState R 0 := by
  rw [latticeCopies_eq n hR, lintegral_map hF (measurable_copyFields hR)]

/-! ### Bounded moments -/

/-- The mean of a function of one copy. -/
theorem integral_one_copy {n : ℕ} (R : ℝ) (i : Fin n) {F : TemperedField → ℝ} (hF : Measurable F) :
    ∫ ω, F (ω i) ∂latticeCopies n R = ∫ T, F T ∂(magneticLaw R 0 : Measure TemperedField) := by
  have h := (measurePreserving_eval (μ := fun _ : Fin n => (magneticLaw R 0 : Measure TemperedField))
    i)
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hF.aestronglyMeasurable]
  rfl

/-- All moments of a polynomial stay bounded as `R → ∞`. -/
theorem exists_poly_moment_le (hin : CriticalInputs Δ) {n : ℕ} (p : FieldPoly (Fin n)) :
    ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ R : ℝ in atTop,
      ∫ ω, |fieldEval p ω| ^ k ∂latticeCopies n R ≤ C := by
  have hint : ∀ (q : FieldPoly (Fin n)) (k : ℕ) {R : ℝ}, 1 ≤ R →
      Integrable (fun ω => |fieldEval q ω| ^ k) (latticeCopies n R) := fun q k R hR =>
    integrable_latticeCopies hR ((continuous_fieldEval q).abs.pow k)
      ((poly_integrable hin n q).1.abs.pow_const k)
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine fun k => ⟨|c| ^ k, Eventually.of_forall fun R => le_of_eq ?_⟩
    have h : ∀ ω : Fin n → TemperedField, fieldEval (MvPolynomial.C c) ω = c := fun ω =>
      MvPolynomial.eval_C c
    simp only [h, integral_const, probReal_univ, one_smul]
  | add p q hp hq =>
    intro k
    obtain ⟨C, hC⟩ := hp k
    obtain ⟨D, hD⟩ := hq k
    refine ⟨2 ^ (k - 1) * (C + D), ?_⟩
    filter_upwards [hC, hD, eventually_ge_atTop 1] with R h1 h2 hR
    calc ∫ ω, |fieldEval (p + q) ω| ^ k ∂latticeCopies n R
        ≤ ∫ ω, 2 ^ (k - 1) * (|fieldEval p ω| ^ k + |fieldEval q ω| ^ k) ∂latticeCopies n R := by
          refine integral_mono (hint _ k hR) (((hint p k hR).add (hint q k hR)).const_mul _)
            fun ω => ?_
          have h : fieldEval (p + q) ω = fieldEval p ω + fieldEval q ω := map_add _ p q
          simp only [h]
          exact (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) k).trans
            (add_pow_le (abs_nonneg _) (abs_nonneg _) k)
      _ = 2 ^ (k - 1) * (∫ ω, |fieldEval p ω| ^ k ∂latticeCopies n R
            + ∫ ω, |fieldEval q ω| ^ k ∂latticeCopies n R) := by
          rw [integral_const_mul, integral_add (hint p k hR) (hint q k hR)]
      _ ≤ _ := by gcongr
  | mul_X p x hp =>
    intro k
    obtain ⟨C, hC⟩ := hp (2 * k)
    have hlim := (moment_convergence hin 0 (2 * k) fun _ => x.2.1).2 (fun _ => 0)
      tendsto_const_nhds
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hlim
    set M := ∫ T : TemperedField, T x.2.1 ^ (2 * k) ∂(magneticLimit 0 : Measure TemperedField)
    refine ⟨C + (M + 1), ?_⟩
    filter_upwards [hC, hlim.eventually_le_const (lt_add_one M), eventually_ge_atTop 1]
      with R h1 h2 hR
    have hX : ∀ ω : Fin n → TemperedField,
        fieldEval (MvPolynomial.X x) ω = ω x.1 x.2.1 := fun ω => MvPolynomial.eval_X x
    have h3 : ∫ ω, |fieldEval (MvPolynomial.X x) ω| ^ (2 * k) ∂latticeCopies n R
        = ∫ T : TemperedField, T x.2.1 ^ (2 * k) ∂(magneticLaw R 0 : Measure TemperedField) := by
      simp only [hX, pow_mul, sq_abs]
      exact integral_one_copy R x.1 (F := fun T => (T x.2.1 ^ 2) ^ k)
        (((continuous_field_apply x.2.1).pow 2).pow k).measurable
    calc ∫ ω, |fieldEval (p * MvPolynomial.X x) ω| ^ k ∂latticeCopies n R
        ≤ ∫ ω, (|fieldEval p ω| ^ (2 * k) + |fieldEval (MvPolynomial.X x) ω| ^ (2 * k))
            ∂latticeCopies n R := by
          refine integral_mono (hint _ k hR) ((hint p _ hR).add (hint _ _ hR)) fun ω => ?_
          have h : fieldEval (p * MvPolynomial.X x) ω
              = fieldEval p ω * fieldEval (MvPolynomial.X x) ω := map_mul _ p _
          simp only [h, abs_mul, mul_pow, mul_comm 2 k, pow_mul]
          nlinarith [sq_nonneg (|fieldEval p ω| ^ k - |fieldEval (MvPolynomial.X x) ω| ^ k),
            sq_nonneg (|fieldEval p ω| ^ k), sq_nonneg (|fieldEval (MvPolynomial.X x) ω| ^ k)]
      _ = ∫ ω, |fieldEval p ω| ^ (2 * k) ∂latticeCopies n R
            + ∫ ω, |fieldEval (MvPolynomial.X x) ω| ^ (2 * k) ∂latticeCopies n R :=
          integral_add (hint p _ hR) (hint _ _ hR)
      _ ≤ _ := add_le_add h1 (h3.le.trans h2)

/-! ### Convergence of means -/

/-- A polynomial is a continuous function of finitely many smears of every copy. -/
theorem exists_fieldEval_eq {n : ℕ} (p : FieldPoly (Fin n)) :
    ∃ G : (Fin n → p.vars → ℝ) → ℝ, Continuous G ∧
      ∀ ω : Fin n → TemperedField, fieldEval p ω = G fun i x => ω i x.1.2.1 := by
  obtain ⟨p₀, hp₀⟩ := MvPolynomial.exists_rename_coe_vars_eq p
  refine ⟨fun z => MvPolynomial.eval (fun x : p.vars => z x.1.1 x) p₀, ?_, fun ω => ?_⟩
  · have h : ∀ q : MvPolynomial p.vars ℝ, Continuous fun z : Fin n → p.vars → ℝ =>
        MvPolynomial.eval (fun x : p.vars => z x.1.1 x) q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simpa only [MvPolynomial.eval_C] using continuous_const
      | add q r hq hr =>
        simp only [map_add]
        exact hq.add hr
      | mul_X q x hq =>
        simp only [map_mul, MvPolynomial.eval_X]
        exact hq.mul ((continuous_apply x).comp (continuous_apply x.1.1))
    exact h p₀
  · unfold fieldEval
    conv_lhs => rw [← hp₀]
    rw [MvPolynomial.eval_rename]
    rfl

/-- The mean of a function of finitely many smears of independent copies. -/
theorem integral_pi_map {n : ℕ} {J : Type} [Fintype J] (f : J → 𝓢(Space, ℝ))
    (μ : Measure TemperedField) [IsProbabilityMeasure μ] {G : (Fin n → J → ℝ) → ℝ}
    (hG : Continuous G) :
    ∫ z, G z ∂Measure.pi (fun _ : Fin n => μ.map fun (T : TemperedField) (j : J) => T (f j))
        = ∫ ω, G (fun i j => ω i (f j)) ∂Measure.pi (fun _ : Fin n => μ) ∧
      (Integrable G (Measure.pi fun _ : Fin n => μ.map fun (T : TemperedField) (j : J) => T (f j)) ↔
        Integrable (fun ω : Fin n → TemperedField => G fun i j => ω i (f j))
          (Measure.pi fun _ : Fin n => μ)) := by
  have hE : Measurable fun (T : TemperedField) (j : J) => T (f j) :=
    Measurable.of_eval fun j => (continuous_field_apply (f j)).measurable
  have hE' : Measurable fun (ω : Fin n → TemperedField) (i : Fin n) (j : J) => ω i (f j) :=
    Measurable.of_eval fun i => hE.comp (measurable_pi_apply i)
  have : IsProbabilityMeasure (μ.map fun (T : TemperedField) (j : J) => T (f j)) :=
    inferInstance
  have h := Measure.pi_map_pi (μ := fun _ : Fin n => μ)
    (f := fun (_ : Fin n) (T : TemperedField) (j : J) => T (f j)) fun _ => hE.aemeasurable
  rw [← h]
  exact ⟨integral_map hE'.aemeasurable hG.aestronglyMeasurable,
    integrable_map_measure hG.aestronglyMeasurable hE'.aemeasurable⟩

/-- **Convergence of means of polynomials in independent copies.** -/
theorem tendsto_poly_mean (hin : CriticalInputs Δ) {n : ℕ} (p : FieldPoly (Fin n)) {Φ : ℝ → ℝ}
    (hΦ : Continuous Φ) (hb : ∀ x, |Φ x| ≤ |x|) :
    Tendsto (fun R : ℝ => ∫ ω, Φ (fieldEval p ω) ∂latticeCopies n R) atTop
      (𝓝 (∫ ω, Φ (fieldEval p ω) ∂copiesLaw (Fin n))) := by
  obtain ⟨G, hG, hpG⟩ := exists_fieldEval_eq p
  let f : p.vars → 𝓢(Space, ℝ) := fun x => x.1.2.1
  let E : TemperedField → p.vars → ℝ := fun T j => T (f j)
  have hE : Continuous E := continuous_pi fun j => continuous_field_apply (f j)
  -- the laws of the smears converge, also for independent copies
  have h1 : Tendsto (fun R : ℝ => (magneticLaw R 0).map E) atTop (𝓝 ((magneticLimit 0).map E)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (tendsto_magneticLaw_const hin 0) hE
  have h2 : Tendsto (fun R : ℝ => ProbabilityMeasure.pi fun _ : Fin n => (magneticLaw R 0).map E)
      atTop (𝓝 (ProbabilityMeasure.pi fun _ : Fin n => (magneticLimit 0).map E)) :=
    ((ProbabilityMeasure.continuous_pi (ι := Fin n) (α := fun _ => p.vars → ℝ)).tendsto
      fun _ => (magneticLimit 0).map E).comp (tendsto_pi_nhds.mpr fun _ => h1)
  have hΦG : Continuous fun z => Φ (G z) := hΦ.comp hG
  -- the second moments are bounded
  obtain ⟨C, hC⟩ := exists_poly_moment_le hin p 2
  have h3 := (integrable_and_tendsto_of_sq_le h2 hΦG (C := C) (by
    filter_upwards [hC, eventually_ge_atTop 1] with R h4 hR
    have h5 := integral_pi_map (n := n) f (magneticLaw R 0 : Measure TemperedField) (hΦG.pow 2)
    have hI : Integrable (fun ω : Fin n → TemperedField => Φ (fieldEval p ω) ^ 2)
        (latticeCopies n R) :=
      integrable_latticeCopies hR ((hΦ.comp (continuous_fieldEval p)).pow 2)
        ((hΦ.measurable.comp (poly_integrable hin n p).1).pow_const 2)
    have hI2 : Integrable (fun ω : Fin n → TemperedField => |fieldEval p ω| ^ 2)
        (latticeCopies n R) :=
      integrable_latticeCopies hR ((continuous_fieldEval p).abs.pow 2)
        ((poly_integrable hin n p).1.abs.pow_const 2)
    have e : (fun ω : Fin n → TemperedField => Φ (fieldEval p ω) ^ 2)
        = fun ω => Φ (G fun i j => ω i (f j)) ^ 2 := funext fun ω => by rw [hpG]
    refine ⟨h5.2.mpr ?_, h5.1.le.trans ?_⟩
    · have := hI
      rwa [e] at this
    · refine le_trans (le_of_eq ?_) ((integral_mono hI hI2 fun ω => ?_).trans h4)
      · rw [e]
        rfl
      · have := pow_le_pow_left₀ (abs_nonneg _) (hb (fieldEval p ω)) 2
        rwa [sq_abs] at this)).2
  -- back to the fields
  have h6 : ∀ μ : ProbabilityMeasure TemperedField,
      ∫ z, Φ (G z) ∂(ProbabilityMeasure.pi fun _ : Fin n => μ.map E : Measure (Fin n → p.vars → ℝ))
        = ∫ ω, Φ (fieldEval p ω) ∂Measure.pi fun _ : Fin n => (μ : Measure TemperedField) := by
    intro μ
    simp only [hpG]
    exact (integral_pi_map (n := n) f (μ : Measure TemperedField) hΦG).1
  simp only [h6] at h3
  exact h3

/-- The absolute means of polynomials are limits of lattice means. -/
theorem tendsto_absMean (hin : CriticalInputs Δ) {n : ℕ} (p : FieldPoly (Fin n)) :
    Tendsto (fun R : ℝ => ∫ ω, |fieldEval p ω| ∂latticeCopies n R) atTop (𝓝 (absMean p)) :=
  tendsto_poly_mean hin p continuous_abs fun x => (abs_abs x).le

end IsingMag
