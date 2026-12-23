-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.Algebra
public import IsingMag.Lattice.EquationOfState

/-!
# Integrability and invariance of the means of polynomials in the field
-/

@[expose] public section

open Filter Topology MeasureTheory Set ProbabilityTheory
open scoped SchwartzMap

namespace IsingMag

variable {Δ : ℝ}

private theorem fieldEval_measurable {ι : Type} (p : FieldPoly ι) :
    Measurable (fieldEval p) := by
  classical
  change Measurable (fun ω : ι → TemperedField =>
    MvPolynomial.eval (fun x : ι × OffTest => ω x.1 x.2.1) p)
  induction p using MvPolynomial.induction_on with
  | C c =>
      simpa only [MvPolynomial.eval_C] using
        (measurable_const : Measurable (fun _ : ι → TemperedField => c))
  | add p q hp hq =>
      simpa only [map_add, Function.comp_def] using
        (measurable_add.comp (hp.prodMk hq))
  | mul_X p x hp =>
      simpa only [map_mul, MvPolynomial.eval_X, Function.comp_def] using
        (measurable_mul.comp
          (hp.prodMk ((continuous_field_apply x.2.1).measurable.comp
            (measurable_pi_apply x.1))))

private theorem smear_pow_integrable (hin : CriticalInputs Δ)
    (f : 𝓢(Space, ℝ)) (m : ℕ) :
    Integrable (fun ω : TemperedField => ω f ^ m) criticalFieldLaw := by
  simpa only [criticalFieldLaw, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] using
      (moment_convergence hin 0 m (fun _ : Fin m => f)).1

private theorem critical_smear_memLp (hin : CriticalInputs Δ)
    (f : 𝓢(Space, ℝ)) (q : ENNReal) (hq : q ≠ ⊤) :
    MemLp (fun ω : TemperedField => ω f) q criticalFieldLaw := by
  have hmeas : AEStronglyMeasurable
      (fun ω : TemperedField => ω f) criticalFieldLaw :=
    (continuous_field_apply f).aestronglyMeasurable
  by_cases hq0 : q = 0
  · subst q
    exact memLp_zero_iff_aestronglyMeasurable.mpr hmeas
  · obtain ⟨m, hm⟩ := exists_nat_gt q.toReal
    have hpow : Integrable
        (fun ω : TemperedField => ‖ω f‖ ^ (m : ℝ)) criticalFieldLaw := by
      simpa only [Real.rpow_natCast, norm_pow] using
        (smear_pow_integrable hin f m).norm
    apply (integrable_norm_rpow_iff hmeas hq0 hq).mp
    exact integrable_norm_rpow_of_le hmeas ENNReal.toReal_nonneg
      (by positivity) hm.le hpow

private theorem copy_smear_memLp (hin : CriticalInputs Δ)
    (n : ℕ) (x : Fin n × OffTest) (q : ENNReal) (hq : q ≠ ⊤) :
    MemLp (fun ω : Fin n → TemperedField => ω x.1 x.2.1)
      q (copiesLaw (Fin n)) := by
  change MemLp
    ((fun ω : TemperedField => ω x.2.1) ∘ Function.eval x.1)
    q (Measure.pi fun _ : Fin n => criticalFieldLaw)
  exact (critical_smear_memLp hin x.2.1 q hq).comp_measurePreserving
    (measurePreserving_eval (μ := fun _ : Fin n => criticalFieldLaw) x.1)

/-- Multiply an all-moments polynomial by one coordinate using Hölder's inequality. -/
private theorem fieldEval_mul_X_memLp (hin : CriticalInputs Δ)
    (n : ℕ) (p : FieldPoly (Fin n)) (x : Fin n × OffTest)
    (hp : ∀ r : ENNReal, r ≠ ⊤ →
      MemLp (fieldEval p) r (copiesLaw (Fin n)))
    (q : ENNReal) (hq : q ≠ ⊤) :
    MemLp (fieldEval (p * MvPolynomial.X x)) q (copiesLaw (Fin n)) := by
  by_cases hq0 : q = 0
  · subst q
    exact memLp_zero_iff_aestronglyMeasurable.mpr
      (fieldEval_measurable (p * MvPolynomial.X x)).aestronglyMeasurable
  · have h2q : (2 : ENNReal) * q ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) hq
    haveI : ENNReal.HolderTriple (2 * q) (2 * q) q := by
      first
      | infer_instance
      | constructor
        have hinv :
            ((2 : ENNReal) * q)⁻¹ = (2 : ENNReal)⁻¹ * q⁻¹ := by
          rw [ENNReal.mul_inv] <;> simp_all
        calc
          ((2 : ENNReal) * q)⁻¹ + ((2 : ENNReal) * q)⁻¹ =
              (2 : ENNReal)⁻¹ * q⁻¹ + (2 : ENNReal)⁻¹ * q⁻¹ := by
            simp only [hinv]
          _ = ((2 : ENNReal)⁻¹ + (2 : ENNReal)⁻¹) * q⁻¹ :=
            (add_mul _ _ _).symm
          _ = q⁻¹ := by
            rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
              one_mul]
    have hmul :=
      (hp (2 * q) h2q).mul (r := q)
        (copy_smear_memLp hin n x (2 * q) h2q)
    have heval : fieldEval (p * MvPolynomial.X x) =
        (fieldEval p * fun ω : Fin n → TemperedField => ω x.1 x.2.1) := by
      funext ω
      change
        MvPolynomial.eval (fun y : Fin n × OffTest => ω y.1 y.2.1)
            (p * MvPolynomial.X x) =
          MvPolynomial.eval (fun y : Fin n × OffTest => ω y.1 y.2.1) p *
            ω x.1 x.2.1
      rw [map_mul, MvPolynomial.eval_X]
    rw [heval]
    exact hmul

private theorem fieldEval_memLp (hin : CriticalInputs Δ)
    (n : ℕ) (p : FieldPoly (Fin n)) (q : ENNReal) (hq : q ≠ ⊤) :
    MemLp (fieldEval p) q (copiesLaw (Fin n)) := by
  classical
  induction p using MvPolynomial.induction_on generalizing q with
  | C c =>
      change MemLp (fun ω : Fin n → TemperedField =>
        MvPolynomial.eval
          (fun x : Fin n × OffTest => ω x.1 x.2.1) (MvPolynomial.C c))
        q (copiesLaw (Fin n))
      simp only [MvPolynomial.eval_C]
      exact memLp_const c
  | add p r hp hr =>
      change MemLp (fun ω : Fin n → TemperedField =>
        MvPolynomial.eval
          (fun x : Fin n × OffTest => ω x.1 x.2.1) (p + r))
        q (copiesLaw (Fin n))
      simp only [map_add]
      exact (hp q hq).add (hr q hq)
  | mul_X p x hp =>
      exact fieldEval_mul_X_memLp hin n p x hp q hq

/-- Polynomials in the smeared spins are measurable and have all moments. -/
theorem poly_integrable (hin : CriticalInputs Δ) : PolyIntegrable := by
  intro n p
  exact ⟨fieldEval_measurable p,
    fun q hq => fieldEval_memLp hin n p q hq⟩

/-- The joint moments of the critical field are the means of products under its law. -/
theorem criticalMoment_eq (hin : CriticalInputs Δ) {k : ℕ} (f : Fin k → 𝓢(Space, ℝ)) :
    criticalMoment f = ∫ ω : TemperedField, ∏ i, ω (f i) ∂criticalFieldLaw := by
  exact (zero_field_moments hin k f).limUnder_eq

/-- The lattice exponential bound passes to the critical law by the square-moment criterion. -/
private theorem critical_exp_abs_integrable (hin : CriticalInputs Δ)
    (f : 𝓢(Space, ℝ)) :
    Integrable (fun ω : TemperedField => Real.exp |ω f|) criticalFieldLaw := by
  let F : TemperedField → ℝ := fun ω => Real.exp |ω f|
  let f₂ : 𝓢(Space, ℝ) := (2 : ℝ) • f
  have hF : Continuous F :=
    Real.continuous_exp.comp (continuous_field_apply f).abs
  obtain ⟨C, _, hC⟩ :=
    exists_exp_smear_le criticalCoupling_nonneg
      hin.limit.toZeroFieldMoments hin.plus
      0 |decaySeminorm f₂| (by norm_num) (abs_nonneg _)
  have hsq : ∀ᶠ R : ℝ in atTop,
      Integrable (fun ω : TemperedField => F ω ^ 2)
          (magneticLaw R 0 : Measure TemperedField) ∧
        (∫ ω : TemperedField, F ω ^ 2
          ∂(magneticLaw R 0 : Measure TemperedField)) ≤ C := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hcomp : Continuous (fun σ : Site → Bool =>
        F (blockField (criticalScale R) R σ) ^ 2) :=
      (hF.comp (continuous_blockField hR)).pow 2
    have hI : Integrable (fun σ : Site → Bool =>
        F (blockField (criticalScale R) R σ) ^ 2) (scaleState R 0) := by
      have hcomplex : Integrable (fun σ : Site → Bool =>
          ((F (blockField (criticalScale R) R σ) ^ 2 : ℝ) : ℂ))
          (scaleState R 0) :=
        integrable_complex_of_continuous
          (Complex.continuous_ofReal.comp hcomp) (scaleState R 0)
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_pow, sq_abs] using
        hcomplex.norm
    constructor
    · rw [magneticLaw_eq R 0]
      exact (integrable_map_measure
        (hF.pow 2).aestronglyMeasurable
        (continuous_blockField hR).measurable.aemeasurable).mpr hI
    · rw [integral_magneticLaw hR 0
        (G := fun ω : TemperedField => F ω ^ 2)
        (hF.pow 2).aestronglyMeasurable]
      have hid (σ : Site → Bool) :
          F (blockField (criticalScale R) R σ) ^ 2 =
            Real.exp |spinSum (smearCoef criticalCoupling R f₂) σ| := by
        rw [← blockField_apply hR σ f₂]
        change (Real.exp |blockField (criticalScale R) R σ f|) ^ 2 =
          Real.exp |blockField (criticalScale R) R σ ((2 : ℝ) • f)|
        have hs :
            blockField (criticalScale R) R σ ((2 : ℝ) • f) =
              2 * blockField (criticalScale R) R σ f := by
          simpa only [smul_eq_mul] using
            map_smul (blockField (criticalScale R) R σ) (2 : ℝ) f
        rw [hs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          pow_two, ← Real.exp_add]
        congr 1
        ring
      simp_rw [hid]
      have hsmear :
          IsSmear criticalCoupling R |decaySeminorm f₂|
            (0 : Space) (smearCoef criticalCoupling R f₂) := by
        apply isSmear_smearCoef criticalCoupling_nonneg hR
        intro x
        simpa only [sub_zero] using
          (abs_le_decaySeminorm f₂ x).trans
            (mul_le_mul_of_nonneg_right
              (le_abs_self (decaySeminorm f₂))
              (decay_pos x).le)
      simpa only [scaleState, zero_div] using
        hC R (0 : Space) (fun _ : Site => (0 : ℝ))
          (smearCoef criticalCoupling R f₂) hR
          (by intro z; simp) hsmear
  change Integrable F (magneticLimit 0 : Measure TemperedField)
  exact (integrable_and_tendsto_of_sq_le
    (tendsto_magneticLaw_const hin 0) hF hsq).1

/-- Every real exponential of a smear is integrable under the critical law. -/
private theorem critical_exp_integrable (hin : CriticalInputs Δ)
    (f : 𝓢(Space, ℝ)) (a : ℝ) :
    Integrable (fun ω : TemperedField => Real.exp (a * ω f)) criticalFieldLaw := by
  have h := critical_exp_abs_integrable hin (a • f)
  have hc : Continuous (fun ω : TemperedField => Real.exp (a * ω f)) :=
    Real.continuous_exp.comp ((continuous_field_apply f).const_mul a)
  refine h.mono hc.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun ω => by
    calc
      ‖Real.exp (a * ω f)‖ = Real.exp (a * ω f) :=
        Real.norm_of_nonneg (Real.exp_pos _).le
      _ ≤ Real.exp |ω (a • f)| := by
        apply Real.exp_le_exp.mpr
        simpa only [map_smul, smul_eq_mul] using le_abs_self (a * ω f)
      _ = ‖Real.exp |ω (a • f)|‖ :=
        (Real.norm_of_nonneg (Real.exp_pos _).le).symm

/-- The characteristic function at one is the sum of its moment series. -/
private theorem char_integral_eq_series
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : Measurable X)
    (hexp : ∀ a : ℝ, Integrable (fun ω => Real.exp (a * X ω)) μ) :
    (∫ ω, Complex.exp ((X ω : ℂ) * Complex.I) ∂μ)
      = ∑' m : ℕ, (Complex.I ^ m / (m.factorial : ℂ)) * ((∫ ω, X ω ^ m ∂μ : ℝ) : ℂ) := by
  have habs : Integrable (fun ω => Real.exp |X ω|) μ := by
    refine ((hexp 1).add (hexp (-1))).mono (Real.measurable_exp.comp hX.abs).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, one_mul, neg_one_mul]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (add_pos (Real.exp_pos _) (Real.exp_pos _)).le]
    have h1 := Real.exp_pos (X ω)
    have h2 := Real.exp_pos (-X ω)
    rcases le_total 0 (X ω) with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  have hterm : ∀ m : ℕ, Integrable (fun ω => |X ω| ^ m / (m.factorial : ℝ)) μ := fun m =>
    habs.mono ((hX.abs.pow_const m).div_const _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.pow_div_factorial_le_exp _ (abs_nonneg _) m)
  let F : ℕ → Ω → ℂ := fun m ω => ((X ω : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)
  have hnorm : ∀ m ω, ‖F m ω‖ = |X ω| ^ m / (m.factorial : ℝ) := fun m ω => by
    simp only [F, norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_natCast]
  have hmeas : ∀ m, Measurable (F m) := fun m =>
    (((Complex.measurable_ofReal.comp hX).mul_const _).pow_const m).div_const _
  have hint : ∀ m, Integrable (F m) μ := fun m =>
    (hterm m).mono' (hmeas m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => (hnorm m ω).le)
  have hsum : Summable fun m => ∫ ω, ‖F m ω‖ ∂μ := by
    refine summable_of_sum_range_le (c := ∫ ω, Real.exp |X ω| ∂μ)
      (fun m => integral_nonneg fun ω => norm_nonneg _) fun n => ?_
    simp only [hnorm]
    rw [← integral_finset_sum _ fun m _ => hterm m]
    exact integral_mono (integrable_finset_sum _ fun m _ => hterm m) habs fun ω =>
      Real.sum_le_exp_of_nonneg (abs_nonneg _) n
  have hexpand : ∀ ω, Complex.exp ((X ω : ℂ) * Complex.I) = ∑' m, F m ω := fun ω => by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  simp only [hexpand]
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  refine tsum_congr fun m => ?_
  rw [← integral_complex_ofReal, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [F, mul_pow, Complex.ofReal_pow]
  ring

/-- Scalar moment determinacy in the presence of all real exponential moments. -/
private theorem char_integral_eq_of_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (h_expX : ∀ a : ℝ, Integrable (fun ω => Real.exp (a * X ω)) μ)
    (h_expY : ∀ a : ℝ, Integrable (fun ω => Real.exp (a * Y ω)) μ)
    (hmom : ∀ m : ℕ, (∫ ω, X ω ^ m ∂μ) = ∫ ω, Y ω ^ m ∂μ) :
    (∫ ω, Complex.exp ((X ω : ℂ) * Complex.I) ∂μ) =
      ∫ ω, Complex.exp ((Y ω : ℂ) * Complex.I) ∂μ := by
  rw [char_integral_eq_series μ X hX h_expX, char_integral_eq_series μ Y hY h_expY]
  simp only [hmom]

private theorem mvPolynomial_eval_continuous
    {σ A : Type*} [TopologicalSpace A]
    (p : MvPolynomial σ ℝ) (a : σ → A → ℝ)
    (ha : ∀ x, Continuous (a x)) :
    Continuous (fun z => MvPolynomial.eval (fun x => a x z) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
      simpa only [MvPolynomial.eval_C] using
        (continuous_const : Continuous (fun _ : A => c))
  | add p q hp hq =>
      simpa only [map_add, Function.comp_def] using
        (continuous_add.comp (hp.prodMk hq))
  | mul_X p x hp =>
      simpa only [map_mul, MvPolynomial.eval_X, Function.comp_def] using
        (continuous_mul.comp (hp.prodMk (ha x)))

/-- A map of tests that keeps all joint moments of tests off the origin keeps the joint law of finitely
many smeared spins, so it keeps the means and the absolute means of all polynomials. -/
theorem mean_mapTests (hin : CriticalInputs Δ) (θ : OffTest → OffTest)
    (hθ : ∀ (k : ℕ) (f : Fin k → OffTest),
      criticalMoment (fun i => (θ (f i)).1) = criticalMoment fun i => (f i).1)
    (n : ℕ) (p : FieldPoly (Fin n)) :
    fieldMean (mapTests θ p) = fieldMean p ∧ absMean (mapTests θ p) = absMean p := by
  classical
  have h_exp (f : 𝓢(Space, ℝ)) (a : ℝ) :
      Integrable (fun ω : TemperedField => Real.exp (a * ω f)) criticalFieldLaw :=
    critical_exp_integrable hin f a
  have h_mom (k : ℕ) (f : Fin k → OffTest) :
      (∫ ω : TemperedField, ∏ i, ω ((θ (f i)).1) ∂criticalFieldLaw) =
        ∫ ω : TemperedField, ∏ i, ω ((f i).1) ∂criticalFieldLaw := by
    rw [← criticalMoment_eq hin, ← criticalMoment_eq hin]
    exact hθ k f
  have h_linear_mom (k : ℕ) (f : Fin k → OffTest)
      (t : Fin k → ℝ) (m : ℕ) :
      (∫ ω : TemperedField, (∑ i, t i * ω ((θ (f i)).1)) ^ m
        ∂criticalFieldLaw) =
      ∫ ω : TemperedField, (∑ i, t i * ω ((f i).1)) ^ m
        ∂criticalFieldLaw := by
    have hI (g : Fin k → OffTest) (j : Fin m → Fin k) :
        Integrable (fun ω : TemperedField =>
          (∏ l, t (j l)) * ∏ l, ω ((g (j l)).1)) criticalFieldLaw := by
      simpa only [criticalFieldLaw] using
        ((moment_convergence hin 0 m (fun l => (g (j l)).1)).1.const_mul
          (∏ l, t (j l)))
    have h_expand (g : Fin k → OffTest) :
        (∫ ω : TemperedField, (∑ i, t i * ω ((g i).1)) ^ m
          ∂criticalFieldLaw) =
        ∑ j : Fin m → Fin k, (∏ l, t (j l)) *
          (∫ ω : TemperedField, ∏ l, ω ((g (j l)).1) ∂criticalFieldLaw) := by
      calc
        (∫ ω : TemperedField, (∑ i, t i * ω ((g i).1)) ^ m
            ∂criticalFieldLaw) =
            ∫ ω : TemperedField,
              ∑ j : Fin m → Fin k,
                (∏ l, t (j l)) * ∏ l, ω ((g (j l)).1)
              ∂criticalFieldLaw := by
          apply integral_congr_ae
          refine Filter.Eventually.of_forall fun ω => ?_
          simpa [Finset.prod_mul_distrib] using
            (Finset.sum_pow' (Finset.univ : Finset (Fin k))
              (fun i => t i * ω ((g i).1)) m)
        _ = ∑ j : Fin m → Fin k,
              ∫ ω : TemperedField,
                (∏ l, t (j l)) * ∏ l, ω ((g (j l)).1)
                ∂criticalFieldLaw :=
          integral_finset_sum _ (fun j _ => hI g j)
        _ = ∑ j : Fin m → Fin k, (∏ l, t (j l)) *
              (∫ ω : TemperedField, ∏ l, ω ((g (j l)).1)
                ∂criticalFieldLaw) := by
          simp_rw [integral_const_mul]
    rw [h_expand (fun i => θ (f i)), h_expand f]
    apply Finset.sum_congr rfl
    intro j _
    rw [h_mom m (fun l => f (j l))]
  have h_smear_mom (k : ℕ) (f : Fin k → OffTest)
      (t : Fin k → ℝ) (m : ℕ) :
      (∫ ω : TemperedField, ω (∑ i, t i • (θ (f i)).1) ^ m
        ∂criticalFieldLaw) =
      ∫ ω : TemperedField, ω (∑ i, t i • (f i).1) ^ m
        ∂criticalFieldLaw := by
    simpa only [map_sum, map_smul, smul_eq_mul] using
      h_linear_mom k f t m
  have h_char (k : ℕ) (f : Fin k → OffTest) (t : Fin k → ℝ) :
      (∫ ω : TemperedField,
        Complex.exp (((∑ j, t j * ω ((θ (f j)).1) : ℝ) : ℂ) * Complex.I)
          ∂criticalFieldLaw) =
      ∫ ω : TemperedField,
        Complex.exp (((∑ j, t j * ω ((f j).1) : ℝ) : ℂ) * Complex.I)
          ∂criticalFieldLaw := by
    have h := char_integral_eq_of_moments criticalFieldLaw
      (fun ω : TemperedField => ω (∑ j, t j • (θ (f j)).1))
      (fun ω : TemperedField => ω (∑ j, t j • (f j).1))
      (continuous_field_apply _).measurable
      (continuous_field_apply _).measurable
      (h_exp _) (h_exp _) (h_smear_mom k f t)
    simpa only [map_sum, map_smul, smul_eq_mul] using h
  have hv (k : ℕ) (g : Fin k → OffTest) :
      Measurable (fun ω : Fin n → TemperedField =>
        fun i : Fin n => fun j : Fin k => ω i ((g j).1)) := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact (continuous_field_apply ((g j).1)).measurable.comp
      (measurable_pi_apply i)
  have h_copy_law (k : ℕ) (f : Fin k → OffTest) :
      (copiesLaw (Fin n)).map
          (fun ω : Fin n → TemperedField =>
            fun i : Fin n => fun j : Fin k => ω i ((θ (f j)).1)) =
        (copiesLaw (Fin n)).map
          (fun ω : Fin n → TemperedField =>
            fun i : Fin n => fun j : Fin k => ω i ((f j).1)) := by
    apply Measure.ext_of_charFunDual
    funext L
    simp only [charFunDual_apply]
    rw [integral_map (hv k (fun j => θ (f j))).aemeasurable (by fun_prop),
      integral_map (hv k f).aemeasurable (by fun_prop)]
    let K (i : Fin n) : StrongDual ℝ (Fin k → ℝ) :=
      L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => Fin k → ℝ) i)
    have hL (z : Fin n → Fin k → ℝ) :
        L z = ∑ i, K i (z i) := by
      have hz : (∑ i : Fin n, Pi.single i (z i)) = z := by
        funext i
        simp [Finset.sum_apply, Pi.single_apply]
      calc
        L z = L (∑ i : Fin n, Pi.single i (z i)) :=
          congrArg L hz.symm
        _ = ∑ i : Fin n, L (Pi.single i (z i)) := by
          rw [map_sum]
        _ = ∑ i : Fin n, K i (z i) := rfl
    have h_factor (g : Fin k → OffTest) :
        (∫ ω : Fin n → TemperedField,
          Complex.exp ((L (fun i j => ω i ((g j).1)) : ℂ) * Complex.I)
            ∂copiesLaw (Fin n)) =
          ∏ i : Fin n, ∫ ω : TemperedField,
            Complex.exp ((K i (fun j => ω ((g j).1)) : ℂ) * Complex.I)
              ∂criticalFieldLaw := by
      calc
        (∫ ω : Fin n → TemperedField,
            Complex.exp ((L (fun i j => ω i ((g j).1)) : ℂ) * Complex.I)
              ∂copiesLaw (Fin n)) =
            ∫ ω : Fin n → TemperedField,
              Complex.exp (((∑ i, K i (fun j => ω i ((g j).1)) : ℝ) : ℂ) *
                Complex.I) ∂copiesLaw (Fin n) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun ω =>
            congrArg (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I)) (hL _)
        _ = ∫ ω : Fin n → TemperedField,
              ∏ i : Fin n,
                Complex.exp ((K i (fun j => ω i ((g j).1)) : ℂ) * Complex.I)
              ∂copiesLaw (Fin n) := by
          apply integral_congr_ae
          refine Filter.Eventually.of_forall fun ω => ?_
          change Complex.exp
              (((∑ i : Fin n, K i (fun j => ω i ((g j).1)) : ℝ) : ℂ) *
                Complex.I) =
            ∏ i : Fin n,
              Complex.exp ((K i (fun j => ω i ((g j).1)) : ℂ) * Complex.I)
          push_cast
          rw [Finset.sum_mul, Complex.exp_sum]
        _ = ∏ i : Fin n, ∫ ω : TemperedField,
              Complex.exp ((K i (fun j => ω ((g j).1)) : ℂ) * Complex.I)
                ∂criticalFieldLaw := by
          unfold copiesLaw
          exact integral_fintype_prod_eq_prod
            (μ := fun _ : Fin n => criticalFieldLaw)
            (f := fun i : Fin n => fun ω : TemperedField =>
              Complex.exp ((K i (fun j => ω ((g j).1)) : ℂ) * Complex.I))
    rw [h_factor (fun j => θ (f j)), h_factor f]
    apply Finset.prod_congr rfl
    intro i _
    have hsingle (j : Fin k) (r : ℝ) :
        (Pi.single j r : Fin k → ℝ) = r • Pi.single j 1 := by
      funext l
      by_cases h : j = l
      · subst l
        simp
      · simp [Pi.single_apply, h]
    have hK (z : Fin k → ℝ) :
        K i z = ∑ j, K i (Pi.single j 1) * z j := by
      have hz : (∑ j : Fin k, Pi.single j (z j)) = z := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      calc
        K i z = K i (∑ j : Fin k, Pi.single j (z j)) :=
          congrArg (K i) hz.symm
        _ = ∑ j : Fin k, K i (Pi.single j (z j)) := by
          rw [map_sum]
        _ = ∑ j, K i (Pi.single j 1) * z j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hsingle, map_smul]
          change z j * K i (Pi.single j 1) = K i (Pi.single j 1) * z j
          exact mul_comm _ _
    have hKi (g : Fin k → OffTest) :
        (∫ ω : TemperedField,
          Complex.exp ((K i (fun j => ω ((g j).1)) : ℂ) * Complex.I)
            ∂criticalFieldLaw) =
          ∫ ω : TemperedField,
            Complex.exp
              (((∑ j, K i (Pi.single j 1) * ω ((g j).1) : ℝ) : ℂ) *
                Complex.I) ∂criticalFieldLaw := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω =>
        congrArg (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I)) (hK _)
    rw [hKi (fun j => θ (f j)), hKi f]
    exact h_char k f (fun j => K i (Pi.single j 1))
  obtain ⟨p₀, hp₀⟩ := MvPolynomial.exists_rename_coe_vars_eq p
  let e : p.vars ≃ Fin (Fintype.card p.vars) := Fintype.equivFin _
  let f : Fin (Fintype.card p.vars) → OffTest := fun j => (e.symm j).1.2
  let G : (Fin n → Fin (Fintype.card p.vars) → ℝ) → ℝ :=
    fun z => MvPolynomial.eval (fun x : p.vars => z x.1.1 (e x)) p₀
  have hG : Continuous G := by
    exact mvPolynomial_eval_continuous p₀
      (fun (x : p.vars) (z : Fin n → Fin (Fintype.card p.vars) → ℝ) =>
        z x.1.1 (e x))
      (fun x => (continuous_apply (e x)).comp (continuous_apply x.1.1))
  have h_eval (a : Fin n × OffTest → ℝ) :
      MvPolynomial.eval a p =
        MvPolynomial.eval (fun x : p.vars => a x.1) p₀ := by
    calc
      MvPolynomial.eval a p =
          MvPolynomial.eval a (MvPolynomial.rename Subtype.val p₀) :=
        congrArg (MvPolynomial.eval a) hp₀.symm
      _ = MvPolynomial.eval (fun x : p.vars => a x.1) p₀ := by
        rw [MvPolynomial.eval_rename]
        rfl
  have hev (ω : Fin n → TemperedField) :
      fieldEval p ω = G (fun i j => ω i ((f j).1)) := by
    change MvPolynomial.eval (fun x : Fin n × OffTest => ω x.1 x.2.1) p = _
    rw [h_eval]
    change MvPolynomial.eval _ p₀ = MvPolynomial.eval _ p₀
    apply congrArg (fun a : p.vars → ℝ => MvPolynomial.eval a p₀)
    funext x
    simp [f]
  have hevθ (ω : Fin n → TemperedField) :
      fieldEval (mapTests θ p) ω = G (fun i j => ω i ((θ (f j)).1)) := by
    change MvPolynomial.eval (fun x : Fin n × OffTest => ω x.1 x.2.1)
      (MvPolynomial.rename (fun x : Fin n × OffTest => (x.1, θ x.2)) p) = _
    rw [MvPolynomial.eval_rename, h_eval]
    change MvPolynomial.eval _ p₀ = MvPolynomial.eval _ p₀
    apply congrArg (fun a : p.vars → ℝ => MvPolynomial.eval a p₀)
    funext x
    simp [Function.comp_def, f]
  have h_obs
      (H : (Fin n → Fin (Fintype.card p.vars) → ℝ) → ℝ)
      (hH : Continuous H) :
      (∫ ω : Fin n → TemperedField,
        H (fun i j => ω i ((θ (f j)).1)) ∂copiesLaw (Fin n)) =
        ∫ ω : Fin n → TemperedField,
          H (fun i j => ω i ((f j).1)) ∂copiesLaw (Fin n) := by
    calc
      (∫ ω : Fin n → TemperedField,
          H (fun i j => ω i ((θ (f j)).1)) ∂copiesLaw (Fin n)) =
          ∫ z, H z ∂((copiesLaw (Fin n)).map
            (fun ω : Fin n → TemperedField =>
              fun i : Fin n => fun j : Fin (Fintype.card p.vars) =>
                ω i ((θ (f j)).1))) :=
        (integral_map
          (hv _ (fun j => θ (f j))).aemeasurable
          hH.aestronglyMeasurable).symm
      _ = ∫ z, H z ∂((copiesLaw (Fin n)).map
            (fun ω : Fin n → TemperedField =>
              fun i : Fin n => fun j : Fin (Fintype.card p.vars) =>
                ω i ((f j).1))) := by
        rw [h_copy_law _ f]
      _ = ∫ ω : Fin n → TemperedField,
            H (fun i j => ω i ((f j).1)) ∂copiesLaw (Fin n) :=
        integral_map (hv _ f).aemeasurable hH.aestronglyMeasurable
  constructor
  · change (∫ ω, fieldEval (mapTests θ p) ω ∂copiesLaw (Fin n)) =
      ∫ ω, fieldEval p ω ∂copiesLaw (Fin n)
    simp_rw [hevθ, hev]
    exact h_obs G hG
  · change (∫ ω, |fieldEval (mapTests θ p) ω| ∂copiesLaw (Fin n)) =
      ∫ ω, |fieldEval p ω| ∂copiesLaw (Fin n)
    simp_rw [hevθ, hev]
    exact h_obs (fun z => |G z|) hG.abs

/-- Scaling keeps all joint moments. -/
theorem criticalMoment_scaled (hin : CriticalInputs Δ) {s : ℝ} (hs : 0 < s)
    {θ : OffTest → OffTest} (hθ : IsScalingMap Δ s θ) (k : ℕ) (f : Fin k → OffTest) :
    criticalMoment (fun i => (θ (f i)).1) = criticalMoment fun i => (f i).1 := by
  have htest (u : OffTest) :
      (θ u).1 = s ^ (-yh Δ) • dilateTest s u.1 := by
    ext x
    change (θ u).1 x = s ^ (-yh Δ) * dilateTest s u.1 x
    rw [dilateTest_eq hs]
    have hexp : -yh Δ = Δ - 3 := by
      unfold yh
      ring
    rw [hexp]
    exact hθ u x
  let Φ : TemperedField → TemperedField :=
    fun ω => s ^ (-yh Δ) • dilateField s ω
  have hΦ : Continuous Φ :=
    continuous_dilateField_smul (s ^ (-yh Δ)) s
  have hlaw : criticalFieldLaw.map Φ = criticalFieldLaw := by
    simpa only [criticalFieldLaw, Φ, mul_zero] using (dilation hin 0 s hs)
  have happly (ω : TemperedField) (u : OffTest) :
      ω ((θ u).1) = Φ ω u.1 := by
    change ω ((θ u).1) = s ^ (-yh Δ) * ω (dilateTest s u.1)
    rw [htest u]
    exact map_smul ω _ _
  have hF : Continuous (fun ω : TemperedField => ∏ i, ω ((f i).1)) := by
    exact continuous_finset_prod _ (fun i _ => continuous_field_apply ((f i).1))
  rw [criticalMoment_eq hin (fun i => (θ (f i)).1),
    criticalMoment_eq hin (fun i => (f i).1)]
  calc
    (∫ ω : TemperedField, ∏ i, ω ((θ (f i)).1) ∂criticalFieldLaw) =
        ∫ ω : TemperedField, ∏ i, Φ ω ((f i).1) ∂criticalFieldLaw := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω =>
        Finset.prod_congr rfl (fun i _ => happly ω (f i))
    _ = ∫ ω : TemperedField, ∏ i, ω ((f i).1) ∂(criticalFieldLaw.map Φ) := by
      exact (integral_map hΦ.measurable.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ ω : TemperedField, ∏ i, ω ((f i).1) ∂criticalFieldLaw := by
      rw [hlaw]

/-- Rotations keep all joint moments. -/
theorem criticalMoment_rotated (hin : CriticalInputs Δ) (g : Space ≃ₗᵢ[ℝ] Space)
    {θ : OffTest → OffTest} (hθ : IsRotationMap g θ) (k : ℕ) (f : Fin k → OffTest) :
    criticalMoment (fun i => (θ (f i)).1) = criticalMoment fun i => (f i).1 := by
  have hlim :=
    hin.limit.euclidean g.toAffineIsometryEquiv k
      (fun i => (f i).1) (fun i => (θ (f i)).1)
      (fun i x => hθ (f i) x) _
      (zero_field_moments hin k (fun i => (f i).1))
  exact hlim.limUnder_eq.trans (criticalMoment_eq hin (fun i => (f i).1)).symm

theorem poly_invariance (hin : CriticalInputs Δ) (hcorr : CriticalCorrelations Δ) :
    PolyInvariance Δ := by
  intro n θ hθ p
  refine mean_mapTests hin θ (fun k f => ?_) n p
  rcases hθ with h | ⟨s, hs, h⟩ | ⟨g, h⟩
  · exact hcorr.inversion k _ _ (fun i => (f i).2) fun i => h (f i)
  · exact criticalMoment_scaled hin hs h k f
  · exact criticalMoment_rotated hin g h k f

end IsingMag
