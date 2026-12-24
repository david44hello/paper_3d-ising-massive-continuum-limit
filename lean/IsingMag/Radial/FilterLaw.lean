-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.PolynomialDense
public import IsingMag.Radial.PolynomialLaw
public import IsingMag.Radial.Steps

/-!
# Test maps keep the joint law of all smeared spins

A map of tests that keeps the joint moments of the critical field keeps the law of the whole family of
smeared spins with tests off the origin.  The same holds for several independent copies, where each copy
may have its own map of tests and the copies may be permuted.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap BoundedContinuousFunction

namespace IsingMag

namespace OverlapFilter

variable {Δ : ℝ} {ι : Type}

/-! ### Values of polynomials -/

theorem eval_mul (p q : FieldPoly ι) (ω : ι → TemperedField) :
    fieldEval (p * q) ω = fieldEval p ω * fieldEval q ω := by simp [fieldEval]

theorem eval_sub (p q : FieldPoly ι) (ω : ι → TemperedField) :
    fieldEval (p - q) ω = fieldEval p ω - fieldEval q ω := by simp [fieldEval]

theorem eval_one (ω : ι → TemperedField) : fieldEval (1 : FieldPoly ι) ω = 1 := by simp [fieldEval]

theorem eval_C (c : ℝ) (ω : ι → TemperedField) :
    fieldEval (MvPolynomial.C c : FieldPoly ι) ω = c := by simp [fieldEval]

theorem eval_X (x : ι × OffTest) (ω : ι → TemperedField) :
    fieldEval (MvPolynomial.X x : FieldPoly ι) ω = ω x.1 x.2.1 := by simp [fieldEval]

theorem eval_sum {κ : Type*} (s : Finset κ) (p : κ → FieldPoly ι) (ω : ι → TemperedField) :
    fieldEval (∑ i ∈ s, p i) ω = ∑ i ∈ s, fieldEval (p i) ω := by simp [fieldEval]

theorem eval_prod {κ : Type*} (s : Finset κ) (p : κ → FieldPoly ι) (ω : ι → TemperedField) :
    fieldEval (∏ i ∈ s, p i) ω = ∏ i ∈ s, fieldEval (p i) ω := by simp [fieldEval]

/-- The values of all smeared spins. -/
noncomputable def config (ω : ι → TemperedField) : ι → OffTest → ℝ := fun i f => ω i f.1

/-- The value of a polynomial at given values of all smeared spins. -/
noncomputable def configEval (p : FieldPoly ι) (c : ι → OffTest → ℝ) : ℝ :=
  MvPolynomial.eval (fun x : ι × OffTest => c x.1 x.2) p

/-- A permutation of the copies together with a map of tests for every copy. -/
noncomputable def twist (σ : ι → ι) (θ : ι → OffTest → OffTest) : FieldPoly ι →ₐ[ℝ] FieldPoly ι :=
  MvPolynomial.rename fun x => (σ x.1, θ x.1 x.2)

/-- The values of the smeared spins after permutation and change of tests. -/
noncomputable def twistConfig (σ : ι → ι) (θ : ι → OffTest → OffTest) (ω : ι → TemperedField) :
    ι → OffTest → ℝ := fun i f => ω (σ i) (θ i f).1

theorem eval_twist (σ : ι → ι) (θ : ι → OffTest → OffTest) (p : FieldPoly ι)
    (ω : ι → TemperedField) :
    fieldEval (twist σ θ p) ω = configEval p (twistConfig σ θ ω) := by
  unfold fieldEval twist configEval twistConfig
  rw [MvPolynomial.eval_rename]
  rfl

theorem measurable_configEval [Countable ι] (p : FieldPoly ι) : Measurable (configEval p) := by
  unfold configEval
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using measurable_const
  | add p q hp hq =>
    simp only [map_add]
    exact Measurable.fun_add hp hq
  | mul_X p x hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact Measurable.fun_mul hp ((measurable_pi_apply x.2).comp (measurable_pi_apply x.1))

/-! ### One copy -/

/-- `θ` keeps all joint moments of the critical field. -/
def KeepsMoments (θ : OffTest → OffTest) : Prop :=
  ∀ (k : ℕ) (f : Fin k → OffTest),
    criticalMoment (fun i => (θ (f i)).1) = criticalMoment fun i => (f i).1

private theorem exp_abs_integrable (hin : CriticalInputs Δ) (f : 𝓢(Space, ℝ)) :
    Integrable (fun ω : TemperedField => Real.exp |ω f|) criticalFieldLaw := by
  let F : TemperedField → ℝ := fun ω => Real.exp |ω f|
  let f₂ : 𝓢(Space, ℝ) := (2 : ℝ) • f
  have hF : Continuous F := Real.continuous_exp.comp (continuous_field_apply f).abs
  obtain ⟨C, _, hC⟩ :=
    exists_exp_smear_le criticalCoupling_nonneg hin.limit.toZeroFieldMoments hin.plus
      0 |decaySeminorm f₂| (by norm_num) (abs_nonneg _)
  have hsq : ∀ᶠ R : ℝ in atTop,
      Integrable (fun ω : TemperedField => F ω ^ 2) (magneticLaw R 0 : Measure TemperedField) ∧
        (∫ ω : TemperedField, F ω ^ 2 ∂(magneticLaw R 0 : Measure TemperedField)) ≤ C := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hcomp : Continuous (fun σ : Site → Bool => F (blockField (criticalScale R) R σ) ^ 2) :=
      (hF.comp (continuous_blockField hR)).pow 2
    have hI : Integrable (fun σ : Site → Bool => F (blockField (criticalScale R) R σ) ^ 2)
        (scaleState R 0) := by
      have hcomplex : Integrable (fun σ : Site → Bool =>
          ((F (blockField (criticalScale R) R σ) ^ 2 : ℝ) : ℂ)) (scaleState R 0) :=
        integrable_complex_of_continuous (Complex.continuous_ofReal.comp hcomp) (scaleState R 0)
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_pow, sq_abs] using hcomplex.norm
    constructor
    · rw [magneticLaw_eq R 0]
      exact (integrable_map_measure (hF.pow 2).aestronglyMeasurable
        (continuous_blockField hR).measurable.aemeasurable).mpr hI
    · rw [integral_magneticLaw hR 0 (G := fun ω : TemperedField => F ω ^ 2)
        (hF.pow 2).aestronglyMeasurable]
      have hid (σ : Site → Bool) : F (blockField (criticalScale R) R σ) ^ 2 =
          Real.exp |spinSum (smearCoef criticalCoupling R f₂) σ| := by
        rw [← blockField_apply hR σ f₂]
        change (Real.exp |blockField (criticalScale R) R σ f|) ^ 2 =
          Real.exp |blockField (criticalScale R) R σ ((2 : ℝ) • f)|
        have hs : blockField (criticalScale R) R σ ((2 : ℝ) • f) =
            2 * blockField (criticalScale R) R σ f := by
          simpa only [smul_eq_mul] using
            map_smul (blockField (criticalScale R) R σ) (2 : ℝ) f
        rw [hs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), pow_two, ← Real.exp_add]
        congr 1
        ring
      simp_rw [hid]
      have hsmear : IsSmear criticalCoupling R |decaySeminorm f₂| (0 : Space)
          (smearCoef criticalCoupling R f₂) := by
        apply isSmear_smearCoef criticalCoupling_nonneg hR
        intro x
        simpa only [sub_zero] using
          (abs_le_decaySeminorm f₂ x).trans
            (mul_le_mul_of_nonneg_right (le_abs_self (decaySeminorm f₂)) (decay_pos x).le)
      simpa only [scaleState, zero_div] using
        hC R (0 : Space) (fun _ : Site => (0 : ℝ)) (smearCoef criticalCoupling R f₂) hR
          (by intro z; simp) hsmear
  change Integrable F (magneticLimit 0 : Measure TemperedField)
  exact (integrable_and_tendsto_of_sq_le (tendsto_magneticLaw_const hin 0) hF hsq).1

private theorem exp_mul_abs_integrable (hin : CriticalInputs Δ) (f : 𝓢(Space, ℝ)) {a : ℝ}
    (ha : 0 ≤ a) :
    Integrable (fun ω : TemperedField => Real.exp (a * |ω f|)) criticalFieldLaw := by
  have h := exp_abs_integrable hin (a • f)
  refine h.congr (Eventually.of_forall fun ω => ?_)
  simp only [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg ha]

private theorem measurable_smears {m : ℕ} (g : Fin m → OffTest) :
    Measurable fun (ω : TemperedField) (j : Fin m) => ω (g j).1 :=
  measurable_pi_iff.mpr fun j => (continuous_field_apply (g j).1).measurable

private theorem smears_exp_integrable (hin : CriticalInputs Δ) {m : ℕ} (g : Fin m → OffTest)
    (c : ℝ) : Integrable (fun y : Fin m → ℝ => Real.exp (c * ∑ i, |y i|))
      (criticalFieldLaw.map fun (ω : TemperedField) (j : Fin m) => ω (g j).1) := by
  have hc : Continuous fun y : Fin m → ℝ => Real.exp (c * ∑ i, |y i|) := by fun_prop
  rw [integrable_map_measure hc.aestronglyMeasurable (measurable_smears g).aemeasurable]
  have hdom : Integrable (fun ω : TemperedField =>
      1 + ∑ i, Real.exp (|c| * m * |ω (g i).1|)) criticalFieldLaw :=
    (integrable_const _).add (integrable_finset_sum _ fun i _ =>
      exp_mul_abs_integrable hin (g i).1 (by positivity))
  refine hdom.mono (hc.measurable.comp (measurable_smears g)).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  have hsum : 0 ≤ ∑ i, Real.exp (|c| * m * |ω (g i).1|) :=
    Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (by simpa using (Real.exp_pos _).le),
    Real.norm_of_nonneg (by linarith)]
  simp only [Function.comp_apply]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => |ω (g i).1|
  have h1 : c * ∑ i, |ω (g i).1| ≤ |c| * m * |ω (g i₀).1| := by
    have h2 : ∑ i, |ω (g i).1| ≤ m * |ω (g i₀).1| := by
      refine (Finset.sum_le_sum fun i _ => hi₀ i).trans ?_
      simp
    have h3 : 0 ≤ ∑ i, |ω (g i).1| := Finset.sum_nonneg fun i _ => abs_nonneg _
    calc c * ∑ i, |ω (g i).1| ≤ |c| * ∑ i, |ω (g i).1| :=
          mul_le_mul_of_nonneg_right (le_abs_self c) h3
      _ ≤ |c| * (m * |ω (g i₀).1|) := mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
      _ = _ := by ring
  have h4 : Real.exp (|c| * m * |ω (g i₀).1|) ≤ ∑ i, Real.exp (|c| * m * |ω (g i).1|) :=
    Finset.single_le_sum (f := fun i => Real.exp (|c| * m * |ω (g i).1|))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)
  linarith [Real.exp_le_exp.mpr h1]

/-- A monomial is a product over a list. -/
private theorem monomial_list {m : ℕ} (d : Fin m →₀ ℕ) :
    ∃ (N : ℕ) (e : Fin N → Fin m), ∀ x : Fin m → ℝ, ∏ j, x j ^ d j = ∏ i, x (e i) := by
  refine ⟨Fintype.card (Σ j, Fin (d j)), fun i => ((Fintype.equivFin (Σ j, Fin (d j))).symm i).1,
    fun x => ?_⟩
  rw [Equiv.prod_comp (Fintype.equivFin (Σ j, Fin (d j))).symm fun y => x y.1, Fintype.prod_sigma]
  simp

private theorem smears_poly_eq (hin : CriticalInputs Δ) {θ : OffTest → OffTest}
    (hθ : KeepsMoments θ) {m : ℕ} (f : Fin m → OffTest) (P : MvPolynomial (Fin m) ℝ) :
    ∫ ω : TemperedField, MvPolynomial.eval (fun j => ω (θ (f j)).1) P ∂criticalFieldLaw
      = ∫ ω : TemperedField, MvPolynomial.eval (fun j => ω (f j).1) P ∂criticalFieldLaw := by
  choose N e he using fun d : Fin m →₀ ℕ => monomial_list d
  have hint (g : Fin m → OffTest) (d : Fin m →₀ ℕ) :
      Integrable (fun ω : TemperedField => ∏ i, ω (g (e d i)).1) criticalFieldLaw := by
    simpa only [criticalFieldLaw] using (moment_convergence hin 0 (N d) fun i => (g (e d i)).1).1
  have hex (g : Fin m → OffTest) :
      ∫ ω : TemperedField, MvPolynomial.eval (fun j => ω (g j).1) P ∂criticalFieldLaw
        = ∑ d ∈ P.support, P.coeff d * criticalMoment fun i => (g (e d i)).1 := by
    simp only [MvPolynomial.eval_eq', he]
    rw [integral_finset_sum _ fun d _ => (hint g d).const_mul _]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [integral_const_mul, criticalMoment_eq hin]
  rw [hex fun j => θ (f j), hex f]
  exact Finset.sum_congr rfl fun d _ => by rw [hθ (N d) fun i => f (e d i)]

private theorem abs_integral_sub_le {α : Type*} [MeasurableSpace α] {ν₁ ν : Measure α}
    [IsProbabilityMeasure ν₁] (hle : ν₁ ≤ ν) {F P : α → ℝ} (hF : Integrable F ν₁)
    (hP : Integrable P ν₁) (hsq : Integrable (fun y => (F y - P y) ^ 2) ν) {η : ℝ} (hη : 0 < η)
    (h : ∫ y, (F y - P y) ^ 2 ∂ν < η ^ 2) : |∫ y, F y ∂ν₁ - ∫ y, P y ∂ν₁| ≤ η := by
  have hsq₁ : Integrable (fun y => (F y - P y) ^ 2) ν₁ := hsq.mono_measure hle
  have h1 : ∫ y, (F y - P y) ^ 2 ∂ν₁ ≤ η ^ 2 :=
    (integral_mono_measure hle (Eventually.of_forall fun y => sq_nonneg _) hsq).trans h.le
  rw [← integral_sub hF hP]
  refine (abs_integral_le_integral_abs).trans ?_
  have h2 : ∫ y, |F y - P y| ∂ν₁ ≤ ∫ y, (η / 2 + (2 * η)⁻¹ * (F y - P y) ^ 2) ∂ν₁ := by
    refine integral_mono (hF.sub hP).abs ((integrable_const _).add (hsq₁.const_mul _)) fun y => ?_
    have h3 : 0 ≤ (2 * η)⁻¹ * (|F y - P y| - η) ^ 2 := by positivity
    have h4 : (2 * η)⁻¹ * (|F y - P y| - η) ^ 2
        = η / 2 + (2 * η)⁻¹ * (F y - P y) ^ 2 - |F y - P y| := by
      rw [sub_sq, sq_abs]
      field_simp
      ring
    change |F y - P y| ≤ η / 2 + (2 * η)⁻¹ * (F y - P y) ^ 2
    linarith
  rw [integral_add (integrable_const _) (hsq₁.const_mul _), integral_const_mul] at h2
  simp only [integral_const, probReal_univ, one_smul, smul_eq_mul, one_mul] at h2
  have h5 : (2 * η)⁻¹ * ∫ y, (F y - P y) ^ 2 ∂ν₁ ≤ (2 * η)⁻¹ * η ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h6 : (2 * η)⁻¹ * η ^ 2 = η / 2 := by
    field_simp
  linarith

/-- The joint law of finitely many smeared spins does not change. -/
theorem finite_law (hin : CriticalInputs Δ) {θ : OffTest → OffTest} (hθ : KeepsMoments θ) {m : ℕ}
    (f : Fin m → OffTest) :
    (criticalFieldLaw.map fun (ω : TemperedField) (j : Fin m) => ω (θ (f j)).1)
      = criticalFieldLaw.map fun (ω : TemperedField) (j : Fin m) => ω (f j).1 := by
  set ν₁ := criticalFieldLaw.map fun (ω : TemperedField) (j : Fin m) => ω (θ (f j)).1 with hν₁
  set ν₂ := criticalFieldLaw.map fun (ω : TemperedField) (j : Fin m) => ω (f j).1 with hν₂
  haveI : IsProbabilityMeasure ν₁ :=
    inferInstance
  haveI : IsProbabilityMeasure ν₂ :=
    inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  have hexp (c : ℝ) : Integrable (fun y : Fin m → ℝ => Real.exp (c * ∑ i, |y i|)) (ν₁ + ν₂) :=
    (smears_exp_integrable hin (fun j => θ (f j)) c).add_measure (smears_exp_integrable hin f c)
  have hF : MemLp (fun y => F y) 2 (ν₁ + ν₂) :=
    MemLp.of_bound F.continuous.aestronglyMeasurable ‖F‖ (Eventually.of_forall F.norm_coe_le_norm)
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨P, hP2, hP⟩ := exists_polynomial_near (ν₁ + ν₂) hexp F hF
    (ε := (ε / 2) ^ 2) (by positivity)
  have hsq : Integrable (fun y => (F y - MvPolynomial.eval y P) ^ 2) (ν₁ + ν₂) :=
    (hF.sub hP2).integrable_sq
  have hP1 : Integrable (fun y => MvPolynomial.eval y P) (ν₁ + ν₂) := hP2.integrable (by norm_num)
  have hF1 : Integrable (fun y => F y) (ν₁ + ν₂) := hF.integrable (by norm_num)
  have hle₁ : ν₁ ≤ ν₁ + ν₂ := Measure.le_add_right le_rfl
  have hle₂ : ν₂ ≤ ν₁ + ν₂ := Measure.le_add_left le_rfl
  have h1 := abs_integral_sub_le hle₁ (hF1.mono_measure hle₁) (hP1.mono_measure hle₁) hsq
    (half_pos hε) hP
  have h2 := abs_integral_sub_le hle₂ (hF1.mono_measure hle₂) (hP1.mono_measure hle₂) hsq
    (half_pos hε) hP
  have hPc : Continuous fun y : Fin m → ℝ => MvPolynomial.eval y P := MvPolynomial.continuous_eval P
  have h3 : ∫ y, MvPolynomial.eval y P ∂ν₁ = ∫ y, MvPolynomial.eval y P ∂ν₂ := by
    rw [hν₁, hν₂, integral_map (measurable_smears fun j => θ (f j)).aemeasurable
      hPc.aestronglyMeasurable, integral_map (measurable_smears f).aemeasurable
      hPc.aestronglyMeasurable]
    exact smears_poly_eq hin hθ f P
  rw [h3] at h1
  rw [Real.dist_eq]
  have h4 := abs_sub_le (∫ y, F y ∂ν₁) (∫ y, MvPolynomial.eval y P ∂ν₂) (∫ y, F y ∂ν₂)
  rw [abs_sub_comm (∫ y, MvPolynomial.eval y P ∂ν₂)] at h4
  linarith

private theorem measurable_family (θ : OffTest → OffTest) :
    Measurable fun (ω : TemperedField) (f : OffTest) => ω (θ f).1 :=
  measurable_pi_iff.mpr fun f => (continuous_field_apply (θ f).1).measurable

/-- The law of the family of all smeared spins of one copy does not change. -/
theorem family_law (hin : CriticalInputs Δ) {θ : OffTest → OffTest} (hθ : KeepsMoments θ) :
    (criticalFieldLaw.map fun (ω : TemperedField) (f : OffTest) => ω (θ f).1)
      = criticalFieldLaw.map fun (ω : TemperedField) (f : OffTest) => ω f.1 := by
  classical
  have hid : Measurable fun (ω : TemperedField) (f : OffTest) => ω f.1 := measurable_family id
  refine IsProjectiveLimit.unique (P := fun I : Finset OffTest =>
    (criticalFieldLaw.map fun (ω : TemperedField) (f : OffTest) => ω f.1).map I.restrict)
    (fun I => ?_) (fun I => rfl)
  change _ = (criticalFieldLaw.map fun (ω : TemperedField) (f : OffTest) => ω f.1).map I.restrict
  rw [Measure.map_map (Finset.measurable_restrict I) (measurable_family θ),
    Measure.map_map (Finset.measurable_restrict I) hid]
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let g : Fin (Fintype.card I) → OffTest := fun j => (e.symm j).1
  have hre : Measurable fun (y : Fin (Fintype.card I) → ℝ) (x : I) => y (e x) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply (e x)
  have h := congrArg (Measure.map fun (y : Fin (Fintype.card I) → ℝ) (x : I) => y (e x))
    (finite_law hin hθ g)
  rw [Measure.map_map hre (measurable_smears fun j => θ (g j)),
    Measure.map_map hre (measurable_smears g)] at h
  convert h using 2
  · funext ω x
    simp [Finset.restrict, g]
  · funext ω x
    simp [Finset.restrict, g]

/-! ### Several copies -/

/-- The law of the family of all smeared spins of all copies does not change, if the copies are
permuted and the tests of each copy are mapped. -/
theorem twist_law (hin : CriticalInputs Δ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    {θ : Fin n → OffTest → OffTest} (hθ : ∀ i, KeepsMoments (θ i)) :
    (copiesLaw (Fin n)).map (twistConfig σ θ) = (copiesLaw (Fin n)).map config := by
  have hperm : MeasurePreserving (fun (ω : Fin n → TemperedField) (i : Fin n) => ω (σ i))
      (copiesLaw (Fin n)) (copiesLaw (Fin n)) := by
    have h := measurePreserving_piCongrLeft (fun _ : Fin n => criticalFieldLaw) σ.symm
    unfold copiesLaw
    convert h using 1
    funext ω i
    have h2 := Equiv.piCongrLeft_apply_apply (fun _ : Fin n => TemperedField) σ.symm ω (σ i)
    rw [Equiv.symm_apply_apply] at h2
    exact h2.symm
  have hpi (θ' : Fin n → OffTest → OffTest) :
      (copiesLaw (Fin n)).map (fun ω i (f : OffTest) => ω i (θ' i f).1)
        = Measure.pi fun i => criticalFieldLaw.map fun (ω : TemperedField) (f : OffTest) =>
            ω (θ' i f).1 := by
    haveI (i : Fin n) : IsProbabilityMeasure
        (criticalFieldLaw.map fun (ω : TemperedField) (f : OffTest) => ω (θ' i f).1) :=
      inferInstance
    exact Measure.pi_map_pi (μ := fun _ : Fin n => criticalFieldLaw)
      (f := fun i (ω : TemperedField) (f : OffTest) => ω (θ' i f).1)
      fun i => (measurable_family (θ' i)).aemeasurable
  have hmeas : Measurable fun (ω : Fin n → TemperedField) i (f : OffTest) => ω i (θ i f).1 :=
    measurable_pi_iff.mpr fun i => (measurable_family (θ i)).comp (measurable_pi_apply i)
  have h1 : (copiesLaw (Fin n)).map (twistConfig σ θ)
      = (copiesLaw (Fin n)).map (fun ω i (f : OffTest) => ω i (θ i f).1) := by
    conv_rhs => rw [← hperm.map_eq]
    rw [Measure.map_map hmeas hperm.measurable]
    rfl
  have h2 : (copiesLaw (Fin n)).map config
      = (copiesLaw (Fin n)).map (fun ω i (f : OffTest) => ω i ((fun _ => id) i f : OffTest).1) := rfl
  rw [h1, h2, hpi θ, hpi fun _ => id]
  congr 1
  funext i
  exact family_law hin (hθ i)

theorem measurable_twistConfig {n : ℕ} (σ : Fin n → Fin n) (θ : Fin n → OffTest → OffTest) :
    Measurable (twistConfig σ θ) :=
  measurable_pi_iff.mpr fun i => (measurable_family (θ i)).comp (measurable_pi_apply (σ i))

/-- The mean of a function of all smeared spins does not change. -/
theorem integral_twist (hin : CriticalInputs Δ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    {θ : Fin n → OffTest → OffTest} (hθ : ∀ i, KeepsMoments (θ i)) {F : (Fin n → OffTest → ℝ) → ℝ}
    (hF : Measurable F) :
    ∫ ω, F (twistConfig σ θ ω) ∂copiesLaw (Fin n) = ∫ ω, F (config ω) ∂copiesLaw (Fin n) := by
  have hc : Measurable (config : (Fin n → TemperedField) → Fin n → OffTest → ℝ) :=
    measurable_twistConfig id fun _ => id
  rw [← integral_map (measurable_twistConfig σ θ).aemeasurable hF.aestronglyMeasurable,
    ← integral_map hc.aemeasurable hF.aestronglyMeasurable, twist_law hin σ hθ]

/-! ### The maps in question -/

theorem keepsMoments_id : KeepsMoments id := fun _ _ => rfl

theorem keepsMoments_inversion (hcorr : CriticalCorrelations Δ) {θ : OffTest → OffTest}
    (hθ : IsInversionMap Δ θ) : KeepsMoments θ := fun k f =>
  hcorr.inversion k _ _ (fun i => (f i).2) fun i => hθ (f i)

theorem keepsMoments_scaling (hin : CriticalInputs Δ) {s : ℝ} (hs : 0 < s) {θ : OffTest → OffTest}
    (hθ : IsScalingMap Δ s θ) : KeepsMoments θ := criticalMoment_scaled hin hs hθ

theorem keepsMoments_rotation (hin : CriticalInputs Δ) {g : Space ≃ₗᵢ[ℝ] Space}
    {θ : OffTest → OffTest} (hθ : IsRotationMap g θ) : KeepsMoments θ :=
  criticalMoment_rotated hin g hθ

/-- The negative of a test. -/
noncomputable def negTest (f : OffTest) : OffTest := ⟨-f.1, by
  have h : (⇑(-f.1) : Space → ℝ) = -⇑f.1 := rfl
  refine ⟨?_, ?_⟩
  · rw [h]; exact f.2.1.neg
  · rw [h, tsupport_neg]; exact f.2.2⟩

theorem negTest_apply (f : OffTest) : (negTest f).1 = -f.1 := rfl

theorem tsupport_negTest (f : OffTest) :
    tsupport ((negTest f).1 : Space → ℝ) = tsupport (f.1 : Space → ℝ) := by
  have h : (⇑(-f.1) : Space → ℝ) = -⇑f.1 := rfl
  rw [negTest_apply, h, tsupport_neg]

theorem keepsMoments_neg (hin : CriticalInputs Δ) : KeepsMoments negTest := fun k f => by
  rw [criticalMoment_eq hin, criticalMoment_eq hin]
  have h := spin_reversal hin 0
  rw [neg_zero] at h
  have hc : Continuous fun ω : TemperedField => ∏ i, ω (f i).1 :=
    continuous_finsetProd _ fun i _ => continuous_field_apply (f i).1
  have h2 : ∫ ω : TemperedField, ∏ i, ω (f i).1 ∂criticalFieldLaw
      = ∫ ω : TemperedField, ∏ i, (-ω) (f i).1 ∂criticalFieldLaw := by
    unfold criticalFieldLaw
    conv_lhs => rw [← h]
    exact integral_map (continuous_neg.measurable.aemeasurable) hc.aestronglyMeasurable
  rw [h2]
  refine integral_congr_ae (Eventually.of_forall fun ω => Finset.prod_congr rfl fun i _ => ?_)
  exact map_neg ω (f i).1

end OverlapFilter

end IsingMag
