-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.CharLimit
public import IsingMag.Lattice.Tightness
public import IsingMag.Lattice.FieldMoments
public import IsingMag.Lattice.SchwartzSeparable
public import IsingMag.Lattice.Steps

/-!
# Convergence of the laws of `X_R` and of their moments

Let `t_R → t`.  The laws of `X_R` at the fields `t_R / s_R` are tight, and their characteristic
functionals converge to `charLimit`.  By Prokhorov's theorem they converge to the law
`magneticLimit t`, whose characteristic functional is `charLimit`.  The moments converge because the
exponential moments are bounded.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ENNReal

namespace IsingMag

/-! ### The distribution `X_R` -/

theorem continuous_field_apply (f : 𝓢(Space, ℝ)) : Continuous fun T : TemperedField => T f :=
  (continuous_apply f).comp
    (PointwiseConvergenceCLM.isEmbedding_coeFn (RingHom.id ℝ) 𝓢(Space, ℝ) ℝ).continuous

theorem blockField_apply {R : ℝ} (hR : 1 ≤ R) (σ : Site → Bool) (f : 𝓢(Space, ℝ)) :
    blockField (criticalScale R) R σ f = spinSum (smearCoef criticalCoupling R f) σ := by
  have h : blockField (criticalScale R) R σ f
      = (criticalScale R)⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z) :=
    strongField_apply _ hR σ f
  rw [h, spinSum, ← tsum_mul_left]
  exact tsum_congr fun z => by rw [smearCoef, mul_assoc]; rfl

theorem continuous_blockField {R : ℝ} (hR : 1 ≤ R) :
    Continuous (blockField (criticalScale R) R) := by
  refine (PointwiseConvergenceCLM.isEmbedding_coeFn (RingHom.id ℝ)
    𝓢(Space, ℝ) ℝ).isInducing.continuous_iff.mpr (continuous_pi fun f => ?_)
  have h : (fun σ => blockField (criticalScale R) R σ f)
      = spinSum (smearCoef criticalCoupling R f) := funext fun σ => blockField_apply hR σ f
  exact h ▸ continuous_spinSum (summable_smearCoef hR (test_schwartz f))

/-- The state of the critical model at the field `u / s_R`. -/
noncomputable abbrev scaleState (R u : ℝ) : Measure (Site → Bool) :=
  (fieldState criticalCoupling (fun _ => u / blockScale (stateCorr criticalCoupling) R) :
    Measure (Site → Bool))

theorem magneticLaw_eq (R u : ℝ) : (magneticLaw R u : Measure TemperedField)
    = (scaleState R u).map (blockField (criticalScale R) R) := rfl

theorem integral_magneticLaw {R : ℝ} (hR : 1 ≤ R) (u : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : TemperedField → E}
    (hG : AEStronglyMeasurable G (magneticLaw R u : Measure TemperedField)) :
    ∫ T, G T ∂(magneticLaw R u : Measure TemperedField)
      = ∫ σ, G (blockField (criticalScale R) R σ) ∂(scaleState R u) :=
  integral_map (continuous_blockField hR).measurable.aemeasurable hG

theorem continuous_exp_apply (f : 𝓢(Space, ℝ)) :
    Continuous fun T : TemperedField => Complex.exp ((T f : ℝ) * Complex.I) := by
  have := continuous_field_apply f
  fun_prop

theorem aestronglyMeasurable_exp_apply (f : 𝓢(Space, ℝ)) (μ : Measure TemperedField) :
    AEStronglyMeasurable (fun T : TemperedField => Complex.exp ((T f : ℝ) * Complex.I)) μ :=
  (continuous_exp_apply f).measurable.aestronglyMeasurable

/-- The characteristic functional of a law on distributions. -/
noncomputable def fieldChar (f : 𝓢(Space, ℝ)) (Q : ProbabilityMeasure TemperedField) : ℂ :=
  ∫ T : TemperedField, Complex.exp ((T f : ℝ) * Complex.I) ∂(Q : Measure TemperedField)

/-- The characteristic functional of the law of `X_R`. -/
theorem charFun_magneticLaw {R : ℝ} (hR : 1 ≤ R) (u : ℝ) (f : 𝓢(Space, ℝ)) :
    fieldChar f (magneticLaw R u)
      = charNum criticalCoupling (fun _ => u / blockScale (stateCorr criticalCoupling) R)
          (smearCoef criticalCoupling R f) := by
  rw [fieldChar, integral_magneticLaw hR u (aestronglyMeasurable_exp_apply f _)]
  simp only [blockField_apply hR]
  rfl

/-- The characteristic functional is continuous in the law. -/
theorem continuous_charFun (f : 𝓢(Space, ℝ)) : Continuous (fieldChar f) := by
  refine continuous_iff_continuousAt.mpr fun Q => ?_
  exact ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ |>.mp
    (tendsto_id (x := 𝓝 Q)) (BoundedContinuousFunction.ofNormedAddCommGroup _
      (continuous_exp_apply f) 1 fun T => (Complex.norm_exp_ofReal_mul_I _).le)

/-- Two laws with the same characteristic functional agree. -/
theorem law_eq_of_charFun {P Q : ProbabilityMeasure TemperedField}
    (h : ∀ f : 𝓢(Space, ℝ), fieldChar f P = fieldChar f Q) : P = Q := by
  haveI := secondCountable_schwartz
  have h1 : (P : Measure TemperedField) = (Q : Measure TemperedField) := law_ext _ _ h
  exact Subtype.ext h1

theorem abs_const_field_le {R u T : ℝ} (hR : 1 ≤ R) (hu : |u| ≤ T) (z : Site) :
    |(fun _ : Site => u / blockScale (stateCorr criticalCoupling) R) z|
      ≤ T / blockScale (stateCorr criticalCoupling) R := by
  have hs := blockScale_pos criticalCoupling_nonneg hR
  simp only [abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right hu hs.le

theorem eventually_abs_le (t : ℝ) : ∀ᶠ p : ℝ × ℝ in atTop ×ˢ 𝓝 t, 1 ≤ p.1 ∧ |p.2| ≤ |t| + 1 := by
  have h1 : Tendsto (fun p : ℝ × ℝ => |p.2|) (atTop ×ˢ 𝓝 t) (𝓝 |t|) := tendsto_snd.abs
  exact (tendsto_fst.eventually (eventually_ge_atTop 1)).and
    ((h1.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le)

/-- A joint limit gives the limit along every curve `(R, s(R))` with `s(R) → t`. -/
theorem tendsto_along {X : Type*} {l : Filter X} {F : ℝ → ℝ → X} {t : ℝ} {s : ℝ → ℝ}
    (hF : Tendsto (fun p : ℝ × ℝ => F p.1 p.2) (atTop ×ˢ 𝓝 t) l) (hs : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun R => F R (s R)) atTop l :=
  hF.comp (tendsto_id.prodMk hs)

/-! ### Convergence of the laws -/

section Critical

variable {Δ : ℝ} (hin : CriticalInputs Δ)

include hin

theorem critical_plusMean : Tendsto (plusMean criticalCoupling) atTop (𝓝 0) :=
  tendsto_plusMean criticalCoupling_nonneg hin.limit.toZeroFieldMoments hin.plus

/-- The laws of `X_R` for bounded `t` are tight. -/
theorem isTight_magneticLaw {T : ℝ} (hT : 0 ≤ T) :
    IsTightMeasureSet {μ : Measure TemperedField | ∃ Q ∈ {Q : ProbabilityMeasure TemperedField |
      ∃ R u : ℝ, 1 ≤ R ∧ |u| ≤ T ∧ Q = magneticLaw R u}, (Q : Measure TemperedField) = μ} := by
  obtain ⟨C, hC0, hC⟩ := exists_measure_exceed_le criticalCoupling_nonneg
    hin.limit.toZeroFieldMoments hin.plus T hT
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  rcases eq_or_ne ε ∞ with rfl | hε'
  · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε'
  set K : NNReal := ⟨C / ε.toReal, by positivity⟩ with hK
  have hK0 : (0 : ℝ) < K := by rw [hK]; change 0 < C / ε.toReal; positivity
  have hcont : Continuous (K • kernelSeminorm) :=
    continuous_const.mul continuous_kernelSeminorm
  refine ⟨polarSet (K • kernelSeminorm), isCompact_polarSet _ hcont, ?_⟩
  rintro _ ⟨_, ⟨R, u, hR, hu, rfl⟩, rfl⟩
  rw [magneticLaw_eq, Measure.map_apply (continuous_blockField hR).measurable
    (isClosed_polarSet _).measurableSet.compl]
  refine (measure_mono fun σ hσ => ?_).trans ((hC R K _ hR hK0 (abs_const_field_le hR hu)).trans ?_)
  · intro hall
    refine hσ fun f => ?_
    rw [blockField_apply hR]
    exact hall f
  · have h1 : C / (K : ℝ) = ε.toReal := by
      rw [hK]; change C / (C / ε.toReal) = _; field_simp
    rw [h1, ENNReal.ofReal_toReal hε']

/-- The characteristic functionals converge. -/
theorem tendsto_charFun (f : 𝓢(Space, ℝ)) (t : ℝ) :
    Tendsto (fun p : ℝ × ℝ => fieldChar f (magneticLaw p.1 p.2)) (atTop ×ˢ 𝓝 t)
      (𝓝 (charLimit criticalCoupling f t)) :=
  (tendsto_charNum criticalCoupling_nonneg hin.limit.toZeroFieldMoments hin.plus f t).congr'
    ((eventually_abs_le t).mono fun p hp => (charFun_magneticLaw hp.1 p.2 f).symm)

theorem exists_limit_magneticLaw (t : ℝ) : ∃ Q : ProbabilityMeasure TemperedField,
    Tendsto (fun p : ℝ × ℝ => magneticLaw p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 Q) := by
  set S : Set (ProbabilityMeasure TemperedField) :=
    {Q | ∃ R u : ℝ, 1 ≤ R ∧ |u| ≤ |t| + 1 ∧ Q = magneticLaw R u}
  have hcomp : IsCompact (closure S) :=
    isCompact_closure_of_isTightMeasureSet (isTight_magneticLaw hin (by positivity))
  have hmem : ∀ᶠ p : ℝ × ℝ in atTop ×ˢ 𝓝 t, magneticLaw p.1 p.2 ∈ closure S :=
    (eventually_abs_le t).mono fun p hp => subset_closure ⟨p.1, p.2, hp.1, hp.2, rfl⟩
  -- every cluster point has the characteristic functional `charLimit`
  have hchar : ∀ Q, MapClusterPt Q (atTop ×ˢ 𝓝 t) (fun p : ℝ × ℝ => magneticLaw p.1 p.2) →
      ∀ f : 𝓢(Space, ℝ), fieldChar f Q = charLimit criticalCoupling f t := fun Q hQ f => by
    have h1 := hQ.continuousAt_comp (continuous_charFun f).continuousAt
    exact eq_of_nhds_neBot (ClusterPt.mono h1 (tendsto_charFun hin f t))
  obtain ⟨Q, -, hQ⟩ := hcomp.exists_mapClusterPt_of_frequently hmem.frequently
  exact ⟨Q, hcomp.tendsto_nhds_of_unique_mapClusterPt hmem fun Q' _ hQ' =>
    law_eq_of_charFun fun f => (hchar Q' hQ' f).trans (hchar Q hQ f).symm⟩

theorem tendsto_magneticLaw_const (t : ℝ) :
    Tendsto (fun R : ℝ => magneticLaw R t) atTop (𝓝 (magneticLimit t)) := by
  obtain ⟨Q, hQ⟩ := exists_limit_magneticLaw hin t
  exact tendsto_nhds_limUnder (Exists.intro Q
    (tendsto_along (F := magneticLaw) hQ tendsto_const_nhds))

/-- The characteristic functional of the limit law. -/
theorem charFun_magneticLimit (f : 𝓢(Space, ℝ)) (t : ℝ) :
    fieldChar f (magneticLimit t) = charLimit criticalCoupling f t :=
  tendsto_nhds_unique
    (((continuous_charFun f).tendsto (magneticLimit t)).comp (tendsto_magneticLaw_const hin t))
    (tendsto_along (F := fun R u => fieldChar f (magneticLaw R u)) (tendsto_charFun hin f t)
      tendsto_const_nhds)

/-- **Convergence of the laws**, jointly in `R → ∞` and `u → t`. -/
theorem tendsto_magneticLaw (t : ℝ) :
    Tendsto (fun p : ℝ × ℝ => magneticLaw p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (magneticLimit t)) := by
  obtain ⟨Q, hQ⟩ := exists_limit_magneticLaw hin t
  have h : Q = magneticLimit t := law_eq_of_charFun fun f => by
    rw [charFun_magneticLimit hin f t]
    exact tendsto_nhds_unique (((continuous_charFun f).tendsto _).comp hQ) (tendsto_charFun hin f t)
  exact h ▸ hQ

/-! ### Convergence of the moments -/

theorem exists_sq_moment_le {ι : Type*} (s : Finset ι) (f : ι → 𝓢(Space, ℝ)) (t : ℝ) :
    ∃ C : ℝ, ∀ᶠ p : ℝ × ℝ in atTop ×ˢ 𝓝 t,
      Integrable (fun T : TemperedField => (∏ i ∈ s, T (f i)) ^ 2)
          (magneticLaw p.1 p.2 : Measure TemperedField) ∧
        ∫ T : TemperedField, (∏ i ∈ s, T (f i)) ^ 2 ∂(magneticLaw p.1 p.2 : Measure TemperedField)
          ≤ C := by
  choose N hN using fun i => (test_schwartz (f i)).bound
  have hN0 : ∀ i, 0 ≤ N i := fun i =>
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hN i 0)) (decay_pos 0)
  obtain ⟨C, -, hC⟩ := exists_exp_sum_smear_le criticalCoupling_nonneg hin.limit.toZeroFieldMoments
    hin.plus (|t| + 1) (2 * ∑ i ∈ s, N i) (by positivity)
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => hN0 i)) s
  refine ⟨C, (eventually_abs_le t).mono fun p hp => ?_⟩
  have hc : Continuous fun T : TemperedField => (∏ i ∈ s, T (f i)) ^ 2 :=
    (continuous_finsetProd _ fun i _ => continuous_field_apply (f i)).pow 2
  have hcX : ∀ i, Continuous (spinSum (smearCoef criticalCoupling p.1 (f i))) := fun i =>
    continuous_spinSum (summable_smearCoef hp.1 (test_schwartz _))
  constructor
  · rw [magneticLaw_eq, integrable_map_measure hc.measurable.aestronglyMeasurable
      (continuous_blockField hp.1).measurable.aemeasurable]
    exact integrable_of_continuous (hc.comp (continuous_blockField hp.1)) _
  · rw [integral_magneticLaw hp.1 p.2 hc.measurable.aestronglyMeasurable]
    simp only [blockField_apply hp.1]
    have h1 := hC p.1 (fun _ => 0) (fun _ => p.2 / blockScale (stateCorr criticalCoupling) p.1)
      (fun i z => 2 * smearCoef criticalCoupling p.1 (f i) z) hp.1
      (abs_const_field_le hp.1 hp.2) fun i hi => ?_
    · refine le_trans (integral_mono ?_ ?_ fun σ => ?_) h1
      · exact integrable_of_continuous ((continuous_finsetProd _ fun i _ => hcX i).pow 2) _
      · refine integrable_of_continuous (Real.continuous_exp.comp
          (continuous_finsetSum _ fun i _ => ?_)) _
        simp only [spinSum_const_mul]
        exact (continuous_const.mul (hcX i)).abs
      · simp only [spinSum_const_mul]
        rw [← Finset.prod_pow, Real.exp_sum]
        refine Finset.prod_le_prod₀ (fun i _ => sq_nonneg _) fun i _ => ?_
        set x := spinSum (smearCoef criticalCoupling p.1 (f i)) σ
        have h2 : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
        rw [abs_mul, abs_two, two_mul, Real.exp_add, ← sq_abs, sq]
        exact mul_le_mul h2 h2 (abs_nonneg _) (Real.exp_pos _).le
    · intro z
      have h2 := isSmear_smearCoef (β := criticalCoupling) criticalCoupling_nonneg hp.1 (y := 0)
        (f := fun x => 2 * f i x) (N := 2 * ∑ i ∈ s, N i) (fun x => by
          rw [abs_mul, abs_two, sub_zero, mul_assoc]
          refine mul_le_mul_of_nonneg_left ((hN i x).trans ?_) zero_le_two
          exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hN0 i) hi)
            (decay_pos x).le) z
      refine le_trans (le_of_eq ?_) h2
      simp only [smearCoef]
      congr 1; ring

/-- **Convergence of the moments**, jointly in `R → ∞` and `u → t`. -/
theorem tendsto_moment {ι : Type*} (s : Finset ι) (f : ι → 𝓢(Space, ℝ)) (t : ℝ) :
    Integrable (fun T : TemperedField => ∏ i ∈ s, T (f i))
        (magneticLimit t : Measure TemperedField) ∧
      Tendsto (fun p : ℝ × ℝ => ∫ T : TemperedField, ∏ i ∈ s, T (f i)
        ∂(magneticLaw p.1 p.2 : Measure TemperedField)) (atTop ×ˢ 𝓝 t)
        (𝓝 (∫ T : TemperedField, ∏ i ∈ s, T (f i) ∂(magneticLimit t : Measure TemperedField))) := by
  obtain ⟨C, hC⟩ := exists_sq_moment_le hin s f t
  exact integrable_and_tendsto_of_sq_le (tendsto_magneticLaw hin t)
    (continuous_finsetProd _ fun i _ => continuous_field_apply (f i)) hC

end Critical

end IsingMag
