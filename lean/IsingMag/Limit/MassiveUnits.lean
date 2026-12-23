-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.MassiveScale

/-!
# The field in the unit `√(χ ξ³)`

* `massSmul a`: multiplication of a distribution by `a`.
* `mass_tendsto_smul`: laws with a common bound of the exponential moments keep converging, with all
  moments, if they are multiplied by a convergent sequence of numbers.
* `thermalLaw_eq`: the law of the rescaled field is the image of `massLaw β ξ` under multiplication by
  `massUnit β`, and this factor converges.
* `mass_covarianceMeasure_smul`, `mass_reflection_positive_smul`: multiples of a field.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate

namespace IsingMag

/-! ### Multiples of a field -/

/-- Multiplication of a distribution by `a`. -/
noncomputable def massSmul (a : ℝ) (T : StrongField) : StrongField := a • T

theorem massSmul_apply (a : ℝ) (T : StrongField) (f : 𝓢(Space, ℝ)) : massSmul a T f = a * T f := rfl

theorem measurable_massSmul (a : ℝ) : Measurable (massSmul a) :=
  strong_measurable_of_apply fun f => (continuous_const.mul (strong_continuous_apply f)).measurable

theorem mass_measurable_prod {k : ℕ} (f : Fin k → 𝓢(Space, ℝ)) :
    Measurable fun T : StrongField => ∏ i, T (f i) :=
  (continuous_finsetProd _ fun i _ => strong_continuous_apply (f i)).measurable

theorem mass_smul_moment (a : ℝ) (P : ProbabilityMeasure StrongField) {k : ℕ} (f : Fin k → 𝓢(Space, ℝ)) :
    ∫ T : StrongField, ∏ i, T (f i) ∂(P.map (massSmul a) : Measure StrongField)
      = a ^ k * ∫ T : StrongField, ∏ i, T (f i) ∂(P : Measure StrongField) := by
  rw [mass_integral_map (measurable_massSmul a) P (mass_measurable_prod f), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun T => ?_)
  simp only [massSmul_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem ExpBound.smul {K : ℝ → ℝ} {P : ProbabilityMeasure StrongField} (h : ExpBound K P) {a A : ℝ}
    (ha : |a| ≤ A) : ExpBound (fun b => K (A * |b|)) (P.map (massSmul a)) := by
  intro b f hf
  have h1 : ∀ T : StrongField, Real.exp |massSmul a T f| = Real.exp |T (a • f)| := fun T => by
    rw [massSmul_apply, map_smul, smul_eq_mul]
  have h2 : decaySeminorm (a • f) ≤ A * |b| := by
    rw [map_smul_eq_mul, Real.norm_eq_abs]
    exact mul_le_mul ha (hf.trans (le_abs_self b)) (apply_nonneg _ _) ((abs_nonneg a).trans ha)
  obtain ⟨h3, h4⟩ := h _ _ h2
  refine ⟨mass_integrable_map (measurable_massSmul a) (mass_continuous_exp f).measurable ?_, ?_⟩
  · simp only [h1]
    exact h3
  · rw [mass_integral_map (measurable_massSmul a) P (mass_continuous_exp f).measurable]
    simp only [h1]
    exact h4

/-- **Multiples of convergent fields.** -/
theorem mass_tendsto_smul {ι : Type*} {l : Filter ι} [l.NeBot] {μ : ι → ProbabilityMeasure StrongField}
    {P : ProbabilityMeasure StrongField} {K : ℝ → ℝ} (hμ : ∀ᶠ i in l, ExpBound K (μ i))
    (hP : ExpBound K P) (hmom : ∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
      Tendsto (fun i => ∫ T : StrongField, ∏ j, T (f j) ∂(μ i : Measure StrongField)) l
        (𝓝 (∫ T : StrongField, ∏ j, T (f j) ∂(P : Measure StrongField)))) {a : ι → ℝ} {a₀ : ℝ}
    (ha : Tendsto a l (𝓝 a₀)) :
    Tendsto (fun i => (μ i).map (massSmul (a i))) l (𝓝 (P.map (massSmul a₀))) ∧
      ∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
        Integrable (fun T : StrongField => ∏ j, T (f j)) (P.map (massSmul a₀) : Measure StrongField) ∧
        Tendsto (fun i => ∫ T : StrongField, ∏ j, T (f j) ∂((μ i).map (massSmul (a i)) : Measure StrongField)) l
          (𝓝 (∫ T : StrongField, ∏ j, T (f j) ∂(P.map (massSmul a₀) : Measure StrongField))) := by
  have hbound : ∀ᶠ i in l, ExpBound (fun b => K ((|a₀| + 1) * |b|)) ((μ i).map (massSmul (a i))) := by
    filter_upwards [hμ, ha.abs.eventually_lt_const (lt_add_one |a₀|)] with i hi hai
    exact hi.smul hai.le
  have hlim : ∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
      Tendsto (fun i => ∫ T : StrongField, ∏ j, T (f j) ∂((μ i).map (massSmul (a i)) : Measure StrongField)) l
        (𝓝 (∫ T : StrongField, ∏ j, T (f j) ∂(P.map (massSmul a₀) : Measure StrongField))) := fun k f => by
    simp only [mass_smul_moment]
    exact (ha.pow k).mul (hmom k f)
  obtain ⟨X, hX, hXm, hXp⟩ := strong_exists_limit_of_moments decaySeminorm continuous_decaySeminorm
    (l := l) (μ := fun i => (μ i).map (massSmul (a i)))
    (M := fun f n => ∫ T : StrongField, T f ^ n ∂(P.map (massSmul a₀) : Measure StrongField))
    (fun b => ⟨K ((|a₀| + 1) * |b|), hbound.mono fun i hi f hf => hi b f hf⟩) fun f n => by
      have h1 := hlim n fun _ => f
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
  have hXP : X = P.map (massSmul a₀) :=
    mass_law_ext (ExpBound.of_tendsto hbound hX).integrable
      (hP.smul (le_refl |a₀|)).integrable hXm
  rw [hXP] at hX hXp
  exact ⟨hX, fun k f => ⟨(hXp Finset.univ f).1, hlim k f⟩⟩

/-- The image of a multiple in the space with the pointwise topology. -/
theorem mass_smul_toPointwise (a : ℝ) (P : ProbabilityMeasure StrongField) :
    ((P.map (massSmul a) : Measure StrongField)).map toPointwise
      = ((P.map toPointwise : ProbabilityMeasure TemperedField) : Measure TemperedField).map
        fun T => a • T := by
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map strong_measurable_toPointwise (measurable_massSmul a),
    Measure.map_map (continuous_const_smul a).measurable strong_measurable_toPointwise]
  rfl

/-- The covariance measure of a multiple. -/
theorem mass_covarianceMeasure_smul {μ : Measure TemperedField} {Γ : Measure Space}
    (h : IsCovarianceMeasure μ Γ) (a : ℝ) :
    IsCovarianceMeasure (μ.map fun T => a • T) (ENNReal.ofReal (a ^ 2) • Γ) := by
  have := h.finite
  refine ⟨Γ.smul_finite ENNReal.ofReal_ne_top, fun f g => ?_⟩
  have h1 := h.covariance f g
  rw [ProbabilityTheory.covariance_map_fun (continuous_eval f).measurable.aestronglyMeasurable
    (continuous_eval g).measurable.aestronglyMeasurable (continuous_const_smul a).measurable.aemeasurable]
  change ProbabilityTheory.covariance (fun T : TemperedField => a * T f) (fun T => a * T g) μ = _
  rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right, h1,
    integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg a), smul_eq_mul]
  ring

/-- Multiples of a reflection positive field are reflection positive. -/
theorem mass_reflection_positive_smul {μ : Measure TemperedField} (a : ℝ)
    (h : ∀ F : TemperedField → ℂ, IsHalfSpaceCylinder F →
      0 ≤ (∫ ω, conj (F (pullField timeReflection ω)) * F ω ∂μ).re ∧
        (∫ ω, conj (F (pullField timeReflection ω)) * F ω ∂μ).im = 0)
    {F : TemperedField → ℂ} (hF : IsHalfSpaceCylinder F) :
    0 ≤ (∫ ω, conj (F (pullField timeReflection ω)) * F ω ∂(μ.map fun T => a • T)).re ∧
      (∫ ω, conj (F (pullField timeReflection ω)) * F ω ∂(μ.map fun T => a • T)).im = 0 := by
  have hc : Continuous fun ω => conj (F (pullField timeReflection ω)) * F ω :=
    (Complex.continuous_conj.comp (hF.continuous.comp (continuous_pullField _))).mul hF.continuous
  rw [integral_map (continuous_const_smul a).measurable.aemeasurable hc.measurable.aestronglyMeasurable]
  exact h _ (hF.comp_map (Φ := fun T => a • T) (A := id) (a := a) (fun T f => rfl) fun f h1 h2 => ⟨h1, h2⟩)

/-! ### The unit of the field -/

/-- The factor `s_ξ / √(χ ξ³)` between the field in the critical unit and the rescaled field. -/
noncomputable def massUnit (β : ℝ) : ℝ := criticalScale (thermalLength β) / thermalScale β

theorem mass_thermal_apply {β : ℝ} (hξ : 1 ≤ thermalLength β) (σ : Site → Bool) :
    strongField (thermalScale β) (thermalLength β) σ
      = massSmul (massUnit β) (strongField (criticalScale (thermalLength β)) (thermalLength β) σ) := by
  ext f
  have hs := criticalScale_pos hξ
  rw [massSmul_apply, mass_apply _ hξ, mass_apply _ hξ, massUnit]
  field_simp

theorem thermalLaw_eq {β : ℝ} (hξ : 1 ≤ thermalLength β) :
    thermalLaw β = (massLaw β (thermalLength β)).map (massSmul (massUnit β)) := by
  refine Subtype.ext ?_
  change (thermalLaw β : Measure StrongField)
    = ((massLaw β (thermalLength β)).map (massSmul (massUnit β)) : Measure StrongField)
  rw [thermalLaw, massLaw, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, Measure.map_map (measurable_massSmul _) (mass_measurable _ _)]
  exact congrArg (fun F => Measure.map F (fieldState β 0 : Measure (Site → Bool)))
    (funext fun σ => mass_thermal_apply hξ σ)

theorem massUnit_eq {β : ℝ} (hξ : 1 ≤ thermalLength β) (hχ : 0 < thermalChi β) :
    massUnit β = (√(massRatio β (thermalLength β)))⁻¹ := by
  have hs := criticalScale_pos hξ
  have hξ0 : 0 < thermalLength β := by linarith
  have h1 : massRatio β (thermalLength β)
      = thermalChi β * thermalLength β ^ 3 / criticalScale (thermalLength β) ^ 2 := by
    rw [massRatio]; ring
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hs.le, inv_div, massUnit, thermalScale]

end IsingMag
