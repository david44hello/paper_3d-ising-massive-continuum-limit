-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.LimitLaw
public import IsingMag.Limit.ResponseFamily

/-!
# The hypotheses of the nonlinear response from the massive scaling limit

* `resp_continuous_strongField`: the rescaled field is a continuous function of the spins, for the strong
  dual topology.
* `resp_integral_thermalLaw`: so the moments of the law `thermalLaw β` are those of the smears.
* `IsMassiveLimit.fourth_ne`: the fourth moments of the limit law are not those of a Gaussian field, because
  at short distances the field is a multiple of the critical one.
* `IsMassiveLimit.thermalFamily`: a massive scaling limit has the properties `ThermalFamily`, if the length
  tends to infinity, the field unit is at least a multiple of the critical scale, and the pair function has
  the exponential tail.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ m : ℝ} {𝒳 : ProbabilityMeasure StrongField}

/-- The rescaled field depends continuously on the spins, for the strong dual topology. -/
theorem resp_continuous_strongField (s : ℝ) {R : ℝ} (hR : 1 ≤ R) : Continuous (strongField s R) := by
  refine continuous_iff_continuousAt.mpr fun σ₀ => ?_
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  rw [(ContinuousLinearMap.hasBasis_nhds_zero (σ := RingHom.id ℝ) (E := 𝓢(Space, ℝ)) (F := ℝ)).tendsto_right_iff]
  rintro ⟨B, V⟩ ⟨hB, hV⟩
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨r, hr, hrB⟩ := ((schwartz_withSeminorms ℝ Space ℝ).isVonNBounded_iff_finset_seminorm_bounded.mp hB)
    (Finset.Iic (4, 0))
  have hdec := summable_decay hR
  -- the distance of two configurations
  let D : (Site → Bool) → ℝ := fun σ => ∑' z : Site, decay (scaled R z) * |spin (σ z) - spin (σ₀ z)|
  have hspin : ∀ (σ : Site → Bool) (z : Site), |spin (σ z) - spin (σ₀ z)| ≤ 2 := fun σ z => by
    refine (abs_sub _ _).trans ?_
    rw [abs_spin, abs_spin]
    norm_num
  have hDb : ∀ (σ : Site → Bool) (z : Site),
      ‖decay (scaled R z) * |spin (σ z) - spin (σ₀ z)|‖ ≤ decay (scaled R z) * 2 := fun σ z => by
    rw [norm_mul, Real.norm_of_nonneg (decay_pos _).le, Real.norm_eq_abs, abs_abs]
    exact mul_le_mul_of_nonneg_left (hspin σ z) (decay_pos _).le
  have hDc : Continuous D := continuous_tsum
    (fun z => continuous_const.mul ((continuous_spin_apply z).sub continuous_const).abs)
    (hdec.mul_right 2) fun z σ => hDb σ z
  have hD0 : D σ₀ = 0 := by simp [D]
  have hlim : Tendsto (fun σ => |s⁻¹| * (2 ^ 4 * r) * D σ) (𝓝 σ₀) (𝓝 0) := by
    have h1 := (hDc.tendsto σ₀).const_mul (|s⁻¹| * (2 ^ 4 * r))
    rwa [hD0, mul_zero] at h1
  filter_upwards [hlim.eventually_lt_const hε] with σ hσ
  intro f hf
  refine hεV ?_
  rw [mem_ball_zero_iff, ContinuousLinearMap.sub_apply, strongField_apply s hR,
    strongField_apply s hR, ← mul_sub, ← (summable_smear hR σ f).tsum_sub (summable_smear hR σ₀ f)]
  refine lt_of_le_of_lt ?_ hσ
  rw [norm_mul, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simp only [D]
  rw [← tsum_mul_left]
  refine tsum_of_norm_bounded ((Summable.of_norm_bounded (hdec.mul_right 2) (hDb σ)).mul_left _).hasSum
    fun z => ?_
  have h2 := norm_schwartz_mul_spin_le f (scaled R z) true
  have h3 : ‖f (scaled R z) * spin true‖ = |f (scaled R z)| := by simp [spin]
  rw [h3] at h2
  have h4 := (hrB f hf).le
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hd := (decay_pos (scaled R z)).le
  calc |f (scaled R z)| * |spin (σ z) - spin (σ₀ z)|
      ≤ 2 ^ 4 * r * decay (scaled R z) * |spin (σ z) - spin (σ₀ z)| := by
        refine mul_le_mul_of_nonneg_right (h2.trans ?_) (abs_nonneg _)
        gcongr
    _ = _ := by ring

/-- The moments of the law of the rescaled field are those of the smears. -/
theorem resp_integral_thermalLaw {β : ℝ} (hR : 1 ≤ thermalLength β) {k : ℕ} (f : Fin k → 𝓢(Space, ℝ)) :
    ∫ T : StrongField, ∏ i, T (f i) ∂(thermalLaw β : Measure StrongField)
      = ∫ σ, ∏ i, thermalSmear β (f i) σ ∂(fieldState β 0 : Measure (Site → Bool)) := by
  have hc : Continuous fun T : StrongField => ∏ i, T (f i) :=
    continuous_finsetProd _ fun i _ => ContinuousEvalConst.continuous_eval_const (f i)
  have h1 : ∫ T : StrongField, ∏ i, T (f i) ∂(thermalLaw β : Measure StrongField)
      = ∫ σ, ∏ i, strongField (thermalScale β) (thermalLength β) σ (f i)
        ∂(fieldState β 0 : Measure (Site → Bool)) :=
    integral_map (resp_continuous_strongField _ hR).measurable.aemeasurable
      hc.measurable.aestronglyMeasurable
  rw [h1]
  congr 1
  funext σ
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [strongField_apply _ hR, thermalSmear, spinSum, ← tsum_mul_left]
  exact tsum_congr fun z => (mul_assoc _ _ _).symm

/-- **The fourth moments of the limit law are not those of a Gaussian field.** -/
theorem IsMassiveLimit.fourth_ne (h : IsMassiveLimit Δ 𝒳 m) (hin : CriticalInputs Δ) :
    ∃ g : 𝓢(Space, ℝ), ∫ T : StrongField, T g ^ 4 ∂(𝒳 : Measure StrongField)
      ≠ 3 * (∫ T : StrongField, T g ^ 2 ∂(𝒳 : Measure StrongField)) ^ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, -, ha, -, -, hshort⟩ := h.short_distance
  have hneg := fourth_cumulant_zero_neg hin (f := innerTest) innerBump.hasCompactSupport innerTest_nonneg
    ⟨0, (innerTest_pos (by simp)).ne'⟩
  have hlim : ∀ n : ℕ, Tendsto (fun b : ℝ => (b ^ (Δ - 3)) ^ n
      * ∫ T : StrongField, T (dilateTest b innerTest) ^ n ∂(𝒳 : Measure StrongField)) (𝓝[>] 0)
      (𝓝 (a ^ n * ∫ ω : TemperedField, ω innerTest ^ n ∂(magneticLimit 0 : Measure TemperedField))) := by
    intro n
    have h1 := (hshort n fun _ => innerTest).2
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, integral_const_mul] at h1
    exact h1
  have h4 := hlim 4
  have h2 := ((hlim 2).pow 2).const_mul 3
  have heq := tendsto_nhds_unique (h4.congr fun b => by
    rw [hcon (dilateTest b innerTest)]
    ring) h2
  have h5 : a ^ 4 * (∫ ω : TemperedField, ω innerTest ^ 4 ∂(magneticLimit 0 : Measure TemperedField)
      - 3 * (∫ ω : TemperedField, ω innerTest ^ 2 ∂(magneticLimit 0 : Measure TemperedField)) ^ 2) = 0 := by
    linear_combination heq
  exact (mul_neg_of_pos_of_neg (pow_pos ha 4) hneg).ne h5

/-- **A massive scaling limit has the properties `ThermalFamily`**, if the length tends to infinity, the
field unit is at least a multiple of the critical scale and the pair function has the exponential tail. -/
theorem IsMassiveLimit.thermalFamily (h : IsMassiveLimit Δ 𝒳 m) (hin : CriticalInputs Δ)
    (hlength : Tendsto thermalLength (𝓝[<] criticalCoupling) atTop)
    (hscale : ∃ c : ℝ, 0 < c ∧ ∀ᶠ β in 𝓝[<] criticalCoupling,
      c * criticalScale (thermalLength β) ≤ thermalScale β)
    (htail : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ β in 𝓝[<] criticalCoupling, ∀ x : Site,
      C * thermalLength β ≤ ‖x‖ → thermalPair β x
        ≤ C * cubeAverage criticalCorr ⌊thermalLength β⌋₊ * Real.exp (-(c * ‖x‖ / thermalLength β))) :
    ThermalFamily 𝒳 := by
  refine ⟨hlength, hscale, htail, fun k f => ?_, ?_⟩
  · refine (h.moments k f).2.2.congr' ?_
    filter_upwards [hlength.eventually_ge_atTop 1] with β hβ using resp_integral_thermalLaw hβ f
  · obtain ⟨g, hg⟩ := h.fourth_ne hin
    refine ⟨fun _ => g, fun heq => hg ?_⟩
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← sq] at heq
    rw [heq]
    ring

end IsingMag
