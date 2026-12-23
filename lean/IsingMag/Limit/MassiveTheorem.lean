-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.MassiveFamily
public import IsingMag.Limit.MassiveUnits
public import IsingMag.Lattice.Objects
public import IsingMag.Lattice.Steps

/-!
# Theorem 1.1 from the convergence of the moments and the thermal units

* `MassFamily.short_distance`: at short distances the limit field becomes a multiple of the critical field.
* `mass_not_gaussian`: therefore it is not Gaussian.
* `exists_massiveLimit`: Theorem 1.1.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate

namespace IsingMag

variable {Δ E θ : ℝ} {V K : ℝ → ℝ} {M : (k : ℕ) → ℝ → (Fin k → CTest) → ℝ}
  {Q : ℝ → ProbabilityMeasure StrongField}

namespace MassFamily

/-- A function of dilated smears of a multiple of `Q s` has the mean of the same function of the smears of
a multiple of `Q (b ^ θ s)`. -/
theorem integral_dilate (hQ : MassFamily V K Q) (hin : CriticalInputs Δ) (hM : ThermalMoments θ V M) {s : ℝ}
    (hs : 0 ≤ s) (a : ℝ) {b : ℝ} (hb : 0 < b) {n : ℕ} (f : Fin n → 𝓢(Space, ℝ)) {H : (Fin n → ℝ) → ℝ}
    (hH : Continuous H) :
    ∫ T : StrongField, H (fun i => b ^ (Δ - 3) * T (dilateTest b (f i)))
        ∂((Q s).map (massSmul a) : Measure StrongField)
      = ∫ T : StrongField, H (fun i => a * T (f i)) ∂(Q (b ^ θ * s) : Measure StrongField) := by
  have hm1 : Measurable fun T : StrongField => H fun i => b ^ (Δ - 3) * T (dilateTest b (f i)) :=
    (hH.comp (continuous_pi fun i => continuous_const.mul (strong_continuous_apply _))).measurable
  have hm2 : Measurable fun T : StrongField => H fun i => a * T (f i) :=
    (hH.comp (continuous_pi fun i => continuous_const.mul (strong_continuous_apply _))).measurable
  rw [mass_integral_map (measurable_massSmul a) _ hm1, ← hQ.dilate hin hM hb hs,
    mass_integral_map (measurable_massDilate _ b) _ hm2]
  refine integral_congr_ae (Eventually.of_forall fun T => congrArg H (funext fun i => ?_))
  rw [massSmul_apply, massDilate_apply, show -yh Δ = Δ - 3 by rw [yh]; ring]
  ring

/-- **Short distances.** -/
theorem short_distance (hQ : MassFamily V K Q) (hin : CriticalInputs Δ) (hM : ThermalMoments θ V M) {s : ℝ}
    (hs : 0 ≤ s) (a : ℝ) (n : ℕ) (f : Fin n → 𝓢(Space, ℝ)) :
    Tendsto (fun b : ℝ => ∫ T : StrongField, ∏ i, b ^ (Δ - 3) * T (dilateTest b (f i))
        ∂((Q s).map (massSmul a) : Measure StrongField)) (𝓝[>] 0)
      (𝓝 (∫ ω : TemperedField, ∏ i, a * ω (f i) ∂(magneticLimit 0 : Measure TemperedField))) ∧
    ∀ φ : BoundedContinuousFunction (Fin n → ℝ) ℝ,
      Tendsto (fun b : ℝ => ∫ T : StrongField, φ fun i => b ^ (Δ - 3) * T (dilateTest b (f i))
          ∂((Q s).map (massSmul a) : Measure StrongField)) (𝓝[>] 0)
        (𝓝 (∫ ω : TemperedField, φ (fun i => a * ω (f i))
          ∂(magneticLimit 0 : Measure TemperedField))) := by
  have hθ := hM.exponent_pos
  have hzero : Tendsto (fun b : ℝ => b ^ θ * s) (𝓝[>] 0) (𝓝[Ici 0] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun b hb =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt hb) _) hs⟩
    have h1 : Tendsto (fun b : ℝ => b ^ θ) (𝓝[>] 0) (𝓝 (0 ^ θ)) :=
      ((Real.continuousAt_rpow_const 0 _ (Or.inr hθ.le)).tendsto).mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow hθ.ne'] at h1
    simpa using h1.mul_const s
  have hcrit : ∀ G : TemperedField → ℝ, ∫ ω, G ω ∂(magneticLimit 0 : Measure TemperedField)
      = ∫ T, G (toPointwise T) ∂(Q 0 : Measure StrongField) := fun G => by
    rw [← hQ.zero hin, strong_integral_map]
  refine ⟨?_, fun φ => ?_⟩
  · have h1 := (((hQ.continuousOn_moment hM.weight_atTop f) 0 self_mem_Ici).tendsto.comp hzero).const_mul
      (a ^ n)
    have hprod : ∀ T : StrongField, ∏ i, a * T (f i) = a ^ n * ∏ i, T (f i) := fun T => by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : ∫ ω : TemperedField, ∏ i, a * ω (f i) ∂(magneticLimit 0 : Measure TemperedField)
        = a ^ n * ∫ T : StrongField, ∏ i, T (f i) ∂(Q 0 : Measure StrongField) := by
      rw [hcrit, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall hprod)
    rw [h2]
    refine h1.congr' (eventually_mem_nhdsWithin.mono fun b hb => ?_)
    have h3 := hQ.integral_dilate hin hM hs a hb f (H := fun y => ∏ i, y i) (by fun_prop)
    simp only [Function.comp_apply]
    rw [h3, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun T => (hprod T).symm)
  · have hG : Continuous fun T : StrongField => φ fun i => a * T (f i) :=
      φ.continuous.comp (continuous_pi fun i => continuous_const.mul (strong_continuous_apply _))
    have h1 := ((hQ.continuousOn_integral hM.weight_atTop hG (C := ‖φ‖) fun T =>
      φ.norm_coe_le_norm _) 0 self_mem_Ici).tendsto.comp hzero
    rw [hcrit]
    refine h1.congr' (eventually_mem_nhdsWithin.mono fun b hb => ?_)
    exact (hQ.integral_dilate hin hM hs a hb f φ.continuous).symm

/-- **Short distances, as convergence of the law of the field** for the strong topology. -/
theorem short_distance_law (hQ : MassFamily V K Q) (hin : CriticalInputs Δ) (hM : ThermalMoments θ V M) {s : ℝ}
    (hs : 0 ≤ s) (a : ℝ) :
    Tendsto (fun b : ℝ => ((Q s).map (massSmul a)).map fun T : StrongField => b ^ (Δ - 3) • T.comp (dilateTest b))
      (𝓝[>] 0) (𝓝 ((Q 0).map (massSmul a))) := by
  have hθ := hM.exponent_pos
  have hzero : Tendsto (fun b : ℝ => b ^ θ * s) (𝓝[>] 0) (𝓝[Ici 0] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun b hb =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt hb) _) hs⟩
    have h1 : Tendsto (fun b : ℝ => b ^ θ) (𝓝[>] 0) (𝓝 (0 ^ θ)) :=
      ((Real.continuousAt_rpow_const 0 _ (Or.inr hθ.le)).tendsto).mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow hθ.ne'] at h1
    simpa using h1.mul_const s
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun φ => ?_
  have hsmul : Continuous (massSmul a) := continuous_const_smul a
  have hφ : Measurable φ := φ.continuous.measurable
  have h1 := ((hQ.continuousOn_integral hM.weight_atTop (φ.continuous.comp hsmul) (C := ‖φ‖) fun T =>
    φ.norm_coe_le_norm _) 0 self_mem_Ici).tendsto.comp hzero
  rw [mass_integral_map (measurable_massSmul a) _ hφ]
  refine h1.congr' (eventually_mem_nhdsWithin.mono fun b hb => ?_)
  have h2 := mass_integral_map (measurable_massDilate (b ^ (Δ - 3)) b) ((Q s).map (massSmul a)) hφ
  refine Eq.trans ?_ h2.symm
  rw [mass_integral_map (measurable_massSmul a) _ (G := fun T => φ (massDilate (b ^ (Δ - 3)) b T))
    (hφ.comp (measurable_massDilate _ b))]
  change ∫ T, φ (massSmul a T) ∂(Q (b ^ θ * s) : Measure StrongField) = _
  rw [← hQ.dilate hin hM hb hs, mass_integral_map (measurable_massDilate _ b) _ (G := fun T => φ (massSmul a T))
    (hφ.comp hsmul.measurable)]
  refine integral_congr_ae (Eventually.of_forall fun T => congrArg φ ?_)
  ext f
  rw [massSmul_apply, massDilate_apply, massDilate_apply, massSmul_apply, show -yh Δ = Δ - 3 by rw [yh]; ring]
  ring

end MassFamily

/-- **The limit is not Gaussian**, because at short distances it becomes a multiple of the critical field,
whose fourth cumulant is negative. -/
theorem mass_not_gaussian (hin : CriticalInputs Δ) {X : ProbabilityMeasure StrongField} {a : ℝ} (ha : 0 < a)
    (h : ∀ (n : ℕ) (f : Fin n → 𝓢(Space, ℝ)),
      Tendsto (fun b : ℝ => ∫ T : StrongField, ∏ i, b ^ (Δ - 3) * T (dilateTest b (f i))
        ∂(X : Measure StrongField)) (𝓝[>] 0)
      (𝓝 (∫ ω : TemperedField, ∏ i, a * ω (f i) ∂(magneticLimit 0 : Measure TemperedField)))) :
    ∃ f : 𝓢(Space, ℝ), ∀ (c : ℝ) (v : NNReal),
      (X : Measure StrongField).map (fun T => T f) ≠ ProbabilityTheory.gaussianReal c v := by
  by_contra hcon
  push Not at hcon
  have hneg := fourth_cumulant_zero_neg hin (f := innerTest) innerBump.hasCompactSupport innerTest_nonneg
    ⟨0, (innerTest_pos (by simp)).ne'⟩
  set f := innerTest
  let m : ℕ → ℝ → ℝ := fun n b =>
    ∫ T : StrongField, (b ^ (Δ - 3) * T (dilateTest b f)) ^ n ∂(X : Measure StrongField)
  let m₀ : ℕ → ℝ := fun n => ∫ T : TemperedField, T f ^ n ∂(magneticLimit 0 : Measure TemperedField)
  have hgauss : ∀ b : ℝ, m 4 b - 4 * m 3 b * m 1 b - 3 * m 2 b ^ 2 + 12 * m 2 b * m 1 b ^ 2
      - 6 * m 1 b ^ 4 = 0 := fun b => by
    obtain ⟨c, v, hcv⟩ := hcon (b ^ (Δ - 3) • dilateTest b f)
    have hmom : ∀ n, m n b = ∫ x, x ^ n ∂ProbabilityTheory.gaussianReal c v := fun n => by
      rw [← hcv, integral_map (strong_continuous_apply _).measurable.aemeasurable
        (continuous_pow n).aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun T => ?_)
      change (b ^ (Δ - 3) * T (dilateTest b f)) ^ n = T (b ^ (Δ - 3) • dilateTest b f) ^ n
      rw [map_smul, smul_eq_mul]
    simp only [hmom]
    exact gaussian_fourth_cumulant c v
  have hm : ∀ n, Tendsto (m n) (𝓝[>] 0) (𝓝 (a ^ n * m₀ n)) := fun n => by
    have h1 := h n fun _ => f
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow] at h1
    rw [integral_const_mul] at h1
    refine h1.congr fun b => integral_congr_ae (Eventually.of_forall fun T => ?_)
    exact (mul_pow _ _ _).symm
  have hlim := ((((hm 4).sub (((hm 3).const_mul 4).mul (hm 1))).sub
    (((hm 2).pow 2).const_mul 3)).add (((hm 2).const_mul 12).mul ((hm 1).pow 2))).sub
      (((hm 1).pow 4).const_mul 6)
  have hzero := tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun b => (hgauss b).symm)
  have h1 : m₀ 1 = 0 := by
    simp only [m₀, pow_one]
    exact mean_zero hin f
  rw [h1] at hzero
  have h2 : m₀ 4 - 3 * m₀ 2 ^ 2 < 0 := hneg
  have h3 : a ^ 4 * (m₀ 4 - 3 * m₀ 2 ^ 2) = 0 := by linarith
  exact (mul_neg_of_pos_of_neg (by positivity) h2).ne h3

/-- **Theorem 1.1.**  As `β ↑ β_c` the laws of the magnetization field, rescaled by the second moment
length and the susceptibility, converge for the strong topology, together with all moments, to a law that is
invariant under rigid motions, reflection positive and not Gaussian, has a covariance measure with integral
one and second moment six, a simple vacuum and a positive gap, the limit of `ξ / ξ_exp`, and becomes a
multiple of the critical field at short distances. -/
theorem exists_massiveLimit (hin : ThermalInputs Δ E) (hM : ThermalMoments θ V M) (hU : ThermalUnits)
    (hosc : ThermalOscillation) :
    ∃ (𝒳 : ProbabilityMeasure StrongField) (m : ℝ), IsMassiveLimit Δ 𝒳 m := by
  have hcrit := hin.critical
  have hξ := hU.length_atTop
  have hβ : ∀ᶠ β in 𝓝[<] criticalCoupling, 0 < β ∧ β ≤ criticalCoupling :=
    (mass_eventually_coupling hcrit).mono fun β h => ⟨h.1, h.2.le⟩
  obtain ⟨K, Q, hQ⟩ := exists_massFamily hcrit hM
  obtain ⟨s, hs, hw⟩ := hQ.exists_weight_limit hcrit hM hU
  obtain ⟨Γ, hΓ, hint, hpos, hmass, hsec⟩ := hQ.exists_scaled_measure hcrit hM.weight_atTop hU le_rfl
    one_pos hs.le (by simpa only [one_mul] using hw)
  simp only [one_mul] at hmass
  rw [one_pow, div_one] at hsec
  set m₀ : ℝ := Γ.real univ with hm₀
  set a : ℝ := (√m₀)⁻¹ with ha
  have ha0 : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
  have ha2 : a ^ 2 * m₀ = 1 := by
    rw [ha, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  -- the factor between the units
  have hunit : Tendsto massUnit (𝓝[<] criticalCoupling) (𝓝 a) := by
    obtain ⟨c, C, -, hχ⟩ := hU.massRatio_bounds hcrit
    refine (hmass.sqrt.inv₀ (Real.sqrt_pos.mpr hpos).ne').congr' ?_
    filter_upwards [hξ.eventually_ge_atTop 1, hχ] with β h1 h2 using (massUnit_eq h1 h2.1).symm
  have hfilter : Tendsto (fun β : ℝ => (β, thermalLength β)) (𝓝[<] criticalCoupling) (massFilter V s) :=
    tendsto_massFilter (hβ.mono fun β h => h.2) hξ hw
  obtain ⟨hlaw, hprod⟩ := mass_tendsto_smul (l := 𝓝[<] criticalCoupling)
    (μ := fun β => massLaw β (thermalLength β)) (P := Q s) (K := K)
    ((hβ.and (hξ.eventually_ge_atTop 1)).mono fun β h => hQ.lattice _ _ h.1.1.le h.1.2 h.2)
    (hQ.expBound s hs.le) (fun k f => by
      have h1 := (hQ.moment s hs.le k f).2.comp hfilter
      simp only [Function.comp_def] at h1
      exact h1) hunit
  have hthermal : ∀ᶠ β in 𝓝[<] criticalCoupling,
      (massLaw β (thermalLength β)).map (massSmul (massUnit β)) = thermalLaw β :=
    (hξ.eventually_ge_atTop 1).mono fun β h => (thermalLaw_eq h).symm
  -- the gap
  have hS := hQ.scalingFamily hin hM hU hosc hs.le hw
  obtain ⟨m, hm, hgap, hgaplim⟩ := hS.exists_gap hcrit hin.odds
  have hpoint := mass_smul_toPointwise a (Q s)
  have hshort := fun n f => hQ.short_distance hcrit hM hs.le a n f
  refine ⟨(Q s).map (massSmul a), m, ?_⟩
  refine
    { state := hβ.mono fun β h => tendsto_boxLaw h.1.le (gap_tendsto_plusMean hcrit h.1.le h.2) 0
        eventually_cube_subset fun _ => Eventually.of_forall fun _ _ _ => rfl
      critical_field := tendsto_magneticLaw_const hcrit 0
      length_atTop := hξ
      law := hlaw.congr' hthermal
      unique := fun 𝒴 h𝒴 => strong_law_eq_of_char fun f => tendsto_nhds_unique
        (((strong_continuous_char f).tendsto 𝒴).comp h𝒴)
        (((strong_continuous_char f).tendsto _).comp (hlaw.congr' hthermal))
      moments := fun k f => ⟨(hprod k f).1, Eventually.of_forall fun β => ?_, ?_⟩
      euclidean := fun g => ?_
      reflection_positive := fun F hF => ?_
      not_gaussian := mass_not_gaussian hcrit ha0 fun n f => (hshort n f).1
      covariance := ⟨ENNReal.ofReal (a ^ 2) • Γ, ?_, ?_, hint.smul_measure ENNReal.ofReal_ne_top, ?_⟩
      gap_pos := hm
      gap := ?_
      gap_limit := hgaplim
      short_distance := ⟨a, (Q 0).map (massSmul a), ha0, ?_, hQ.short_distance_law hcrit hM hs.le a,
        fun n f => ⟨?_, (hshort n f).1⟩⟩ }
  · exact mass_integrable β _ _ (mass_measurable_prod f)
      (continuous_finsetProd _ fun i _ => mass_continuous_apply _ _ (f i))
  · refine (hprod k f).2.congr' (hthermal.mono fun β h => ?_)
    simp only [h]
  · rw [hpoint, Measure.map_map (continuous_pullField g).measurable (continuous_const_smul a).measurable]
    have h1 := hQ.euclidean hM hs.le g
    conv_rhs => rw [← h1]
    rw [Measure.map_map (continuous_const_smul a).measurable (continuous_pullField g).measurable]
    rfl
  · rw [hpoint]
    exact mass_reflection_positive_smul a (fun G hG => hS.reflection_positive hcrit hG) hF
  · rw [hpoint]
    exact mass_covarianceMeasure_smul hΓ a
  · rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (sq_nonneg a)]
    exact ha2
  · rw [integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg a), smul_eq_mul, hsec]
    linear_combination 6 * ha2
  · rw [hpoint]
    exact gap_hasMassGap_smul ha0.ne' hgap
  · rw [mass_smul_toPointwise, hQ.zero hcrit]
  · simp only [Finset.prod_mul_distrib]
    exact (tendsto_moment hcrit Finset.univ f 0).1.const_mul _

end IsingMag
