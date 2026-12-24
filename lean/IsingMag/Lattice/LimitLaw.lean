-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.LawLimit

/-!
# The limit laws and their symmetries

* `law_convergence`: if `t_R → t`, the laws of `X_R` at the fields `t_R / s_R` converge to
  `magneticLimit t`.  `law_unique`: at the fields `t / s_R` this is the only limit.
* `moment_convergence`, `cumulant_convergence`, `zero_field_moments`: the moments and the connected
  correlations converge, and at zero field the limits are those of the lattice moments.
* `euclidean_invariance`, `dilation`, `spin_reversal`: the symmetries of the limit laws.
* `not_gaussian`: no limit law is Gaussian.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ : ℝ} (hin : CriticalInputs Δ)

include hin

/-! ### Laws and moments -/

theorem law_convergence : LawConvergence := fun t _ hs =>
  tendsto_along (F := magneticLaw) (tendsto_magneticLaw hin t) hs

theorem law_unique : ∀ (t : ℝ) (Q : ProbabilityMeasure TemperedField),
    Tendsto (fun R : ℝ => magneticLaw R t) atTop (𝓝 Q) → Q = magneticLimit t := fun t Q hQ =>
  law_eq_of_charFun fun f => tendsto_nhds_unique (((continuous_charFun f).tendsto _).comp hQ)
    (((continuous_charFun f).tendsto _).comp (tendsto_magneticLaw_const hin t))

theorem moment_convergence : MomentConvergence := fun t k f => by
  obtain ⟨h1, h2⟩ := tendsto_moment hin (Finset.univ : Finset (Fin k)) f t
  exact ⟨h1, fun s hs => tendsto_along (F := fun R u => ∫ ω : TemperedField, ∏ i, ω (f i)
    ∂(magneticLaw R u : Measure TemperedField)) h2 hs⟩

theorem zero_field_moments : ∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
    Tendsto (fun R : ℝ => latticeMoment criticalCorr R fun i => ⇑(f i)) atTop
      (𝓝 (∫ ω : TemperedField, ∏ i, ω (f i) ∂(magneticLimit 0))) := fun k f => by
  have h := (moment_convergence hin 0 k f).2 (fun _ => 0) tendsto_const_nhds
  refine h.congr' ((eventually_ge_atTop 1).mono fun R hR => ?_)
  have hc : Continuous fun T : TemperedField => ∏ i, T (f i) :=
    continuous_finsetProd _ fun i _ => continuous_field_apply (f i)
  rw [integral_magneticLaw hR 0 hc.measurable.aestronglyMeasurable]
  simp only [blockField_apply hR, scaleState, zero_div]
  exact integral_prod_smear criticalCoupling_nonneg (critical_plusMean hin) hR
    fun i => test_schwartz (f i)

/-! ### Symmetries -/

/-- A continuous map of distributions that acts on tests maps one limit law to another if the
characteristic functionals agree. -/
theorem map_magneticLimit_eq {Θ : TemperedField → TemperedField} (hΘ : Continuous Θ)
    {A : 𝓢(Space, ℝ) → 𝓢(Space, ℝ)} (hA : ∀ T f, Θ T f = T (A f)) {t u : ℝ}
    (h : ∀ f, charLimit criticalCoupling (A f) t = charLimit criticalCoupling f u) :
    (magneticLimit t : Measure TemperedField).map Θ = magneticLimit u := by
  have h1 : (magneticLimit t).map Θ = magneticLimit u := law_eq_of_charFun fun f => by
    rw [charFun_magneticLimit hin, ← h f, ← charFun_magneticLimit hin, fieldChar, fieldChar,
      ProbabilityMeasure.toMeasure_map, integral_map hΘ.measurable.aemeasurable
        (aestronglyMeasurable_exp_apply f _)]
    simp only [hA]
  exact congrArg (fun Q : ProbabilityMeasure TemperedField => (Q : Measure TemperedField)) h1

/-- The limits of the zero-field moments are invariant under rigid motions. -/
theorem limMixed_pull (g : Space ≃ᵃⁱ[ℝ] Space) (f φ : 𝓢(Space, ℝ)) (j m : ℕ) :
    limMixed criticalCoupling (pullTest g f) (pullTest g φ) j m
      = limMixed criticalCoupling f φ j m := by
  refine tendsto_nhds_unique (tendsto_mixed hin.limit.toZeroFieldMoments _ _ j m)
    (hin.limit.euclidean g (j + m) (mixedTest f φ j m) _ (fun i x => ?_) _
      (tendsto_mixed hin.limit.toZeroFieldMoments f φ j m))
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [mixedTest, Fin.append_left]; rfl
  · simp only [mixedTest, Fin.append_right]; rfl

theorem charLimit_pull (g : Space ≃ᵃⁱ[ℝ] Space) (f : 𝓢(Space, ℝ)) (t : ℝ) :
    charLimit criticalCoupling (pullTest g f) t = charLimit criticalCoupling f t := by
  have hβ := criticalCoupling_nonneg
  have hmom := hin.limit.toZeroFieldMoments
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_cutoffLimit_near hβ hmom hin.plus (pullTest g f) t
    (half_pos hε)
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_cutoffLimit_near hβ hmom hin.plus f t (half_pos hε)
  set r := max B₂ (B₁ + ‖g 0‖) with hr
  have hr0 : 0 < r := hB₂0.trans_le (le_max_left _ _)
  set φ := bumpSchwartz r hr0
  have hφc : HasCompactSupport φ := bumpSchwartz_compact hr0
  have h1 := hB₁ (pullTest g φ) (hφc.comp_homeomorph g.toHomeomorph)
    (fun x => abs_bumpSchwartz_le hr0 (g x)) fun x hx => by
      refine bumpSchwartz_eq_one hr0 (x := g x) (le_trans ?_ (le_max_right _ _))
      have h2 : ‖g x - g 0‖ = ‖x‖ := by
        rw [← dist_eq_norm, g.dist_map, dist_zero_right]
      calc ‖g x‖ = ‖(g x - g 0) + g 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖g x - g 0‖ + ‖g 0‖ := norm_add_le _ _
        _ ≤ B₁ + ‖g 0‖ := by rw [h2]; linarith
  have h2 := hB₂ φ hφc (abs_bumpSchwartz_le hr0) fun x hx =>
    bumpSchwartz_eq_one hr0 (hx.trans (le_max_left _ _))
  have h3 : cutoffLimit criticalCoupling (pullTest g f) (pullTest g φ) t
      = cutoffLimit criticalCoupling f φ t := by
    simp only [cutoffLimit, limMixed_pull hin]
  rw [h3] at h1
  rw [dist_eq_norm]
  calc ‖charLimit criticalCoupling (pullTest g f) t - charLimit criticalCoupling f t‖
      = ‖(charLimit criticalCoupling (pullTest g f) t - cutoffLimit criticalCoupling f φ t)
          - (charLimit criticalCoupling f t - cutoffLimit criticalCoupling f φ t)‖ := by
        congr 1; ring
    _ ≤ ε / 2 + ε / 2 := (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = ε := by ring

/-- **Euclidean invariance.** -/
theorem euclidean_invariance : EuclideanInvariance := fun t g =>
  map_magneticLimit_eq hin (PointwiseConvergenceCLM.precomp ℝ (pullTest g)).continuous
    (A := pullTest g) (fun _ _ => rfl) fun f => charLimit_pull hin g f t

theorem charLimit_neg (f : 𝓢(Space, ℝ)) (t : ℝ) :
    charLimit criticalCoupling (-f) t = charLimit criticalCoupling f (-t) := by
  have hβ := criticalCoupling_nonneg
  have hmom := hin.limit.toZeroFieldMoments
  have hneg : Tendsto (fun p : ℝ × ℝ => (p.1, -p.2)) (atTop ×ˢ 𝓝 t) (atTop ×ˢ 𝓝 (-t)) :=
    tendsto_fst.prodMk tendsto_snd.neg
  refine tendsto_nhds_unique (tendsto_charNum hβ hmom hin.plus (-f) t)
    (((tendsto_charNum hβ hmom hin.plus f (-t)).comp hneg).congr' ?_)
  refine (eventually_abs_le t).mono fun p hp => ?_
  have hcont := continuous_spinSum (summable_smearCoef (β := criticalCoupling) hp.1
    (test_schwartz f))
  have h1 := integral_neg_field hβ (critical_plusMean hin)
    (fun _ => p.2 / blockScale (stateCorr criticalCoupling) p.1)
    (F := fun σ => Complex.exp (spinSum (smearCoef criticalCoupling p.1 f) σ * Complex.I))
    (by fun_prop)
  simp only [Function.comp_apply, charNum, neg_div]
  refine h1.trans (integral_congr_ae (Eventually.of_forall fun σ => ?_))
  have h2 : smearCoef criticalCoupling p.1 (-f : 𝓢(Space, ℝ))
      = fun z => (-1) * smearCoef criticalCoupling p.1 f z := funext fun z => by
    simp only [smearCoef]
    change _ * (-(f _)) = _
    ring
  simp only [spinSum_flipAll, h2, spinSum_const_mul]
  rw [neg_one_mul]

/-- **Spin reversal.** -/
theorem spin_reversal : SpinReversal := fun t =>
  map_magneticLimit_eq hin continuous_neg (A := fun f => -f) (fun T f => (map_neg T f).symm)
    fun f => charLimit_neg hin f t

omit hin in
theorem dilateTest_eq {b : ℝ} (hb : 0 < b) (f : 𝓢(Space, ℝ)) (x : Space) :
    dilateTest b f x = f (b⁻¹ • x) := by
  rw [dilateTest, dif_pos hb.ne']
  rfl

omit hin in
theorem inv_smul_scaled {b R : ℝ} (z : Site) : b⁻¹ • scaled R z = scaled (b * R) z := by
  ext i
  simp only [scaled, PiLp.smul_apply, smul_eq_mul]
  rw [mul_comm b R, ← div_div, div_eq_inv_mul _ b]

theorem charLimit_dilate {b : ℝ} (hb : 0 < b) (f : 𝓢(Space, ℝ)) (t : ℝ) :
    charLimit criticalCoupling (b ^ (-yh Δ) • dilateTest b f) t
      = charLimit criticalCoupling f (b ^ yh Δ * t) := by
  have hβ := criticalCoupling_nonneg
  have hmom := hin.limit.toZeroFieldMoments
  set s := blockScale (stateCorr criticalCoupling) with hs
  have hratio : Tendsto (fun R => s (b * R) / s R) atTop (𝓝 (b ^ yh Δ)) :=
    tendsto_blockScale_ratio hβ hmom hb
  have hpow : b ^ (-yh Δ) * b ^ yh Δ = 1 := by
    rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero]
  let c : ℝ → ℝ := fun R => b ^ (-yh Δ) * (s (b * R) / s R)
  let u : ℝ → ℝ := fun R => s (b * R) / s R * t
  have hc : Tendsto c atTop (𝓝 1) := by
    have := hratio.const_mul (b ^ (-yh Δ))
    rwa [hpow] at this
  have hu : Tendsto u atTop (𝓝 (b ^ yh Δ * t)) := hratio.mul_const t
  have hbR : Tendsto (fun R : ℝ => b * R) atTop atTop := tendsto_id.const_mul_atTop hb
  -- the characteristic numbers of the dilated test and of `f` itself at the scale `b R`
  have h1 := tendsto_along (F := fun R u => charNum criticalCoupling (fun _ => u / s R)
      (smearCoef criticalCoupling R (b ^ (-yh Δ) • dilateTest b f : 𝓢(Space, ℝ))))
    (tendsto_charNum hβ hmom hin.plus (b ^ (-yh Δ) • dilateTest b f) t)
    (tendsto_const_nhds (x := t))
  have h2 := (tendsto_charNum hβ hmom hin.plus f (b ^ yh Δ * t)).comp (hbR.prodMk hu)
  obtain ⟨N, hN⟩ := (test_schwartz f).bound
  have hN0 : 0 ≤ N := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hN 0)) (decay_pos 0)
  obtain ⟨D, hD0, hD⟩ := exists_abs_smear_le hβ hmom hin.plus (|b ^ yh Δ * t| + 1) (by positivity)
  have hue : ∀ᶠ R in atTop, |u R| ≤ |b ^ yh Δ * t| + 1 :=
    (hu.abs.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  have herr : Tendsto (fun R => D * (|c R - 1| * N)) atTop (𝓝 0) := by
    have := (((hc.sub_const 1).abs).mul_const N).const_mul D
    simpa using this
  refine tendsto_nhds_unique h1 (tendsto_of_tendsto_of_dist h2 (squeeze_zero'
    (Eventually.of_forall fun _ => dist_nonneg) ?_ herr))
  filter_upwards [eventually_ge_atTop 1, hbR.eventually (eventually_ge_atTop 1), hue]
    with R hR hbR1 huR
  have hsR : 0 < s R := blockScale_pos hβ hR
  have hsb : 0 < s (b * R) := blockScale_pos hβ hbR1
  have hcoef : smearCoef criticalCoupling R (b ^ (-yh Δ) • dilateTest b f : 𝓢(Space, ℝ))
      = fun z => c R * smearCoef criticalCoupling (b * R) f z := funext fun z => by
    have h3 : (b ^ (-yh Δ) • dilateTest b f : 𝓢(Space, ℝ)) (scaled R z)
        = b ^ (-yh Δ) * f (scaled (b * R) z) := by
      rw [SchwartzMap.smul_apply, dilateTest_eq hb, inv_smul_scaled, smul_eq_mul]
    simp only [smearCoef]
    rw [h3, ← hs]
    simp only [c]
    field_simp
  have hfield : t / s R = u R / s (b * R) := by
    simp only [u]
    field_simp
  have hsum : Summable (smearCoef criticalCoupling (b * R) f) :=
    summable_smearCoef hbR1 (test_schwartz f)
  simp only [Function.comp_apply]
  rw [hcoef, ← hs, hfield, dist_comm, dist_eq_norm]
  refine (norm_charNum_sub_test_le _ (hsum.mul_left _) hsum).trans ?_
  refine hD (b * R) (|c R - 1| * N) 0 _ _ hbR1 (by positivity) (abs_const_field_le hbR1 huR)
    fun z => ?_
  have h4 := isSmear_smearCoef hβ hbR1 (y := 0) (f := fun x => (c R - 1) * f x)
    (N := |c R - 1| * N) (fun x => by
      rw [abs_mul, sub_zero, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hN x) (abs_nonneg _)) z
  refine le_trans (le_of_eq ?_) h4
  simp only [smearCoef]
  congr 1; ring

omit hin in
theorem continuous_dilateField_smul (a b : ℝ) :
    Continuous fun T : TemperedField => a • dilateField b T :=
  (continuous_const_smul a).comp (PointwiseConvergenceCLM.precomp ℝ (dilateTest b)).continuous

/-- **The dilation (5.4).** -/
theorem dilation : Dilation Δ := fun t b hb =>
  map_magneticLimit_eq hin (continuous_dilateField_smul _ b)
    (A := fun f => b ^ (-yh Δ) • dilateTest b f)
    (fun T f => (map_smul T (b ^ (-yh Δ)) (dilateTest b f)).symm)
    fun f => charLimit_dilate hin hb f t

/-! ### The limit laws are not Gaussian -/

/-- The fourth cumulant at zero field is negative. -/
theorem fourth_cumulant_zero_neg {f : 𝓢(Space, ℝ)} (hf : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∃ x, f x ≠ 0) :
    ∫ T : TemperedField, T f ^ 4 ∂(magneticLimit 0 : Measure TemperedField)
      - 3 * (∫ T : TemperedField, T f ^ 2 ∂(magneticLimit 0 : Measure TemperedField)) ^ 2 < 0 := by
  obtain ⟨L, hL, hlim⟩ := hin.limit.fourth_cumulant (fun _ => f) (fun _ => hf) (fun _ => hf0)
    fun _ => hf1
  have h4 := zero_field_moments hin 4 fun _ => f
  have h2 := zero_field_moments hin 2 fun _ => f
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h4 h2
  have hpair : (![⇑f, ⇑f] : Fin 2 → Space → ℝ) = fun _ => ⇑f := by
    funext i
    fin_cases i <;> rfl
  simp only [hpair] at hlim
  have h := ((h4.sub (h2.mul h2)).sub (h2.mul h2)).sub (h2.mul h2)
  have he := tendsto_nhds_unique hlim h
  rw [he] at hL
  linarith

/-- The mean at zero field vanishes. -/
theorem mean_zero (f : 𝓢(Space, ℝ)) :
    ∫ T : TemperedField, T f ∂(magneticLimit 0 : Measure TemperedField) = 0 := by
  have h := spin_reversal hin 0
  rw [neg_zero] at h
  have h1 : ∫ T : TemperedField, T f ∂(magneticLimit 0 : Measure TemperedField)
      = ∫ T : TemperedField, (-T) f ∂(magneticLimit 0 : Measure TemperedField) := by
    conv_lhs => rw [← h]
    exact integral_map continuous_neg.measurable.aemeasurable
      (continuous_field_apply f).measurable.aestronglyMeasurable
  have h2 : ∀ T : TemperedField, (-T) f = -(T f) := fun T => rfl
  simp only [h2, integral_neg] at h1
  linarith

end IsingMag
