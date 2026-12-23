-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.MassiveLaw
public import IsingMag.Lattice.Objects
public import IsingMag.Lattice.DiscreteLaws
public import IsingMag.Lattice.LimitCovariance
public import IsingMag.Lattice.Overlap
public import IsingMag.Lattice.PairBounds
public import IsingMag.Lattice.SpinSumCovariance
public import IsingMag.Lattice.Susceptibility

/-!
# The covariance measure of a limit law below the critical coupling

The pair function `G_β(x)` gives the points `x / R` the masses `(R³ / s_R²) G_β(x)`.

* `PairFamily`: couplings and scales for which the total masses lie between positive constants and the
  fourth moments are bounded.
* `PairFamily.exists_covarianceMeasure`: if the covariances of the smears converge to those of a law, then
  this law has a covariance measure, and the total masses and the second moments converge to its mass and
  its second moment.
* `mass_covarianceMeasure_unique`: a law has at most one covariance measure.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

/-- The total mass `(R³ / s_R²) χ` of the pair function in units of the scale `R`. -/
noncomputable def massRatio (β R : ℝ) : ℝ := R ^ 3 / criticalScale R ^ 2 * thermalChi β

/-- A law has at most one covariance measure. -/
theorem mass_covarianceMeasure_unique {μ : Measure TemperedField} {Γ Γ' : Measure Space}
    (h : IsCovarianceMeasure μ Γ) (h' : IsCovarianceMeasure μ Γ') : Γ = Γ' := by
  have := h.finite
  have := h'.finite
  exact measure_ext_of_overlap fun f g => (h.covariance f g).symm.trans (h'.covariance f g)

section Lattice

variable {Δ β : ℝ}

/-- The mean of a smear vanishes. -/
theorem mass_mean_zero (hin : CriticalInputs Δ) (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) {R : ℝ}
    (hR : 1 ≤ R) (f : 𝓢(Space, ℝ)) : ∫ T : StrongField, T f ∂(massLaw β R : Measure StrongField) = 0 := by
  rw [massLaw, mass_integral β _ R (strong_continuous_apply f).measurable]
  simp only [mass_apply_eq]
  exact gap_expect_odd hβ (gap_tendsto_plusMean hin hβ hβc) hR (continuous_eval f) fun T => rfl

/-- The covariance of two smears as a sum over the pair function. -/
theorem mass_pair_eq (hin : CriticalInputs Δ) (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) {R : ℝ}
    (hR : 1 ≤ R) (f g : 𝓢(Space, ℝ)) :
    ∫ T : StrongField, T f * T g ∂(massLaw β R : Measure StrongField)
      = R ^ 3 / criticalScale R ^ 2 * ∑' w, thermalPair β w * latticeOverlap R f g (scaled R w) := by
  have hplus := gap_tendsto_plusMean hin hβ hβc
  have hs := criticalScale_pos hR
  have hR3 : R ^ 3 ≠ 0 := by positivity
  have hsf := summable_smearCoef (β := criticalCoupling) hR (test_schwartz f)
  have hsg := summable_smearCoef (β := criticalCoupling) hR (test_schwartz g)
  have h0 : ∀ k : 𝓢(Space, ℝ), stateExpect β (constField 0) (spinSum (smearCoef criticalCoupling R k)) = 0 :=
    fun k => by
      have h1 := gap_expect_odd hβ hplus hR (continuous_eval k) fun T => rfl
      simp only [blockField_apply hR] at h1
      exact h1
  have h2 := covar_eq β (constField 0) (continuous_spinSum hsf) (continuous_spinSum hsg)
  rw [h0 f, zero_mul, sub_zero, covar_spinSum hβ hplus 0 hsf hsg] at h2
  have hm : Measurable fun T : StrongField => T f * T g :=
    ((strong_continuous_apply f).mul (strong_continuous_apply g)).measurable
  rw [massLaw, mass_integral β _ R hm]
  simp only [mass_apply_eq, blockField_apply hR]
  refine Eq.trans h2.symm ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun w => ?_
  have h3 : ∑' x, smearCoef criticalCoupling R f x * smearCoef criticalCoupling R g (x + w)
      = (criticalScale R)⁻¹ ^ 2 * ∑' x : Site, f (scaled R x) * g (scaled R x + scaled R w) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun x => ?_
    simp only [smearCoef, scaled_add]
    change (criticalScale R)⁻¹ * _ * ((criticalScale R)⁻¹ * _) = _
    ring
  rw [h3, gap_pairCov_eq hβ hβc, latticeOverlap]
  field_simp

end Lattice

/-- Couplings `β i ≤ β_c` and scales `R i → ∞` such that the masses `(R³ / s_R²) χ` lie between positive
constants and the fourth moments of the pair function in units of `R` are bounded. -/
structure PairFamily {ι : Type*} (l : Filter ι) (β R : ι → ℝ) : Prop where
  coupling : ∀ᶠ i in l, 0 < β i ∧ β i ≤ criticalCoupling
  scale : Tendsto R l atTop
  mass : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ i in l, c ≤ massRatio (β i) (R i) ∧ massRatio (β i) (R i) ≤ C
  fourth : ∃ C : ℝ, ∀ᶠ i in l, Summable (thermalPair (β i)) ∧
    Summable (fun x => thermalPair (β i) x * ‖scaled (R i) x‖ ^ 4) ∧
    ∑' x, thermalPair (β i) x * ‖scaled (R i) x‖ ^ 4 ≤ C * thermalChi (β i)

section Family

variable {ι : Type*} {l : Filter ι} {β R : ι → ℝ} {Δ : ℝ}

theorem PairFamily.mono {l' : Filter ι} (h : PairFamily l β R) (hl : l' ≤ l) : PairFamily l' β R := by
  obtain ⟨c, C, hc, hm⟩ := h.mass
  obtain ⟨D, hD⟩ := h.fourth
  exact ⟨h.coupling.filter_mono hl, h.scale.mono_left hl, ⟨c, C, hc, hm.filter_mono hl⟩,
    ⟨D, hD.filter_mono hl⟩⟩

/-- The laws of the points `x / R` with masses proportional to the pair function. -/
theorem PairFamily.exists_laws (h : PairFamily l β R) :
    ∃ (P : ι → ProbabilityMeasure Space) (C : ℝ), ∀ᶠ i in l,
      (∀ F : Space → ℝ, Summable (fun x => thermalPair (β i) x * |F (scaled (R i) x)|) →
        Integrable F (P i : Measure Space) ∧ ∑' x, thermalPair (β i) x * F (scaled (R i) x)
          = thermalChi (β i) * ∫ v, F v ∂(P i : Measure Space)) ∧
      (Integrable (fun v : Space => ‖v‖ ^ 4) (P i : Measure Space) ∧
        ∫ v : Space, ‖v‖ ^ 4 ∂(P i : Measure Space) ≤ C) ∧
      Summable fun x => thermalPair (β i) x * ‖scaled (R i) x‖ ^ 2 := by
  obtain ⟨C, hC⟩ := h.fourth
  obtain ⟨c, C', hc, hm⟩ := h.mass
  have hex : ∀ i : ι, ∃ P : ProbabilityMeasure Space, 0 ≤ β i → 0 < thermalChi (β i) →
      Summable (thermalPair (β i)) →
      ∀ F : Space → ℝ, Summable (fun x => thermalPair (β i) x * |F (scaled (R i) x)|) →
        Integrable F (P : Measure Space) ∧ ∑' x, thermalPair (β i) x * F (scaled (R i) x)
          = thermalChi (β i) * ∫ v, F v ∂(P : Measure Space) := by
    intro i
    by_cases hi : 0 ≤ β i ∧ 0 < thermalChi (β i) ∧ Summable (thermalPair (β i))
    · obtain ⟨hβ, hS, hsum⟩ := hi
      have h1 : HasSum (fun x => thermalPair (β i) x / thermalChi (β i)) 1 := by
        have h2 := hsum.hasSum.div_const (thermalChi (β i))
        rwa [← thermalChi, div_self hS.ne'] at h2
      obtain ⟨P, hP⟩ := exists_discrete_law
        (fun x => div_nonneg (gap_thermalPair_nonneg hβ x) hS.le) h1 (scaled (R i))
      refine ⟨P, fun _ _ _ F hF => ?_⟩
      obtain ⟨h3, h4⟩ := hP F ((hF.div_const (thermalChi (β i))).congr fun x => by ring)
      refine ⟨h3, ?_⟩
      rw [h4, ← tsum_mul_left]
      exact tsum_congr fun x => by field_simp
    · exact ⟨⟨Measure.dirac 0, inferInstance⟩, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hi⟩
  choose P hP using hex
  refine ⟨P, C, ?_⟩
  filter_upwards [h.coupling, h.scale.eventually_ge_atTop 1, hm, hC] with i hβ hR hmi hi
  have hs := criticalScale_pos hR
  have hS : 0 < thermalChi (β i) := by
    have h1 : 0 < R i ^ 3 / criticalScale (R i) ^ 2 := by positivity
    exact pos_of_mul_pos_right (hc.trans_le hmi.1) h1.le
  have hK := gap_thermalPair_nonneg hβ.1.le
  have h1 := hP i hβ.1.le hS hi.1 (fun v => ‖v‖ ^ 4) (hi.2.1.congr fun x => by
    rw [abs_of_nonneg (by positivity)])
  refine ⟨hP i hβ.1.le hS hi.1, ⟨h1.1, ?_⟩, ?_⟩
  · have h2 := h1.2
    have h3 := hi.2.2
    rw [h2, mul_comm C] at h3
    exact le_of_mul_le_mul_left h3 hS
  · refine Summable.of_nonneg_of_le (fun x => mul_nonneg (hK x) (by positivity)) (fun x => ?_)
      (hi.1.add hi.2.1)
    have h2 : ‖scaled (R i) x‖ ^ 2 ≤ 1 + ‖scaled (R i) x‖ ^ 4 := by
      nlinarith [sq_nonneg (‖scaled (R i) x‖ ^ 2 - 1), sq_nonneg (‖scaled (R i) x‖ ^ 2)]
    calc _ ≤ thermalPair (β i) x * (1 + ‖scaled (R i) x‖ ^ 4) := mul_le_mul_of_nonneg_left h2 (hK x)
      _ = _ := by ring

/-- The covariance of two smears is asymptotically an integral of the overlap. -/
theorem PairFamily.tendsto_sub_overlap (h : PairFamily l β R) (hin : CriticalInputs Δ)
    {P : ι → ProbabilityMeasure Space} (hP : ∀ᶠ i in l, ∀ F : Space → ℝ,
      Summable (fun x => thermalPair (β i) x * |F (scaled (R i) x)|) →
        Integrable F (P i : Measure Space) ∧ ∑' x, thermalPair (β i) x * F (scaled (R i) x)
          = thermalChi (β i) * ∫ v, F v ∂(P i : Measure Space)) (f g : 𝓢(Space, ℝ)) :
    Tendsto (fun i => ∫ T : StrongField, T f * T g ∂(massLaw (β i) (R i) : Measure StrongField)
      - massRatio (β i) (R i) * ∫ v, overlap f g v ∂(P i : Measure Space)) l (𝓝 0) := by
  obtain ⟨G, hG0, hG⟩ := exists_schwartz_bound g
  obtain ⟨c, m, hc, hm⟩ := h.mass
  obtain ⟨C₄, h4⟩ := h.fourth
  set D : ℝ := G * ∫ u, |f u| with hD
  have hbound : ∀ v, |overlap f g v| ≤ D := abs_overlap_le f g hG
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hη : 0 < ε / (2 * (|m| + 1)) := by positivity
  filter_upwards [h.coupling, h.scale.eventually_ge_atTop 1, hP, h4,
    h.scale.eventually (tendsto_lattice_overlap f g hη), hm] with i hβ hR hPi hi hov hmi
  have hs := criticalScale_pos hR
  have hK := gap_thermalPair_nonneg hβ.1.le
  have hsum := hi.1
  have hq : 0 < R i ^ 3 / criticalScale (R i) ^ 2 := by positivity
  have hsum1 : Summable fun x => thermalPair (β i) x * overlap f g (scaled (R i) x) :=
    Summable.of_norm_bounded (hsum.mul_right D) fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK x)]
      exact mul_le_mul_of_nonneg_left (hbound _) (hK x)
  have hsum1' : Summable fun x => thermalPair (β i) x * |overlap f g (scaled (R i) x)| :=
    hsum1.abs.congr fun x => by rw [abs_mul, abs_of_nonneg (hK x)]
  have hdiff : ∀ x, ‖thermalPair (β i) x
      * (latticeOverlap (R i) f g (scaled (R i) x) - overlap f g (scaled (R i) x))‖
      ≤ thermalPair (β i) x * (ε / (2 * (|m| + 1))) := fun x => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK x)]
    exact mul_le_mul_of_nonneg_left (hov _) (hK x)
  have hsum2 : Summable fun x => thermalPair (β i) x
      * (latticeOverlap (R i) f g (scaled (R i) x) - overlap f g (scaled (R i) x)) :=
    Summable.of_norm_bounded (hsum.mul_right _) hdiff
  have h2 : ∑' w, thermalPair (β i) w * latticeOverlap (R i) f g (scaled (R i) w)
      = (∑' x, thermalPair (β i) x
          * (latticeOverlap (R i) f g (scaled (R i) x) - overlap f g (scaled (R i) x)))
        + thermalChi (β i) * ∫ v, overlap f g v ∂(P i : Measure Space) := by
    rw [← (hPi _ hsum1').2, ← hsum2.tsum_add hsum1]
    exact tsum_congr fun x => by ring
  have h3 : |∑' x, thermalPair (β i) x
        * (latticeOverlap (R i) f g (scaled (R i) x) - overlap f g (scaled (R i) x))|
      ≤ thermalChi (β i) * (ε / (2 * (|m| + 1))) :=
    tsum_of_norm_bounded (hsum.hasSum.mul_right _) hdiff
  rw [mass_pair_eq hin hβ.1.le hβ.2 hR f g, h2, massRatio, mul_add, ← mul_assoc, add_sub_cancel_right,
    dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hq]
  have hmR : R i ^ 3 / criticalScale (R i) ^ 2 * thermalChi (β i) ≤ |m| + 1 :=
    (hmi.2.trans (le_abs_self m)).trans (by linarith)
  calc _ ≤ R i ^ 3 / criticalScale (R i) ^ 2 * (thermalChi (β i) * (ε / (2 * (|m| + 1)))) :=
        mul_le_mul_of_nonneg_left h3 hq.le
    _ = R i ^ 3 / criticalScale (R i) ^ 2 * thermalChi (β i) * (ε / (2 * (|m| + 1))) := by ring
    _ ≤ (|m| + 1) * (ε / (2 * (|m| + 1))) := mul_le_mul_of_nonneg_right hmR hη.le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

variable {P : ProbabilityMeasure StrongField}

/-- The limit along an ultrafilter. -/
theorem PairFamily.exists_along_ultrafilter {U : Ultrafilter ι} (h : PairFamily (U : Filter ι) β R)
    (hin : CriticalInputs Δ)
    (hcov : ∀ f g : 𝓢(Space, ℝ), Tendsto (fun i => ∫ T : StrongField, T f * T g
      ∂(massLaw (β i) (R i) : Measure StrongField)) U (𝓝 (∫ T : StrongField, T f * T g ∂(P : Measure StrongField)))) :
    ∃ Γ : Measure Space, IsFiniteMeasure Γ ∧
      (∀ f g : 𝓢(Space, ℝ), ∫ T : StrongField, T f * T g ∂(P : Measure StrongField)
        = ∫ v, overlap f g v ∂Γ) ∧
      Integrable (fun v : Space => ‖v‖ ^ 2) Γ ∧
      Tendsto (fun i => massRatio (β i) (R i)) U (𝓝 (Γ.real univ)) ∧
      Tendsto (fun i => R i ^ 3 / criticalScale (R i) ^ 2
        * ∑' x, thermalPair (β i) x * ‖scaled (R i) x‖ ^ 2) U (𝓝 (∫ v : Space, ‖v‖ ^ 2 ∂Γ)) := by
  obtain ⟨L, C, hL⟩ := h.exists_laws
  obtain ⟨c, m, hc, hm⟩ := h.mass
  obtain ⟨κ, hκ, hlim⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map fun i => massRatio (β i) (R i))
    (le_principal_iff.mpr (hm.mono fun i hi => ⟨hi.1, hi.2⟩ : ∀ᶠ i in (U : Filter ι),
      massRatio (β i) (R i) ∈ Icc c m))
  have hlim' : Tendsto (fun i => massRatio (β i) (R i)) U (𝓝 κ) := hlim
  have hκ0 : 0 < κ := hc.trans_le hκ.1
  obtain ⟨Q, hQ⟩ := exists_ultrafilter_limit (C := C) U (hL.mono fun i hi => hi.2.1)
  have hfour : ∀ v : Space, (‖v‖ ^ 2) ^ 2 = ‖v‖ ^ 4 := fun v => by ring
  have h2 := integrable_and_tendsto_of_sq_le hQ (F := fun v : Space => ‖v‖ ^ 2) (by fun_prop) (C := C)
    (hL.mono fun i hi => by simp only [hfour]; exact hi.2.1)
  have hint : ∀ F : Space → ℝ, ∫ v, F v ∂(ENNReal.ofReal κ • (Q : Measure Space))
      = κ * ∫ v, F v ∂(Q : Measure Space) := fun F => by
    rw [integral_smul_measure, ENNReal.toReal_ofReal hκ0.le, smul_eq_mul]
  refine ⟨ENNReal.ofReal κ • (Q : Measure Space), (Q : Measure Space).smul_finite ENNReal.ofReal_ne_top,
    fun f g => ?_, h2.1.smul_measure ENNReal.ofReal_ne_top, ?_, ?_⟩
  · obtain ⟨G, -, hG⟩ := exists_schwartz_bound g
    have h3 := h.tendsto_sub_overlap hin (hL.mono fun i hi => hi.1) f g
    have h4 := hlim'.mul (tendsto_integral_of_bounded hQ (continuous_overlap f g) (abs_overlap_le f g hG))
    have h5 := h3.add h4
    simp only [sub_add_cancel, zero_add] at h5
    rw [hint]
    exact tendsto_nhds_unique (hcov f g) h5
  · rw [measureReal_ennreal_smul_apply, probReal_univ, mul_one, ENNReal.toReal_ofReal hκ0.le]
    exact hlim'
  · rw [hint]
    refine (hlim'.mul h2.2).congr' (hL.mono fun i hi => ?_)
    have h3 := (hi.1 (fun v => ‖v‖ ^ 2) (hi.2.2.congr fun x => by rw [abs_of_nonneg (by positivity)])).2
    change _ = R i ^ 3 / criticalScale (R i) ^ 2 * ∑' x, thermalPair (β i) x * ‖scaled (R i) x‖ ^ 2
    rw [h3, massRatio, mul_assoc]

/-- **The covariance measure of a limit law.**  If the covariances of the smears converge to those of the
law `P`, then `P` has a covariance measure `Γ`.  The total masses converge to the mass of `Γ`, and the
second moments of the pair function in units of `R` to the second moment of `Γ`. -/
theorem PairFamily.exists_covarianceMeasure [l.NeBot] (h : PairFamily l β R) (hin : CriticalInputs Δ)
    (hP : ∀ f : 𝓢(Space, ℝ), MemLp (fun T : StrongField => T f) 2 (P : Measure StrongField))
    (hmean : ∀ f : 𝓢(Space, ℝ), ∫ T : StrongField, T f ∂(P : Measure StrongField) = 0)
    (hcov : ∀ f g : 𝓢(Space, ℝ), Tendsto (fun i => ∫ T : StrongField, T f * T g
      ∂(massLaw (β i) (R i) : Measure StrongField)) l (𝓝 (∫ T : StrongField, T f * T g ∂(P : Measure StrongField)))) :
    ∃ Γ : Measure Space,
      IsCovarianceMeasure (P.map toPointwise : ProbabilityMeasure TemperedField) Γ ∧
      Integrable (fun v : Space => ‖v‖ ^ 2) Γ ∧
      Tendsto (fun i => massRatio (β i) (R i)) l (𝓝 (Γ.real univ)) ∧
      Tendsto (fun i => R i ^ 3 / criticalScale (R i) ^ 2
        * ∑' x, thermalPair (β i) x * ‖scaled (R i) x‖ ^ 2) l (𝓝 (∫ v : Space, ‖v‖ ^ 2 ∂Γ)) := by
  have hU : ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l → _ := fun U hU =>
    (h.mono hU).exists_along_ultrafilter hin (P := P) fun f g => (hcov f g).mono_left hU
  obtain ⟨Γ, hfin, hΓ, hint, -, -⟩ := hU (Ultrafilter.of l) (Ultrafilter.of_le l)
  have huniq : ∀ Γ' : Measure Space, IsFiniteMeasure Γ' →
      (∀ f g : 𝓢(Space, ℝ), ∫ T : StrongField, T f * T g ∂(P : Measure StrongField)
        = ∫ v, overlap f g v ∂Γ') → Γ' = Γ := fun Γ' _ hΓ' =>
    measure_ext_of_overlap fun f g => (hΓ' f g).symm.trans (hΓ f g)
  refine ⟨Γ, ⟨hfin, fun f g => ?_⟩, hint, (tendsto_iff_ultrafilter _ _ _).mpr fun U hUl => ?_,
    (tendsto_iff_ultrafilter _ _ _).mpr fun U hUl => ?_⟩
  · have hmap : ProbabilityTheory.covariance (fun ω : TemperedField => ω f) (fun ω => ω g)
        (P.map toPointwise : ProbabilityMeasure TemperedField)
        = ProbabilityTheory.covariance (fun T : StrongField => T f) (fun T => T g)
          (P : Measure StrongField) := by
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityTheory.covariance_map
        (continuous_eval f).measurable.aestronglyMeasurable
        (continuous_eval g).measurable.aestronglyMeasurable strong_measurable_toPointwise.aemeasurable]
      rfl
    rw [hmap, ProbabilityTheory.covariance_eq_sub (hP f) (hP g), hmean f, zero_mul, sub_zero]
    exact hΓ f g
  · obtain ⟨Γ', hfin', hΓ', -, h1, -⟩ := hU U hUl
    rw [← huniq Γ' hfin' hΓ']
    exact h1
  · obtain ⟨Γ', hfin', hΓ', -, -, h1⟩ := hU U hUl
    rw [← huniq Γ' hfin' hΓ']
    exact h1

end Family

end IsingMag
