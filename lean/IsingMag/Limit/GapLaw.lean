-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.GapAxis
public import IsingMag.Lattice.MassUpper
public import IsingMag.Lattice.LimitCovariance

/-!
# The limit law of a scaling family

* `ScalingFamily.tendsto_integral`: means of bounded continuous functions of the field converge.
* `ScalingFamily.isReflectionLaw`: the limit law is reflection positive and invariant under time
  translations.  Reflection positivity comes from the lattice.
* `ScalingFamily.tendsto_covar`: covariances of smears converge.
* `ScalingFamily.exists_correlated_cylinder`: some cylinder is correlated with its reflection.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate InnerProductSpace ContDiff NNReal

namespace IsingMag

/-! ### Means on the lattice -/

/-- Means in the law of `X_R` are means in the zero-field state. -/
theorem gap_integral_law (β R : ℝ) {G : TemperedField → ℝ} (hG : Continuous G) :
    ∫ T, G T ∂(zeroFieldLaw β R : Measure TemperedField)
      = stateExpect β (constField 0) fun σ => G (blockField (criticalScale R) R σ) := by
  change ∫ T, G T ∂((fieldState β 0 : Measure (Site → Bool)).map
    (blockField (criticalScale R) R)) = _
  rw [integral_map (blockField_continuous _ _).measurable.aemeasurable hG.aestronglyMeasurable]
  rfl

/-- The field of the reversed configuration. -/
theorem gap_blockField_flip (s : ℝ) {R : ℝ} (hR : 1 ≤ R) (σ : Site → Bool) :
    blockField s R (flipSpins σ) = -blockField s R σ := by
  refine field_ext fun f => ?_
  change blockField s R (flipSpins σ) f = -(blockField s R σ f)
  rw [blockField_eq_tsum s hR, blockField_eq_tsum s hR, ← mul_neg, ← tsum_neg]
  congr 1
  refine tsum_congr fun z => ?_
  rw [spin_flipSpins, mul_neg]

/-- Odd functions of the field have mean zero in the zero-field state. -/
theorem gap_expect_odd {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) {R : ℝ}
    (hR : 1 ≤ R) {G : TemperedField → ℝ} (hG : Continuous G) (hodd : ∀ T, G (-T) = -G T) :
    stateExpect β (constField 0) (fun σ => G (blockField (criticalScale R) R σ)) = 0 := by
  have h1 := stateExpect_flip hβ hplus (constField 0)
    (F := fun σ => G (blockField (criticalScale R) R σ)) (hG.comp (blockField_continuous _ _))
  simp only [gap_blockField_flip _ hR, hodd, neg_zero] at h1
  have h2 : stateExpect β (constField 0) (fun σ => -G (blockField (criticalScale R) R σ))
      = -stateExpect β (constField 0) fun σ => G (blockField (criticalScale R) R σ) :=
    integral_neg _
  rw [h2] at h1
  linarith

/-! ### Convergence -/

section Family

variable {ι : Type*} {l : Filter ι} {β R : ι → ℝ} {Q : ProbabilityMeasure TemperedField} {Δ : ℝ}

/-- Means of bounded continuous functions of the field converge. -/
theorem ScalingFamily.tendsto_integral (hF : ScalingFamily l β R Q) {G : TemperedField → ℝ}
    (hG : Continuous G) {C : ℝ} (hC : ∀ T, |G T| ≤ C) :
    Tendsto (fun i => stateExpect (β i) (constField 0) fun σ =>
      G (blockField (criticalScale (R i)) (R i) σ)) l (𝓝 (∫ T, G T ∂(Q : Measure TemperedField))) := by
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hF.law
    (BoundedContinuousFunction.ofNormedAddCommGroup G hG C hC)
  exact h.congr fun i => gap_integral_law _ _ hG

/-- **Reflection positivity** of the limit law. -/
theorem ScalingFamily.reflection_positive [l.NeBot] (hF : ScalingFamily l β R Q)
    (hin : CriticalInputs Δ) {F : TemperedField → ℂ} (hFc : IsHalfSpaceCylinder F) :
    0 ≤ (∫ T, conj (F (pullField timeReflection T)) * F T ∂(Q : Measure TemperedField)).re ∧
      (∫ T, conj (F (pullField timeReflection T)) * F T ∂(Q : Measure TemperedField)).im = 0 := by
  obtain ⟨C, hC⟩ := hFc.exists_bound
  have hFθ : Continuous fun T => F (pullField timeReflection T) :=
    hFc.continuous.comp (continuous_pullField _)
  set G : TemperedField → ℂ := fun T => conj (F (pullField timeReflection T)) * F T with hG
  have hGc : Continuous G := (Complex.continuous_conj.comp hFθ).mul hFc.continuous
  have hGb : ∀ T, ‖G T‖ ≤ C * C := fun T => by
    rw [hG]
    simp only [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hC _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hC T))
  have hint : Integrable G (Q : Measure TemperedField) := integrable_field hGc hGb _
  -- the real and the imaginary part on the lattice
  have hreg : ∀ R : ℝ, 1 ≤ R → ∀ (p : ℂ → ℝ), Continuous p →
      OnRight (fun σ => p (F (blockField (criticalScale R) R σ))) ∧
        Continuous fun σ => p (F (blockField (criticalScale R) R σ)) := fun R hR p hp =>
    ⟨fun σ τ h => by simp only [hFc.onRight _ hR h],
      hp.comp (hFc.continuous.comp (blockField_continuous _ _))⟩
  constructor
  · have h1 : (∫ T, G T ∂(Q : Measure TemperedField)).re
        = ∫ T, (G T).re ∂(Q : Measure TemperedField) :=
      (Complex.reCLM.integral_comp_comm hint).symm
    rw [h1]
    refine ge_of_tendsto (hF.tendsto_integral (Complex.continuous_re.comp hGc)
      fun T => (Complex.abs_re_le_norm _).trans (hGb T)) ?_
    filter_upwards [hF.eventually_state hin] with i hstate
    obtain ⟨hβ, -, hplus, hR⟩ := hstate
    obtain ⟨hu, huc⟩ := hreg _ hR Complex.re Complex.continuous_re
    obtain ⟨hv, hvc⟩ := hreg _ hR Complex.im Complex.continuous_im
    have hsum : stateExpect (β i) (constField 0)
          (fun σ => (G (blockField (criticalScale (R i)) (R i) σ)).re)
        = stateExpect (β i) (constField 0)
            (fun σ => (F (blockField (criticalScale (R i)) (R i) fun z => σ (mirror z))).re
              * (F (blockField (criticalScale (R i)) (R i) σ)).re)
          + stateExpect (β i) (constField 0)
            fun σ => (F (blockField (criticalScale (R i)) (R i) fun z => σ (mirror z))).im
              * (F (blockField (criticalScale (R i)) (R i) σ)).im := by
      refine Eq.trans ?_ (stateExpect_add (β i) (constField 0)
        ((huc.comp continuous_mirror).mul huc) ((hvc.comp continuous_mirror).mul hvc))
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      simp only [hG, blockField_mirror _ hR, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    change 0 ≤ stateExpect (β i) (constField 0)
      fun σ => (G (blockField (criticalScale (R i)) (R i) σ)).re
    rw [hsum]
    exact add_nonneg (stateExpect_mirror_nonneg hβ.le hplus _ hu huc)
      (stateExpect_mirror_nonneg hβ.le hplus _ hv hvc)
  · have h1 : (∫ T, G T ∂(Q : Measure TemperedField)).im
        = ∫ T, (G T).im ∂(Q : Measure TemperedField) :=
      (Complex.imCLM.integral_comp_comm hint).symm
    rw [h1]
    refine tendsto_nhds_unique (hF.tendsto_integral (Complex.continuous_im.comp hGc)
      fun T => (Complex.abs_im_le_norm _).trans (hGb T)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hF.eventually_state hin] with i hstate
    obtain ⟨hβ, -, hplus, hR⟩ := hstate
    obtain ⟨hu, huc⟩ := hreg _ hR Complex.re Complex.continuous_re
    obtain ⟨hv, hvc⟩ := hreg _ hR Complex.im Complex.continuous_im
    have hsum : stateExpect (β i) (constField 0)
          (fun σ => (G (blockField (criticalScale (R i)) (R i) σ)).im)
        = stateExpect (β i) (constField 0)
            (fun σ => (F (blockField (criticalScale (R i)) (R i) fun z => σ (mirror z))).re
              * (F (blockField (criticalScale (R i)) (R i) σ)).im)
          - stateExpect (β i) (constField 0)
            fun σ => (F (blockField (criticalScale (R i)) (R i) fun z => σ (mirror z))).im
              * (F (blockField (criticalScale (R i)) (R i) σ)).re := by
      refine Eq.trans ?_ (stateExpect_sub (β i) (constField 0)
        ((huc.comp continuous_mirror).mul hvc) ((hvc.comp continuous_mirror).mul huc))
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      simp only [hG, blockField_mirror _ hR, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    change 0 = stateExpect (β i) (constField 0)
      fun σ => (G (blockField (criticalScale (R i)) (R i) σ)).im
    rw [hsum, stateExpect_mirror_symm hβ.le hplus _ hu huc hv hvc, sub_self]

/-- The limit law is reflection positive and invariant. -/
theorem ScalingFamily.isReflectionLaw [l.NeBot] (hF : ScalingFamily l β R Q)
    (hin : CriticalInputs Δ) : IsReflectionLaw (Q : Measure TemperedField) :=
  ⟨inferInstance, hF.euclidean timeReflection, fun u => hF.euclidean (timeShift u), fun _ hFc =>
    (hF.reflection_positive hin hFc).1⟩

/-! ### Means of smears -/

/-- Bounded odd functions of the field have mean zero in the limit law. -/
theorem ScalingFamily.integral_odd [l.NeBot] (hF : ScalingFamily l β R Q) (hin : CriticalInputs Δ)
    {G : TemperedField → ℝ} (hG : Continuous G) {C : ℝ} (hC : ∀ T, |G T| ≤ C)
    (hodd : ∀ T, G (-T) = -G T) : ∫ T, G T ∂(Q : Measure TemperedField) = 0 := by
  refine tendsto_nhds_unique (hF.tendsto_integral hG hC) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hF.eventually_state hin] with i hstate
  exact (gap_expect_odd hstate.1.le hstate.2.2.1 hstate.2.2.2 hG hodd).symm

theorem gap_clamp_neg {M : ℝ} (hM : 0 ≤ M) (y : ℝ) : clamp M (-y) = -clamp M y := by
  unfold clamp
  rcases le_total y M with h1 | h1 <;> rcases le_total (-M) y with h2 | h2
  · rw [min_eq_left (by linarith), min_eq_left h1, max_eq_right (by linarith), max_eq_right h2]
  · rw [min_eq_right (by linarith), min_eq_left h1, max_eq_right (by linarith), max_eq_left h2,
      neg_neg]
  · rw [min_eq_left (by linarith), min_eq_right h1, max_eq_left (by linarith),
      max_eq_right (by linarith)]
  · rw [min_eq_left (by linarith), min_eq_right h1, max_eq_left (by linarith),
      max_eq_right (by linarith)]

theorem ScalingFamily.integral_clamp [l.NeBot] (hF : ScalingFamily l β R Q) (hin : CriticalInputs Δ)
    (n : ℕ) (f : 𝓢(Space, ℝ)) :
    ∫ T : TemperedField, clamp n (T f) ∂(Q : Measure TemperedField) = 0 :=
  hF.integral_odd hin (continuous_clamp_eval n f) (fun _ => abs_clamp_le (Nat.cast_nonneg n) _)
    fun T => by
      change clamp n (-(T f)) = _
      exact gap_clamp_neg (Nat.cast_nonneg n) _

/-- Covariances of smears on the lattice converge to the second moments of the limit law. -/
theorem ScalingFamily.tendsto_covar (hF : ScalingFamily l β R Q) (hin : CriticalInputs Δ)
    {f k : 𝓢(Space, ℝ)} (hf : HasCompactSupport f) (hk : HasCompactSupport k) :
    Tendsto (fun i => covar (β i) (constField 0)
        (fun σ => blockField (criticalScale (R i)) (R i) σ f)
        fun σ => blockField (criticalScale (R i)) (R i) σ k) l
      (𝓝 (∫ T : TemperedField, T f * T k ∂(Q : Measure TemperedField))) := by
  refine (hF.moment f k hf hk).2.congr' ?_
  filter_upwards [hF.eventually_state hin] with i hstate
  have hcf : ∀ g : 𝓢(Space, ℝ), Continuous fun σ => blockField (criticalScale (R i)) (R i) σ g :=
    fun g => (continuous_eval g).comp (blockField_continuous _ _)
  have h0 : stateExpect (β i) (constField 0)
      (fun σ => blockField (criticalScale (R i)) (R i) σ f) = 0 :=
    gap_expect_odd hstate.1.le hstate.2.2.1 hstate.2.2.2 (continuous_eval f) fun T => rfl
  rw [gap_integral_law _ _ (G := fun T => T f * T k) ((continuous_eval f).mul (continuous_eval k)),
    covar_eq _ _ (hcf f) (hcf k), h0, zero_mul, sub_zero]

/-! ### A cylinder that is correlated with its reflection -/

/-- A nonnegative smooth test, not zero, with small compact support in the half space. -/
theorem gap_exists_small_bump {r : ℝ} (hr : 0 < r) : ∃ f : 𝓢(Space, ℝ), HasCompactSupport f ∧
    (∀ x, f x ≠ 0 → r ≤ x 0 ∧ ‖x‖ ≤ 3 * r) ∧ tsupport f ⊆ {x | 0 < x 0} ∧ (∀ x, 0 ≤ f x) ∧
      ∃ x, f x ≠ 0 := by
  let centre : Space := EuclideanSpace.single 0 (2 * r)
  let bump : ContDiffBump centre := ⟨r / 2, r, by positivity, by linarith⟩
  have hsupp : HasCompactSupport (bump : Space → ℝ) := bump.hasCompactSupport
  have hsmooth : ContDiff ℝ ∞ (bump : Space → ℝ) := bump.contDiff
  have hball : ∀ x ∈ tsupport (bump : Space → ℝ), r ≤ x 0 ∧ ‖x‖ ≤ 3 * r := fun x hx => by
    rw [bump.tsupport_eq, Metric.mem_closedBall, dist_eq_norm] at hx
    have h1 : |x 0 - centre 0| ≤ r :=
      ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (x - centre) 0)).trans hx
    have h2 : centre 0 = 2 * r := by simp [centre]
    have h3 : ‖centre‖ = 2 * r := by
      exact (norm_time (2 * r)).trans (abs_of_pos (by positivity))
    rw [h2, abs_le] at h1
    refine ⟨by linarith [h1.1], ?_⟩
    calc ‖x‖ = ‖(x - centre) + centre‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - centre‖ + ‖centre‖ := norm_add_le _ _
      _ ≤ 3 * r := by rw [h3]; change ‖x - centre‖ ≤ r at hx; linarith
  refine ⟨hsupp.toSchwartzMap hsmooth, hsupp, fun x hx => hball x (subset_tsupport _ hx),
    fun x hx => lt_of_lt_of_le hr (hball x hx).1, fun x => bump.nonneg, centre, ?_⟩
  change bump centre ≠ 0
  rw [bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)]
  exact one_ne_zero

/-- The covariance of a nonnegative smear with small support and its reflection is positive in the
limit law. -/
theorem ScalingFamily.exists_correlated_smear [l.NeBot] (hF : ScalingFamily l β R Q)
    (hin : CriticalInputs Δ) : ∃ f : 𝓢(Space, ℝ), HasCompactSupport f ∧ tsupport f ⊆ {x | 0 < x 0} ∧
      0 < ∫ T : TemperedField, T (pullTest timeReflection f) * T f ∂(Q : Measure TemperedField) := by
  have hβc := criticalCoupling_nonneg
  obtain ⟨-, ε, K, hA⟩ := hin.basic
  obtain ⟨C₃, hC₃, hscale⟩ := hA.exists_blockScale_sq_le hβc
  obtain ⟨c, e, hc, he, hlow⟩ := hF.exists_pair_lower hin
  set r : ℝ := e / 18 with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨f, hf, hfr, hf', hf0, x₀, hx₀⟩ := gap_exists_small_bump hr0
  set k := pullTest timeReflection f with hk
  have hkc : HasCompactSupport k := hasCompactSupport_pullTest timeReflection hf
  have hfi : 0 < ∫ x, f x :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hf hf0 hx₀
  have hki : 0 < ∫ x, k x :=
    k.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hkc (fun x => hf0 _)
      (x := timeReflection x₀) (by rwa [hk, pullTest_apply, timeReflection_involutive])
  refine ⟨f, hf, hf', ?_⟩
  set I : ℝ := ∫ x, f x with hI
  set I' : ℝ := ∫ x, k x with hI'
  have hpos : 0 < c * (I' / 2 * (I / 2)) / C₃ := by positivity
  refine hpos.trans_le (ge_of_tendsto (hF.tendsto_covar hin hkc hf) ?_)
  have hsumf := hF.scale.eventually
    ((tendsto_riemann (test_schwartz f)).eventually_const_lt (half_lt_self hfi))
  have hsumk := hF.scale.eventually
    ((tendsto_riemann (test_schwartz k)).eventually_const_lt (half_lt_self hki))
  filter_upwards [hsumf, hsumk, hlow, hF.eventually_state hin, hF.scale.eventually_ge_atTop r⁻¹]
    with i hSf hSk hpair hstate hRr
  obtain ⟨hβ, hβi, hplus, hR1⟩ := hstate
  set R := R i with hRdef
  have hRpos : 0 < R := by linarith
  have hrR : 1 ≤ r * R := by rwa [inv_le_iff_one_le_mul₀ hr0, mul_comm] at hRr
  have hs : 0 < criticalScale R := blockScale_pos hβc hR1
  have hsq : criticalScale R ^ 2 ≤ C₃ * (R ^ 6 * avg criticalCoupling ⌊R⌋₊) := hscale R hR1
  have ha := avg_pos hβc (Nat.le_floor (by simpa using hR1) : 1 ≤ ⌊R⌋₊)
  set s := criticalScale R with hsdef
  set A := testSites k R with hAdef
  set B := testSites f R with hBdef
  have h1 : (fun σ => blockField s R σ k) = linearSum A fun z => s⁻¹ * k (scaled R z) :=
    funext fun σ => blockField_eq_sum s hR1 σ hkc subset_rfl
  have h2 : (fun σ => blockField s R σ f) = linearSum B fun z => s⁻¹ * f (scaled R z) :=
    funext fun σ => blockField_eq_sum s hR1 σ hf subset_rfl
  rw [h1, h2, covar_linearSum_linearSum hβ.le hplus]
  have hcoord : ∀ {z : Site} {a : ℝ}, ‖scaled R z‖ ≤ a → ∀ j, |(z j : ℝ)| ≤ a * R :=
    fun {z a} hz j => by
      rw [abs_scaled_apply hRpos, mul_comm]
      exact mul_le_mul_of_nonneg_right (((Real.norm_eq_abs _).symm.trans_le
        (PiLp.norm_apply_le (scaled R z) j)).trans hz) hRpos.le
  set κ : ℝ := c * avg criticalCoupling ⌊R⌋₊ with hκ
  have hpair' : ∀ x ∈ A, ∀ y ∈ B, κ ≤ covar (β i) (constField 0) (fun σ => spin (σ 0))
      (fun σ => spin (σ (y - x))) := fun x hx y hy => by
    have hx1 : f (timeReflection (scaled R x)) ≠ 0 := (mem_testSites hkc hRpos).mp hx
    obtain ⟨hx2, hx3⟩ := hfr _ hx1
    obtain ⟨hy2, hy3⟩ := hfr _ ((mem_testSites hf hRpos).mp hy)
    rw [timeReflection_coord, if_pos rfl] at hx2
    rw [norm_reflection] at hx3
    have hx4 : (x 0 : ℝ) ≤ -(r * R) := by
      have h3 : r ≤ -((x 0 : ℝ) / R) := hx2
      have h4 := mul_le_mul_of_nonneg_right h3 hRpos.le
      rw [neg_mul, div_mul_cancel₀ _ hRpos.ne'] at h4
      linarith
    have hy4 : r * R ≤ (y 0 : ℝ) := by
      have h3 : r ≤ (y 0 : ℝ) / R := hy2
      rwa [le_div_iff₀ hRpos] at h3
    have habs : ∀ j, (((y - x) j).natAbs : ℝ) = |(y j : ℝ) - x j| := fun j => by
      rw [Nat.cast_natAbs, Pi.sub_apply]
      push_cast
      rfl
    refine hpair (y - x) ?_ ?_
    · have h3 : (2 : ℝ) ≤ (((y - x) 0).natAbs : ℝ) := by
        rw [habs]
        exact le_trans (by linarith) (le_abs_self _)
      have h4 : 2 ≤ ((y - x) 0).natAbs := by exact_mod_cast h3
      exact h4.trans (Finset.single_le_sum (f := fun j => ((y - x) j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0))
    · push_cast
      have h3 : ∀ j, (((y - x) j).natAbs : ℝ) ≤ 6 * r * R := fun j => by
        rw [habs]
        refine (abs_sub _ _).trans ?_
        have h4 := hcoord hx3 j
        have h5 := hcoord hy3 j
        linarith
      refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => h3 j).trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hr]
      push_cast
      ring
  have hfs : 0 ≤ s⁻¹ := (inv_pos.mpr hs).le
  have hk0 : ∀ x, 0 ≤ k x := fun x => hf0 _
  refine le_trans ?_ (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
    mul_le_mul_of_nonneg_left (hpair' x hx y hy)
      (mul_nonneg (mul_nonneg hfs (hk0 _)) (mul_nonneg hfs (hf0 _))))
  have hfactor : ∑ x ∈ A, ∑ y ∈ B, s⁻¹ * k (scaled R x) * (s⁻¹ * f (scaled R y)) * κ
      = s⁻¹ * s⁻¹ * κ * ((∑ x ∈ A, k (scaled R x)) * ∑ y ∈ B, f (scaled R y)) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have htsum : ∀ {g : 𝓢(Space, ℝ)}, HasCompactSupport g →
      ∑' z : Site, g (scaled R z) = ∑ z ∈ testSites g R, g (scaled R z) := fun {g} hg =>
    tsum_eq_sum fun z hz => by
      by_contra h
      exact hz ((mem_testSites hg hRpos).mpr h)
  rw [htsum hf, lt_div_iff₀ (by positivity)] at hSf
  rw [htsum hkc, lt_div_iff₀ (by positivity)] at hSk
  rw [hfactor]
  have hκ0 : 0 < κ := by positivity
  have hinv : 1 / C₃ ≤ s⁻¹ * s⁻¹ * (R ^ 6 * avg criticalCoupling ⌊R⌋₊) := by
    rw [div_le_iff₀ hC₃, ← mul_inv, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc 1 * (s * s) = s ^ 2 := by ring
      _ ≤ C₃ * (R ^ 6 * avg criticalCoupling ⌊R⌋₊) := hsq
      _ = R ^ 6 * avg criticalCoupling ⌊R⌋₊ * C₃ := by ring
  calc c * (I' / 2 * (I / 2)) / C₃ = c * (I' / 2 * (I / 2)) * (1 / C₃) := by ring
    _ ≤ c * (I' / 2 * (I / 2)) * (s⁻¹ * s⁻¹ * (R ^ 6 * avg criticalCoupling ⌊R⌋₊)) := by gcongr
    _ = s⁻¹ * s⁻¹ * κ * ((I' / 2 * R ^ 3) * (I / 2 * R ^ 3)) := by rw [hκ]; ring
    _ ≤ s⁻¹ * s⁻¹ * κ * ((∑ x ∈ A, k (scaled R x)) * ∑ y ∈ B, f (scaled R y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hSk.le hSf.le (by positivity)
          (Finset.sum_nonneg fun _ _ => hk0 _)) (by positivity)

/-- Some cylinder is correlated with its reflection. -/
theorem ScalingFamily.exists_correlated_cylinder [l.NeBot] (hF : ScalingFamily l β R Q)
    (hin : CriticalInputs Δ) :
    ∃ F : halfSpaceCylinders,
      ∫ T, conj (F.1 (pullField timeReflection T)) * F.1 T ∂(Q : Measure TemperedField)
        ≠ conj (∫ T, F.1 T ∂(Q : Measure TemperedField))
          * ∫ T, F.1 T ∂(Q : Measure TemperedField) := by
  obtain ⟨f, hf, hf', hcov⟩ := hF.exists_correlated_smear hin
  set μ : Measure TemperedField := (Q : Measure TemperedField) with hμ
  set g := pullTest timeReflection f with hg
  have hint := (hF.moment g f (hasCompactSupport_pullTest timeReflection hf) hf).1
  have hlim : Tendsto (fun n : ℕ => ∫ T : TemperedField, clamp n (T g) * clamp n (T f) ∂μ) atTop
      (𝓝 (∫ T : TemperedField, T g * T f ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun T => |T g * T f|)
      (fun n => ((continuous_clamp_eval n g).mul (continuous_clamp_eval n f)).aestronglyMeasurable)
      hint.abs (fun n => Eventually.of_forall fun T => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (abs_clamp_le_abs (Nat.cast_nonneg n) _)
          (abs_clamp_le_abs (Nat.cast_nonneg n) _) (abs_nonneg _) (abs_nonneg _))
      (Eventually.of_forall fun T => (tendsto_clamp _).mul (tendsto_clamp _))
  obtain ⟨n, hn⟩ := (hlim.eventually_const_lt hcov).exists
  let F : halfSpaceCylinders := clampCylinder n hf hf'
  have hmean : ∫ T, F.1 T ∂μ = 0 := by
    have h1 : ∫ T, F.1 T ∂μ = ((∫ T : TemperedField, clamp n (T f) ∂μ : ℝ) : ℂ) := integral_ofReal
    rw [h1, hF.integral_clamp hin, Complex.ofReal_zero]
  have hpair : ∫ T, conj (F.1 (pullField timeReflection T)) * F.1 T ∂μ
      = ((∫ T : TemperedField, clamp n (T g) * clamp n (T f) ∂μ : ℝ) : ℂ) := by
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun T => ?_))
      (integral_ofReal (f := fun T : TemperedField => clamp n (T g) * clamp n (T f)))
    change conj ((clamp n (T g) : ℝ) : ℂ) * ((clamp n (T f) : ℝ) : ℂ) = _
    rw [Complex.conj_ofReal]
    exact (Complex.ofReal_mul _ _).symm
  refine ⟨F, fun h => ?_⟩
  rw [hpair, hmean, mul_zero] at h
  exact hn.ne' (Complex.ofReal_injective (h.trans Complex.ofReal_zero.symm))

end Family

end IsingMag
