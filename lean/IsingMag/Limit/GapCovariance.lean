-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.GapLaw
public import IsingMag.Limit.GapSteps
public import IsingMag.Lattice.BlockMajorant
public import IsingMag.Lattice.BlockSteps
public import IsingMag.Lattice.LimitCovariance
public import IsingMag.Lattice.LimitLaw
public import IsingMag.Lattice.UniformMixing

/-!
# Decay of the covariances of block spins of a scaling family at the rate of the gap

* `ScalingFamily.exists_pair_decay`: in the limit law the second moment of a radial smear and its
  translate by `v` is at most a constant times `exp (-m |v|)`.
* `ScalingFamily.exists_block_far`: the bound for blocks at a large distance.
* `ScalingFamily.block_decay`: the covariance of two block spins of radius `lam R` at Euclidean
  distance at least `r R` is at most a constant times `exp (-m r)`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate InnerProductSpace

namespace IsingMag

variable {ι : Type*} {l : Filter ι} {β R : ι → ℝ} {Q : ProbabilityMeasure TemperedField} {Δ : ℝ}

/-! ### The gap in the limit law -/

/-- The gap bound for the truncations of a smear. -/
theorem ScalingFamily.clamp_pair_le [l.NeBot] (hF : ScalingFamily l β R Q) (hin : CriticalInputs Δ)
    {m : ℝ} (hgap : HasMassGap (Q : Measure TemperedField) m) {f : 𝓢(Space, ℝ)}
    (hf : HasCompactSupport f) (hf' : tsupport f ⊆ {x | 0 < x 0}) {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    ∫ T : TemperedField, clamp n (T (pullTest timeReflection f))
        * clamp n (T (pullTest (timeShift u) f)) ∂(Q : Measure TemperedField)
      ≤ Real.exp (-(m * u)) * ∫ T : TemperedField, T f * T f ∂(Q : Measure TemperedField) := by
  obtain ⟨H, i₁, i₂, i₃, vec, S, ht, -, hlub⟩ := hgap
  have hrefl := hF.isReflectionLaw hin
  set μ : Measure TemperedField := (Q : Measure TemperedField) with hμ
  let F := clampCylinder n hf hf'
  have hFv : ∀ T, F.1 T = ((clamp n (T f) : ℝ) : ℂ) := fun T => rfl
  -- the truncation is orthogonal to the vacuum
  have horth : ⟪vec oneCylinder, vec F⟫_ℂ = 0 := by
    rw [inner_vacuum ht]
    refine (integral_ofReal (f := fun T : TemperedField => clamp n (T f))).trans ?_
    rw [hF.integral_clamp hin]
    exact Complex.ofReal_zero
  -- the matrix element is the second moment
  have hmatrix : ⟪vec F, S u (vec F)⟫_ℂ
      = ((∫ T : TemperedField, clamp n (T (pullTest timeReflection f))
          * clamp n (T (pullTest (timeShift u) f)) ∂μ : ℝ) : ℂ) := by
    rw [ht.shift u hu F (shiftCylinder u F) (shiftCylinder_apply hu F), ht.inner_vec]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun T => ?_))
      (integral_ofReal (f := fun T : TemperedField => clamp n (T (pullTest timeReflection f))
        * clamp n (T (pullTest (timeShift u) f))))
    simp only [shiftCylinder_apply hu, hFv, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul]
    rfl
  -- the norm is at most the second moment
  have hnorm : ‖vec F‖ ^ 2 ≤ ∫ T : TemperedField, T f * T f ∂μ := by
    refine (norm_vec_sq_le hrefl ht F).trans ?_
    have h1 : ∀ T : TemperedField, ‖F.1 T‖ ^ 2 = clamp n (T f) ^ 2 := fun T => by
      rw [hFv, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [h1]
    refine integral_mono ((memLp_clamp n f μ).integrable_sq) (hF.moment f f hf hf).1 fun T => ?_
    change clamp n (T f) ^ 2 ≤ T f * T f
    rw [← sq, ← sq_abs, ← sq_abs (T f)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_le_abs (Nat.cast_nonneg n) _) 2
  have hexp := (Real.exp_pos (-(m * u))).le
  calc _ ≤ ‖⟪vec F, S u (vec F)⟫_ℂ‖ := by
        rw [hmatrix, Complex.norm_real]
        exact Real.le_norm_self _
    _ ≤ ‖vec F‖ * ‖S u (vec F)‖ := norm_inner_le_norm _ _
    _ ≤ ‖vec F‖ * (Real.exp (-(m * u)) * ‖vec F‖) :=
        mul_le_mul_of_nonneg_left (norm_apply_le_of_isLUB (hlub u hu) horth) (norm_nonneg _)
    _ = Real.exp (-(m * u)) * ‖vec F‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm hexp

/-- The gap bound for the second moment of a reflected and a shifted smear. -/
theorem ScalingFamily.pair_shift_le [l.NeBot] (hF : ScalingFamily l β R Q) (hin : CriticalInputs Δ)
    {m : ℝ} (hgap : HasMassGap (Q : Measure TemperedField) m) {f : 𝓢(Space, ℝ)}
    (hf : HasCompactSupport f) (hf' : tsupport f ⊆ {x | 0 < x 0}) {u : ℝ} (hu : 0 ≤ u) :
    ∫ T : TemperedField, T (pullTest timeReflection f) * T (pullTest (timeShift u) f)
        ∂(Q : Measure TemperedField)
      ≤ Real.exp (-(m * u)) * ∫ T : TemperedField, T f * T f ∂(Q : Measure TemperedField) := by
  have hint := (hF.moment _ _ (hasCompactSupport_pullTest timeReflection hf)
    (hasCompactSupport_pullTest (timeShift u) hf)).1
  refine le_of_tendsto' (tendsto_integral_of_dominated_convergence
    (fun T => |T (pullTest timeReflection f) * T (pullTest (timeShift u) f)|)
    (fun n => ((continuous_clamp_eval n _).mul (continuous_clamp_eval n _)).aestronglyMeasurable)
    hint.abs (fun n => Eventually.of_forall fun T => ?_)
    (Eventually.of_forall fun T => (tendsto_clamp _).mul (tendsto_clamp _)))
    fun n => hF.clamp_pair_le hin hgap hf hf' hu n
  rw [Real.norm_eq_abs]
  change |clamp n (T (pullTest timeReflection f)) * clamp n (T (pullTest (timeShift u) f))|
    ≤ |T (pullTest timeReflection f) * T (pullTest (timeShift u) f)|
  rw [abs_mul, abs_mul]
  exact mul_le_mul (abs_clamp_le_abs (Nat.cast_nonneg n) _)
    (abs_clamp_le_abs (Nat.cast_nonneg n) _) (abs_nonneg _) (abs_nonneg _)

/-- Second moments of the limit law do not change under rigid motions. -/
theorem ScalingFamily.pair_pull (hF : ScalingFamily l β R Q) (g : Space ≃ᵃⁱ[ℝ] Space)
    (f k : 𝓢(Space, ℝ)) :
    ∫ T : TemperedField, T (pullTest g f) * T (pullTest g k) ∂(Q : Measure TemperedField)
      = ∫ T : TemperedField, T f * T k ∂(Q : Measure TemperedField) :=
  integral_map_field (continuous_pullField g) (hF.euclidean g)
    (G := fun T : TemperedField => T f * T k) ((continuous_eval f).mul (continuous_eval k))

/-- **Decay at the rate of the gap in all directions.** -/
theorem ScalingFamily.exists_pair_decay [l.NeBot] (hF : ScalingFamily l β R Q)
    (hin : CriticalInputs Δ) {m : ℝ} (hm : 0 < m) (hgap : HasMassGap (Q : Measure TemperedField) m) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Space,
      ∫ T : TemperedField, T radialTest * T (pullTest (translation v) radialTest)
        ∂(Q : Measure TemperedField) ≤ C * Real.exp (-(m * ‖v‖)) := by
  set S : ℝ := ∫ T : TemperedField, T radialTest * T radialTest ∂(Q : Measure TemperedField) with hS
  have hS0 : 0 ≤ S := integral_nonneg fun T => mul_self_nonneg _
  refine ⟨Real.exp (6 * m) * (S + 1), by positivity, fun v => ?_⟩
  suffices h : ∫ T : TemperedField, T radialTest * T (pullTest (translation v) radialTest)
      ∂(Q : Measure TemperedField) ≤ Real.exp (-(m * (‖v‖ - 6))) * S by
    refine h.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (Real.exp_pos _).le).trans (le_of_eq ?_))
    have h1 : -(m * (‖v‖ - 6)) = 6 * m + -(m * ‖v‖) := by ring
    rw [h1, Real.exp_add]
    ring
  rcases le_or_gt 6 ‖v‖ with hv | hv
  · obtain ⟨g, hg1, hg2⟩ := exists_aligning_motion v
    rw [← hF.pair_pull g, hg1, hg2]
    have h1 := hF.pair_shift_le hin hgap hasCompactSupport_timeTest tsupport_timeTest
      (u := ‖v‖ - 6) (by linarith)
    rwa [timeTest, hF.pair_pull (timeShift 3), ← hS, ← timeTest] at h1
  · -- bounded distances: Cauchy-Schwarz
    set f' := pullTest (translation v) radialTest with hf'
    have hc := hasCompactSupport_radialTest
    have hc' : HasCompactSupport f' := hasCompactSupport_pullTest (translation v) hc
    have h1 : ∫ T : TemperedField, T f' * T f' ∂(Q : Measure TemperedField) = S :=
      hF.pair_pull (translation v) radialTest radialTest
    have hi1 := (hF.moment radialTest radialTest hc hc).1
    have hi2 := (hF.moment f' f' hc' hc').1
    have h3 : ∫ T : TemperedField, T radialTest * T f' ∂(Q : Measure TemperedField) ≤ S := by
      calc _ ≤ ∫ T : TemperedField, (T radialTest * T radialTest + T f' * T f') / 2
            ∂(Q : Measure TemperedField) := by
            refine integral_mono (hF.moment radialTest f' hc hc').1 ((hi1.add hi2).div_const 2)
              fun T => ?_
            change T radialTest * T f' ≤ (T radialTest * T radialTest + T f' * T f') / 2
            nlinarith [sq_nonneg (T radialTest - T f')]
        _ = S := by
            rw [integral_div, integral_add hi1 hi2, h1, ← hS]
            ring
    refine h3.trans (le_mul_of_one_le_left hS0 (Real.one_le_exp ?_))
    nlinarith

/-! ### Blocks on the lattice -/

/-- The covariance of two block spins is at most the largest pair covariance divided by the critical
average. -/
theorem gap_covar_cubeSpin_le {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    {z : Site} {a : ℕ} (ha : 1 ≤ a) {κ : ℝ}
    (hκ : ∀ x ∈ closedCube 0 a, ∀ y ∈ closedCube z a, pairCov β 0 (y - x) ≤ κ) :
    covar β (constField 0) (cubeSpin criticalCoupling 0 a) (cubeSpin criticalCoupling z a)
      ≤ κ / avg criticalCoupling a := by
  have hA := avg_pos criticalCoupling_nonneg ha
  have hb := blockCoef_nonneg criticalCoupling a
  rw [cubeSpin_eq, cubeSpin_eq, covar_linearSum_linearSum hβ hplus]
  have hsum : ∑ x ∈ closedCube 0 a, ∑ y ∈ closedCube z a,
      blockCoef criticalCoupling a * blockCoef criticalCoupling a
        * covar β (constField 0) (fun σ => spin (σ 0)) (fun σ => spin (σ (y - x)))
      ≤ (closedCube 0 a).card * ((closedCube z a).card
        * (blockCoef criticalCoupling a * blockCoef criticalCoupling a * κ)) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun y hy =>
      mul_le_mul_of_nonneg_left (hκ x hx y hy) (mul_nonneg hb hb)
  refine hsum.trans (le_of_eq ?_)
  rw [card_closedCube, card_closedCube, blockCoef]
  have hN : ((((2 * a + 1) ^ 3 : ℕ)) : ℝ) ≠ 0 := by positivity
  have hs : √(avg criticalCoupling a) * √(avg criticalCoupling a) = avg criticalCoupling a :=
    Real.mul_self_sqrt hA.le
  have hs0 : √(avg criticalCoupling a) ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hdiv : κ / avg criticalCoupling a
      = κ / (√(avg criticalCoupling a) * √(avg criticalCoupling a)) := by rw [hs]
  rw [hdiv]
  field_simp

/-- The covariance of two block spins is at most a constant times the covariance of a radial smear
and its translate by `v`, for every `v` near `z / R`, uniformly in the coupling. -/
theorem gap_exists_block_le_smear (hin : CriticalInputs Δ) {lam : ℝ} (hlam : 0 < lam)
    (hlam1 : lam ≤ 1 / 4) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ β : ℝ, 0 ≤ β → β ≤ criticalCoupling → ∀ R : ℝ, lam⁻¹ ≤ R →
      ∀ (z : Site) (v : Space), ‖scaled R z - v‖ ≤ 1 / 2 →
      covar β (constField 0) (cubeSpin criticalCoupling 0 ⌊lam * R⌋₊)
          (cubeSpin criticalCoupling z ⌊lam * R⌋₊)
        ≤ κ * covar β (constField 0)
            (fun σ => blockField (criticalScale R) R σ radialTest)
            fun σ => blockField (criticalScale R) R σ (pullTest (translation v) radialTest) := by
  obtain ⟨κ, hκ, hcoef⟩ := exists_blockCoef_le hin hlam hlam1
  refine ⟨κ * κ, by positivity, fun β hβ hβi R hR z v hv => ?_⟩
  have hplus := gap_tendsto_plusMean hin hβ hβi
  have hR1 : 1 ≤ R := by
    refine le_trans ?_ hR
    rw [one_le_inv₀ hlam]
    linarith
  have hR0 : 0 < R := by linarith
  have hs : 0 < criticalScale R := blockScale_pos criticalCoupling_nonneg hR1
  have hsi : 0 ≤ (criticalScale R)⁻¹ := (inv_pos.mpr hs).le
  have hc := hcoef R hR
  -- the two blocks lie where the tests are one
  have hone : ∀ (z : Site) (v : Space), ‖scaled R z - v‖ ≤ 1 / 2 →
      closedCube z ⌊lam * R⌋₊ ⊆ testSites (pullTest (translation v) radialTest) R ∧
      ∀ x ∈ closedCube z ⌊lam * R⌋₊, blockCoef criticalCoupling ⌊lam * R⌋₊
        ≤ κ * ((criticalScale R)⁻¹ * pullTest (translation v) radialTest (scaled R x)) :=
    fun z v hv => by
      refine ⟨fun x hx => (mem_testSites (hasCompactSupport_pullTest _
        hasCompactSupport_radialTest) hR0).mpr ?_, fun x hx => ?_⟩
      · rw [translate_eq_one hlam hlam1 hR0 hv hx]
        exact one_ne_zero
      · rw [translate_eq_one hlam hlam1 hR0 hv hx, mul_one]
        exact hc
  have h0 := hone 0 0 (by
    have : scaled R 0 = 0 := by ext i; simp [scaled]
    rw [this, sub_zero, norm_zero]
    norm_num)
  rw [translation_zero_test] at h0
  have hz := hone z v hv
  have hsup := hasCompactSupport_pullTest (translation v) hasCompactSupport_radialTest
  rw [cubeSpin_eq, cubeSpin_eq]
  refine (covar_linearSum_mono hβ hplus 0
    (d' := fun x => κ * ((criticalScale R)⁻¹ * radialTest (scaled R x)))
    (e' := fun x => κ * ((criticalScale R)⁻¹ * pullTest (translation v) radialTest (scaled R x)))
    h0.1 hz.1 (fun _ => blockCoef_nonneg _ _)
    (fun x => mul_nonneg hκ.le (mul_nonneg hsi (radialTest_nonneg _)))
    (fun x => mul_nonneg hκ.le (mul_nonneg hsi (radialTest_nonneg _))) h0.2 hz.2).trans
    (le_of_eq ?_)
  rw [smear_eq_linearSum _ hR1 hasCompactSupport_radialTest, smear_eq_linearSum _ hR1 hsup,
    covar_linearSum_linearSum hβ hplus, covar_linearSum_linearSum hβ hplus, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- Two blocks at a large distance. -/
theorem ScalingFamily.exists_block_far (hF : ScalingFamily l β R Q) (hin : CriticalInputs Δ) {lam : ℝ}
    (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 4) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ i in l, ∀ z : Site, 2 * R i ≤ ‖z‖ →
      covar (β i) (constField 0) (cubeSpin criticalCoupling 0 ⌊lam * R i⌋₊)
          (cubeSpin criticalCoupling z ⌊lam * R i⌋₊)
        ≤ C * Real.exp (-(c * (‖z‖ / R i))) := by
  have hβc := criticalCoupling_nonneg
  obtain ⟨c, C, hc, hC, hb⟩ := hF.pair_le hin
  obtain ⟨-, ε, K, hA⟩ := hin.basic
  have hK := hA.K_pos hβc
  refine ⟨c / 2, C * K, by positivity, by positivity, ?_⟩
  filter_upwards [hb, hF.eventually_state hin, hF.scale.eventually_ge_atTop lam⁻¹]
    with i hpair hstate hRl z hz
  obtain ⟨hβ, -, hplus, hR1⟩ := hstate
  set R := R i with hRdef
  have hRpos : 0 < R := by linarith
  have hlR : 1 ≤ lam * R := by
    rw [inv_le_iff_one_le_mul₀ hlam] at hRl
    linarith
  set a := ⌊lam * R⌋₊ with ha
  have ha1 : 1 ≤ a := Nat.le_floor (by simpa using hlR)
  have haR : a ≤ ⌊R⌋₊ := Nat.floor_mono (by nlinarith)
  have haR' : (a : ℝ) ≤ R / 4 := (Nat.floor_le (by positivity)).trans (by nlinarith)
  have hAa := avg_pos hβc ha1
  have hAR : 0 ≤ avg criticalCoupling ⌊R⌋₊ := (avg_pos hβc (ha1.trans haR)).le
  refine (gap_covar_cubeSpin_le hβ.le hplus ha1
    (κ := C * avg criticalCoupling ⌊R⌋₊ * Real.exp (-(c / 2 * (‖z‖ / R))))
    fun x hx y hy => ?_).trans ?_
  · -- every pair is far apart
    have hx1 : ‖x‖ ≤ a := by
      rw [← dist_zero_right]
      exact mem_closedCube.mp hx
    have hy1 : ‖z - y‖ ≤ a := by
      rw [← dist_eq_norm, dist_comm]
      exact mem_closedCube.mp hy
    have hfar : ‖z‖ / 2 ≤ ‖y - x‖ := by
      have h1 : ‖z‖ ≤ ‖z - y‖ + ‖y - x‖ + ‖x‖ := by
        calc ‖z‖ = ‖(z - y) + (y - x) + x‖ := by congr 1; abel
          _ ≤ ‖(z - y) + (y - x)‖ + ‖x‖ := norm_add_le _ _
          _ ≤ _ := by gcongr; exact norm_add_le _ _
      linarith
    refine (hpair (y - x) (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Real.exp_le_exp, neg_le_neg_iff]
    calc c / 2 * (‖z‖ / R) = c * (‖z‖ / 2) / R := by ring
      _ ≤ c * ‖y - x‖ / R := by gcongr
  · rw [div_le_iff₀ hAa]
    have h1 := hA.avg_le hβc ha1 haR
    calc C * avg criticalCoupling ⌊R⌋₊ * Real.exp (-(c / 2 * (‖z‖ / R)))
        ≤ C * (K * avg criticalCoupling a) * Real.exp (-(c / 2 * (‖z‖ / R))) := by gcongr
      _ = _ := by ring

/-- **Decay of the block covariances** at the rate of the gap of the limit law. -/
theorem ScalingFamily.block_decay [l.NeBot] (hF : ScalingFamily l β R Q) (hin : CriticalInputs Δ)
    {m : ℝ} (hm : 0 < m) (hgap : HasMassGap (Q : Measure TemperedField) m) {lam : ℝ}
    (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 4) : FamilyBlockDecay l β R m lam := by
  obtain ⟨C₁, hC₁, hlimit⟩ := hF.exists_pair_decay hin hm hgap
  obtain ⟨κ, hκ, hnear⟩ := gap_exists_block_le_smear hin hlam hlam1
  obtain ⟨c, C₂, hc, hC₂, hfar⟩ := hF.exists_block_far hin hlam hlam1
  refine ⟨κ * (2 * C₁) + 1, by positivity, fun r hr => ?_⟩
  have hexp := Real.exp_pos (-(m * r))
  -- beyond the distance `B` the bound for pairs is enough
  obtain ⟨B, hB4, hB⟩ : ∃ B : ℝ, 4 ≤ B ∧ C₂ * Real.exp (-(c * (B / 2))) ≤ Real.exp (-(m * r)) := by
    have h1 : Tendsto (fun B : ℝ => C₂ * Real.exp (-(c * (B / 2)))) atTop (𝓝 (C₂ * 0)) := by
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_).const_mul C₂
      exact (tendsto_id.atTop_div_const two_pos).const_mul_atTop hc
    rw [mul_zero] at h1
    obtain ⟨B, h2, h3⟩ := ((h1.eventually_lt_const hexp).and (eventually_ge_atTop 4)).exists
    exact ⟨B, h3, h2.le⟩
  -- finitely many vectors for the bounded distances
  have hcompact : IsCompact (Metric.closedBall (0 : Space) B ∩ {v | r ≤ ‖v‖}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨V, hV, hVfin, hcover⟩ := hcompact.finite_cover_balls (one_half_pos (α := ℝ))
  have hconv : ∀ᶠ i in l, ∀ v ∈ V,
      covar (β i) (constField 0)
        (fun σ => blockField (criticalScale (R i)) (R i) σ radialTest)
        (fun σ => blockField (criticalScale (R i)) (R i) σ (pullTest (translation v) radialTest))
        < 2 * C₁ * Real.exp (-(m * r)) := by
    refine (eventually_all_finite hVfin).mpr fun v hv => ?_
    refine (hF.tendsto_covar hin hasCompactSupport_radialTest
      (hasCompactSupport_pullTest (translation v)
        hasCompactSupport_radialTest)).eventually_lt_const ((hlimit v).trans_lt ?_)
    have h1 : Real.exp (-(m * ‖v‖)) ≤ Real.exp (-(m * r)) := by
      rw [Real.exp_le_exp, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (hV hv).2 hm.le
    have h2 := mul_le_mul_of_nonneg_left h1 hC₁.le
    have h3 := mul_pos hC₁ hexp
    linarith
  filter_upwards [hconv, hfar, hF.eventually_state hin, hF.scale.eventually_ge_atTop lam⁻¹]
    with i hRV hRfar hstate hRl z hz
  obtain ⟨hβ, hβi, -, hR1⟩ := hstate
  set R := R i with hRdef
  have hR0 : 0 < R := by linarith
  have hnorm : ‖scaled R z‖ = siteNorm z / R := norm_scaled hR0 z
  have hzr : r ≤ ‖scaled R z‖ := by rwa [hnorm, le_div_iff₀ hR0]
  rcases le_or_gt ‖scaled R z‖ B with hzB | hzB
  · obtain ⟨v, hvV, hv⟩ := mem_iUnion₂.mp (hcover ⟨by simpa using hzB, hzr⟩)
    rw [Metric.mem_ball, dist_eq_norm] at hv
    refine (hnear _ hβ.le hβi R hRl z v hv.le).trans ?_
    calc _ ≤ κ * (2 * C₁ * Real.exp (-(m * r))) :=
          mul_le_mul_of_nonneg_left (hRV v hvV).le hκ.le
      _ ≤ (κ * (2 * C₁) + 1) * Real.exp (-(m * r)) := by linarith
  · have h1 : B / 2 ≤ ‖z‖ / R := by linarith [norm_scaled_le hR0 z]
    have h2 : 2 * R ≤ ‖z‖ := by
      rw [← le_div_iff₀ hR0]
      linarith
    refine (hRfar z h2).trans ?_
    calc C₂ * Real.exp (-(c * (‖z‖ / R))) ≤ C₂ * Real.exp (-(c * (B / 2))) := by gcongr
      _ ≤ Real.exp (-(m * r)) := hB
      _ ≤ (κ * (2 * C₁) + 1) * Real.exp (-(m * r)) :=
          le_mul_of_one_le_left hexp.le (by linarith [mul_pos hκ (mul_pos two_pos hC₁)])

end IsingMag
