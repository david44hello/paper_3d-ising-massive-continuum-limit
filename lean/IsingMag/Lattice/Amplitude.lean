-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Smear

/-!
# The amplitude of the magnetization

`b_R m(1 / s_R)`, multiplied by the Riemann sums of a test function, converges, and it stays above a
positive number.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ContDiff

namespace IsingMag

variable {β Δ : ℝ}

/-- A function that is approximated by convergent functions converges. -/
theorem exists_limit_of_approx {ι : Type*} [Nonempty ι] [SemilatticeSup ι] (F : ι → ℝ)
    (h : ∀ ε > 0, ∃ (g : ι → ℝ) (l : ℝ), Tendsto g atTop (𝓝 l) ∧ ∀ᶠ R in atTop, |F R - g R| ≤ ε) :
    ∃ l, Tendsto F atTop (𝓝 l) := by
  have hcauchy : CauchySeq F := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨g, l, hg, hFg⟩ := h (ε / 5) (by positivity)
    have hclose := (Metric.tendsto_nhds.mp hg) (ε / 5) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hFg.and hclose)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hN n hn
    obtain ⟨h3, h4⟩ := hN N le_rfl
    rw [Real.dist_eq] at h2 h4 ⊢
    rw [abs_le] at h1 h3
    rw [abs_lt] at h2 h4 ⊢
    constructor <;> linarith
  exact cauchySeq_tendsto_of_complete hcauchy

/-! ### Test functions -/

/-- The bump that is one on the ball of radius `r` and zero outside the ball of radius `r + 1`. -/
noncomputable def bump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : Space) :=
  ⟨r, r + 1, hr, lt_add_one r⟩

/-- The bump as a Schwartz function. -/
noncomputable def bumpSchwartz (r : ℝ) (hr : 0 < r) : 𝓢(Space, ℝ) :=
  HasCompactSupport.toSchwartzMap (f := fun x => bump r hr x) (bump r hr).hasCompactSupport
    (bump r hr).contDiff

theorem bumpSchwartz_apply (r : ℝ) (hr : 0 < r) (x : Space) :
    bumpSchwartz r hr x = bump r hr x := rfl

/-- The test function `f`: a bump with support in the unit ball. -/
noncomputable def innerBump : ContDiffBump (0 : Space) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The test function as a Schwartz function. -/
noncomputable def innerTest : 𝓢(Space, ℝ) :=
  HasCompactSupport.toSchwartzMap (f := fun x => innerBump x) innerBump.hasCompactSupport
    innerBump.contDiff

theorem innerTest_nonneg (x : Space) : 0 ≤ innerTest x := innerBump.nonneg

theorem innerTest_le_one (x : Space) : innerTest x ≤ 1 := innerBump.le_one

theorem innerTest_eq_zero {x : Space} (hx : 1 ≤ ‖x‖) : innerTest x = 0 :=
  innerBump.zero_of_le_dist (by rw [dist_zero_right]; exact hx)

theorem innerTest_pos {x : Space} (hx : ‖x‖ < 1) : 0 < innerTest x :=
  innerBump.pos_of_mem_ball (by rw [Metric.mem_ball, dist_zero_right]; exact hx)

theorem abs_apply_le_norm (x : Space) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le x i

theorem norm_le_two_mul {x : Space} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, |x i| ≤ B) : ‖x‖ ≤ 2 * B := by
  have hsq : ‖x‖ ^ 2 ≤ (2 * B) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin 3, B ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
      _ = 3 * B ^ 2 := by simp
      _ ≤ (2 * B) ^ 2 := by nlinarith [sq_nonneg B]
  exact le_of_sq_le_sq hsq (by positivity)

theorem innerTest_integral_pos : 0 < ∫ x, innerTest x := by
  rw [integral_pos_iff_support_of_nonneg innerTest_nonneg innerTest.integrable]
  refine (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self one_pos⟩).trans_le
    (measure_mono fun x hx => ?_)
  rw [Metric.mem_ball, dist_zero_right] at hx
  exact (innerTest_pos hx).ne'

/-! ### The second moment of the test function -/

theorem innerTest_pair_pos (hβ : 0 ≤ β) (hmom : ZeroFieldMoments (stateCorr β) Δ) :
    ∃ V, 0 < V ∧ Tendsto (fun R => latticeMoment (stateCorr β) R fun _ : Fin 2 => ⇑innerTest) atTop
      (𝓝 V) := by
  obtain ⟨c, hc0, hc⟩ := hmom.pair
  let κ : Space × Space → ℝ := fun x => ‖x.1 - x.2‖ ^ (-(2 * Δ))
  have hκ : ∀ x, 0 ≤ κ x := fun x => Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨c * ∫ x : Space × Space, innerTest x.1 * innerTest x.2 * κ x, mul_pos hc0 ?_, ?_⟩
  swap
  · refine (hc innerTest innerTest).congr fun R => ?_
    congr 1
    funext i
    fin_cases i <;> rfl
  -- the Gaussian integral is not zero, so its integrand is integrable
  have hgauss : Integrable fun x : Space × Space => gauss x.1 * gauss x.2 * κ x := by
    by_contra hnot
    have h := hc gaussSchwartz gaussSchwartz
    simp only [coe_gaussSchwartz] at h
    rw [integral_undef hnot, mul_zero] at h
    have hone : ∀ᶠ R in atTop, latticeMoment (stateCorr β) R ![gauss, gauss] = 1 := by
      filter_upwards [eventually_ge_atTop 1] with R hR
      rw [latticeMoment_two, inv_pow, blockScale_sq hβ hR]
      exact inv_mul_cancel₀ (one_pos.trans_le (one_le_pairSum hβ hR)).ne'
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr'
      (hone.mono fun _ hR => hR.symm)) h)
  have hle : ∀ x, innerTest x ≤ Real.exp 1 * gauss x := by
    intro x
    rcases lt_or_ge ‖x‖ 1 with hx | hx
    · refine (innerTest_le_one x).trans ?_
      rw [gauss, ← Real.exp_add]
      refine Real.one_le_exp ?_
      nlinarith [norm_nonneg x]
    · rw [innerTest_eq_zero hx]
      exact mul_nonneg (Real.exp_pos _).le (gauss_pos x).le
  have hmeas : AEStronglyMeasurable (fun x : Space × Space => innerTest x.1 * innerTest x.2 * κ x) := by
    have h1 : Measurable fun x : Space => innerTest x := innerTest.continuous.measurable
    have h2 : Measurable κ := by simp only [κ]; fun_prop
    exact (((h1.comp measurable_fst).mul (h1.comp measurable_snd)).mul h2).aestronglyMeasurable
  have hint : Integrable fun x : Space × Space => innerTest x.1 * innerTest x.2 * κ x := by
    refine (hgauss.const_mul (Real.exp 1 * Real.exp 1)).mono' hmeas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (innerTest_nonneg _) (innerTest_nonneg _)) (hκ x))]
    calc innerTest x.1 * innerTest x.2 * κ x
        ≤ Real.exp 1 * gauss x.1 * (Real.exp 1 * gauss x.2) * κ x :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hle _) (hle _) (innerTest_nonneg _)
            (mul_nonneg (Real.exp_pos _).le (gauss_pos _).le)) (hκ x)
      _ = Real.exp 1 * Real.exp 1 * (gauss x.1 * gauss x.2 * κ x) := by ring
  rw [integral_pos_iff_support_of_nonneg (fun x => mul_nonneg
    (mul_nonneg (innerTest_nonneg _) (innerTest_nonneg _)) (hκ x)) hint]
  have hopen : IsOpen {x : Space × Space | ‖x.1‖ < 1 ∧ ‖x.2‖ < 1 ∧ x.1 ≠ x.2} := by
    have o1 : IsOpen {x : Space × Space | ‖x.1‖ < 1} := isOpen_lt (by fun_prop) continuous_const
    have o2 : IsOpen {x : Space × Space | ‖x.2‖ < 1} := isOpen_lt (by fun_prop) continuous_const
    have o3 : IsOpen {x : Space × Space | x.1 ≠ x.2} :=
      isOpen_ne_fun continuous_fst continuous_snd
    exact o1.inter (o2.inter o3)
  have hne : {x : Space × Space | ‖x.1‖ < 1 ∧ ‖x.2‖ < 1 ∧ x.1 ≠ x.2}.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : Space)
    have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
    refine ⟨((2 * ‖v‖)⁻¹ • v, 0), ?_, by simp, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
      norm_num
    · exact smul_ne_zero (by positivity) hv
  refine (hopen.measure_pos volume hne).trans_le (measure_mono fun x hx => ?_)
  have hdist : 0 < ‖x.1 - x.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx.2.2)
  exact (mul_pos (mul_pos (innerTest_pos hx.1) (innerTest_pos hx.2.1))
    (Real.rpow_pos_of_pos hdist _)).ne'

/-! ### The amplitude -/

/-- The Riemann sum of the test function. -/
noncomputable def riemannSum (R : ℝ) : ℝ := (∑' z : Site, innerTest (scaled R z)) / R ^ 3

theorem tendsto_riemannSum : Tendsto riemannSum atTop (𝓝 (∫ x, innerTest x)) :=
  tendsto_riemann (test_schwartz innerTest)

theorem sum_smearCoef {ρ R : ℝ} (hρ : 1 ≤ ρ) (hR : 1 ≤ R) :
    ∑ z ∈ smearBox ρ R, smearCoef β R innerTest z
      = bScale (blockScale (stateCorr β)) R * riemannSum R := by
  have hR0 : 0 < R := by linarith
  have h : ∑ z ∈ smearBox ρ R, innerTest (scaled R z) = ∑' z : Site, innerTest (scaled R z) := by
    refine (tsum_eq_sum fun z hz => ?_).symm
    refine innerTest_eq_zero (le_of_lt (hρ.trans_lt (lt_of_not_ge fun h => hz ?_)))
    exact mem_smearBox hR0 h
  simp only [smearCoef, ← Finset.mul_sum, h, bScale, riemannSum]
  field_simp

theorem smearMean_eq {ρ R : ℝ} (hρ : 1 ≤ ρ) (hR : 1 ≤ R) :
    smearMean β ρ R innerTest = bScale (blockScale (stateCorr β)) R
      * magnetization β (1 / blockScale (stateCorr β) R) * riemannSum R := by
  rw [smearMean, ← Finset.sum_mul, sum_smearCoef hρ hR, one_div]
  ring

/-- `b_R m(1 / s_R)` times the Riemann sum converges. -/
theorem exists_amplitude (hβ : 0 ≤ β) (hmom : ZeroFieldMoments (stateCorr β) Δ)
    (hplus : PlusBoundaryBound (stateCorr β) (plusMean β)) :
    ∃ l, Tendsto (fun R => bScale (blockScale (stateCorr β)) R
      * magnetization β (1 / blockScale (stateCorr β) R) * riemannSum R) atTop (𝓝 l) := by
  have hp0 := tendsto_plusMean hβ hmom hplus
  have hΔ : 0 < Δ := by linarith [hmom.lower]
  set I := ∫ x, innerTest x
  have hI : 0 < I := innerTest_integral_pos
  obtain ⟨K, hK, hsmall⟩ := exists_bScale_mul_plusMean_le hβ hmom hplus
  refine exists_limit_of_approx _ fun ε hε => ?_
  -- choose the cutoff
  have hdecay : Tendsto (fun B : ℝ => 2 * (I + 1) * (K * (B - 1) ^ (-Δ))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hΔ).comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id))
    simpa [Function.comp_def, sub_eq_add_neg] using (h.const_mul K).const_mul (2 * (I + 1))
  obtain ⟨B, hBε, hB2⟩ := ((hdecay.eventually_lt_const hε).and (eventually_ge_atTop 2)).exists
  have hr : 0 < 2 * B := by linarith
  set φ := bumpSchwartz (2 * B) hr
  set ρ := 2 * B + 1
  have hρ : 1 ≤ ρ := by simp only [ρ]; linarith
  have hφ : ∀ x, ρ < ‖x‖ → φ x = 0 := fun x hx =>
    (bump (2 * B) hr).zero_of_le_dist (by rw [dist_zero_right]; exact hx.le)
  have hφ1 : ∀ x : Space, ‖x‖ ≤ 2 * B → φ x = 1 := fun x hx =>
    (bump (2 * B) hr).one_of_mem_closedBall
      (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx)
  have hfφ : ∀ x, innerTest x ≤ φ x := fun x => by
    rcases lt_or_ge ‖x‖ 1 with hx | hx
    · rw [hφ1 x (by linarith)]
      exact innerTest_le_one x
    · rw [innerTest_eq_zero hx]
      exact (bump (2 * B) hr).nonneg
  obtain ⟨l, hl⟩ := tendsto_stateTilted hβ hmom innerTest φ innerTest_nonneg hfφ hφ
  refine ⟨_, l, hl, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hsmall B hB2,
    tendsto_riemannSum.eventually_lt_const (lt_add_one I)] with R hR hbp hriem
  rw [← smearMean_eq hρ hR]
  have h := abs_smearMean_sub_le hβ hp0 hR (by linarith : 1 ≤ B) innerTest_nonneg hfφ hφ
    (fun x hx => by
      obtain ⟨i, hi⟩ := hx
      exact innerTest_eq_zero (hi.le.trans (abs_apply_le_norm x i)))
    (fun x hx => hφ1 x (norm_le_two_mul (by linarith) hx))
  rw [sum_smearCoef hρ hR] at h
  refine h.trans (le_of_lt (lt_of_le_of_lt ?_ hBε))
  have hb := bScale_pos hβ hR
  have hp := plusMean_nonneg hβ ⌊(B - 1) * R⌋₊
  have hr0 : 0 ≤ riemannSum R := div_nonneg (tsum_nonneg fun _ => innerTest_nonneg _) (by positivity)
  calc bScale (blockScale (stateCorr β)) R * riemannSum R * (2 * plusMean β ⌊(B - 1) * R⌋₊)
      = 2 * riemannSum R * (bScale (blockScale (stateCorr β)) R * plusMean β ⌊(B - 1) * R⌋₊) := by
        ring
    _ ≤ 2 * (I + 1) * (K * (B - 1) ^ (-Δ)) :=
        mul_le_mul (by linarith) hbp (mul_nonneg hb.le hp) (by linarith)

/-- `b_R m(1 / s_R)` stays above a positive number. -/
theorem exists_amplitude_lower (hβ : 0 ≤ β) (hmom : ZeroFieldMoments (stateCorr β) Δ)
    (hplus : PlusBoundaryBound (stateCorr β) (plusMean β)) :
    ∃ l : ℝ, 0 < l ∧ ∀ᶠ R in atTop, l ≤ bScale (blockScale (stateCorr β)) R
      * magnetization β (1 / blockScale (stateCorr β) R) := by
  have hp0 := tendsto_plusMean hβ hmom hplus
  set I := ∫ x, innerTest x
  have hI : 0 < I := innerTest_integral_pos
  obtain ⟨V, hV, hlim⟩ := innerTest_pair_pos hβ hmom
  set δ := V / 2 / (2 * Real.exp (8 * (V + 1)))
  have hδ : 0 < δ := by positivity
  refine ⟨δ / (I + 1), by positivity, ?_⟩
  have hf : ∀ x : Space, (1 : ℝ) < ‖x‖ → innerTest x = 0 := fun x hx => innerTest_eq_zero hx.le
  filter_upwards [eventually_ge_atTop 1, hlim.eventually_lt_const (lt_add_one V),
    hlim.eventually_const_lt (half_lt_self hV), tendsto_riemannSum.eventually_lt_const (lt_add_one I)]
    with R hR hV1 hV2 hriem
  have hR0 : 0 < R := by linarith
  have h1 := stateTilted_le_smearMean hβ hp0 hR innerTest_nonneg innerTest_le_one hf
  have h2 := le_stateTilted_self hβ (T := smearBox 1 R) (smearCoef_nonneg hβ hR innerTest_nonneg)
    fun z hz => smearCoef_eq_zero hR0 hf hz
  rw [selfMoment_smear hR0 hf] at h2
  rw [smearMean_eq le_rfl hR] at h1
  have h3 : δ ≤ latticeMoment (stateCorr β) R (fun _ : Fin 2 => ⇑innerTest)
      / (2 * Real.exp (8 * latticeMoment (stateCorr β) R fun _ : Fin 2 => ⇑innerTest)) := by
    refine div_le_div₀ (by linarith) hV2.le (by positivity) ?_
    have := Real.exp_le_exp.mpr (show 8 * latticeMoment (stateCorr β) R
      (fun _ : Fin 2 => ⇑innerTest) ≤ 8 * (V + 1) by linarith)
    linarith
  have h4 := (h3.trans h2).trans h1
  have hr0 : 0 ≤ riemannSum R := div_nonneg (tsum_nonneg fun _ => innerTest_nonneg _) (by positivity)
  have hpos : 0 < bScale (blockScale (stateCorr β)) R
      * magnetization β (1 / blockScale (stateCorr β) R) := by
    by_contra hnot
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hnot) hr0
    linarith
  rw [div_le_iff₀ (by linarith)]
  exact h4.trans (mul_le_mul_of_nonneg_left hriem.le hpos.le)

end IsingMag
