-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.PointSmooth

/-!
# The vector of a single spin near the origin

The scalar product of the vectors of single spins at `x` and `y` is
`c (1 - 2 x·y + |x|² |y|²) ^ (-Δ)`.  So the vector of a spin at `z` is `σ + ∑ z_m P_m` up to an error of
order `|z|²`, with vectors `σ`, `P_m` whose pairings with all single spins are known.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace

namespace IsingMag

/-! ### The pair function -/

/-- The density of the second moments is the pair function. -/
theorem exists_pointCorr_two {Δ : ℝ} (hin : CriticalInputs Δ) (hc : CriticalCorrelations Δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : Fin 2 → Space, Function.Injective X → (∀ i, X i ≠ 0) →
      pointCorr Δ 2 X = c * ‖X 0 - X 1‖ ^ (-(2 * Δ)) := by
  obtain ⟨c, hc0, hpair⟩ := hin.limit.pair
  refine ⟨c, hc0, fun X hX hX0 => ?_⟩
  let G : (Fin 2 → Space) → ℝ := fun Y => ‖Y 0 - Y 1‖ ^ (-(2 * Δ))
  have hG : ContinuousOn G {Y | Function.Injective Y} := fun Y hY => by
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ‖Y 0 - Y 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h =>
      absurd (hY h) (by decide))
    exact ((continuous_apply 0).sub (continuous_apply 1)).norm.continuousAt.rpow_const (Or.inl h1)
  obtain ⟨ρ, hρ, hρX⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ i, ρ < ‖X i‖ := by
    refine ⟨min ‖X 0‖ ‖X 1‖ / 2, by
      have := norm_pos_iff.mpr (hX0 0)
      have := norm_pos_iff.mpr (hX0 1)
      positivity, fun i => ?_⟩
    have h1 : 0 < min ‖X 0‖ ‖X 1‖ := lt_min (norm_pos_iff.mpr (hX0 0)) (norm_pos_iff.mpr (hX0 1))
    refine (half_lt_self h1).trans_le ?_
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hconc := concentrates_pointBump hρ hρX
  set f : ℕ → Fin 2 → OffTest := fun n i => pointBump (X i) (ρ / (n + 2))
  have hev : ∀ᶠ n in atTop, supportBox (f n) ⊆ {Y | Function.Injective Y} := by
    have hd : 0 < dist (X 0) (X 1) := dist_pos.mpr fun h => absurd (hX h) (by decide)
    filter_upwards [hconc.supp (dist (X 0) (X 1) / 3) (by positivity)] with n hn Y hY
    have h0 := hn 0 (hY 0 (mem_univ 0))
    have h1 := hn 1 (hY 1 (mem_univ 1))
    rw [Metric.mem_closedBall] at h0 h1
    have hne : Y 0 ≠ Y 1 := fun h => by
      rw [← h] at h1
      have h2 := dist_triangle_left (X 0) (X 1) (Y 0)
      linarith
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hne
    · exact absurd hij.symm hne
    · rfl
  have hG1 := hconc.tendsto_integral (Γ := G)
    (hG.continuousAt ((isOpen_injective 2).mem_nhds hX))
    (hev.mono fun n hn => integrable_prod_smul (isOpen_injective 2) hn hG)
  have hS := hconc.tendsto_integral (Γ := pointCorr Δ 2)
    (pointCorr_analytic hc X hX).continuousAt
    (Eventually.of_forall fun n => (pointCorr_spec hc (f n)).1)
  rw [Finset.prod_const_one, one_mul] at hG1 hS
  refine tendsto_nhds_unique hS ((hG1.const_mul c).congr fun n => ?_)
  have h1 := (hpair (f n 0).1 (f n 1).1).limUnder_eq
  have h2 : criticalMoment (fun i => (f n i).1)
      = c * ∫ x : Space × Space, (f n 0).1 x.1 * (f n 1).1 x.2 * ‖x.1 - x.2‖ ^ (-(2 * Δ)) := by
    have h3 : (fun i => ((f n i).1 : Space → ℝ)) = ![⇑(f n 0).1, ⇑(f n 1).1] := by
      funext i
      fin_cases i <;> rfl
    rw [← h1, criticalMoment, h3]
  rw [← (pointCorr_spec hc (f n)).2, h2]
  congr 1
  rw [← (volume_preserving_finTwoArrow Space).integral_comp
    (MeasurableEquiv.finTwoArrow).measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
  change (∏ i, (f n i).1 (Y i)) * G Y = _
  rw [Fin.prod_univ_two]
  rfl

/-- The constant of the pair function. -/
noncomputable def point_pairConst (Δ : ℝ) : ℝ :=
  open Classical in if h : ∃ c : ℝ, 0 < c ∧ ∀ X : Fin 2 → Space, Function.Injective X →
    (∀ i, X i ≠ 0) → pointCorr Δ 2 X = c * ‖X 0 - X 1‖ ^ (-(2 * Δ)) then h.choose else 1

theorem pairConst_pos (Δ : ℝ) : 0 < point_pairConst Δ := by
  rw [point_pairConst]
  split_ifs with h
  · exact h.choose_spec.1
  · exact one_pos

theorem pointCorr_two {Δ : ℝ} (hin : CriticalInputs Δ) (hc : CriticalCorrelations Δ)
    {X : Fin 2 → Space} (hX : Function.Injective X) (hX0 : ∀ i, X i ≠ 0) :
    pointCorr Δ 2 X = point_pairConst Δ * ‖X 0 - X 1‖ ^ (-(2 * Δ)) := by
  rw [point_pairConst, dif_pos (exists_pointCorr_two hin hc)]
  exact (exists_pointCorr_two hin hc).choose_spec.2 X hX hX0

/-! ### Scalar products of single spins -/

/-- The scalar product of the vectors of single spins. -/
noncomputable def spinKernel (Δ : ℝ) (x y : Space) : ℝ :=
  point_pairConst Δ * (1 - 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 * ‖y‖ ^ 2) ^ (-Δ)

theorem const_mem_pointSet {x : Space} (h0 : x ≠ 0) (h1 : ‖x‖ < 1) :
    (fun _ : Fin 1 => x) ∈ pointSet 1 :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨h0, h1⟩⟩

theorem norm_mul_norm_invPoint_sub {x : Space} (h0 : x ≠ 0) (y : Space) :
    (‖x‖ * ‖invPoint x - y‖) ^ 2 = 1 - 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have h1 := norm_pos_iff.mpr h0
  rw [mul_pow, norm_sub_sq_real, norm_invPoint, invPoint, real_inner_smul_left]
  field_simp

theorem pointKernel_one {Δ : ℝ} (hin : CriticalInputs Δ) (hc : CriticalCorrelations Δ) {x y : Space}
    (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1) (hy0 : y ≠ 0) (hy1 : ‖y‖ < 1) :
    pointKernel Δ (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) = spinKernel Δ x y := by
  have hinj := injective_append_invPoint (const_mem_pointSet hx0 hx1) (const_mem_pointSet hy0 hy1)
  have h2 : pointCorr Δ (1 + 1) (Fin.append (fun _ : Fin 1 => invPoint x) fun _ : Fin 1 => y)
      = point_pairConst Δ * ‖invPoint x - y‖ ^ (-(2 * Δ)) := by
    refine pointCorr_two hin hc hinj fun i => ?_
    refine Fin.addCases (motive := fun i : Fin (1 + 1) => Fin.append (fun _ : Fin 1 => invPoint x)
      (fun _ : Fin 1 => y) i ≠ 0) (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact invPoint_ne_zero hx0
    · rw [Fin.append_right]
      exact hy0
  rw [pointKernel, h2, Fin.prod_univ_one, spinKernel, ← norm_mul_norm_invPoint_sub hx0 y]
  rw [← Real.rpow_natCast (‖x‖ * ‖invPoint x - y‖) 2, ← Real.rpow_mul (by positivity),
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  rw [show ((2 : ℕ) : ℝ) * -Δ = -(2 * Δ) by push_cast; ring]
  ring

/-! ### Expansion at the origin -/

/-- The second order remainder of a twice continuously differentiable function of one variable. -/
theorem exists_quadratic_bound {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    ∃ M r : ℝ, 0 ≤ M ∧ 0 < r ∧ ∀ t, |t| < r → |f t - f 0 - deriv f 0 * t| ≤ M * t ^ 2 := by
  obtain ⟨M, s, hs, hlip⟩ := (hf.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have hdiff : ∀ᶠ p in 𝓝 (0 : ℝ), DifferentiableAt ℝ f p :=
    (hf.eventually (by simp)).mono fun p hp => hp.differentiableAt (by simp)
  obtain ⟨r, hr, h1⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs hdiff)
  refine ⟨M, r, M.coe_nonneg, hr, fun t ht => ?_⟩
  have hsub : Metric.closedBall (0 : ℝ) |t| ⊆ Metric.ball 0 r := Metric.closedBall_subset_ball ht
  have h0 : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) |t| := Metric.mem_closedBall_self (abs_nonneg _)
  have ht' : t ∈ Metric.closedBall (0 : ℝ) |t| := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  have hder : ∀ y ∈ Metric.closedBall (0 : ℝ) |t|, HasFDerivWithinAt (fun y => f y - fderiv ℝ f 0 y)
      (fderiv ℝ f y - fderiv ℝ f 0) (Metric.closedBall 0 |t|) y := fun y hy =>
    ((h1 (hsub hy)).2.hasFDerivAt.sub (fderiv ℝ f 0).hasFDerivAt).hasFDerivWithinAt
  have hbd : ∀ y ∈ Metric.closedBall (0 : ℝ) |t|, ‖fderiv ℝ f y - fderiv ℝ f 0‖ ≤ M * |t| :=
    fun y hy => by
      refine (hlip.norm_sub_le (h1 (hsub hy)).1 (h1 (hsub h0)).1).trans ?_
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      gcongr
  have h2 := (convex_closedBall (0 : ℝ) |t|).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hder hbd h0 ht'
  rw [map_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← pow_two,
    sq_abs] at h2
  have h3 : fderiv ℝ f 0 t = deriv f 0 * t := by
    rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  rw [h3] at h2
  rwa [sub_right_comm] at h2

theorem hasDerivAt_one_sub_rpow (Δ : ℝ) : HasDerivAt (fun t : ℝ => (1 - t) ^ (-Δ)) Δ 0 := by
  have h1 := ((hasDerivAt_id (0 : ℝ)).const_sub 1).rpow_const (p := -Δ) (Or.inl (by norm_num))
  simpa using h1

/-- The kernel is `c + 2 Δ c x·y` up to an error of order `|x|² |y|²`. -/
theorem exists_spinKernel_bound {Δ : ℝ} : ∃ M r : ℝ, 0 ≤ M ∧ 0 < r ∧ r < 1 ∧
    ∀ x y : Space, ‖x‖ ≤ r → ‖y‖ ≤ r →
      |spinKernel Δ x y - point_pairConst Δ - 2 * Δ * point_pairConst Δ * ⟪x, y⟫_ℝ|
        ≤ M * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  have hf : ContDiffAt ℝ 2 (fun t : ℝ => (1 - t) ^ (-Δ)) 0 :=
    (contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne (by norm_num)
  obtain ⟨M, r, hM, hr, hbd⟩ := exists_quadratic_bound hf
  have hcp := pairConst_pos Δ
  refine ⟨point_pairConst Δ * (9 * M + |Δ|), min (1 / 2) (r / 4), by positivity, by positivity,
    (min_le_left _ _).trans_lt (by norm_num), fun x y hx hy => ?_⟩
  set t := 2 * ⟪x, y⟫_ℝ - ‖x‖ ^ 2 * ‖y‖ ^ 2 with htdef
  have hx1 := hx.trans (min_le_left _ _)
  have hy1 := hy.trans (min_le_left _ _)
  have hx2 := hx.trans (min_le_right _ _)
  have hxy : ‖x‖ * ‖y‖ ≤ 1 := by nlinarith [norm_nonneg x, norm_nonneg y]
  have hxy2 : ‖x‖ * ‖y‖ ≤ r / 4 := by nlinarith [norm_nonneg x, norm_nonneg y]
  have hxy0 : 0 ≤ ‖x‖ * ‖y‖ := by positivity
  have hinner := abs_real_inner_le_norm x y
  have ht : |t| ≤ 3 * (‖x‖ * ‖y‖) := by
    rw [htdef, abs_le]
    rw [abs_le] at hinner
    constructor <;> nlinarith [hinner.1, hinner.2]
  have h1 := hbd t (ht.trans_lt (by linarith))
  rw [(hasDerivAt_one_sub_rpow Δ).deriv, sub_zero, Real.one_rpow] at h1
  have h2 : spinKernel Δ x y = point_pairConst Δ * (1 - t) ^ (-Δ) := by
    rw [spinKernel, htdef]
    congr 2
    ring
  have h3 : spinKernel Δ x y - point_pairConst Δ - 2 * Δ * point_pairConst Δ * ⟪x, y⟫_ℝ
      = point_pairConst Δ * (((1 - t) ^ (-Δ) - 1 - Δ * t) - Δ * (‖x‖ ^ 2 * ‖y‖ ^ 2)) := by
    rw [h2, htdef]
    ring
  have h4 : t ^ 2 ≤ 9 * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
    rw [← sq_abs]
    calc |t| ^ 2 ≤ (3 * (‖x‖ * ‖y‖)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
      _ = 9 * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by ring
  rw [h3, abs_mul, abs_of_pos hcp, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hcp.le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul Δ, abs_of_nonneg (show 0 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 by positivity), add_mul]
  refine add_le_add (h1.trans ?_) le_rfl
  calc M * t ^ 2 ≤ M * (9 * (‖x‖ ^ 2 * ‖y‖ ^ 2)) := mul_le_mul_of_nonneg_left h4 hM
    _ = 9 * M * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by ring

/-- A combination of vectors whose weights have total zero and first moment zero is of second order. -/
theorem norm_sum_smul_le {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {κ : Space → H} {c d M r : ℝ} (hM : 0 ≤ M)
    (hκ : ∀ x y : Space, x ≠ 0 → y ≠ 0 → ‖x‖ ≤ r → ‖y‖ ≤ r →
      |⟪κ x, κ y⟫_ℝ - c - d * ⟪x, y⟫_ℝ| ≤ M * (‖x‖ ^ 2 * ‖y‖ ^ 2))
    (μ : ι → ℝ) (x : ι → Space) (hx0 : ∀ i, x i ≠ 0) (hxr : ∀ i, ‖x i‖ ≤ r) (h0 : ∑ i, μ i = 0)
    (h1 : ∑ i, μ i • x i = 0) : ‖∑ i, μ i • κ (x i)‖ ≤ √M * ∑ i, |μ i| * ‖x i‖ ^ 2 := by
  have h2 : ‖∑ i, μ i • κ (x i)‖ ^ 2
      = ∑ i, ∑ j, μ i * μ j * (⟪κ (x i), κ (x j)⟫_ℝ - c - d * ⟪x i, x j⟫_ℝ) := by
    have h3 : ∑ i, ∑ j, μ i * μ j * c = 0 := by
      simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, h0, zero_mul, mul_zero,
        Finset.sum_const_zero]
    have h4 : ∑ i, ∑ j, μ i * μ j * (d * ⟪x i, x j⟫_ℝ) = 0 := by
      have h5 : ⟪∑ i, μ i • x i, ∑ j, μ j • x j⟫_ℝ = 0 := by rw [h1, inner_zero_left]
      rw [sum_inner] at h5
      simp only [inner_sum, real_inner_smul_left, real_inner_smul_right] at h5
      calc ∑ i, ∑ j, μ i * μ j * (d * ⟪x i, x j⟫_ℝ)
          = d * ∑ i, ∑ j, μ j * (μ i * ⟪x i, x j⟫_ℝ) := by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [h5, mul_zero]
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, mul_sub,
      Finset.sum_sub_distrib]
    rw [h3, h4, sub_zero, sub_zero]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h3 : ‖∑ i, μ i • κ (x i)‖ ^ 2 ≤ (√M * ∑ i, |μ i| * ‖x i‖ ^ 2) ^ 2 := by
    rw [h2, mul_pow, Real.sq_sqrt hM]
    calc ∑ i, ∑ j, μ i * μ j * (⟪κ (x i), κ (x j)⟫_ℝ - c - d * ⟪x i, x j⟫_ℝ)
        ≤ ∑ i, ∑ j, |μ i| * |μ j| * (M * (‖x i‖ ^ 2 * ‖x j‖ ^ 2)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            refine (le_abs_self _).trans ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (hκ _ _ (hx0 i) (hx0 j) (hxr i) (hxr j)) (by positivity)
      _ = M * (∑ i, |μ i| * ‖x i‖ ^ 2) ^ 2 := by
          rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3

end IsingMag
