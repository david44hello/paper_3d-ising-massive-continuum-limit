-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.OverlapKernel

/-!
# Smooth bumps and averages of the kernel `|x - y| ^ (-q)`

* `moll n x`: a smooth bump of integral one in the ball of radius `1 / (n + 1)` about `x`.
* `continuous_powerPot`: potentials of continuous functions with compact support are continuous.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

/-! ### Bumps -/

/-- The radius `1 / (n + 1)`. -/
noncomputable def mollRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem mollRadius_pos (n : ℕ) : 0 < mollRadius n := by unfold mollRadius; positivity

theorem tendsto_mollRadius : Tendsto mollRadius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- A bump about the origin. -/
noncomputable def mollBump (n : ℕ) : ContDiffBump (0 : Space) :=
  ⟨mollRadius n / 2, mollRadius n, half_pos (mollRadius_pos n), half_lt_self (mollRadius_pos n)⟩

/-- The bump about the origin with integral one. -/
noncomputable def mollBase (n : ℕ) : 𝓢(Space, ℝ) :=
  ((mollBump n).hasCompactSupport_normed (μ := volume)).toSchwartzMap (mollBump n).contDiff_normed

/-- The bump about `x` with integral one. -/
noncomputable def moll (n : ℕ) (x : Space) : 𝓢(Space, ℝ) := (mollBase n).compSubConstCLM ℝ x

theorem moll_apply (n : ℕ) (x y : Space) : moll n x y = (mollBump n).normed volume (y - x) := rfl

theorem moll_nonneg (n : ℕ) (x y : Space) : 0 ≤ moll n x y := (mollBump n).nonneg_normed _

theorem integral_moll (n : ℕ) (x : Space) : ∫ y, moll n x y = 1 := by
  simp only [moll_apply]
  rw [integral_sub_right_eq_self fun y => (mollBump n).normed volume y]
  exact (mollBump n).integral_normed

theorem moll_eq_zero {n : ℕ} {x y : Space} (h : mollRadius n ≤ ‖y - x‖) : moll n x y = 0 := by
  rw [moll_apply]
  by_contra hne
  have h1 : y - x ∈ Function.support ((mollBump n).normed volume) := hne
  rw [(mollBump n).support_normed_eq, Metric.mem_ball, dist_zero_right] at h1
  exact absurd h1 (not_lt.mpr h)

theorem tsupport_moll (n : ℕ) (x : Space) :
    tsupport (moll n x : Space → ℝ) ⊆ Metric.closedBall x (mollRadius n) := by
  refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra h
  exact hy (moll_eq_zero (not_le.mp h).le)

theorem hasCompactSupport_moll (n : ℕ) (x : Space) : HasCompactSupport (moll n x) :=
  (isCompact_closedBall x (mollRadius n)).of_isClosed_subset (isClosed_tsupport _) (tsupport_moll n x)

theorem exists_moll_le : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x y : Space),
    moll n x y ≤ C / mollRadius n ^ 3 := by
  set v : ℝ := volume.real (Metric.ball (0 : Space) 1) with hv
  have hv0 : 0 < v := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne'
    measure_ball_lt_top.ne
  refine ⟨8 / v, by positivity, fun n x y => ?_⟩
  have hr := mollRadius_pos n
  refine ((mollBump n).normed_le_div_measure_closedBall_rIn volume (y - x)).trans (le_of_eq ?_)
  have h1 : volume.real (Metric.closedBall (0 : Space) (mollRadius n / 2))
      = (mollRadius n / 2) ^ 3 * v := by
    rw [Measure.addHaar_real_closedBall _ _ (by positivity), finrank_euclideanSpace_fin]
  change 1 / volume.real (Metric.closedBall (0 : Space) (mollRadius n / 2)) = _
  rw [h1]
  field_simp
  norm_num

/-- If a function is within `η` of `L` on the ball of the bump, so is its average. -/
theorem moll_average {F : Space → ℝ} (hF : AEStronglyMeasurable F volume) {L η : ℝ} (n : ℕ)
    (x : Space) (h : ∀ᵐ y, ‖y - x‖ < mollRadius n → |F y - L| ≤ η) :
    Integrable (fun y => moll n x y * F y) ∧ |(∫ y, moll n x y * F y) - L| ≤ η := by
  have hint : Integrable fun y => moll n x y * F y := by
    refine ((moll n x).integrable.mul_const (|L| + η)).mono'
      ((moll n x).continuous.aestronglyMeasurable.mul hF) (h.mono fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (moll_nonneg n x y)]
    rcases lt_or_ge ‖y - x‖ (mollRadius n) with h1 | h1
    · refine mul_le_mul_of_nonneg_left ?_ (moll_nonneg n x y)
      have h2 := abs_sub_abs_le_abs_sub (F y) L
      linarith [hy h1]
    · rw [moll_eq_zero h1, zero_mul, zero_mul]
  refine ⟨hint, ?_⟩
  have h1 : (∫ y, moll n x y * F y) - L = ∫ y, moll n x y * (F y - L) := by
    simp only [mul_sub]
    rw [integral_sub hint ((moll n x).integrable.mul_const L), integral_mul_const, integral_moll,
      one_mul]
  rw [h1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((moll n x).integrable.mul_const η)
    (h.mono fun y hy => ?_)).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (moll_nonneg n x y)]
    rcases lt_or_ge ‖y - x‖ (mollRadius n) with h1 | h1
    · exact mul_le_mul_of_nonneg_left (hy h1) (moll_nonneg n x y)
    · rw [moll_eq_zero h1, zero_mul, zero_mul]
  · rw [integral_mul_const, integral_moll, one_mul]

/-- The averages of a function against the bumps converge at every point of continuity. -/
theorem tendsto_moll_average {F : Space → ℝ} (hF : AEStronglyMeasurable F volume) {x : Space}
    (hx : ContinuousAt F x) : Tendsto (fun n => ∫ y, moll n x y * F y) atTop (𝓝 (F x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hx (ε / 2) (half_pos hε)
  filter_upwards [tendsto_mollRadius.eventually_lt_const hδ] with n hn
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (moll_average hF n x (Eventually.of_forall fun y hy => ?_)).2
    (half_lt_self hε)
  exact (h (by rw [dist_eq_norm]; exact hy.trans hn)).le

/-! ### The kernel -/

section Kernel

variable {q : ℝ}

theorem measurable_kernel (x : Space) (q : ℝ) : Measurable fun y : Space => ‖x - y‖ ^ (-q) := by
  fun_prop

theorem kernel_nonneg (x y : Space) (q : ℝ) : 0 ≤ ‖x - y‖ ^ (-q) :=
  Real.rpow_nonneg (norm_nonneg _) _

theorem locallyIntegrable_kernel (hq : q < 3) :
    LocallyIntegrable fun x : Space => ‖x‖ ^ (-q) := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := q) ?_ ?_ (Eventually.of_forall fun x => ?_)
    (measurable_norm.pow_const _).aestronglyMeasurable
  · rw [finrank_euclideanSpace_fin]; norm_num
  · rw [finrank_euclideanSpace_fin]; exact_mod_cast hq
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]

theorem powerPot_eq_convolution (q : ℝ) (f : Space → ℝ) :
    powerPot q f = MeasureTheory.convolution f (fun x : Space => ‖x‖ ^ (-q))
      (ContinuousLinearMap.mul ℝ ℝ) volume := rfl

theorem continuous_powerPot (hq : q < 3) {f : Space → ℝ} (hf : Continuous f)
    (hs : HasCompactSupport f) : Continuous (powerPot q f) := by
  rw [powerPot_eq_convolution]
  exact hs.continuous_convolution_left _ hf (locallyIntegrable_kernel hq)

theorem integrable_mul_kernel (hq : q < 3) {f : Space → ℝ} (hf : Continuous f)
    (hs : HasCompactSupport f) (x : Space) : Integrable fun y => f y * ‖x - y‖ ^ (-q) :=
  (hs.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hf (locallyIntegrable_kernel hq)) x

/-- The double integral of two continuous functions with compact support against the kernel. -/
theorem integral_pair_kernel (hq : q < 3) {f g : Space → ℝ} (hf : Continuous f)
    (hfs : HasCompactSupport f) (hg : Continuous g) (hgs : HasCompactSupport g) :
    ∫ p : Space × Space, f p.1 * g p.2 * ‖p.1 - p.2‖ ^ (-q) = ∫ x, f x * powerPot q g x := by
  have hint : Integrable (fun p : Space × Space => f p.1 * g p.2 * ‖p.1 - p.2‖ ^ (-q))
      (volume.prod volume) := by
    have hmeas : Measurable fun p : Space × Space => f p.1 * g p.2 * ‖p.1 - p.2‖ ^ (-q) :=
      ((hf.measurable.comp measurable_fst).mul (hg.measurable.comp measurable_snd)).mul
        ((measurable_fst.sub measurable_snd).norm.pow_const _)
    rw [integrable_prod_iff hmeas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · simp only [mul_assoc]
      exact (integrable_mul_kernel hq hg hgs x).const_mul (f x)
    · have h1 : ∀ x, ∫ y, ‖f x * g y * ‖x - y‖ ^ (-q)‖ = |f x| * powerPot q (fun y => |g y|) x :=
        fun x => by
          rw [powerPot, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          change ‖f x * g y * ‖x - y‖ ^ (-q)‖ = |f x| * (|g y| * ‖x - y‖ ^ (-q))
          rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            Real.norm_of_nonneg (kernel_nonneg x y q), mul_assoc]
      simp only [h1]
      exact (hf.abs.mul (continuous_powerPot hq hg.abs hgs.abs)).integrable_of_hasCompactSupport
        hfs.abs.mul_right
  change ∫ p : Space × Space, f p.1 * g p.2 * ‖p.1 - p.2‖ ^ (-q) ∂(volume.prod volume) = _
  rw [integral_prod _ hint]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change ∫ y, f x * g y * ‖x - y‖ ^ (-q) = f x * powerPot q g x
  rw [powerPot, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_assoc _ _ _)

/-- The integral of the kernel over a ball scales. -/
theorem integral_kernel_ball {ρ : ℝ} (hρ : 0 < ρ) (q : ℝ) :
    ∫ w : Space, (Metric.ball (0 : Space) ρ).indicator (fun w => ‖w‖ ^ (-q)) w
      = ρ ^ (3 - q) * ∫ w : Space, (Metric.ball (0 : Space) 1).indicator (fun w => ‖w‖ ^ (-q)) w := by
  have h1 := Measure.integral_comp_smul (volume : Measure Space)
    (fun w => (Metric.ball (0 : Space) ρ).indicator (fun w => ‖w‖ ^ (-q)) w) ρ
  have h2 : ∀ w : Space, (Metric.ball (0 : Space) ρ).indicator (fun w => ‖w‖ ^ (-q)) (ρ • w)
      = ρ ^ (-q) * (Metric.ball (0 : Space) 1).indicator (fun w => ‖w‖ ^ (-q)) w := fun w => by
    have h3 : ρ • w ∈ Metric.ball (0 : Space) ρ ↔ w ∈ Metric.ball (0 : Space) 1 := by
      rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ.le]
      exact mul_lt_iff_lt_one_right hρ
    by_cases hw : w ∈ Metric.ball (0 : Space) 1
    · rw [indicator_of_mem (h3.mpr hw), indicator_of_mem hw, norm_smul, Real.norm_of_nonneg hρ.le,
        Real.mul_rpow hρ.le (norm_nonneg _)]
    · rw [indicator_of_notMem fun h => hw (h3.mp h), indicator_of_notMem hw, mul_zero]
  simp only [h2] at h1
  rw [integral_const_mul, finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul] at h1
  have h4 : ρ ^ (3 - q) = ρ ^ 3 * ρ ^ (-q) := by
    rw [← Real.rpow_natCast ρ 3, ← Real.rpow_add hρ]
    congr 1
  rw [h4, mul_assoc, h1, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- The average of the kernel over a bump is at most a constant times the kernel. -/
theorem exists_moll_kernel_le (hq0 : 0 ≤ q) (hq : q < 3) : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (x u : Space), u ≠ x → powerPot q (moll n x) u ≤ C * ‖u - x‖ ^ (-q) := by
  obtain ⟨C, hC, hle⟩ := exists_moll_le
  set I : ℝ := ∫ w : Space, (Metric.ball (0 : Space) 1).indicator (fun w => ‖w‖ ^ (-q)) w with hI
  have hI0 : 0 ≤ I := integral_nonneg fun w =>
    indicator_nonneg (fun w _ => Real.rpow_nonneg (norm_nonneg _) _) w
  refine ⟨2 ^ q * (1 + C * 3 ^ (3 - q) * I), by positivity, fun n x u hu => ?_⟩
  set r := mollRadius n with hr
  have hr0 : 0 < r := mollRadius_pos n
  set d := ‖u - x‖ with hd
  have hd0 : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
  have hhalf : (d / 2) ^ (-q) = 2 ^ q * d ^ (-q) := by
    rw [Real.div_rpow hd0.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
  have hint := integrable_mul_kernel hq (moll n x).continuous (hasCompactSupport_moll n x) u
  rcases le_or_gt (2 * r) d with h | h
  · -- the point is far from the ball
    have h1 : powerPot q (moll n x) u ≤ ∫ v, moll n x v * (2 ^ q * d ^ (-q)) := by
      refine integral_mono hint ((moll n x).integrable.mul_const _) fun v => ?_
      change moll n x v * _ ≤ _
      rcases lt_or_ge ‖v - x‖ r with hv | hv
      · refine mul_le_mul_of_nonneg_left ?_ (moll_nonneg n x v)
        rw [← hhalf]
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
        have h2 := norm_sub_le_norm_sub_add_norm_sub u v x
        linarith
      · rw [moll_eq_zero hv, zero_mul, zero_mul]
    refine h1.trans ?_
    rw [integral_mul_const, integral_moll, one_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_mul_of_one_le_left (by positivity) ?_
    have : 0 ≤ C * 3 ^ (3 - q) * I := by positivity
    linarith
  · -- the point is near
    have hball : Integrable fun v : Space =>
        (Metric.ball (0 : Space) (3 * r)).indicator (fun w => ‖w‖ ^ (-q)) (u - v) := by
      have h1 : Integrable ((Metric.ball (0 : Space) (3 * r)).indicator
          fun w : Space => ‖w‖ ^ (-q)) := by
        rw [integrable_indicator_iff measurableSet_ball]
        exact ((locallyIntegrable_kernel hq).integrableOn_isCompact
          (isCompact_closedBall 0 (3 * r))).mono_set Metric.ball_subset_closedBall
      exact h1.comp_sub_left u
    have h1 : powerPot q (moll n x) u ≤ ∫ v, C / r ^ 3 *
        (Metric.ball (0 : Space) (3 * r)).indicator (fun w => ‖w‖ ^ (-q)) (u - v) := by
      refine integral_mono hint (hball.const_mul _) fun v => ?_
      change moll n x v * _ ≤ _
      rcases lt_or_ge ‖v - x‖ r with hv | hv
      · have h2 : u - v ∈ Metric.ball (0 : Space) (3 * r) := by
          rw [mem_ball_zero_iff]
          have h3 := norm_sub_le_norm_sub_add_norm_sub u x v
          rw [norm_sub_rev x v] at h3
          linarith
        rw [indicator_of_mem h2]
        exact mul_le_mul_of_nonneg_right (hle n x v) (kernel_nonneg u v q)
      · rw [moll_eq_zero hv, zero_mul]
        exact mul_nonneg (by positivity)
          (indicator_nonneg (fun w _ => Real.rpow_nonneg (norm_nonneg _) _) _)
    refine h1.trans ?_
    rw [integral_const_mul, integral_sub_left_eq_self (fun w : Space =>
      (Metric.ball (0 : Space) (3 * r)).indicator (fun w => ‖w‖ ^ (-q)) w) volume u,
      integral_kernel_ball (by positivity), Real.mul_rpow (by norm_num) hr0.le]
    have h2 : r ^ (3 - q) = r ^ 3 * r ^ (-q) := by
      rw [← Real.rpow_natCast r 3, ← Real.rpow_add hr0]
      congr 1
    have h3 : r ^ (-q) ≤ 2 ^ q * d ^ (-q) := by
      rw [← hhalf]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    calc C / r ^ 3 * (3 ^ (3 - q) * r ^ (3 - q) * I)
        = C * 3 ^ (3 - q) * I * r ^ (-q) := by rw [h2]; field_simp
      _ ≤ C * 3 ^ (3 - q) * I * (2 ^ q * d ^ (-q)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ 2 ^ q * (1 + C * 3 ^ (3 - q) * I) * d ^ (-q) := by
          have : 0 ≤ 2 ^ q * d ^ (-q) := by positivity
          nlinarith

theorem powerPot_nonneg {f : Space → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Space) : 0 ≤ powerPot q f x :=
  integral_nonneg fun y => mul_nonneg (hf y) (kernel_nonneg x y q)

/-- The average of the kernel over two bumps. -/
noncomputable def mollPair (q : ℝ) (n m : ℕ) (x y : Space) : ℝ :=
  ∫ u, moll n x u * powerPot q (moll m y) u

theorem mollPair_nonneg (n m : ℕ) (x y : Space) : 0 ≤ mollPair q n m x y :=
  integral_nonneg fun u => mul_nonneg (moll_nonneg n x u) (powerPot_nonneg (moll_nonneg m y) u)

theorem exists_mollPair_le (hq0 : 0 ≤ q) (hq : q < 3) : ∃ C : ℝ, 0 < C ∧
    ∀ (n m : ℕ) (x y : Space), x ≠ y → mollPair q n m x y ≤ C * ‖x - y‖ ^ (-q) := by
  obtain ⟨C, hC, h⟩ := exists_moll_kernel_le hq0 hq
  refine ⟨C * C, by positivity, fun n m x y hxy => ?_⟩
  have hint := integrable_mul_kernel hq (moll n x).continuous (hasCompactSupport_moll n x) y
  have hpot := continuous_powerPot hq (moll m y).continuous (hasCompactSupport_moll m y)
  have h1 : mollPair q n m x y ≤ ∫ u, C * (moll n x u * ‖y - u‖ ^ (-q)) := by
    refine integral_mono_ae (((moll n x).continuous.mul hpot).integrable_of_hasCompactSupport
      (hasCompactSupport_moll n x).mul_right) (hint.const_mul C) ((ae_ne_point y).mono fun u hu => ?_)
    change moll n x u * _ ≤ _
    calc moll n x u * powerPot q (moll m y) u ≤ moll n x u * (C * ‖u - y‖ ^ (-q)) :=
          mul_le_mul_of_nonneg_left (h m y u hu) (moll_nonneg n x u)
      _ = C * (moll n x u * ‖y - u‖ ^ (-q)) := by rw [norm_sub_rev]; ring
  refine h1.trans ?_
  rw [integral_const_mul, mul_assoc, norm_sub_rev x y]
  exact mul_le_mul_of_nonneg_left (h n x y hxy.symm) hC.le

theorem tendsto_mollPair (hq : q < 3) {x y : Space} (hxy : x ≠ y) :
    Tendsto (fun p : ℕ × ℕ => mollPair q p.1 p.2 x y) (atTop ×ˢ atTop) (𝓝 (‖x - y‖ ^ (-q))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hcont : ContinuousAt (fun p : Space × Space => ‖p.1 - p.2‖ ^ (-q)) (x, y) :=
    (continuous_fst.sub continuous_snd).norm.continuousAt.rpow_const
      (Or.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)))
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  have hev := tendsto_mollRadius.eventually_lt_const hδ
  filter_upwards [hev.prod_mk hev] with p hp
  rw [Real.dist_eq]
  have hpot := continuous_powerPot hq (moll p.2 y).continuous (hasCompactSupport_moll p.2 y)
  refine lt_of_le_of_lt (moll_average hpot.aestronglyMeasurable p.1 x
    (Eventually.of_forall fun u hu => ?_)).2 (half_lt_self hε)
  refine (moll_average (measurable_kernel u q).aestronglyMeasurable p.2 y
    (Eventually.of_forall fun v hv => ?_)).2
  have h1 : dist (u, v) (x, y) < δ := by
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨hu.trans hp.1, hv.trans hp.2⟩
  exact (h h1).le

end Kernel

end IsingMag
