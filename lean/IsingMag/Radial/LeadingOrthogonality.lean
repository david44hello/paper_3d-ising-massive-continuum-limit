-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.Factorization

/-!
# Orthogonality under an odd number of overlaps

If `w` and `v` are orthogonal under an even number of overlaps, then `w ⊗ Ω - Ω ⊗ w` is orthogonal to
`P_n ⊗ σ - σ ⊗ P_n` under an odd number of overlaps in small balls about distinct points.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

/-- A nonnegative smooth function of the norm with support in a shell. -/
theorem exists_shellTest : ∃ ρ : OffTest, (∀ x, 0 ≤ ρ.1 x) ∧
    (∀ x y : Space, ‖x‖ = ‖y‖ → ρ.1 x = ρ.1 y) ∧
      (tsupport (ρ.1 : Space → ℝ) ⊆ closedShell (6 / 25) (41 / 100)) ∧
        ∀ n, 0 < ρ.1 ((1 / 3 : ℝ) • axis n) := by
  let b : ContDiffBump (1 / 9 : ℝ) := ⟨1 / 40, 1 / 20, by norm_num, by norm_num⟩
  have hsupp : tsupport (fun x : Space => b (‖x‖ ^ 2)) ⊆ closedShell (6 / 25) (41 / 100) := by
    refine tsupport_subset_of_eq_zero ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun x hx => ?_
    refine b.zero_of_le_dist ?_
    change (1 / 20 : ℝ) ≤ dist (‖x‖ ^ 2) (1 / 9)
    rw [Real.dist_eq]
    by_contra hlt
    rw [not_le, abs_lt] at hlt
    refine hx ⟨?_, ?_⟩
    · by_contra h1
      nlinarith [norm_nonneg x, hlt.1, not_le.mp h1]
    · by_contra h1
      nlinarith [norm_nonneg x, hlt.2, not_le.mp h1]
  have hcomp : HasCompactSupport fun x : Space => b (‖x‖ ^ 2) :=
    (isCompact_closedBall (0 : Space) (41 / 100)).of_isClosed_subset (isClosed_tsupport _) fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hsupp hx).2
  have h0 : (0 : Space) ∉ tsupport fun x : Space => b (‖x‖ ^ 2) := fun h => by
    have h1 := (hsupp h).1
    rw [norm_zero] at h1
    norm_num at h1
  refine ⟨mkOff _ (b.contDiff.comp (contDiff_norm_sq ℝ)) hcomp h0, fun x => b.nonneg,
    fun x y hxy => ?_, hsupp, fun n => ?_⟩
  · change b (‖x‖ ^ 2) = b (‖y‖ ^ 2)
    rw [hxy]
  · change 0 < b (‖(1 / 3 : ℝ) • axis n‖ ^ 2)
    rw [norm_smul, norm_axis]
    refine b.pos_of_mem_ball ?_
    rw [Metric.mem_ball, Real.dist_eq]
    norm_num

/-- The matrix of the weights of the leading vectors is invertible. -/
theorem eq_zero_of_leadWeight {E : ℝ} {ρ : OffTest} (hρ : ∀ x, 0 ≤ ρ.1 x)
    (hρ' : ∀ n, 0 < ρ.1 ((1 / 3 : ℝ) • axis n)) {W : Fin 3 → ℝ}
    (hW : ∀ m, ∑ n, RadialSetup.leadWeight E ρ m n * W n = 0) (n : Fin 3) : W n = 0 := by
  let L : Space → ℝ := fun z => ∑ m, W m * z m
  have hL : Continuous L := by fun_prop
  have hcont : ∀ G : Space → ℝ, Continuous G → Continuous fun z => ρ.1 z * (G z * ‖z‖ ^ (-E)) :=
    fun G hG => by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z = 0
      · subst hz
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds ρ.2.2] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      · exact (continuous_offTest ρ).continuousAt.mul (hG.continuousAt.mul
          (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hz))))
  have hint : ∀ G : Space → ℝ, Continuous G → Integrable fun z => ρ.1 z * (G z * ‖z‖ ^ (-E)) :=
    fun G hG => (hcont G hG).integrable_of_hasCompactSupport ρ.2.1.mul_right
  have hw : ∀ m n, RadialSetup.leadWeight E ρ m n = ∫ z, ρ.1 z * ((z m * z n) * ‖z‖ ^ (-E)) :=
    fun m n => integral_congr_ae (Eventually.of_forall fun z => by
      change z m * ρ.1 z * (z n * ‖z‖ ^ (-E)) = ρ.1 z * ((z m * z n) * ‖z‖ ^ (-E))
      ring)
  have h1 : ∫ z, ρ.1 z * (L z ^ 2 * ‖z‖ ^ (-E))
      = ∑ m, W m * ∑ n, RadialSetup.leadWeight E ρ m n * W n := by
    have h2 : ∀ z, ρ.1 z * (L z ^ 2 * ‖z‖ ^ (-E))
        = ∑ m, ∑ n, W m * W n * (ρ.1 z * ((z m * z n) * ‖z‖ ^ (-E))) := fun z => by
      simp only [L, Fin.sum_univ_three]
      ring
    have h3 : ∀ m n : Fin 3, Integrable fun z : Space =>
        W m * W n * (ρ.1 z * ((z m * z n) * ‖z‖ ^ (-E))) := fun m n =>
      (hint (fun z => z m * z n) (by fun_prop)).const_mul _
    rw [integral_congr_ae (Eventually.of_forall h2), integral_finset_sum _ fun m _ =>
      integrable_finset_sum _ fun n _ => h3 m n]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finset_sum _ fun n _ => h3 m n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, hw]
    ring
  have h2 : ∫ z, ρ.1 z * (L z ^ 2 * ‖z‖ ^ (-E)) = 0 := by
    rw [h1]
    simp only [hW, mul_zero, Finset.sum_const_zero]
  have hnn : ∀ z, 0 ≤ ρ.1 z * (L z ^ 2 * ‖z‖ ^ (-E)) := fun z =>
    mul_nonneg (hρ z) (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hcz := hcont (fun z => L z ^ 2) (hL.pow 2)
  by_contra hne
  have hpos := hcz.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) ρ.2.1.mul_right hnn
    (x := (1 / 3 : ℝ) • axis n) (by
      have h3 : L ((1 / 3 : ℝ) • axis n) = 1 / 3 * W n := by
        simp only [L, PiLp.smul_apply, axis_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        ring
      have h4 : 0 < ‖(1 / 3 : ℝ) • axis n‖ := by
        rw [norm_smul, norm_axis]
        norm_num
      have h5 := (Real.rpow_pos_of_pos h4 (-E)).ne'
      change ρ.1 _ * (L _ ^ 2 * _) ≠ 0
      rw [h3]
      exact mul_ne_zero (hρ' n).ne' (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (by norm_num) hne)) h5))
  exact hpos.ne' h2

section Setup

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

namespace RadialSetup

/-- A test in a shell can be cut into pieces with supports in balls of a given small radius. -/
theorem exists_overlapCut (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {s a b a' b' r : ℝ} (hs : 0 < s) (hsa : s < a)
    (hab : a ≤ b) (hb : b < 1) (hr : 0 < r) (hra : a + 2 * r ≤ a') (hrb : b' + 2 * r ≤ b) {g : OffTest}
    (hg : tsupport (g.1 : Space → ℝ) ⊆ closedShell a' b') :
    ∃ (N : ℕ) (x : Fin N → Space) (φ : Fin N → OffTest)
      (T : Fin N → UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)),
        IsOverlapCut Δ s a b Ψ₂ Q g x r φ T ∧ ∀ i, a' ≤ ‖x i‖ ∧ ‖x i‖ ≤ b' := by
  obtain ⟨N, x, χ, hχs, -, -, hχ1, hχx⟩ := exists_partition g.2.1.isCompact hr
  have hball : ∀ i, Metric.closedBall (x i) (2 * r) ⊆ closedShell a b := fun i y hy => by
    have h1 := hg (hχx i).2
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have h2 := abs_le.mp ((abs_norm_sub_norm_le y (x i)).trans hy)
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hsupp : ∀ i, tsupport ((mulOff (χ i) (hχs i) g).1 : Space → ℝ) ⊆ Metric.ball (x i) r := fun i =>
    ((tsupport_mulOff_subset _ g).trans inter_subset_left).trans (hχx i).1
  have hop : ∀ i, ∃ T, IsMeanOperator Δ Ψ₂ s (Q (mulOff (χ i) (hχs i) g)) T := fun i => by
    obtain ⟨p, hp, hlim⟩ := h.exists_pairSum_seq Metric.isOpen_ball (hsupp i)
    obtain ⟨T, -, hT⟩ := h.exists_overlapOp_one hs hsa hab hb Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans
        (hball i))) (hsupp i) hp hlim
    exact ⟨T, hT⟩
  choose T hT using hop
  exact ⟨N, x, fun i => mulOff (χ i) (hχs i) g, T, ⟨hr, sum_mulOff hχs g hχ1, hball, hsupp, hT⟩,
    fun i => hg (hχx i).2⟩

/-- The operator of overlaps in small balls about distinct points. -/
theorem exists_outerOp (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {n : ℕ} {y : Fin n → Space} {ρ₀ r : ℝ}
    (hρ₀ : 0 < ρ₀) (hy : ∀ j, ρ₀ ≤ ‖y j‖ ∧ ‖y j‖ ≤ 1 - ρ₀)
    (hd : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (y i) ρ₀) (Metric.closedBall (y j) ρ₀))
    (hr : 0 < r) (hrρ : 800 * r ≤ ρ₀) {β : Fin n → OffTest}
    (hβ : ∀ j, tsupport ((β j).1 : Space → ℝ) ⊆ Metric.ball (y j) r) (hn : 0 < n) :
    ∃ T, IsMeanOperator Δ Ψ₂ (ρ₀ / 4) (fun ω => ∏ j, Q (β j) ω) T := by
  have h1 := hy ⟨0, hn⟩
  have hρ1 : ρ₀ ≤ 1 / 2 := by linarith [h1.1, h1.2]
  obtain ⟨hqint, hqapp⟩ := (h.overlap.separated n y r β hr (fun i j hij =>
    (hd i j hij).mono (Metric.closedBall_subset_closedBall (by linarith))
      (Metric.closedBall_subset_closedBall (by linarith))) hβ).1
  choose p hpU hplt using fun k : ℕ => hqapp (1 / ((k : ℝ) + 1)) (by positivity)
  have hp : ∀ k, InRegion (closedShell (ρ₀ / 2) (1 - ρ₀ / 2)) (p k) := fun k =>
    (hpU k).mono (iUnion_subset fun j z hz => by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h2 := abs_le.mp ((abs_norm_sub_norm_le z (y j)).trans hz.le)
      exact ⟨by linarith [(hy j).1, h2.1], by linarith [(hy j).2, h2.2]⟩)
  obtain ⟨T, -, hT⟩ := exists_meanOperator h.integrable h.mixing h.shell h.maps h.two
    (s := ρ₀ / 4) (a := ρ₀ / 2) (b := 1 - ρ₀ / 2) (by positivity) (by linarith) (by linarith)
    (by linarith) hqint hp (squeeze_zero (fun k => integral_nonneg fun _ => abs_nonneg _)
      (fun k => (hplt k).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  exact ⟨T, hT⟩

omit [CompleteSpace H] in
theorem norm_of_mem_closedBall {c z : Space} {e : ℝ} (hz : z ∈ Metric.closedBall c e) :
    ‖c‖ - e ≤ ‖z‖ ∧ ‖z‖ ≤ ‖c‖ + e := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have h2 := abs_le.mp ((abs_norm_sub_norm_le z c).trans hz)
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

set_option maxHeartbeats 400000 in
/-- The orthogonality for outer overlaps in small balls, a scaling and one overlap. -/
theorem inner_wedge_cut (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {v w : H}
    (horth : OverlapOrthogonal Δ vec Ψ₂ Q v w) {M : ℕ} {y : Fin (2 * M + 1) → Space}
    {ρ₀ r : ℝ} (hρ₀ : 0 < ρ₀) (hy : ∀ j, ρ₀ ≤ ‖y j‖ ∧ ‖y j‖ ≤ 1 - ρ₀)
    (hd : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (y i) ρ₀) (Metric.closedBall (y j) ρ₀))
    (hr : 0 < r) (hrρ : 800 * r ≤ ρ₀) {β : Fin (2 * M + 1) → OffTest}
    (hβ : ∀ j, tsupport ((β j).1 : Space → ℝ) ⊆ Metric.ball (y j) r)
    {T T₀ : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
    (hT : IsMeanOperator Δ Ψ₂ (ρ₀ / 4) (fun ω => ∏ j, Q (β j) ω) T) {x₀ : Space} {φ₀ : OffTest}
    (hx₀ : 6 / 25 ≤ ‖x₀‖ ∧ ‖x₀‖ ≤ 41 / 100) (hφ₀ : tsupport (φ₀.1 : Space → ℝ) ⊆ Metric.ball x₀ r)
    (hT₀ : IsMeanOperator Δ Ψ₂ (1 / 10) (Q φ₀) T₀) {q : ℝ} (hq : q ∈ Ioo (1 / 2 : ℝ) 1) :
    ⟪wedgeVacuum vec w, T (scaleOp Δ Ψ₂ q (T₀ (wedgeVacuum vec v)))⟫_ℝ = 0 := by
  have h1 := hy 0
  have hρ1 : ρ₀ ≤ 1 / 2 := by linarith [h1.1, h1.2]
  have hq0 : 0 < q := by linarith [hq.1]
  obtain ⟨t, ht⟩ : ∃ t, t = q * (ρ₀ / 4) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ ρ₀ / 4 := by rw [ht]; nlinarith [hq.2]
  have ht2 : ρ₀ / 8 ≤ t := by rw [ht]; nlinarith [hq.1]
  have hTt := h.meanOperator_scale ht0 (by positivity : 0 < ρ₀ / 4) ht1 hT
  have hqt : t / (ρ₀ / 4) = q := by
    rw [ht]
    field_simp
  rw [hqt] at hTt
  have hnx : ‖t • x₀‖ = t * ‖x₀‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
  have hnxl : t / 5 ≤ ‖t • x₀‖ := by rw [hnx]; nlinarith [hx₀.1]
  have hnxu : ‖t • x₀‖ ≤ ρ₀ / 8 := by rw [hnx]; nlinarith [hx₀.2]
  have hin : Metric.ball x₀ r ⊆ closedShell (1 / 5) (9 / 20) := fun z hz => by
    have h2 := norm_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    exact ⟨by linarith [h2.1, hx₀.1], by linarith [h2.2, hx₀.2]⟩
  have hout : ∀ j, Metric.ball (y j) r ⊆ closedShell (ρ₀ / 2) (1 - ρ₀ / 2) := fun j z hz => by
    have h2 := norm_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    exact ⟨by linarith [(hy j).1, h2.1], by linarith [(hy j).2, h2.2]⟩
  have hdr : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (y i) (2 * r)) (Metric.closedBall (y j) (2 * r)) :=
    fun i j hij => (hd i j hij).mono (Metric.closedBall_subset_closedBall (by linarith))
      (Metric.closedBall_subset_closedBall (by linarith))
  have hd₀ : ∀ j, Disjoint (Metric.closedBall (t • x₀) (2 * r)) (Metric.closedBall (y j) (2 * r)) :=
    fun j => Set.disjoint_left.mpr fun z hz hz' => by
      have h2 := norm_of_mem_closedBall hz
      have h3 := norm_of_mem_closedBall hz'
      linarith [(hy j).1, h2.2, h3.1]
  have hxa : Metric.closedBall (t • x₀) r ⊆ closedShell (t / 5 - r) (1 - ρ₀ / 2) := fun z hz => by
    have h2 := norm_of_mem_closedBall hz
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hya : ∀ j, Metric.closedBall (y j) r ⊆ closedShell (t / 5 - r) (1 - ρ₀ / 2) := fun j z hz => by
    have h2 := norm_of_mem_closedBall hz
    exact ⟨by linarith [(hy j).1, h2.1], by linarith [(hy j).2, h2.2]⟩
  have e1 : t ≤ 1 := by linarith
  have e2 : t < ρ₀ / 2 := by linarith
  have e3 : ρ₀ / 2 ≤ 1 - ρ₀ / 2 := by linarith
  have e4 : 1 - ρ₀ / 2 < 1 := by linarith
  have e5 : t * (1 / 10) < t / 5 - r := by linarith
  have e6 : t / 5 - r ≤ 1 - ρ₀ / 2 := by linarith
  have h2 := h.inner_wedge_split horth hr ht0 e1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hφ₀ hin e2 e3 e4 hout hβ hdr hd₀ e5 e6 e4 hxa hya hTt hT₀
  rwa [ContinuousLinearMap.comp_apply] at h2

/-- Orthogonality to `P_n ⊗ σ - σ ⊗ P_n` under an odd number of overlaps. -/
theorem inner_outer_leading (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {v w : H} {C : ℝ}
    (hve : IsSpinEven vec v) (hv : IsProperRotationInvariant vec v) (hC : HasPairCoupling Δ vec E v C)
    (hC0 : C ≠ 0) (horth : OverlapOrthogonal Δ vec Ψ₂ Q v w) {M : ℕ} {y : Fin (2 * M + 1) → Space}
    {ρ₀ r : ℝ} (hρ₀ : 0 < ρ₀) (hy : ∀ j, ρ₀ ≤ ‖y j‖ ∧ ‖y j‖ ≤ 1 - ρ₀)
    (hd : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (y i) ρ₀) (Metric.closedBall (y j) ρ₀))
    (hr : 0 < r) (hrρ : 800 * r ≤ ρ₀) {β : Fin (2 * M + 1) → OffTest}
    (hβ : ∀ j, tsupport ((β j).1 : Space → ℝ) ⊆ Metric.ball (y j) r)
    {T : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
    (hT : IsMeanOperator Δ Ψ₂ (ρ₀ / 4) (fun ω => ∏ j, Q (β j) ω) T) (n : Fin 3) :
    ⟪wedgeVacuum vec w, T (pairVec (h.spinOne n) h.spinZero - pairVec h.spinZero (h.spinOne n))⟫_ℝ
      = 0 := by
  have h1 := hy 0
  have hρ1 : ρ₀ ≤ 1 / 2 := by linarith [h1.1, h1.2]
  have hE := h.least.1.1
  have hΔ := h.delta_pos
  have hc := pairConst_pos Δ
  obtain ⟨ρ, hρ0, hρr, hρs, hρp⟩ := exists_shellTest
  have hρs' : tsupport (ρ.1 : Space → ℝ) ⊆ closedShell (1 / 5) (9 / 20) := fun x hx =>
    ⟨by linarith [(hρs hx).1], by linarith [(hρs hx).2]⟩
  set ζ := ContinuousLinearMap.adjoint T (wedgeVacuum vec w) with hζ
  have hζT : ∀ x, ⟪ζ, x⟫_ℝ = ⟪wedgeVacuum vec w, T x⟫_ℝ := fun x =>
    ContinuousLinearMap.adjoint_inner_left T x _
  have hlead : ∀ m, ⟪ζ, h.leadVec ρ m⟫_ℝ = 0 := fun m => by
    obtain ⟨N, x, φ, T₀, hcut, hx⟩ := h.exists_overlapCut (s := 1 / 10) (a := 1 / 5) (b := 9 / 20)
      (a' := 6 / 25) (b' := 41 / 100) (r := r) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr
      (by linarith) (by linarith) ((tsupport_coordTest m ρ).trans hρs)
    have hzero : ∀ q ∈ Ioo (1 / 2 : ℝ) 1,
        ⟪ζ, scaleOp Δ Ψ₂ q (∑ i, T₀ i (wedgeVacuum vec v))⟫_ℝ = 0 := fun q hq => by
      rw [map_sum, inner_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hζT]
      exact h.inner_wedge_cut horth hρ₀ hy hd hr hrρ hβ hT (hx i) (hcut.supp i) (hcut.op i) hq
    have h2 := h.inner_eq_zero_of_scaleOp (ζ := ζ) (η := h.leadVec ρ m) (M := 2 * Δ + 1) (r₀ := 1 / 2)
      (by norm_num) (by norm_num) hzero (fun l l' x' y' hx' hy' hl =>
        h.inner_overlap_wedge (by norm_num) (by norm_num) (by norm_num) (by norm_num) hve hv hC hρs' hρr m
          hcut hx' hy' hl) fun l l' x' y' hx' hy' hl => h.inner_leadVec_eq_zero ρ m hx' hy' hl
    refine (mul_eq_zero.mp h2).resolve_left ?_
    have h3 : (0 : ℝ) < (1 / 10) ^ E := Real.rpow_pos_of_pos (by norm_num) E
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hE.ne' hC0) h3.ne')) (by positivity)
  rw [← hζT]
  refine eq_zero_of_leadWeight (E := E) hρ0 hρp (W := fun n =>
    ⟪ζ, pairVec (h.spinOne n) h.spinZero - pairVec h.spinZero (h.spinOne n)⟫_ℝ) (fun m => ?_) n
  have h2 := hlead m
  rw [leadVec, inner_sum] at h2
  simpa only [real_inner_smul_right] using h2

end RadialSetup

end Setup

end IsingMag
