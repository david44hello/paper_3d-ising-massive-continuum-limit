-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.PointPairing

/-!
# Pairings with points are continuously differentiable

A family of vectors with twice continuously differentiable scalar products is locally Lipschitz.  So the
functions `y ↦ ⟪u, κ y⟫` that are continuously differentiable belong to a closed subspace of vectors
`u`.  It contains the vectors of points, hence all vectors.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace

namespace IsingMag

section Abstract

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- Vectors with twice continuously differentiable scalar products are locally Lipschitz. -/
theorem exists_lipschitz_of_gram {κ : E → H} {K : E × E → ℝ} {D : Set E} (hD : IsOpen D) {x : E}
    (hx : x ∈ D) (hK : ContDiffAt ℝ 2 K (x, x)) (hG : ∀ a ∈ D, ∀ b ∈ D, ⟪κ a, κ b⟫_ℝ = K (a, b)) :
    ∃ L r : ℝ, 0 ≤ L ∧ 0 < r ∧ Metric.ball x r ⊆ D ∧
      ∀ a ∈ Metric.ball x r, ∀ b ∈ Metric.ball x r, ‖κ a - κ b‖ ≤ L * ‖a - b‖ := by
  obtain ⟨M, s, hs, hlip⟩ := (hK.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have hdiff : ∀ᶠ p in 𝓝 (x, x), DifferentiableAt ℝ K p :=
    (hK.eventually (by simp)).mono fun p hp => hp.differentiableAt (by simp)
  obtain ⟨r₁, hr₁, h1⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs hdiff)
  obtain ⟨r₂, hr₂, h2⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hx)
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hD' : Metric.ball x r ⊆ D := (Metric.ball_subset_ball (min_le_right _ _)).trans h2
  have hpair : ∀ a ∈ Metric.ball x r, ∀ b ∈ Metric.ball x r, (a, b) ∈ s ∧ DifferentiableAt ℝ K (a, b) :=
    fun a ha b hb => by
      have h3 : (a, b) ∈ Metric.ball (x, x) r := by
        rw [← ball_prod_same]
        exact ⟨ha, hb⟩
      exact h1 (Metric.ball_subset_ball (min_le_left r₁ r₂) h3)
  refine ⟨√M, r, Real.sqrt_nonneg _, hr, hD', fun a ha b hb => ?_⟩
  have hder : ∀ y ∈ Metric.ball x r, HasFDerivWithinAt (fun y => K (y, a) - K (y, b))
      ((fderiv ℝ K (y, a) - fderiv ℝ K (y, b)).comp (ContinuousLinearMap.inl ℝ E E))
      (Metric.ball x r) y := fun y hy => by
    have h3 : ∀ z ∈ Metric.ball x r, HasFDerivAt (fun y => K (y, z))
        ((fderiv ℝ K (y, z)).comp (ContinuousLinearMap.inl ℝ E E)) y := fun z hz =>
      HasFDerivAt.comp y (f := fun y => (y, z)) (hpair y hy z hz).2.hasFDerivAt
        (hasFDerivAt_prodMk_left y z)
    rw [ContinuousLinearMap.sub_comp]
    exact ((h3 a ha).sub (h3 b hb)).hasFDerivWithinAt
  have hbd : ∀ y ∈ Metric.ball x r,
      ‖(fderiv ℝ K (y, a) - fderiv ℝ K (y, b)).comp (ContinuousLinearMap.inl ℝ E E)‖
        ≤ M * ‖a - b‖ := fun y hy => by
    have h3 := hlip.norm_sub_le (hpair y hy a ha).1 (hpair y hy b hb).1
    have h4 : ‖((y, a) : E × E) - (y, b)‖ = ‖a - b‖ := by
      rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    rw [h4] at h3
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ ‖fderiv ℝ K (y, a) - fderiv ℝ K (y, b)‖ * 1 :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ E E) (norm_nonneg _)
      _ ≤ M * ‖a - b‖ := by rw [mul_one]; exact h3
  have h5 := (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd hb ha
  have h6 : ‖κ a - κ b‖ ^ 2 = K (a, a) - K (a, b) - (K (b, a) - K (b, b)) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      hG a (hD' ha) a (hD' ha), hG a (hD' ha) b (hD' hb), hG b (hD' hb) a (hD' ha),
      hG b (hD' hb) b (hD' hb)]
  have h7 : ‖κ a - κ b‖ ^ 2 ≤ (√M * ‖a - b‖) ^ 2 := by
    rw [h6, mul_pow, Real.sq_sqrt M.coe_nonneg]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact h5.trans (le_of_eq (by ring))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h7

/-- Limits of vectors with continuously differentiable pairings have continuously differentiable
pairings. -/
theorem contDiffAt_inner_of_tendsto {κ : E → H} {D : Set E}
    (hL : ∀ x ∈ D, ∃ L r : ℝ, 0 ≤ L ∧ 0 < r ∧ Metric.ball x r ⊆ D ∧
      ∀ a ∈ Metric.ball x r, ∀ b ∈ Metric.ball x r, ‖κ a - κ b‖ ≤ L * ‖a - b‖)
    {u : ℕ → H} {v : H} (hu : Tendsto u atTop (𝓝 v))
    (hC : ∀ n, ∀ x ∈ D, ContDiffAt ℝ 1 (fun y => ⟪u n, κ y⟫_ℝ) x) :
    ∀ x ∈ D, ContDiffAt ℝ 1 (fun y => ⟪v, κ y⟫_ℝ) x := by
  intro x hx
  obtain ⟨L, r, hL0, hr, hrD, hlip⟩ := hL x hx
  let F : ℕ → E → E →L[ℝ] ℝ := fun n => fderiv ℝ fun y => ⟪u n, κ y⟫_ℝ
  have hd : ∀ n, ∀ y ∈ Metric.ball x r, DifferentiableAt ℝ (fun y => ⟪u n, κ y⟫_ℝ) y :=
    fun n y hy => (hC n y (hrD hy)).differentiableAt (by simp)
  have hbd : ∀ n m, ∀ y ∈ Metric.ball x r, ‖F n y - F m y‖ ≤ L * ‖u n - u m‖ := fun n m y hy => by
    have h1 : F n y - F m y = fderiv ℝ (fun y => ⟪u n - u m, κ y⟫_ℝ) y := by
      have h2 : (fun y => ⟪u n - u m, κ y⟫_ℝ)
          = (fun y => ⟪u n, κ y⟫_ℝ) - fun y => ⟪u m, κ y⟫_ℝ := by
        funext z
        exact inner_sub_left _ _ _
      rw [h2, fderiv_sub (hd n y hy) (hd m y hy)]
    rw [h1]
    refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    rw [← inner_sub_right]
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖u n - u m‖ * ‖κ z - κ y‖ ≤ ‖u n - u m‖ * (L * ‖z - y‖) :=
          mul_le_mul_of_nonneg_left (hlip z hz y hy) (norm_nonneg _)
      _ = L * ‖u n - u m‖ * ‖z - y‖ := by ring
  have hcau : UniformCauchySeqOn F atTop (Metric.ball x r) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu.cauchySeq (ε / (L + 1)) (by positivity)
    refine ⟨N, fun m hm n hn y hy => ?_⟩
    have h1 := hN m hm n hn
    rw [dist_eq_norm] at h1 ⊢
    calc ‖F m y - F n y‖ ≤ L * ‖u m - u n‖ := hbd m n y hy
      _ ≤ (L + 1) * ‖u m - u n‖ := by gcongr; linarith
      _ < (L + 1) * (ε / (L + 1)) := by gcongr
      _ = ε := by field_simp
  have hlim : ∀ y ∈ Metric.ball x r, ∃ T, Tendsto (fun n => F n y) atTop (𝓝 T) := fun y hy => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hcau ε hε
    exact ⟨N, fun m hm n hn => hN m hm n hn y hy⟩
  classical
  let G : E → E →L[ℝ] ℝ := fun y => if hy : y ∈ Metric.ball x r then (hlim y hy).choose else 0
  have hG : ∀ y ∈ Metric.ball x r, Tendsto (fun n => F n y) atTop (𝓝 (G y)) := fun y hy => by
    simp only [G, dif_pos hy]
    exact (hlim y hy).choose_spec
  have hunif : TendstoUniformlyOn F G atTop (Metric.ball x r) :=
    hcau.tendstoUniformlyOn_of_tendsto hG
  refine contDiffAt_one_iff.mpr ⟨G, Metric.ball x r, Metric.ball_mem_nhds x hr, ?_, fun y hy => ?_⟩
  · refine hunif.continuousOn (Eventually.of_forall fun n y hy => ?_).frequently
    exact ((hC n y (hrD hy)).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  · exact hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hunif
      (fun n z hz => (hd n z hz).hasFDerivAt) (fun z _ => hu.inner tendsto_const_nhds) hy

end Abstract

variable {Δ : ℝ} (hin : CriticalInputs Δ) (hc : CriticalCorrelations Δ) (hm : TestMaps Δ)
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  (hR : IsRealization Δ 1 Ψ) [CompleteSpace H]
include hin hc hm hR

/-- The pairing of a vector with the vector of a list of points is continuously differentiable in the
points. -/
theorem contDiffAt_inner_pointVector (u : H) {k : ℕ} {X : Fin k → Space} (hX : X ∈ pointSet k) :
    ContDiffAt ℝ 1 (fun Y : Fin k → Space => ⟪u, pointVector Ψ Y⟫_ℝ) X := by
  have hL : ∀ X ∈ pointSet k, ∃ L r : ℝ, 0 ≤ L ∧ 0 < r ∧ Metric.ball X r ⊆ pointSet k ∧
      ∀ a ∈ Metric.ball X r, ∀ b ∈ Metric.ball X r,
        ‖pointVector Ψ a - pointVector Ψ b‖ ≤ L * ‖a - b‖ := fun X hX =>
    exists_lipschitz_of_gram (κ := fun Y : Fin k → Space => pointVector Ψ Y)
      (K := fun p => pointKernel Δ p.1 p.2) (isOpen_pointSet k) hX (contDiffAt_pointKernel hc hX hX)
      fun a ha b hb => inner_pointVector hin hc hm hR ha hb
  let S : Submodule ℝ H := Submodule.span ℝ {v | ∃ (l : ℕ) (Y : Fin l → Space),
    Y ∈ pointSet l ∧ v = pointVector Ψ Y}
  have hS : S.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro v hv
    refine ext_pointVector hin hc hm hR fun l Y hY => ?_
    rw [inner_zero_left, real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hv _ (Submodule.subset_span ⟨l, Y, hY, rfl⟩)
  have hspan : ∀ v ∈ S, ∀ X ∈ pointSet k,
      ContDiffAt ℝ 1 (fun Y : Fin k → Space => ⟪v, pointVector Ψ Y⟫_ℝ) X := fun v hv => by
    refine Submodule.span_induction (p := fun v _ => ∀ X ∈ pointSet k,
      ContDiffAt ℝ 1 (fun Y : Fin k → Space => ⟪v, pointVector Ψ Y⟫_ℝ) X) ?_ ?_ ?_ ?_ hv
    · rintro - ⟨l, Z, hZ, rfl⟩ X hX
      have h1 : ContDiffAt ℝ 1 (fun Y : Fin k → Space => pointKernel Δ Z Y) X :=
        ContDiffAt.comp X (f := fun Y : Fin k → Space => (Z, Y))
          (g := fun p : (Fin l → Space) × (Fin k → Space) => pointKernel Δ p.1 p.2)
          ((contDiffAt_pointKernel hc hZ hX).of_le (by norm_num))
          (contDiffAt_const.prodMk contDiffAt_id)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_pointSet k).mem_nhds hX] with Y hY
      exact inner_pointVector hin hc hm hR hZ hY
    · intro X _
      simp only [inner_zero_left]
      exact contDiffAt_const
    · intro v w _ _ h1 h2 X hX
      simp only [inner_add_left]
      exact (h1 X hX).add (h2 X hX)
    · intro c v _ h1 X hX
      simp only [real_inner_smul_left]
      exact contDiffAt_const.mul (h1 X hX)
  have hmem : u ∈ closure (S : Set H) := by
    have h1 : u ∈ S.topologicalClosure := by
      rw [hS]
      exact Submodule.mem_top
    exact h1
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp hmem
  exact contDiffAt_inner_of_tendsto (κ := fun Y : Fin k → Space => pointVector Ψ Y) hL hlim
    (fun n => hspan (v n) (hv n)) X hX

end IsingMag
