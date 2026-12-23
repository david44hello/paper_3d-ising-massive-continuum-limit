-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.OverlapInsertion

/-!
# Splitting an even number of overlaps

An even number of overlaps in disjoint balls, one of them much closer to the origin than the others, is
the product of the operator of the outer overlaps and the operator of the inner one.  So the
orthogonality of `w` and `v` under an even number of overlaps is a statement on the vector that one
overlap makes from `v`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

theorem tendsto_inner_comp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {A B : ℕ → F →L[ℝ] F} {A₀ B₀ : F →L[ℝ] F} (hA : Tendsto A atTop (𝓝 A₀)) (hB : Tendsto B atTop (𝓝 B₀))
    (x y : F) : Tendsto (fun k => ⟪x, (A k ∘L B k) y⟫_ℝ) atTop (𝓝 ⟪x, A₀ (B₀ y)⟫_ℝ) := by
  have h1 : Tendsto (fun k => A k ∘L B k) atTop (𝓝 (A₀ ∘L B₀)) :=
    ((ContinuousLinearMap.compL ℝ F F F).continuous₂.tendsto (A₀, B₀)).comp (hA.prodMk_nhds hB)
  exact tendsto_const_nhds.inner (((ContinuousLinearMap.apply ℝ F y).continuous.tendsto _).comp h1)

section Setup

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

namespace RadialSetup

omit [CompleteSpace H] in
theorem wedgeVacuum_eq (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (v : H) :
    wedgeVacuum vec v = pairVec v (Ψ 1) - pairVec (Ψ 1) v := by
  rw [wedgeVacuum, UniformSpace.Completion.coe_sub, h.vacuum_eq]
  rfl

/-- The overlap field scaled by `t`: the test is `t ^ (2 Δ - 3) φ (x / t)`. -/
noncomputable def scaleOverlap (Δ t : ℝ) (φ : OffTest) : OffTest := t ^ Δ • scaleTest Δ t φ

omit [CompleteSpace H] in
theorem scaleOverlap_apply (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {t : ℝ} (ht : 0 < t) (φ : OffTest)
    (x : Space) : (scaleOverlap Δ t φ).1 x = t ^ (2 * Δ - 3) * φ.1 (t⁻¹ • x) := by
  change t ^ Δ * (scaleTest Δ t φ).1 x = _
  rw [scaleTest_apply h.maps ht, ← mul_assoc, ← Real.rpow_add ht]
  congr 2
  ring

omit [CompleteSpace H] in
theorem tsupport_scaleOverlap (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {t r : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {φ : OffTest} {x₀ : Space} (hφ : tsupport (φ.1 : Space → ℝ) ⊆ Metric.ball x₀ r) :
    tsupport ((scaleOverlap Δ t φ).1 : Space → ℝ) ⊆ Metric.ball (t • x₀) r := fun x hx => by
  have h1 := hφ (mem_tsupport_scaleTest h.maps ht (tsupport_smul_subset _ _ hx))
  rw [Metric.mem_ball, dist_eq_norm] at h1 ⊢
  have h2 : x - t • x₀ = t • (t⁻¹ • x - x₀) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  rw [h2, norm_smul, Real.norm_of_nonneg ht.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans_lt h1

theorem inner_wedge_split (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {v w : H}
    (horth : OverlapOrthogonal Δ vec Ψ₂ Q v w) {M : ℕ} {y : Fin (2 * M + 1) → Space}
    {β : Fin (2 * M + 1) → OffTest} {x₀ : Space} {φ₀ : OffTest} {r t u a b a₀ b₀ a₁ b₁ : ℝ}
    (hr : 0 < r) (ht : 0 < t) (ht1 : t ≤ 1) (hu : 0 < u) (hua : u < a₀) (hab₀ : a₀ ≤ b₀) (hb₀ : b₀ < 1)
    (hφ₀ : tsupport (φ₀.1 : Space → ℝ) ⊆ Metric.ball x₀ r) (hx₀ : Metric.ball x₀ r ⊆ closedShell a₀ b₀)
    (hta : t < a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ < 1) (hy : ∀ j, Metric.ball (y j) r ⊆ closedShell a₁ b₁)
    (hβ : ∀ j, tsupport ((β j).1 : Space → ℝ) ⊆ Metric.ball (y j) r)
    (hd : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (y i) (2 * r)) (Metric.closedBall (y j) (2 * r)))
    (hd₀ : ∀ j, Disjoint (Metric.closedBall (t • x₀) (2 * r)) (Metric.closedBall (y j) (2 * r)))
    (hsa : t * u < a) (hab : a ≤ b) (hb : b < 1) (hxa : Metric.closedBall (t • x₀) r ⊆ closedShell a b)
    (hya : ∀ j, Metric.closedBall (y j) r ⊆ closedShell a b)
    {T₁ T₀ : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
    (hT₁ : IsMeanOperator Δ Ψ₂ t (fun ω => ∏ j, Q (β j) ω) T₁)
    (hT₀ : IsMeanOperator Δ Ψ₂ u (Q φ₀) T₀) :
    ⟪wedgeVacuum vec w, T₁ (T₀ (wedgeVacuum vec v))⟫_ℝ = 0 := by
  have hu1 : u ≤ 1 := (hua.trans_le (hab₀.trans hb₀.le)).le
  have hint : ∀ P : FieldPoly (Fin 2), Integrable (fieldEval P) (copiesLaw (Fin 2)) :=
    point_integrable_fieldEval h.integrable
  -- polynomials for the outer overlaps
  obtain ⟨hqint, hqapp⟩ := (h.overlap.separated (2 * M + 1) y r β hr hd hβ).1
  choose p₁ hp₁U hp₁lt using fun k : ℕ => hqapp (1 / ((k : ℝ) + 1)) (by positivity)
  have hp₁ : ∀ k, InRegion (closedShell a₁ b₁) (p₁ k) := fun k =>
    (hp₁U k).mono (iUnion_subset hy)
  have hlim₁ : Tendsto (fun k => ∫ ω, |∏ j, Q (β j) ω - fieldEval (p₁ k) ω| ∂copiesLaw (Fin 2)) atTop
      (𝓝 0) := squeeze_zero (fun k => integral_nonneg fun _ => abs_nonneg _) (fun k => (hp₁lt k).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨T₁', hT₁'lim, hT₁'⟩ := exists_meanOperator h.integrable h.mixing h.shell h.maps h.two ht hta
    hab₁ hb₁ hqint hp₁ hlim₁
  rw [← meanOperator_unique h.two hT₁' hT₁]
  -- polynomials for the inner overlap
  obtain ⟨p₀, hp₀, hsq₀⟩ := h.exists_pairSum_seq Metric.isOpen_ball hφ₀
  obtain ⟨T₀', hT₀'lim, hT₀'⟩ := h.exists_overlapOp_one hu hua hab₀ hb₀ Metric.isOpen_ball hx₀ hφ₀ hp₀
    hsq₀
  rw [← meanOperator_unique h.two hT₀' hT₀]
  have hp₀r : ∀ k, InRegion (closedShell a₀ b₀) (p₀ k) := fun k => (hp₀ k).inRegion.mono hx₀
  set φ₁ := scaleOverlap Δ t φ₀ with hφ₁
  let p₀' : ℕ → FieldPoly (Fin 2) := fun k => mapTests (scaleTest Δ t) (p₀ k)
  have hsq₀' : Tendsto (fun k => ∫ ω, (Q φ₁ ω - fieldEval (p₀' k) ω) ^ 2 ∂copiesLaw (Fin 2)) atTop
      (𝓝 0) := by
    refine hsq₀.congr fun k => ?_
    obtain ⟨N, c, f, g, -, hpk⟩ := hp₀ k
    exact (h.overlap.scaled t ht _ (isScalingMap_scaleTest h.maps ht) φ₀ φ₁
      (fun x => h.scaleOverlap_apply ht φ₀ x) (p₀ k)
      ⟨N, c, f, g, fun i => ⟨subset_univ _, subset_univ _⟩, hpk⟩).symm
  have hlim₀ : Tendsto (fun k => ∫ ω, |Q φ₁ ω - fieldEval (p₀' k) ω| ∂copiesLaw (Fin 2)) atTop (𝓝 0) :=
    tendsto_mean_of_meanSquare (fun k => h.memLp_overlap_sub φ₁ (p₀' k)) hsq₀'
  have hp₀in : ∀ k, InRegion {x | ‖x‖ ≤ t * b₀} (p₀' k) := fun k =>
    ((hp₀r k).scale_shell h.maps ht).mono fun x hx => hx.2
  -- products converge in mean
  have hb₀0 : 0 < b₀ := hu.trans (hua.trans_le hab₀)
  have htb : 0 < t * b₀ := mul_pos ht hb₀0
  have hκ : 1 < a₁ / (t * b₀) := (one_lt_div htb).mpr
    ((mul_lt_of_lt_one_right ht hb₀).trans hta)
  obtain ⟨C, hC0, hC⟩ := h.mixing 2 _ hκ
  have hmix : ∀ P R : FieldPoly (Fin 2), InRegion (closedShell a₁ b₁) P →
      InRegion {x | ‖x‖ ≤ t * b₀} R → absMean (P * R) ≤ C * absMean P * absMean R := fun P R hP hR => by
    have h1 := hC (t * b₀) R P htb hR (hP.mono fun x hx => by
      change a₁ / (t * b₀) * (t * b₀) ≤ ‖x‖
      rw [div_mul_cancel₀ _ htb.ne']
      exact hx.1)
    rw [mul_comm P R]
    linarith
  obtain ⟨-, hlimprod⟩ := tendsto_mul_in_mean (μ := copiesLaw (Fin 2))
    (f := fun ω => ∏ j, Q (β j) ω) (g := Q φ₁) (f' := fun k => fieldEval (p₁ k))
    (g' := fun k => fieldEval (p₀' k)) hC0.le (fun k => hint _) (fun k => hint _) hqint
    (h.integrable_overlap φ₁) hlim₁ hlim₀
    (fun k l => (hint (p₁ k * p₀' l)).congr (Eventually.of_forall fun ω => point_fieldEval_mul _ _ _))
    (fun k l => by
      have h1 := hmix (p₁ l - p₁ k) (p₀' l) ((hp₁ l).sub (hp₁ k)) (hp₀in l)
      rw [absMean_mul, absMean_eq, absMean_eq] at h1
      simpa only [point_fieldEval_sub] using h1)
    (fun k l => by
      have h1 := hmix (p₁ k) (p₀' l - p₀' k) (hp₁ k) ((hp₀in l).sub (hp₀in k))
      rw [absMean_mul, absMean_eq, absMean_eq] at h1
      simpa only [point_fieldEval_sub] using h1)
  -- the orthogonality for all overlaps together
  let X : Fin (2 * M + 1 + 1) → Space := Fin.cons (t • x₀) y
  let Φ : Fin (2 * M + 1 + 1) → OffTest := Fin.cons φ₁ β
  have hXd : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (X i) (2 * r)) (Metric.closedBall (X j) (2 * r)) :=
    fun i j => by
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases (fun hij => absurd rfl hij) (fun j _ => ?_) j
        simp only [X, Fin.cons_zero, Fin.cons_succ]
        exact hd₀ j
      · refine Fin.cases (fun _ => ?_) (fun j hij => ?_) j
        · simp only [X, Fin.cons_zero, Fin.cons_succ]
          exact (hd₀ i).symm
        · simp only [X, Fin.cons_succ]
          exact hd i j fun h0 => hij (by rw [h0])
  have hXa : ∀ j, Metric.closedBall (X j) r ⊆ closedShell a b := fun j => by
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [X, Fin.cons_zero]
      exact hxa
    · simp only [X, Fin.cons_succ]
      exact hya j
  have hφ₁s : tsupport (φ₁.1 : Space → ℝ) ⊆ Metric.ball (t • x₀) r := h.tsupport_scaleOverlap ht ht1 hφ₀
  have hΦ : ∀ j, tsupport ((Φ j).1 : Space → ℝ) ⊆ Metric.ball (X j) r := fun j => by
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [X, Φ, Fin.cons_zero]
      exact hφ₁s
    · simp only [X, Φ, Fin.cons_succ]
      exact hβ j
  let p : ℕ → FieldPoly (Fin 2) := fun k => p₁ k * p₀' k
  let T : ℕ → UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H) := fun k =>
    shellOp Δ Ψ₂ t (p₁ k) ∘L shellOp Δ Ψ₂ u (p₀ k)
  have hp₀s : ∀ k, InRegion (closedShell a b) (p₀' k) := fun k => by
    refine ((hp₀ k).inRegion.map (V := Metric.ball (t • x₀) r) fun f hf x hx => ?_).mono
      (Metric.ball_subset_closedBall.trans hxa)
    have h1 := hf (mem_tsupport_scaleTest h.maps ht hx)
    rw [Metric.mem_ball, dist_eq_norm] at h1 ⊢
    have h2 : x - t • x₀ = t • (t⁻¹ • x - x₀) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    rw [h2, norm_smul, Real.norm_of_nonneg ht.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans_lt h1
  have hfin := horth (M + 1) X r (t * u) a b Φ (scaleTest Δ (t * u)) hr (mul_pos ht hu) hsa hab hb
    (isScalingMap_scaleTest h.maps (mul_pos ht hu)) hXd hXa hΦ p T
    (fun k => ((hp₁U k).mono (iUnion_subset fun j => Metric.ball_subset_closedBall.trans (hya j))).mul
      (hp₀s k))
    (by
      refine hlimprod.congr fun k => integral_congr_ae (Eventually.of_forall fun ω => ?_)
      change |(∏ j, Q (β j) ω) * Q φ₁ ω - fieldEval (p₁ k) ω * fieldEval (p₀' k) ω|
        = |(∏ j : Fin (2 * M + 1 + 1), Q (Φ j) ω) - fieldEval (p₁ k * p₀' k) ω|
      have h1 : ∏ j : Fin (2 * M + 1 + 1), Q (Φ j) ω = Q φ₁ ω * ∏ j, Q (β j) ω :=
        Fin.prod_univ_succ fun j : Fin (2 * M + 1 + 1) => Q (Φ j) ω
      rw [h1, point_fieldEval_mul, mul_comm (Q φ₁ ω)])
    (fun k U hU => by
      have hU' := hU.scale_unitBall h.maps hu hu1
      have hZ := ((hp₀r k).mono (closedShell_subset_unitBall hb₀)).mul hU'
      change shellOp Δ Ψ₂ t (p₁ k) (shellOp Δ Ψ₂ u (p₀ k) (Ψ₂ U)) = _
      rw [shellOp_apply h.shell h.maps h.two hu hua hab₀ hb₀ (hp₀r k) hU,
        shellOp_apply h.shell h.maps h.two ht hta hab₁ hb₁ (hp₁ k) hZ,
        map_mul (mapTests (scaleTest Δ t)), mapTests_comp]
      simp only [scaleTest_scaleTest h.maps ht hu]
      rw [← mul_assoc])
  have hTlim : Tendsto (fun k => ⟪wedgeVacuum vec w, T k (wedgeVacuum vec v)⟫_ℝ) atTop
      (𝓝 ⟪wedgeVacuum vec w, T₁' (T₀' (wedgeVacuum vec v))⟫_ℝ) :=
    tendsto_inner_comp hT₁'lim hT₀'lim _ _
  exact tendsto_nhds_unique hTlim hfin

/-- The operator of outer overlaps at a smaller scale is the one at the larger scale after a scaling. -/
theorem meanOperator_scale (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {q : (Fin 2 → TemperedField) → ℝ}
    {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (htt : t ≤ t')
    {T : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
    (hT : IsMeanOperator Δ Ψ₂ t' q T) : IsMeanOperator Δ Ψ₂ t q (T ∘L scaleOp Δ Ψ₂ (t / t')) := by
  intro U V hU hV
  have h1 : 0 < t / t' := div_pos ht ht'
  have h2 : t / t' ≤ 1 := (div_le_one ht').mpr htt
  rw [ContinuousLinearMap.comp_apply, (scaleOp_spec h.scaling h.maps h.two h1 h2).2.2 V hV,
    hT U _ hU (hV.scale_unitBall h.maps h1 h2), mapTests_comp]
  simp only [scaleTest_scaleTest h.maps ht' h1, mul_div_cancel₀ t ht'.ne']

end RadialSetup

end Setup

end IsingMag
