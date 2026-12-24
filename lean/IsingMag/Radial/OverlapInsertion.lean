-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.MixedVector

/-!
# One overlap on a vector and the vacuum

The operator of one overlap applied to `v ⊗ Ω`.  Its matrix elements are those of a single spin inserted
into `v`, if the second factor on the left pairs with a single spin by an affine function.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

/-- On a probability space convergence in mean square implies convergence in mean. -/
theorem tendsto_mean_of_meanSquare {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : ∀ k, MemLp (f k) 2 μ)
    (h : Tendsto (fun k => ∫ ω, f k ω ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ ω, |f k ω| ∂μ) atTop (𝓝 0) := by
  have h1 := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h1
  refine squeeze_zero (fun k => integral_nonneg fun _ => abs_nonneg _) (fun k => ?_) h1
  rw [Function.comp_apply]
  refine Real.le_sqrt_of_sq_le ?_
  have h2 : MemLp (fun ω => |f k ω|) 2 μ := (hf k).abs
  have h3 := ProbabilityTheory.variance_nonneg (fun ω => |f k ω|) μ
  rw [ProbabilityTheory.variance_eq_sub h2] at h3
  have h4 : ∫ ω, ((fun ω => |f k ω|) ^ 2) ω ∂μ = ∫ ω, f k ω ^ 2 ∂μ :=
    integral_congr_ae (Eventually.of_forall fun ω => by
      change |f k ω| ^ 2 = _
      rw [sq_abs])
  rw [h4] at h3
  linarith

theorem IsPairSum.inRegion {U : Set Space} {p : FieldPoly (Fin 2)} (hp : IsPairSum U p) :
    InRegion U p := by
  obtain ⟨N, c, f, g, hfg, rfl⟩ := hp
  exact InRegion.sum fun i _ => (InRegion.C _).mul ((InRegion.X (hfg i).1).mul (InRegion.X (hfg i).2))

section Setup

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

namespace RadialSetup

variable {s a b : ℝ}

theorem memLp_overlap_sub (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (φ : OffTest) (p : FieldPoly (Fin 2)) :
    MemLp (fun ω => Q φ ω - fieldEval p ω) 2 (copiesLaw (Fin 2)) :=
  (h.overlap.memLp φ).sub ((h.integrable 2 p).2 2 (by simp))

/-- Sums of products of one spin of each copy that converge to an overlap. -/
theorem exists_pairSum_seq (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {φ : OffTest} {U : Set Space}
    (hU : IsOpen U) (hφ : tsupport (φ.1 : Space → ℝ) ⊆ U) : ∃ p : ℕ → FieldPoly (Fin 2),
      (∀ k, IsPairSum U (p k)) ∧
        Tendsto (fun k => ∫ ω, (Q φ ω - fieldEval (p k) ω) ^ 2 ∂copiesLaw (Fin 2)) atTop (𝓝 0) := by
  choose p hp hlt using fun k : ℕ =>
    h.overlap.approx φ U hU hφ (1 / ((k : ℝ) + 1)) (by positivity)
  exact ⟨p, hp, squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) (fun k => (hlt k).le)
    tendsto_one_div_add_atTop_nhds_zero_nat⟩

theorem integrable_overlap (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (φ : OffTest) :
    Integrable (Q φ) (copiesLaw (Fin 2)) := (h.overlap.memLp φ).integrable (by norm_num)

/-- The operator of one overlap, as a limit of operators of sums of products of single spins. -/
theorem exists_overlapOp_one (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hsa : s < a) (hab : a ≤ b)
    (hb : b < 1) {φ : OffTest} {U : Set Space} (hU : IsOpen U) (hUs : U ⊆ closedShell a b)
    (hφ : tsupport (φ.1 : Space → ℝ) ⊆ U) {p : ℕ → FieldPoly (Fin 2)} (hp : ∀ k, IsPairSum U (p k))
    (hlim : Tendsto (fun k => ∫ ω, (Q φ ω - fieldEval (p k) ω) ^ 2 ∂copiesLaw (Fin 2)) atTop (𝓝 0)) :
    ∃ T : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H),
      Tendsto (fun k => shellOp Δ Ψ₂ s (p k)) atTop (𝓝 T) ∧ IsMeanOperator Δ Ψ₂ s (Q φ) T :=
  exists_meanOperator h.integrable h.mixing h.shell h.maps h.two hs hsa hab hb (h.integrable_overlap φ)
    (fun k => (hp k).inRegion.mono hUs)
    (tendsto_mean_of_meanSquare (fun k => h.memLp_overlap_sub φ (p k)) hlim)

/-- A sum of products of single spins on `v ⊗ Ω`. -/
theorem shellOp_pairSum (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hsa : s < a) (hab : a ≤ b)
    (hb : b < 1) {N : ℕ} (c : Fin N → ℝ) (f g : Fin N → OffTest)
    (hfg : ∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ closedShell a b
      ∧ tsupport ((g i).1 : Space → ℝ) ⊆ closedShell a b) (v : H) :
    shellOp Δ Ψ₂ s (∑ i, MvPolynomial.C (c i) * (MvPolynomial.X (0, f i) * MvPolynomial.X (1, g i)))
      (pairVec v (Ψ 1)) = ∑ i, c i • pairVec (spinOp Δ Ψ s (f i) v)
        (Ψ (MvPolynomial.X (0, g i))) := by
  have hpc : ∀ y, Continuous fun x : H => pairVec x y := fun y =>
    continuous_pairVec.comp (continuous_id.prodMk continuous_const)
  have hF : Continuous fun v => shellOp Δ Ψ₂ s
      (∑ i, MvPolynomial.C (c i) * (MvPolynomial.X (0, f i) * MvPolynomial.X (1, g i)))
        (pairVec v (Ψ 1)) := by
    have h1 := hpc (Ψ 1)
    fun_prop
  have hG : Continuous fun v => ∑ i, c i • pairVec (spinOp Δ Ψ s (f i) v)
      (Ψ (MvPolynomial.X (0, g i))) := by
    refine continuous_finsetSum _ fun i _ => ?_
    have h1 : Continuous fun v => pairVec (spinOp Δ Ψ s (f i) v) (Ψ (MvPolynomial.X (0, g i))) :=
      (hpc _).comp (spinOp Δ Ψ s (f i)).continuous
    exact h1.const_smul (c i)
  refine eq_of_eq_realization h.one hF hG (fun V hV => ?_) v
  change shellOp Δ Ψ₂ s _ (pairVec (Ψ V) (Ψ 1)) = ∑ i, c i • pairVec (spinOp Δ Ψ s (f i) (Ψ V)) _
  rw [← h.pairVec_eq, copyPoly_one, mul_one, shellOp_apply h.shell h.maps h.two hs hsa hab hb
    (InRegion.sum fun i _ => (InRegion.C _).mul ((InRegion.X (hfg i).1).mul (InRegion.X (hfg i).2)))
    (hV.copyPoly 0), Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.spinOp_apply hs hsa hab hb (hfg i).1 hV, ← h.pairVec_eq, ← map_smul, mapTests_copyPoly,
    copyPoly_mul, copyPoly_X, copyPoly_X, MvPolynomial.smul_eq_C_mul]
  congr 1
  ring

/-- If `y` is orthogonal to all insertions into `v`, or `y'` to all single spins, the matrix element of
an overlap between `y ⊗ y'` and `v ⊗ Ω` vanishes. -/
theorem inner_overlap_vacuum_eq_zero (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hsa : s < a)
    (hab : a ≤ b) (hb : b < 1) {φ : OffTest} {U : Set Space} (hU : IsOpen U) (hUs : U ⊆ closedShell a b)
    (hφ : tsupport (φ.1 : Space → ℝ) ⊆ U)
    {T : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
    (hT : IsMeanOperator Δ Ψ₂ s (Q φ) T) {v y y' : H}
    (hy : (∀ f : OffTest, tsupport (f.1 : Space → ℝ) ⊆ closedShell a b → ⟪y, spinOp Δ Ψ s f v⟫_ℝ = 0) ∨
      ∀ g : OffTest, tsupport (g.1 : Space → ℝ) ⊆ closedShell a b →
        ⟪y', Ψ (MvPolynomial.X (0, g))⟫_ℝ = 0) :
    ⟪pairVec y y', T (pairVec v (Ψ 1))⟫_ℝ = 0 := by
  obtain ⟨p, hp, hlim⟩ := h.exists_pairSum_seq hU hφ
  obtain ⟨T', hT'lim, hT'⟩ := h.exists_overlapOp_one hs hsa hab hb hU hUs hφ hp hlim
  rw [meanOperator_unique h.two hT hT']
  have h1 : Tendsto (fun k => ⟪pairVec y y', shellOp Δ Ψ₂ s (p k) (pairVec v (Ψ 1))⟫_ℝ) atTop
      (𝓝 ⟪pairVec y y', T' (pairVec v (Ψ 1))⟫_ℝ) :=
    tendsto_const_nhds.inner (((ContinuousLinearMap.apply ℝ _ (pairVec v (Ψ 1))).continuous.tendsto
      T').comp hT'lim)
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k => ?_)
  obtain ⟨N, c, f, g, hfg, hpk⟩ := hp k
  rw [hpk, h.shellOp_pairSum hs hsa hab hb c f g
    fun i => ⟨(hfg i).1.trans hUs, (hfg i).2.trans hUs⟩, inner_sum]
  refine (Finset.sum_eq_zero fun i _ => ?_).symm
  rw [real_inner_smul_right, inner_pairVec]
  rcases hy with hy | hy
  · rw [hy _ ((hfg i).1.trans hUs), zero_mul, mul_zero]
  · rw [hy _ ((hfg i).2.trans hUs), mul_zero, mul_zero]

/-- A single operator as an operator of a product of one factor. -/
theorem meanOperator_fin_one {φ : Fin 1 → OffTest}
    {T : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
    (hT : IsMeanOperator Δ Ψ₂ s (Q (φ 0)) T) :
    IsMeanOperator Δ Ψ₂ s (fun ω => ∏ j, Q (φ j) ω) T := by
  have h1 : (fun ω => ∏ j, Q (φ j) ω) = Q (φ 0) := funext fun ω => Fin.prod_univ_one _
  rw [h1]
  exact hT

theorem mixedVec_nil (Y : Fin 1 → Space) :
    mixedVec Δ Ψ s (Fin.elim0 : Fin 0 → OffTest) Y = spinAt Ψ (Y 0) := by
  have h1 : ∀ A : Fin 0 → Space, (∏ i, (scaleTest Δ s ((Fin.elim0 : Fin 0 → OffTest) i)).1 (A i))
      • pointVector Ψ (Fin.append Y A) = spinAt Ψ (Y 0) := fun A => by
    rw [Fin.prod_univ_zero, one_smul, spinAt]
    refine congrArg (fun X : Fin 1 → Space => pointVector Ψ X) ?_
    have h2 : ∀ i : Fin (1 + 0), Fin.append Y A i = Y 0 := fun i =>
      Fin.addCases (motive := fun i : Fin (1 + 0) => Fin.append Y A i = Y 0)
        (fun i => by rw [Fin.append_left, Subsingleton.elim i 0]) (fun i => i.elim0) i
    exact funext h2
  rw [mixedVec]
  simp only [h1]
  rw [integral_const, Measure.volume_pi_eq_dirac (Fin.elim0 : Fin 0 → Space)]
  simp

/-- The matrix element of an overlap between `y ⊗ y'` and `v ⊗ Ω`, if `y'` pairs with a single spin by
an affine function. -/
theorem inner_overlap_vacuum (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hsa : s < a) (hab : a ≤ b)
    (hb : b < 1) {φ : OffTest} {x₀ : Space} {r : ℝ} (hr : 0 < r)
    (hx : Metric.closedBall x₀ (2 * r) ⊆ closedShell a b)
    (hφ : tsupport (φ.1 : Space → ℝ) ⊆ Metric.ball x₀ r)
    {T : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
    (hT : IsMeanOperator Δ Ψ₂ s (Q φ) T) {y y' : H} {α : ℝ} {β : Fin 3 → ℝ}
    (hy' : ∀ z : Space, z ≠ 0 → ‖z‖ < 1 → ⟪y', spinAt Ψ z⟫_ℝ = α + ∑ n, z n * β n) (v : H) :
    ⟪pairVec y y', T (pairVec v (Ψ 1))⟫_ℝ
      = α * ⟪y, spinOp Δ Ψ s φ v⟫_ℝ + ∑ n, β n * ⟪y, spinOp Δ Ψ s (coordTest n φ) v⟫_ℝ := by
  have hs1 : s ≤ 1 := (hsa.trans_le (hab.trans hb.le)).le
  have hball : Metric.ball x₀ r ⊆ Metric.closedBall x₀ (2 * r) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hφs : tsupport (φ.1 : Space → ℝ) ⊆ closedShell a b := (hφ.trans hball).trans hx
  have hcs : ∀ n, tsupport ((coordTest n φ).1 : Space → ℝ) ⊆ closedShell a b := fun n =>
    (tsupport_coordTest n φ).trans hφs
  have hnil : IsDisjointList (Fin.elim0 : Fin 0 → OffTest) := ⟨fun i => i.elim0, fun i => i.elim0⟩
  have hone : ∀ g : OffTest, tsupport (g.1 : Space → ℝ) ⊆ closedShell a b →
      IsDisjointList fun _ : Fin 1 => g := fun g hg =>
    ⟨fun _ => hg.trans (closedShell_subset_unitBall hb), fun i j hij =>
      absurd (Subsingleton.elim i j) hij⟩
  have hlin : innerSL ℝ (pairVec y y') ∘L T ∘L pairVecL.flip (Ψ 1)
      = α • (innerSL ℝ y ∘L spinOp Δ Ψ s φ)
        + ∑ n, β n • (innerSL ℝ y ∘L spinOp Δ Ψ s (coordTest n φ)) := by
    refine clm_ext_disjointList h.inputs h.correlations h.maps h.one fun k f hf => ?_
    have hins : ∀ g : OffTest, tsupport (g.1 : Space → ℝ) ⊆ closedShell a b →
        ⟪y, spinOp Δ Ψ s g (Ψ (spinProduct f))⟫_ℝ
          = ∫ Y : Fin 1 → Space, g.1 (Y 0) * ⟪y, mixedVec Δ Ψ s f Y⟫_ℝ := fun g hg => by
      have h1 := h.inner_spinProduct_mul hs hs1 hf (hone g hg)
        (fun _ x hx => hsa.trans_le (hg hx).1) y
      rw [h.spinOp_apply hs hsa hab hb hg (inRegion_spinProduct hf.1), mapTests_spinProduct,
        ← spinProduct_one, h1]
      simp only [Fin.prod_univ_one]
    have hint : ∀ g : OffTest, tsupport (g.1 : Space → ℝ) ⊆ closedShell a b →
        Integrable fun Y : Fin 1 → Space => g.1 (Y 0) * ⟪y, mixedVec Δ Ψ s f Y⟫_ℝ := fun g hg => by
      have h1 := integrable_prod_smul (f := fun _ : Fin 1 => g) (isOpen_shellSet s 1) (fun Y hY =>
        ⟨fun i j _ => Subsingleton.elim i j, fun j => ⟨hsa.trans_le (hg (hY j (mem_univ j))).1,
          (hg (hY j (mem_univ j))).2.trans_lt hb⟩⟩)
        (continuousOn_const.inner (h.continuousOn_mixedVec hs hs1 hf) :
          ContinuousOn (fun Y : Fin 1 → Space => ⟪y, mixedVec Δ Ψ s f Y⟫_ℝ) (shellSet s 1))
      simpa only [Fin.prod_univ_one, smul_eq_mul] using h1
    have h2 := h.inner_overlapOp hs hsa hab hb (x := fun _ : Fin 1 => x₀) hr
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => hx) (φ := fun _ => φ)
      (fun _ => hφ) (meanOperator_fin_one (φ := fun _ => φ) hT) hf hnil y y'
    have h3 : spinProduct (Fin.elim0 : Fin 0 → OffTest) = 1 := Fin.prod_univ_zero _
    rw [h3] at h2
    change ⟪pairVec y y', T (pairVec (Ψ (spinProduct f)) (Ψ 1))⟫_ℝ = _
    rw [h2, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply]
    change _ = α * ⟪y, spinOp Δ Ψ s φ (Ψ (spinProduct f))⟫_ℝ
      + ∑ n, β n * ⟪y, spinOp Δ Ψ s (coordTest n φ) (Ψ (spinProduct f))⟫_ℝ
    rw [hins φ hφs, ← integral_const_mul]
    simp only [hins _ (hcs _), ← integral_const_mul]
    rw [← integral_finset_sum _ fun n _ => (hint _ (hcs n)).const_mul (β n),
      ← integral_add ((hint φ hφs).const_mul α)
        (integrable_finset_sum _ fun n _ => (hint _ (hcs n)).const_mul (β n))]
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    change (∏ j : Fin 1, φ.1 (Y j)) * _ = α * (φ.1 (Y 0) * _)
      + ∑ n, β n * ((coordTest n φ).1 (Y 0) * ⟪y, mixedVec Δ Ψ s f Y⟫_ℝ)
    rw [Fin.prod_univ_one, mixedVec_nil]
    by_cases hY : Y 0 ∈ tsupport (φ.1 : Space → ℝ)
    · rw [hy' _ (fun h0 => φ.2.2 (h0 ▸ hY)) ((hφs hY).2.trans_lt hb)]
      simp only [coordTest_apply, Fin.sum_univ_three]
      ring
    · simp only [coordTest_apply, image_eq_zero_of_notMem_tsupport hY, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero]
  have h1 := congrArg (fun A : H →L[ℝ] ℝ => A v) hlin
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply] at h1
  exact h1

end RadialSetup

end Setup

end IsingMag
