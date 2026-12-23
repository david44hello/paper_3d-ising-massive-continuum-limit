-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.SpinOne

/-!
# Insertion of a single spin into a rotation invariant vector

`shellOp Δ Ψ s (X (0, g))` multiplies by the smeared spin with the test `g` after the scaling by `s`.
Applied to a rotation invariant vector `v` of energy `E` with a pair coupling, its components along the
state `σ` of a single spin and along the first descendants `P_m` are explicit integrals, and for the
tests `x_m ρ(|x|)` it has no other odd component of an energy in `(Δ, Δ + 1]`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

/-- Differentiation under an integral over a compact set. -/
theorem hasDerivAt_integral_compact {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ] {K : Set Y}
    (hK : IsCompact K) {F F' : ℝ → Y → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hF : ContinuousOn (fun p : ℝ × Y => F p.1 p.2) (Metric.closedBall 0 δ ×ˢ K))
    (hF' : ContinuousOn (fun p : ℝ × Y => F' p.1 p.2) (Metric.closedBall 0 δ ×ˢ K))
    (h0 : ∀ t, |t| < δ → ∀ y, y ∉ K → F t y = 0) (h0' : ∀ t, |t| < δ → ∀ y, y ∉ K → F' t y = 0)
    (hd : ∀ t, |t| < δ → ∀ y ∈ K, HasDerivAt (fun t => F t y) (F' t y) t) :
    HasDerivAt (fun t => ∫ y, F t y ∂μ) (∫ y, F' 0 y ∂μ) 0 := by
  have habs : ∀ t ∈ Metric.ball (0 : ℝ) δ, |t| < δ := fun t ht => by
    rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  have hslice : ∀ {G : ℝ → Y → ℝ}, ContinuousOn (fun p : ℝ × Y => G p.1 p.2)
      (Metric.closedBall 0 δ ×ˢ K) → (∀ t, |t| < δ → ∀ y, y ∉ K → G t y = 0) →
        ∀ t, |t| < δ → Integrable (G t) μ := fun {G} hG hG0 t ht => by
    have h1 : ContinuousOn (G t) K := hG.comp (continuousOn_const.prodMk continuousOn_id) fun y hy =>
      ⟨by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact ht.le, hy⟩
    have h2 : IntegrableOn (G t) K μ := h1.integrableOn_compact hK
    rw [← integrable_indicator_iff hK.measurableSet] at h2
    refine h2.congr (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ K
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy, hG0 t ht y hy]
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) δ).prod hK).exists_bound_of_continuousOn hF'
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F') (x₀ := 0)
    (bound := K.indicator fun _ => C) (Metric.ball_mem_nhds 0 hδ) ?_ (hslice hF h0 0 (by rwa [abs_zero]))
    (hslice hF' h0' 0 (by rwa [abs_zero])).aestronglyMeasurable (Eventually.of_forall fun y t ht => ?_)
    ((integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_ne_top))
    (Eventually.of_forall fun y t ht => ?_)).2
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    exact (hslice hF h0 t (habs t ht)).aestronglyMeasurable
  · by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      exact hC (t, y) ⟨Metric.ball_subset_closedBall ht, hy⟩
    · rw [indicator_of_notMem hy, h0' t (habs t ht) y hy, norm_zero]
  · by_cases hy : y ∈ K
    · exact hd t (habs t ht) y hy
    · rw [h0' t (habs t ht) y hy]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
      exact h0 s (habs s hs) y hy

section Adjoint

variable {Δ : ℝ} {n : ℕ} {𝓗 : Type} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
  {Ψ : FieldPoly (Fin n) →ₗ[ℝ] 𝓗}

/-- The operator of a polynomial of a shell acts on the left vector as the inverted polynomial. -/
theorem inner_shellOp_adjoint (hsh : ShellOperators Δ) (hm : TestMaps Δ) (hinv : PolyInvariance Δ)
    (hR : IsRealization Δ n Ψ) {s a b : ℝ} (hs : 0 < s) (hsa : s < a) (hab : a ≤ b) (hb : b < 1)
    {Z U : FieldPoly (Fin n)} (hZ : InRegion (closedShell a b) Z) (hU : InRegion unitBall U) (x : 𝓗) :
    ⟪Ψ U, shellOp Δ Ψ s Z x⟫_ℝ
      = ⟪x, Ψ (mapTests (scaleTest Δ s) U * mapTests (scaleTest Δ s) (mapTests (invTest Δ) Z))⟫_ℝ := by
  have hs1 : s ≤ 1 := (hsa.trans_le (hab.trans hb.le)).le
  have ha : 0 < a := hs.trans hsa
  have hZ' : InRegion unitBall (mapTests (scaleTest Δ s) (mapTests (invTest Δ) Z)) := by
    refine InRegion.map (U := {x | ‖x‖ ≤ a⁻¹}) (fun f hf x hx => ?_) (hZ.map fun f hf x hx => ?_)
    · have h1 : ‖s⁻¹ • x‖ ≤ a⁻¹ := hf (mem_tsupport_scaleTest hm hs hx)
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs).le, inv_mul_le_iff₀ hs] at h1
      refine h1.trans_lt ?_
      rwa [← div_eq_mul_inv, div_lt_one ha]
    · obtain ⟨h0, h1⟩ := mem_tsupport_invTest hm hx
      have h2 := (hf h1).1
      rw [norm_invPoint] at h2
      change ‖x‖ ≤ a⁻¹
      exact (le_inv_comm₀ ha (norm_pos_iff.mpr h0)).mp h2
  refine eq_of_eq_realization hR (F := fun x => ⟪Ψ U, shellOp Δ Ψ s Z x⟫_ℝ)
    (G := fun x => ⟪x, Ψ (mapTests (scaleTest Δ s) U
      * mapTests (scaleTest Δ s) (mapTests (invTest Δ) Z))⟫_ℝ) (by fun_prop) (by fun_prop)
    (fun V hV => ?_) x
  change ⟪Ψ U, shellOp Δ Ψ s Z (Ψ V)⟫_ℝ = ⟪Ψ V, _⟫_ℝ
  rw [shellOp_apply hsh hm hR hs hsa hab hb hZ hV, inner_realization hm hR hU
    ((hZ.mono (closedShell_subset_unitBall hb)).mul (hV.scale_unitBall hm hs hs1)),
    inner_realization hm hR hV ((hU.scale_unitBall hm hs hs1).mul hZ'),
    ← (hinv n _ (Or.inl (isInversionMap_invTest hm)) _).1,
    ← (hinv n _ (Or.inr (Or.inl ⟨s, hs, isScalingMap_scaleTest hm hs⟩)) _).1]
  congr 1
  simp only [map_mul, mapTests_comp, invTest_invTest hm]
  have h1 : (fun f => scaleTest Δ s (invTest Δ (scaleTest Δ s f))) = invTest Δ := funext fun f => by
    rw [invTest_scaleTest hm hs, scaleTest_scaleTest hm hs (inv_pos.mpr hs), mul_inv_cancel₀ hs.ne',
      scaleTest_one hm]
  rw [h1]
  ring

end Adjoint

theorem spinProduct_one (g : OffTest) : spinProduct (fun _ : Fin 1 => g) = MvPolynomial.X (0, g) :=
  Fin.prod_univ_one _

/-- The test `x ↦ x_m ρ(x)`. -/
noncomputable def coordTest (m : Fin 3) (ρ : OffTest) : OffTest :=
  mulOff (fun x => x m) (EuclideanSpace.proj (𝕜 := ℝ) m).contDiff ρ

theorem coordTest_apply (m : Fin 3) (ρ : OffTest) (x : Space) : (coordTest m ρ).1 x = x m * ρ.1 x := rfl

theorem tsupport_coordTest (m : Fin 3) (ρ : OffTest) :
    tsupport ((coordTest m ρ).1 : Space → ℝ) ⊆ tsupport (ρ.1 : Space → ℝ) :=
  (tsupport_mulOff_subset _ ρ).trans inter_subset_right

section Setup

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

/-- Multiplication by the smeared spin with the test `g` after the scaling by `s`. -/
noncomputable def spinOp (Δ : ℝ) (Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H) (s : ℝ) (g : OffTest) : H →L[ℝ] H :=
  shellOp Δ Ψ s (MvPolynomial.X (0, g))

namespace RadialSetup

variable {s a b : ℝ}

theorem spinOp_apply (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hsa : s < a) (hab : a ≤ b)
    (hb : b < 1) {g : OffTest} (hg : tsupport (g.1 : Space → ℝ) ⊆ closedShell a b)
    {U : FieldPoly (Fin 1)} (hU : InRegion unitBall U) :
    spinOp Δ Ψ s g (Ψ U) = Ψ (MvPolynomial.X (0, g) * mapTests (scaleTest Δ s) U) :=
  shellOp_apply h.shell h.maps h.one hs hsa hab hb (InRegion.X hg) hU

theorem spinOp_add (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hsa : s < a) (hab : a ≤ b)
    (hb : b < 1) {f g : OffTest} (hf : tsupport (f.1 : Space → ℝ) ⊆ closedShell a b)
    (hg : tsupport (g.1 : Space → ℝ) ⊆ closedShell a b)
    (hfg : tsupport ((f + g).1 : Space → ℝ) ⊆ closedShell a b) :
    spinOp Δ Ψ s (f + g) = spinOp Δ Ψ s f + spinOp Δ Ψ s g := by
  rw [spinOp, spinOp, spinOp, ← shellOp_add h.shell h.maps h.one hs hsa hab hb (InRegion.X hf)
    (InRegion.X hg)]
  refine shellOp_congr h.shell h.maps h.one hs hsa hab hb (InRegion.X hfg)
    ((InRegion.X hf).add (InRegion.X hg)) fun ω => ?_
  rw [point_fieldEval_add, point_fieldEval_X, point_fieldEval_X, point_fieldEval_X]
  exact map_add (ω 0) f.1 g.1

theorem spinOp_smul (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hsa : s < a) (hab : a ≤ b)
    (hb : b < 1) {f : OffTest} (hf : tsupport (f.1 : Space → ℝ) ⊆ closedShell a b) (c : ℝ)
    (hcf : tsupport ((c • f).1 : Space → ℝ) ⊆ closedShell a b) :
    spinOp Δ Ψ s (c • f) = c • spinOp Δ Ψ s f := by
  rw [spinOp, spinOp, ← shellOp_smul h.shell h.maps h.one hs hsa hab hb (InRegion.X hf)]
  refine shellOp_congr h.shell h.maps h.one hs hsa hab hb (InRegion.X hcf)
    ((InRegion.X hf).smul c) fun ω => ?_
  rw [fieldEval_smul, point_fieldEval_X, point_fieldEval_X]
  exact map_smul (ω 0) c f.1

omit [CompleteSpace H] in
theorem isClosed_closedShell (a b : ℝ) : IsClosed (closedShell a b) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

theorem tsupport_sum_subset {ι : Type*} (S : Finset ι) (f : ι → OffTest) {C : Set Space}
    (hC : IsClosed C) (hf : ∀ i ∈ S, tsupport ((f i).1 : Space → ℝ) ⊆ C) :
    tsupport ((∑ i ∈ S, f i).1 : Space → ℝ) ⊆ C :=
  tsupport_subset_of_eq_zero hC fun x hx => by
    rw [offTest_sum, SchwartzMap.sum_apply]
    exact Finset.sum_eq_zero fun i hi => image_eq_zero_of_notMem_tsupport fun h => hx (hf i hi h)

theorem tsupport_smul_subset (c : ℝ) (f : OffTest) :
    tsupport ((c • f).1 : Space → ℝ) ⊆ tsupport (f.1 : Space → ℝ) :=
  tsupport_subset_of_eq_zero (isClosed_tsupport _) fun x hx => by
    change c * f.1 x = 0
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

theorem spinOp_sum (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hsa : s < a) (hab : a ≤ b)
    (hb : b < 1) {ι : Type*} (S : Finset ι) (f : ι → OffTest)
    (hf : ∀ i ∈ S, tsupport ((f i).1 : Space → ℝ) ⊆ closedShell a b) :
    spinOp Δ Ψ s (∑ i ∈ S, f i) = ∑ i ∈ S, spinOp Δ Ψ s (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h0 : tsupport ((0 : OffTest).1 : Space → ℝ) ⊆ closedShell a b := by
      have h1 : tsupport (((0 : OffTest).1 : 𝓢(Space, ℝ)) : Space → ℝ) = ∅ :=
        tsupport_eq_empty_iff.mpr rfl
      rw [h1]
      exact empty_subset _
    have h1 := h.spinOp_smul hs hsa hab hb h0 0 (by rw [zero_smul]; exact h0)
    rwa [zero_smul, zero_smul] at h1
  | insert i S hi ih =>
    have h1 := tsupport_sum_subset (insert i S) f (isClosed_closedShell a b) hf
    rw [Finset.sum_insert hi] at h1 ⊢
    rw [Finset.sum_insert hi, h.spinOp_add hs hsa hab hb (hf i (Finset.mem_insert_self i S))
      (tsupport_sum_subset S f (isClosed_closedShell a b) fun j hj =>
        hf j (Finset.mem_insert_of_mem hj)) h1,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- Spin reversal anticommutes with a spin. -/
theorem flipOp_spinOp (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hsa : s < a) (hab : a ≤ b)
    (hb : b < 1) {g : OffTest} (hg : tsupport (g.1 : Space → ℝ) ⊆ closedShell a b) (x : H) :
    h.flipOp (spinOp Δ Ψ s g x) = -spinOp Δ Ψ s g (h.flipOp x) := by
  have hs1 : s ≤ 1 := (hsa.trans_le (hab.trans hb.le)).le
  have hgb := hg.trans (closedShell_subset_unitBall (a := a) hb)
  have h1 : h.flipOp ∘L spinOp Δ Ψ s g = -(spinOp Δ Ψ s g ∘L h.flipOp) :=
    clm_ext_disjointList h.inputs h.correlations h.maps h.one fun k f hf => by
      have hfs : ∀ i, tsupport ((scaleTest Δ s (f i)).1 : Space → ℝ) ⊆ unitBall := fun i =>
        h.scaleTest_ball hs hs1 (hf.1 i)
      rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, h.flipOp_product hf.1, map_smul,
        h.spinOp_apply hs hsa hab hb hg (inRegion_spinProduct hf.1), mapTests_spinProduct]
      have h2 : MvPolynomial.X (0, g) * spinProduct (fun i => scaleTest Δ s (f i))
          = spinProduct (Fin.append (fun _ : Fin 1 => g) fun i => scaleTest Δ s (f i)) := by
        rw [spinProduct_append, spinProduct_one]
      rw [h2, h.flipOp_product fun i => ?_, pow_add, pow_one, neg_one_mul, neg_smul]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        exact hgb
      · rw [Fin.append_right]
        exact hfs i
  exact congrArg (fun A : H →L[ℝ] H => A x) h1

theorem rotOp_spinOp (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hsa : s < a) (hab : a ≤ b)
    (hb : b < 1) {g : OffTest} (hg : tsupport (g.1 : Space → ℝ) ⊆ closedShell a b)
    (τ : Space ≃ₗᵢ[ℝ] Space) (x : H) :
    h.rotOp τ (spinOp Δ Ψ s g x) = spinOp Δ Ψ s (rotTest τ g) (h.rotOp τ x) := by
  have hs1 : s ≤ 1 := (hsa.trans_le (hab.trans hb.le)).le
  have hg' : tsupport ((rotTest τ g).1 : Space → ℝ) ⊆ closedShell a b := fun y hy => by
    have h1 := hg (mem_tsupport_rotTest h.maps hy)
    change a ≤ ‖τ y‖ ∧ ‖τ y‖ ≤ b at h1
    rwa [τ.norm_map] at h1
  refine eq_of_eq_realization h.one (F := fun x => h.rotOp τ (spinOp Δ Ψ s g x))
    (G := fun x => spinOp Δ Ψ s (rotTest τ g) (h.rotOp τ x)) (by fun_prop) (by fun_prop)
    (fun U hU => ?_) x
  change h.rotOp τ (spinOp Δ Ψ s g (Ψ U)) = spinOp Δ Ψ s (rotTest τ g) (h.rotOp τ (Ψ U))
  have hUr : InRegion unitBall (mapTests (rotTest τ) U) := hU.rot h.maps fun y hy => by
    change ‖y‖ < 1
    rw [← τ.norm_map]
    exact hy
  rw [h.spinOp_apply hs hsa hab hb hg hU, h.rotOp_apply τ hU, h.spinOp_apply hs hsa hab hb hg' hUr,
    h.rotOp_apply τ ((InRegion.X (hg.trans (closedShell_subset_unitBall hb))).mul
      (hU.scale_unitBall h.maps hs hs1)), map_mul, mapTests_X, mapTests_comp, mapTests_comp]
  simp only [rotTest_scaleTest h.maps τ hs]

/-- For the tests `x_m ρ(|x|)` the insertion into a rotation invariant vector is orthogonal to the odd
vectors of an energy at most `Δ + 1` that are orthogonal to the first descendants of `σ`. -/
theorem inner_spinOp_coordTest_eq_zero (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hsa : s < a)
    (hab : a ≤ b) (hb : b < 1) {v : H} (hv : IsProperRotationInvariant vec v) {ρ : OffTest}
    (hρ : tsupport (ρ.1 : Space → ℝ) ⊆ closedShell a b) (hρr : ∀ x y : Space, ‖x‖ = ‖y‖ → ρ.1 x = ρ.1 y)
    {l : ℝ} (hl : l ≤ Δ + 1) {y : H} (hy : HasEnergy Δ vec l y) (hyo : IsSpinOdd vec y)
    (hyP : ∀ k, ⟪y, h.spinOne k⟫_ℝ = 0) (m : Fin 3) :
    ⟪y, spinOp Δ Ψ s (coordTest m ρ) v⟫_ℝ = 0 := by
  classical
  let 𝒱 : Submodule ℝ H :=
    { carrier := {y | (∀ t : ℝ, 0 < t → t ≤ 1 → scaleOp Δ Ψ t y = t ^ l • y) ∧ h.flipOp y = -y ∧
        ∀ k, ⟪y, h.spinOne k⟫_ℝ = 0}
      add_mem' := fun {x y} hx hy => ⟨fun t ht ht1 => by
          rw [map_add, hx.1 t ht ht1, hy.1 t ht ht1, smul_add], by
          rw [map_add, hx.2.1, hy.2.1, neg_add], fun k => by
          rw [inner_add_left, hx.2.2, hy.2.2, add_zero]⟩
      zero_mem' := ⟨fun t _ _ => by rw [map_zero, smul_zero], by rw [map_zero, neg_zero],
        fun k => inner_zero_left _⟩
      smul_mem' := fun c x hx => ⟨fun t ht ht1 => by
          rw [map_smul, hx.1 t ht ht1, smul_comm], by
          rw [map_smul, hx.2.1, smul_neg], fun k => by
          rw [real_inner_smul_left, hx.2.2, mul_zero]⟩ }
  have hclosed : IsClosed (𝒱 : Set H) := by
    have h1 : (𝒱 : Set H) = (⋂ (t : ℝ) (_ : 0 < t) (_ : t ≤ 1), {y | scaleOp Δ Ψ t y = t ^ l • y})
        ∩ ({y | h.flipOp y = -y} ∩ ⋂ k, {y | ⟪y, h.spinOne k⟫_ℝ = 0}) := by
      ext y
      simp only [mem_inter_iff, mem_iInter, mem_setOf_eq]
      exact Iff.rfl
    rw [h1]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq (scaleOp Δ Ψ t).continuous (continuous_const_smul _)
    · exact isClosed_eq h.flipOp.continuous continuous_neg
    · exact isClosed_iInter fun k => isClosed_eq (by fun_prop) continuous_const
  haveI : CompleteSpace 𝒱 := hclosed.completeSpace_coe
  have hcoord : ∀ m, tsupport ((coordTest m ρ).1 : Space → ℝ) ⊆ closedShell a b := fun m =>
    (tsupport_coordTest m ρ).trans hρ
  let u : Fin 3 → H := fun m => 𝒱.starProjection (spinOp Δ Ψ s (coordTest m ρ) v)
  have hu : ∀ m, u m ∈ 𝒱 := fun m => 𝒱.starProjection_apply_mem _
  have hproj : ∀ x, ∀ w ∈ 𝒱, ⟪𝒱.starProjection x, w⟫_ℝ = ⟪x, w⟫_ℝ := fun x w hw => by
    have h1 := 𝒱.starProjection_inner_eq_zero x w hw
    rw [inner_sub_left] at h1
    linarith
  -- rotations keep the subspace
  have hrot𝒱 : ∀ (τ : Space ≃ₗᵢ[ℝ] Space), ∀ w ∈ 𝒱, h.rotOp τ w ∈ 𝒱 := fun τ w hw => by
    refine ⟨fun t ht ht1 => ?_, ?_, fun k => ?_⟩
    · rw [← h.rotOp_scaleOp τ ht ht1, hw.1 t ht ht1, map_smul]
    · rw [← h.rotOp_flipOp, hw.2.1, map_neg]
    · rw [h.rotOp_adjoint, h.rotOp_spinOne, inner_sum]
      exact Finset.sum_eq_zero fun n _ => by rw [real_inner_smul_right, hw.2.2, mul_zero]
  have hrotu : ∀ (i j : Fin 3) (hij : i ≠ j) (t : ℝ) (m : Fin 3),
      h.rotOp (planeRotation hij t) (u m) = ∑ k, (planePoint i j t (axis k)) m • u k := by
    intro i j hij t m
    set τ := planeRotation hij t with hτ
    have hvτ : h.rotOp τ v = v := h.rotOp_of_invariant hv (by
      rw [hτ, planeRotation_symm]
      exact det_planeRotation hij (-t))
    have htest : rotTest τ (coordTest m ρ) = ∑ k, (planePoint i j t (axis k)) m • coordTest k ρ := by
      refine offTest_ext fun x => ?_
      rw [rotTest_apply h.maps, coordTest_apply, hρr (τ x) x (τ.norm_map x), offTest_sum,
        SchwartzMap.sum_apply]
      have h1 : (τ x) m = ∑ k, x k * (planePoint i j t (axis k)) m := by
        conv_lhs => rw [← sum_smul_axis x, map_sum]
        simp only [map_smul]
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        rfl
      rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      change _ = (planePoint i j t (axis k)) m * (x k * ρ.1 x)
      ring
    have h2 : h.rotOp τ (spinOp Δ Ψ s (coordTest m ρ) v)
        = ∑ k, (planePoint i j t (axis k)) m • spinOp Δ Ψ s (coordTest k ρ) v := by
      rw [h.rotOp_spinOp hs hsa hab hb (hcoord m), hvτ, htest, h.spinOp_sum hs hsa hab hb _ _
        fun k _ => (tsupport_smul_subset _ _).trans (hcoord k), ContinuousLinearMap.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h.spinOp_smul hs hsa hab hb (hcoord k) _ ((tsupport_smul_subset _ _).trans (hcoord k))]
      rfl
    have hmem2 : ∑ k, (planePoint i j t (axis k)) m • u k ∈ 𝒱 :=
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hu k)
    have hdiff : ∀ w ∈ 𝒱, ⟪h.rotOp τ (u m) - ∑ k, (planePoint i j t (axis k)) m • u k, w⟫_ℝ = 0 := by
      intro w hw
      have h3 : ⟪h.rotOp τ (u m), w⟫_ℝ = ⟪h.rotOp τ (spinOp Δ Ψ s (coordTest m ρ) v), w⟫_ℝ := by
        rw [h.rotOp_adjoint, h.rotOp_adjoint]
        exact hproj _ _ (hrot𝒱 τ.symm w hw)
      rw [inner_sub_left, h3, h2, sum_inner, sum_inner, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [real_inner_smul_left, real_inner_smul_left, hproj _ _ hw, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp
      (hdiff _ (Submodule.sub_mem _ (hrot𝒱 τ _ (hu m)) hmem2)))
  have hum : u m = 0 := h.spin_one hl (fun m => h.energy_of_scaleOp (hu m).1)
    (fun m => h.spinOdd_iff.mpr (hu m).2.1) (fun m k => (hu m).2.2 k) hrotu m
  have hy𝒱 : y ∈ 𝒱 := ⟨fun t ht ht1 => h.scaleOp_of_energy hy ht ht1, h.spinOdd_iff.mp hyo, hyP⟩
  rw [real_inner_comm, ← hproj _ y hy𝒱]
  change ⟪u m, y⟫_ℝ = 0
  rw [hum, inner_zero_left]

end RadialSetup

end Setup

end IsingMag
