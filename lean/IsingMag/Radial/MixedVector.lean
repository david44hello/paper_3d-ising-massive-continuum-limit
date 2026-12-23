-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.TwoCopies

/-!
# Overlaps as operators on two copies

The operator of a product of overlaps in disjoint balls of a shell, on products of smeared spins inside.
Its matrix elements are integrals over the positions of the overlaps of products of one matrix element
for each copy.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

/-- The lists of distinct points of the open shell `s < |y| < 1`. -/
def shellSet (s : ℝ) (m : ℕ) : Set (Fin m → Space) :=
  {Y | Function.Injective Y ∧ ∀ j, s < ‖Y j‖ ∧ ‖Y j‖ < 1}

theorem isOpen_shellSet (s : ℝ) (m : ℕ) : IsOpen (shellSet s m) := by
  have h : shellSet s m = {Y | Function.Injective Y}
      ∩ ⋂ j : Fin m, (fun Y : Fin m → Space => Y j) ⁻¹' {x | s < ‖x‖ ∧ ‖x‖ < 1} := by
    ext Y
    simp only [shellSet, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_preimage]
  rw [h]
  refine (isOpen_injective m).inter (isOpen_iInter_of_finite fun j =>
    IsOpen.preimage (continuous_apply j) ?_)
  exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The vector of spins at the points of `Y` and of the smeared spins with the scaled tests `a`. -/
noncomputable def mixedVec {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (Δ : ℝ)
    (Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H) (s : ℝ) {m k : ℕ} (a : Fin k → OffTest) (Y : Fin m → Space) : H :=
  ∫ A : Fin k → Space, (∏ i, (scaleTest Δ s (a i)).1 (A i)) • pointVector Ψ (Fin.append Y A)

section Setup

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

namespace RadialSetup

variable {s : ℝ}

omit [CompleteSpace H] in
theorem norm_lt_of_scaled (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) {f : OffTest}
    (hf : tsupport (f.1 : Space → ℝ) ⊆ unitBall) {x : Space}
    (hx : x ∈ tsupport ((scaleTest Δ s f).1 : Space → ℝ)) : ‖x‖ < s := by
  have h1 : ‖s⁻¹ • x‖ < 1 := hf (mem_tsupport_scaleTest h.maps hs hx)
  rwa [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs).le, inv_mul_lt_iff₀ hs, mul_one] at h1

omit [CompleteSpace H] in
theorem disjointList_scaled (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hs1 : s ≤ 1) {k : ℕ}
    {a : Fin k → OffTest} (ha : IsDisjointList a) : IsDisjointList fun i => scaleTest Δ s (a i) :=
  ⟨fun i => h.scaleTest_ball hs hs1 (ha.1 i), fun i j hij => Set.disjoint_left.mpr fun _ hx hx' =>
    Set.disjoint_left.mp (ha.2 i j hij) (mem_tsupport_scaleTest h.maps hs hx)
      (mem_tsupport_scaleTest h.maps hs hx')⟩

omit [CompleteSpace H] in
theorem append_mem_pointSet (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hs1 : s ≤ 1) {m k : ℕ}
    {a : Fin k → OffTest} (ha : IsDisjointList a) {Y : Fin m → Space} (hY : Y ∈ shellSet s m)
    {A : Fin k → Space} (hA : A ∈ supportBox fun i => scaleTest Δ s (a i)) :
    Fin.append Y A ∈ pointSet (m + k) := by
  have hA' := supportBox_subset (h.disjointList_scaled hs hs1 ha) hA
  have hlt : ∀ i, ‖A i‖ < s := fun i => h.norm_lt_of_scaled hs (ha.1 i) (hA i (mem_univ i))
  refine ⟨?_, fun i => ?_⟩
  · rw [Fin.append_injective_iff]
    exact ⟨hY.1, hA'.1, fun i j hij => absurd (hY.2 i).1 (not_lt.mpr (hij ▸ (hlt j).le))⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact ⟨norm_pos_iff.mp (hs.trans (hY.2 i).1), (hY.2 i).2⟩
    · rw [Fin.append_right]
      exact hA'.2 i

theorem continuousOn_mixed_integrand (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hs1 : s ≤ 1)
    {m k : ℕ} {a : Fin k → OffTest} (ha : IsDisjointList a) :
    ContinuousOn (fun p : (Fin m → Space) × (Fin k → Space) =>
      (∏ i, (scaleTest Δ s (a i)).1 (p.2 i)) • pointVector Ψ (Fin.append p.1 p.2))
      (shellSet s m ×ˢ univ) := by
  rintro ⟨Y, A⟩ ⟨hY, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hA : A ∈ supportBox fun i => scaleTest Δ s (a i)
  · have h1 := h.append_mem_pointSet hs hs1 ha hY hA
    refine ContinuousAt.smul ((continuous_prod_test _).comp continuous_snd).continuousAt ?_
    exact ContinuousAt.comp (f := fun p : (Fin m → Space) × (Fin k → Space) => Fin.append p.1 p.2)
      (g := fun X => pointVector Ψ X) (x := (Y, A))
      ((continuousOn_pointVector h.inputs h.correlations h.maps h.one (m + k)).continuousAt
        ((isOpen_pointSet _).mem_nhds h1)) (continuous_append m k).continuousAt
  · refine (continuousAt_const (y := (0 : H))).congr ?_
    have h1 := (isCompact_supportBox fun i => scaleTest Δ s (a i)).isClosed.isOpen_compl.mem_nhds hA
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds h1] with p hp
    rw [prod_eq_zero_of_notMem hp, zero_smul]

theorem continuousOn_mixedVec (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hs1 : s ≤ 1) {m k : ℕ}
    {a : Fin k → OffTest} (ha : IsDisjointList a) :
    ContinuousOn (mixedVec Δ Ψ s (m := m) a) (shellSet s m) :=
  continuousOn_integral_of_compact_support (isCompact_supportBox fun i => scaleTest Δ s (a i))
    (h.continuousOn_mixed_integrand hs hs1 ha) fun Y A _ hA => by
      change (∏ i, (scaleTest Δ s (a i)).1 (A i)) • _ = 0
      rw [prod_eq_zero_of_notMem hA, zero_smul]

theorem inner_mixedVec (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hs1 : s ≤ 1) {m k : ℕ}
    {a : Fin k → OffTest} (ha : IsDisjointList a) {Y : Fin m → Space} (hY : Y ∈ shellSet s m) (x : H) :
    ⟪x, mixedVec Δ Ψ s a Y⟫_ℝ = ∫ A : Fin k → Space, (∏ i, (scaleTest Δ s (a i)).1 (A i))
      * ⟪x, pointVector Ψ (Fin.append Y A)⟫_ℝ := by
  have hc : Continuous fun A : Fin k → Space =>
      (∏ i, (scaleTest Δ s (a i)).1 (A i)) • pointVector Ψ (Fin.append Y A) := by
    rw [← continuousOn_univ]
    exact (h.continuousOn_mixed_integrand hs hs1 ha).comp
      (continuous_const.prodMk continuous_id).continuousOn fun A _ => ⟨hY, mem_univ _⟩
  have hint : Integrable fun A : Fin k → Space =>
      (∏ i, (scaleTest Δ s (a i)).1 (A i)) • pointVector Ψ (Fin.append Y A) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.intro
      (isCompact_supportBox fun i => scaleTest Δ s (a i)) fun A hA => by
        rw [prod_eq_zero_of_notMem hA, zero_smul])
  rw [mixedVec, ← integral_inner hint]
  simp only [real_inner_smul_right]

theorem disjointList_append (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hs1 : s ≤ 1) {m k : ℕ}
    {a : Fin k → OffTest} (ha : IsDisjointList a) {f : Fin m → OffTest} (hf : IsDisjointList f)
    (hfs : ∀ j, ∀ x ∈ tsupport ((f j).1 : Space → ℝ), s < ‖x‖) :
    IsDisjointList (Fin.append f fun i => scaleTest Δ s (a i)) := by
  have h1 := h.disjointList_scaled hs hs1 ha
  have h2 : ∀ (j : Fin m) (i : Fin k), Disjoint (tsupport ((f j).1 : Space → ℝ))
      (tsupport ((scaleTest Δ s (a i)).1 : Space → ℝ)) := fun j i => Set.disjoint_left.mpr
    fun x hx hx' => absurd (hfs j x hx) (not_lt.mpr (h.norm_lt_of_scaled hs (ha.1 i) hx').le)
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact hf.1 i
    · rw [Fin.append_right]
      exact h1.1 i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · intro hij
        rw [Fin.append_left, Fin.append_left]
        exact hf.2 i j fun h0 => hij (by rw [h0])
      · intro _
        rw [Fin.append_left, Fin.append_right]
        exact h2 i j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · intro _
        rw [Fin.append_left, Fin.append_right]
        exact (h2 j i).symm
      · intro hij
        rw [Fin.append_right, Fin.append_right]
        exact h1.2 i j fun h0 => hij (by rw [h0])

/-- The vector of tests outside and scaled tests inside is an integral of mixed vectors. -/
theorem inner_spinProduct_mul (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hs1 : s ≤ 1) {m k : ℕ}
    {a : Fin k → OffTest} (ha : IsDisjointList a) {f : Fin m → OffTest} (hf : IsDisjointList f)
    (hfs : ∀ j, ∀ x ∈ tsupport ((f j).1 : Space → ℝ), s < ‖x‖) (x : H) :
    ⟪x, Ψ (spinProduct f * spinProduct fun i => scaleTest Δ s (a i))⟫_ℝ
      = ∫ Y : Fin m → Space, (∏ j, (f j).1 (Y j)) * ⟪x, mixedVec Δ Ψ s a Y⟫_ℝ := by
  have hd := h.disjointList_append hs hs1 ha hf hfs
  rw [← spinProduct_append, inner_spinProduct_eq_integral h.inputs h.correlations h.maps h.one x hd,
    integral_append]
  have hint := integrable_append.mpr (integrable_prod_smul (isOpen_pointSet _) (supportBox_subset hd)
    (continuousOn_inner_pointVector h.inputs h.correlations h.maps h.one x (m + k)))
  refine (integral_prod _ hint).trans (integral_congr_ae (Eventually.of_forall fun Y => ?_))
  change ∫ A : Fin k → Space, (∏ i, (Fin.append f (fun i => scaleTest Δ s (a i)) i).1
    (Fin.append Y A i)) * ⟪x, pointVector Ψ (Fin.append Y A)⟫_ℝ = _
  have h1 : ∀ A : Fin k → Space, (∏ i, (Fin.append f (fun i => scaleTest Δ s (a i)) i).1
      (Fin.append Y A i)) * ⟪x, pointVector Ψ (Fin.append Y A)⟫_ℝ
      = (∏ j, (f j).1 (Y j)) * ((∏ i, (scaleTest Δ s (a i)).1 (A i))
        * ⟪x, pointVector Ψ (Fin.append Y A)⟫_ℝ) := fun A => by
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    ring
  simp only [h1]
  rw [integral_const_mul]
  by_cases hY : Y ∈ supportBox f
  · rw [h.inner_mixedVec hs hs1 ha ⟨(supportBox_subset hf hY).1, fun j =>
      ⟨hfs j _ (hY j (mem_univ j)), ((supportBox_subset hf hY).2 j).2⟩⟩]
  · rw [prod_eq_zero_of_notMem hY, zero_mul, zero_mul]

/-- The density of an insertion between a polynomial outside and a product of tests inside. -/
theorem isInsertionDensity (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hs1 : s ≤ 1) {m k : ℕ}
    {a : Fin k → OffTest} (ha : IsDisjointList a) {x : Fin m → Space} {r : ℝ}
    (hd : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (x i) r) (Metric.closedBall (x j) r))
    (hx : ∀ j, Metric.closedBall (x j) r ⊆ {y | s < ‖y‖ ∧ ‖y‖ < 1}) {U : FieldPoly (Fin 1)}
    (hU : InRegion unitBall U) :
    IsInsertionDensity x r (mapTests (invTest Δ) U * mapTests (scaleTest Δ s) (spinProduct a))
      fun Y => ⟪Ψ U, mixedVec Δ Ψ s a Y⟫_ℝ := by
  have hsub : {X : Fin m → Space | ∀ j, X j ∈ Metric.closedBall (x j) r} ⊆ shellSet s m :=
    fun X hX => by
      refine ⟨fun i j hij => ?_, fun j => hx j (hX j)⟩
      by_contra hne
      exact Set.disjoint_left.mp (hd i j hne) (hX i) (hij ▸ hX j)
  refine ⟨(continuousOn_const.inner (h.continuousOn_mixedVec hs hs1 ha)).mono hsub, fun f hf => ?_⟩
  have hf' : ∀ j, tsupport ((f j).1 : Space → ℝ) ⊆ Metric.closedBall (x j) r := fun j =>
    (hf j).trans Metric.ball_subset_closedBall
  have hfd : IsDisjointList f := ⟨fun j y hy => (hx j (hf' j hy)).2, fun i j hij =>
    (hd i j hij).mono (hf' i) (hf' j)⟩
  rw [← h.inner_spinProduct_mul hs hs1 ha hfd (fun j y hy => (hx j (hf' j hy)).1), mapTests_spinProduct,
    inner_realization h.maps h.one hU ((inRegion_spinProduct hfd.1).mul
      (inRegion_spinProduct (h.disjointList_scaled hs hs1 ha).1))]
  congr 1
  change spinProduct f * _ = _
  ring

/-! ### Operators of overlaps -/

/-- An operator with given matrix elements is unique. -/
theorem meanOperator_unique {n : ℕ} {𝓗 : Type} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    {Φ : FieldPoly (Fin n) →ₗ[ℝ] 𝓗} (hR : IsRealization Δ n Φ) {q : (Fin n → TemperedField) → ℝ}
    {T T' : 𝓗 →L[ℝ] 𝓗} (hT : IsMeanOperator Δ Φ s q T) (hT' : IsMeanOperator Δ Φ s q T') : T = T' := by
  ext x
  exact eq_of_eq_realization hR T.continuous T'.continuous (fun V hV => ext_realization hR fun U hU =>
    (hT U V hU hV).trans (hT' U V hU hV).symm) x

/-- The matrix elements of a product of overlaps between products of vectors. -/
theorem inner_overlapOp (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) {a b : ℝ} (hsa : s < a)
    (hab : a ≤ b) (hb : b < 1) {m : ℕ} {x : Fin m → Space} {r : ℝ} (hr : 0 < r)
    (hd : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (x i) (2 * r)) (Metric.closedBall (x j) (2 * r)))
    (hx : ∀ j, Metric.closedBall (x j) (2 * r) ⊆ closedShell a b) {φ : Fin m → OffTest}
    (hφ : ∀ j, tsupport ((φ j).1 : Space → ℝ) ⊆ Metric.ball (x j) r)
    {T : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
    (hT : IsMeanOperator Δ Ψ₂ s (fun ω => ∏ j, Q (φ j) ω) T) {k k' : ℕ} {f : Fin k → OffTest}
    {f' : Fin k' → OffTest} (hf : IsDisjointList f) (hf' : IsDisjointList f') (x₁ x₂ : H) :
    ⟪pairVec x₁ x₂, T (pairVec (Ψ (spinProduct f)) (Ψ (spinProduct f')))⟫_ℝ
      = ∫ Y : Fin m → Space, (∏ j, (φ j).1 (Y j))
        * (⟪x₁, mixedVec Δ Ψ s f Y⟫_ℝ * ⟪x₂, mixedVec Δ Ψ s f' Y⟫_ℝ) := by
  have hs1 : s ≤ 1 := (hsa.trans_le (hab.trans hb.le)).le
  have hrr : ∀ j, Metric.closedBall (x j) r ⊆ Metric.closedBall (x j) (2 * r) := fun j =>
    Metric.closedBall_subset_closedBall (by linarith)
  have hdr : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (x i) r) (Metric.closedBall (x j) r) :=
    fun i j hij => (hd i j hij).mono (hrr i) (hrr j)
  have hxr : ∀ j, Metric.closedBall (x j) r ⊆ {y | s < ‖y‖ ∧ ‖y‖ < 1} := fun j y hy =>
    ⟨hsa.trans_le (hx j (hrr j hy)).1, (hx j (hrr j hy)).2.trans_lt hb⟩
  have hregion : ∀ {l : ℕ} {g : Fin l → OffTest} {U : FieldPoly (Fin 1)}, IsDisjointList g →
      InRegion unitBall U → InRegion {y | ∀ j, 2 * r ≤ dist y (x j)}
        (mapTests (invTest Δ) U * mapTests (scaleTest Δ s) (spinProduct g)) := fun {l g U} hg hU => by
    refine InRegion.mul (InRegion.mono ?_ (hU.inv_ball h.maps))
      (InRegion.mono ?_ ((inRegion_spinProduct hg.1).scale_ball h.maps hs))
    · intro y hy j
      by_contra hlt
      exact absurd (hx j (Metric.mem_closedBall.mpr (not_le.mp hlt).le)).2
        (not_le.mpr (hb.trans_le hy))
    · intro y hy j
      by_contra hlt
      exact absurd (hx j (Metric.mem_closedBall.mpr (not_le.mp hlt).le)).1
        (not_le.mpr ((show ‖y‖ ≤ s from hy).trans_lt hsa))
  have hbox : supportBox φ ⊆ shellSet s m := fun Y hY => by
    have h1 : ∀ j, Y j ∈ Metric.closedBall (x j) r := fun j =>
      Metric.ball_subset_closedBall (hφ j (hY j (mem_univ j)))
    refine ⟨fun i j hij => ?_, fun j => hxr j (h1 j)⟩
    by_contra hne
    exact Set.disjoint_left.mp (hdr i j hne) (h1 i) (hij ▸ h1 j)
  have hcm : ∀ {l : ℕ} {g : Fin l → OffTest}, IsDisjointList g →
      ContinuousOn (mixedVec Δ Ψ s (m := m) g) (shellSet s m) := fun hg =>
    h.continuousOn_mixedVec hs hs1 hg
  -- the formula on polynomials
  have hpoly : ∀ U₁ U₂ : FieldPoly (Fin 1), InRegion unitBall U₁ → InRegion unitBall U₂ →
      ⟪pairVec (Ψ U₁) (Ψ U₂), T (pairVec (Ψ (spinProduct f)) (Ψ (spinProduct f')))⟫_ℝ
        = ∫ Y : Fin m → Space, (∏ j, (φ j).1 (Y j))
          * (⟪Ψ U₁, mixedVec Δ Ψ s f Y⟫_ℝ * ⟪Ψ U₂, mixedVec Δ Ψ s f' Y⟫_ℝ) := fun U₁ U₂ h1 h2 => by
    rw [← h.pairVec_eq, ← h.pairVec_eq, hT _ _ ((h1.copyPoly 0).mul (h2.copyPoly 1))
      (((inRegion_spinProduct hf.1).copyPoly 0).mul ((inRegion_spinProduct hf'.1).copyPoly 1)),
      ← (h.overlap.separated m x r φ hr hd hφ).2 _ _ _ _ (hregion hf h1) (hregion hf' h2)
        (h.isInsertionDensity hs hs1 hf hdr hxr h1) (h.isInsertionDensity hs hs1 hf' hdr hxr h2)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change (∏ j, Q (φ j) ω) * _ = (∏ j, Q (φ j) ω) * _
    congr 1
    simp only [map_mul, mapTests_copyPoly, point_fieldEval_mul, fieldEval_copyPoly]
    ring
  -- extension to all vectors
  have hlin : ∀ (y : H) {l l' : ℕ} {g : Fin l → OffTest} {g' : Fin l' → OffTest}, IsDisjointList g →
      IsDisjointList g' → Continuous fun x : H => ∫ Y : Fin m → Space, (∏ j, (φ j).1 (Y j))
        * (⟪x, mixedVec Δ Ψ s g Y⟫_ℝ * ⟪y, mixedVec Δ Ψ s g' Y⟫_ℝ) := by
    intro y l l' g g' hg hg'
    have hint : Integrable fun Y : Fin m → Space => (∏ j, (φ j).1 (Y j))
        • (⟪y, mixedVec Δ Ψ s g' Y⟫_ℝ • mixedVec Δ Ψ s g Y) :=
      integrable_prod_smul (isOpen_shellSet s m) hbox
        ((continuousOn_const.inner (hcm hg')).smul (hcm hg))
    have h1 : (fun x : H => ∫ Y : Fin m → Space, (∏ j, (φ j).1 (Y j))
        * (⟪x, mixedVec Δ Ψ s g Y⟫_ℝ * ⟪y, mixedVec Δ Ψ s g' Y⟫_ℝ))
        = fun x => ⟪x, ∫ Y : Fin m → Space, (∏ j, (φ j).1 (Y j))
          • (⟪y, mixedVec Δ Ψ s g' Y⟫_ℝ • mixedVec Δ Ψ s g Y)⟫_ℝ := by
      funext x
      rw [← integral_inner hint]
      refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
      simp only [real_inner_smul_right]
      ring
    rw [h1]
    fun_prop
  have hpc : ∀ y, Continuous fun x : H => pairVec x y := fun y =>
    continuous_pairVec.comp (continuous_id.prodMk continuous_const)
  have hpc' : ∀ x, Continuous fun y : H => pairVec x y := fun x =>
    continuous_pairVec.comp (continuous_const.prodMk continuous_id)
  refine eq_of_eq_realization h.one
    (F := fun x₁ => ⟪pairVec x₁ x₂, T (pairVec (Ψ (spinProduct f)) (Ψ (spinProduct f')))⟫_ℝ)
    (G := fun x₁ => ∫ Y : Fin m → Space, (∏ j, (φ j).1 (Y j))
        * (⟪x₁, mixedVec Δ Ψ s f Y⟫_ℝ * ⟪x₂, mixedVec Δ Ψ s f' Y⟫_ℝ))
    ((hpc x₂).inner continuous_const) (hlin x₂ hf hf') (fun U₁ hU₁ => ?_) x₁
  refine eq_of_eq_realization h.one
    (F := fun x₂ => ⟪pairVec (Ψ U₁) x₂, T (pairVec (Ψ (spinProduct f)) (Ψ (spinProduct f')))⟫_ℝ)
    (G := fun x₂ => ∫ Y : Fin m → Space, (∏ j, (φ j).1 (Y j))
        * (⟪Ψ U₁, mixedVec Δ Ψ s f Y⟫_ℝ * ⟪x₂, mixedVec Δ Ψ s f' Y⟫_ℝ))
    ((hpc' _).inner continuous_const) ?_ (fun U₂ hU₂ => hpoly U₁ U₂ hU₁ hU₂) x₂
  have h1 := hlin (Ψ U₁) hf' hf
  refine h1.congr fun x => integral_congr_ae (Eventually.of_forall fun Y => ?_)
  change _ * (_ * _) = _ * (_ * _)
  ring

/-- Exchange of the two copies. -/
theorem inner_overlapOp_swap (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) {a b : ℝ} (hsa : s < a)
    (hab : a ≤ b) (hb : b < 1) {m : ℕ} {x : Fin m → Space} {r : ℝ} (hr : 0 < r)
    (hd : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (x i) (2 * r)) (Metric.closedBall (x j) (2 * r)))
    (hx : ∀ j, Metric.closedBall (x j) (2 * r) ⊆ closedShell a b) {φ : Fin m → OffTest}
    (hφ : ∀ j, tsupport ((φ j).1 : Space → ℝ) ⊆ Metric.ball (x j) r)
    {T : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
    (hT : IsMeanOperator Δ Ψ₂ s (fun ω => ∏ j, Q (φ j) ω) T) (x₁ x₂ y₁ y₂ : H) :
    ⟪pairVec x₁ x₂, T (pairVec y₁ y₂)⟫_ℝ = ⟪pairVec x₂ x₁, T (pairVec y₂ y₁)⟫_ℝ := by
  have h1 : ∀ (k k' : ℕ) (f : Fin k → OffTest) (f' : Fin k' → OffTest), IsDisjointList f →
      IsDisjointList f' → ⟪pairVec x₁ x₂, T (pairVec (Ψ (spinProduct f)) (Ψ (spinProduct f')))⟫_ℝ
        = ⟪pairVec x₂ x₁, T (pairVec (Ψ (spinProduct f')) (Ψ (spinProduct f)))⟫_ℝ :=
    fun k k' f f' hf hf' => by
      rw [h.inner_overlapOp hs hsa hab hb hr hd hx hφ hT hf hf',
        h.inner_overlapOp hs hsa hab hb hr hd hx hφ hT hf' hf]
      refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
      change _ * (_ * _) = _ * (_ * _)
      ring
  have h2 : ∀ (k : ℕ) (f : Fin k → OffTest), IsDisjointList f → ∀ y₂,
      ⟪pairVec x₁ x₂, T (pairVec (Ψ (spinProduct f)) y₂)⟫_ℝ
        = ⟪pairVec x₂ x₁, T (pairVec y₂ (Ψ (spinProduct f)))⟫_ℝ := fun k f hf y₂ => by
    have h3 : innerSL ℝ (pairVec x₁ x₂) ∘L T ∘L pairVecL (Ψ (spinProduct f))
        = innerSL ℝ (pairVec x₂ x₁) ∘L T ∘L pairVecL.flip (Ψ (spinProduct f)) :=
      clm_ext_disjointList h.inputs h.correlations h.maps h.one fun k' f' hf' => h1 k k' f f' hf hf'
    exact congrArg (fun A : H →L[ℝ] ℝ => A y₂) h3
  have h3 : innerSL ℝ (pairVec x₁ x₂) ∘L T ∘L pairVecL.flip y₂
      = innerSL ℝ (pairVec x₂ x₁) ∘L T ∘L pairVecL y₂ :=
    clm_ext_disjointList h.inputs h.correlations h.maps h.one fun k f hf => h2 k f hf y₂
  exact congrArg (fun A : H →L[ℝ] ℝ => A y₁) h3

end RadialSetup

end Setup

end IsingMag
