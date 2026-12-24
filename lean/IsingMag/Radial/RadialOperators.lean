-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.SpinExpansion

/-!
# Scalings, spin reversal and rotations as operators of the radial space

The operators act on products of tests and on the vectors of points.  Energies, parity and rotation
invariance of a vector are eigenvalue equations for them.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

/-! ### Scalings of a realization -/

section Scale

variable {Δ : ℝ} {n : ℕ} {𝓗 : Type} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
  {Ψ : FieldPoly (Fin n) →ₗ[ℝ] 𝓗}

open Classical in
/-- The scaling by `s`. -/
noncomputable def scaleOp (Δ : ℝ) (Ψ : FieldPoly (Fin n) →ₗ[ℝ] 𝓗) (s : ℝ) : 𝓗 →L[ℝ] 𝓗 :=
  if h : ∃ T : 𝓗 →L[ℝ] 𝓗, ‖T‖ ≤ 1 ∧ (∀ v w, ⟪T v, w⟫_ℝ = ⟪v, T w⟫_ℝ) ∧
    ∀ U, InRegion unitBall U → T (Ψ U) = Ψ (mapTests (scaleTest Δ s) U) then h.choose else 0

theorem scaleOp_spec [CompleteSpace 𝓗] (hsc : ScalingContraction Δ) (hm : TestMaps Δ)
    (hR : IsRealization Δ n Ψ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ‖scaleOp Δ Ψ s‖ ≤ 1 ∧ (∀ v w, ⟪scaleOp Δ Ψ s v, w⟫_ℝ = ⟪v, scaleOp Δ Ψ s w⟫_ℝ) ∧
      ∀ U, InRegion unitBall U → scaleOp Δ Ψ s (Ψ U) = Ψ (mapTests (scaleTest Δ s) U) := by
  have h := hsc n s hs hs1 𝓗 Ψ hR (scaleTest Δ s) (isScalingMap_scaleTest hm hs)
  rw [scaleOp, dif_pos h]
  exact h.choose_spec

end Scale

/-- A test in the punctured ball as a test off the origin. -/
def ballOff (f : 𝓢(Space, ℝ)) (hf : BallTest f) : OffTest := ⟨f, hf.1, fun h => (hf.2 h).1 rfl⟩

theorem tsupport_ballOff {f : 𝓢(Space, ℝ)} (hf : BallTest f) :
    tsupport ((ballOff f hf).1 : Space → ℝ) ⊆ unitBall := fun _ hx => (hf.2 hx).2

theorem ballTest_of_subset (f : OffTest) (hf : tsupport (f.1 : Space → ℝ) ⊆ unitBall) :
    BallTest f.1 := ⟨f.2.1, fun x hx => ⟨fun h => f.2.2 (h ▸ hx), hf hx⟩⟩

section Setup

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

namespace RadialSetup

omit [CompleteSpace H] in
theorem vec_eq (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {k : ℕ} (f : Fin k → OffTest)
    (hf : ∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) :
    vec k (fun i => (f i).1) = Ψ (spinProduct f) :=
  (h.one_apply k f fun i => ballTest_of_subset _ (hf i)).symm

omit [CompleteSpace H] in
theorem vacuum_eq (h : RadialSetup Δ E vec Ψ Ψ₂ Q) : vacuum vec = Ψ 1 := by
  have h1 := h.vec_eq (Fin.elim0 : Fin 0 → OffTest) fun i => i.elim0
  rw [spinProduct, Fin.prod_univ_zero] at h1
  rw [← h1, vacuum]
  congr 1
  exact Subsingleton.elim _ _

theorem ext (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {x y : H}
    (hxy : ∀ (k : ℕ) (f : Fin k → OffTest), IsDisjointList f →
      ⟪x, Ψ (spinProduct f)⟫_ℝ = ⟪y, Ψ (spinProduct f)⟫_ℝ) : x = y :=
  ext_disjointList h.inputs h.correlations h.maps h.one fun k f hf => by
    rw [real_inner_comm, hxy k f hf, real_inner_comm]

/-! ### Scalings and energies -/

theorem scaleOp_product (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {k : ℕ}
    {f : Fin k → OffTest} (hf : ∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) :
    scaleOp Δ Ψ s (Ψ (spinProduct f)) = Ψ (spinProduct fun i => scaleTest Δ s (f i)) := by
  rw [(scaleOp_spec h.scaling h.maps h.one hs hs1).2.2 _ (inRegion_spinProduct hf),
    mapTests_spinProduct]

theorem scaleOp_symm (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (v w : H) :
    ⟪scaleOp Δ Ψ s v, w⟫_ℝ = ⟪v, scaleOp Δ Ψ s w⟫_ℝ :=
  (scaleOp_spec h.scaling h.maps h.one hs hs1).2.1 v w

omit [CompleteSpace H] in
theorem scaleTest_ball (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    {f : OffTest} (hf : tsupport (f.1 : Space → ℝ) ⊆ unitBall) :
    tsupport ((scaleTest Δ s f).1 : Space → ℝ) ⊆ unitBall := fun x hx => by
  have h1 : ‖s⁻¹ • x‖ < 1 := hf (mem_tsupport_scaleTest h.maps hs hx)
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs).le, inv_mul_lt_iff₀ hs, mul_one] at h1
  exact h1.trans_le hs1

theorem scaleOp_of_energy (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {l : ℝ} {u : H}
    (hu : HasEnergy Δ vec l u) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    scaleOp Δ Ψ s u = s ^ l • u := by
  refine h.ext fun k f hf => ?_
  rw [h.scaleOp_symm hs hs1, h.scaleOp_product hs hs1 hf.1, real_inner_smul_left,
    ← h.vec_eq f hf.1, ← h.vec_eq _ fun i => h.scaleTest_ball hs hs1 (hf.1 i)]
  exact hu s hs hs1 k _ _ (fun i => ballTest_of_subset _ (hf.1 i))
    fun i => isScalingMap_scaleTest h.maps hs (f i)

theorem energy_of_scaleOp (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {l : ℝ} {u : H}
    (hu : ∀ s : ℝ, 0 < s → s ≤ 1 → scaleOp Δ Ψ s u = s ^ l • u) : HasEnergy Δ vec l u := by
  intro s hs hs1 k f f' hf hff'
  have h1 : f' = fun i => (scaleTest Δ s (ballOff (f i) (hf i))).1 := by
    funext i
    ext x
    rw [hff' i x, scaleTest_apply h.maps hs]
    rfl
  have h2 : f = fun i => (ballOff (f i) (hf i)).1 := rfl
  rw [h1, h.vec_eq _ fun i => h.scaleTest_ball hs hs1 (tsupport_ballOff (hf i))]
  conv_rhs => rw [h2, h.vec_eq _ fun i => tsupport_ballOff (hf i)]
  rw [← h.scaleOp_product hs hs1 fun i => tsupport_ballOff (hf i), ← h.scaleOp_symm hs hs1,
    hu s hs hs1, real_inner_smul_left]

/-- Vectors of different energies are orthogonal. -/
theorem inner_eq_zero_of_energy (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {l l' : ℝ} (hl : l ≠ l') {u v : H}
    (hu : HasEnergy Δ vec l u) (hv : HasEnergy Δ vec l' v) : ⟪u, v⟫_ℝ = 0 := by
  have h1 := h.scaleOp_symm (s := 1 / 2) (by norm_num) (by norm_num) u v
  rw [h.scaleOp_of_energy hu (by norm_num) (by norm_num),
    h.scaleOp_of_energy hv (by norm_num) (by norm_num), real_inner_smul_left,
    real_inner_smul_right] at h1
  have h2 : ((1 / 2 : ℝ) ^ l - (1 / 2) ^ l') * ⟪u, v⟫_ℝ = 0 := by rw [sub_mul, h1, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · refine absurd ?_ hl
    have h4 := congrArg Real.log (sub_eq_zero.mp h3)
    rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at h4
    exact mul_right_cancel₀ (Real.log_neg (by norm_num) (by norm_num)).ne h4
  · exact h3

/-! ### Spin reversal -/

theorem fieldMean_neg (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (p : FieldPoly (Fin 1)) :
    fieldMean (mapTests (fun f => -f) p) = fieldMean p := by
  have h1 := spin_reversal h.inputs 0
  rw [neg_zero] at h1
  have hmeas : Measurable fun ω : TemperedField => fieldEval p fun _ : Fin 1 => ω :=
    (h.integrable 1 p).1.comp (measurable_pi_iff.mpr fun _ => measurable_id)
  rw [fieldMean_one_copy, fieldMean_one_copy, criticalFieldLaw]
  conv_rhs => rw [← h1]
  rw [integral_map (continuous_neg.measurable.aemeasurable) hmeas.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change fieldEval _ _ = fieldEval p fun _ => -ω
  rw [fieldEval_mapTests, fieldEval]
  congr 1
  congr 1
  funext x
  exact map_neg ω x.2.1

theorem exists_flipOp (h : RadialSetup Δ E vec Ψ Ψ₂ Q) : ∃ N : H →L[ℝ] H,
    (∀ U, InRegion unitBall U → N (Ψ U) = Ψ (mapTests (fun f => -f) U)) ∧
      ∀ x y, ⟪N x, N y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hneg : ∀ f : OffTest, tsupport ((-f).1 : Space → ℝ) = tsupport (f.1 : Space → ℝ) :=
    fun f => by
      have h1 : ((-f).1 : Space → ℝ) = -(f.1 : Space → ℝ) := rfl
      rw [h1, tsupport, Function.support_neg]
      rfl
  refine exists_isometry_of_testMap h.maps h.one (fun p hp => hp.map fun f hf => ?_) (fun f => ?_)
    h.fieldMean_neg
  · rw [hneg]
    exact hf
  · have h1 := invTest_smul h.maps (-1) f
    rwa [neg_one_smul, neg_one_smul] at h1

/-- The spin reversal. -/
noncomputable def flipOp (h : RadialSetup Δ E vec Ψ Ψ₂ Q) : H →L[ℝ] H := h.exists_flipOp.choose

theorem flipOp_apply (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {U : FieldPoly (Fin 1)}
    (hU : InRegion unitBall U) : h.flipOp (Ψ U) = Ψ (mapTests (fun f => -f) U) :=
  h.exists_flipOp.choose_spec.1 U hU

theorem flipOp_product (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {k : ℕ} {f : Fin k → OffTest}
    (hf : ∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) :
    h.flipOp (Ψ (spinProduct f)) = (-1 : ℝ) ^ k • Ψ (spinProduct f) := by
  rw [h.flipOp_apply (inRegion_spinProduct hf), mapTests_spinProduct, ← map_smul]
  have hneg : ∀ f : OffTest, tsupport (f.1 : Space → ℝ) ⊆ unitBall →
      tsupport ((-f).1 : Space → ℝ) ⊆ unitBall := fun f hf => by
    have h1 : ((-f).1 : Space → ℝ) = -(f.1 : Space → ℝ) := rfl
    rw [h1, tsupport, Function.support_neg]
    exact hf
  refine realization_congr h.maps h.one (inRegion_spinProduct fun i => hneg _ (hf i))
    ((inRegion_spinProduct hf).smul _) fun ω => ?_
  rw [fieldEval_smul, spinProduct, spinProduct, point_fieldEval_prod, point_fieldEval_prod]
  simp only [point_fieldEval_X]
  have h1 : ∀ i, ω 0 (-f i).1 = (-1) * ω 0 (f i).1 := fun i => by
    rw [neg_one_mul]
    exact map_neg (ω 0) (f i).1
  simp only [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem flipOp_flipOp (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (x : H) : h.flipOp (h.flipOp x) = x := by
  have h1 : h.flipOp ∘L h.flipOp = ContinuousLinearMap.id ℝ H :=
    clm_ext_disjointList h.inputs h.correlations h.maps h.one fun k f hf => by
      rw [ContinuousLinearMap.comp_apply, h.flipOp_product hf.1, map_smul, h.flipOp_product hf.1,
        smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
      rfl
  exact congrArg (fun A : H →L[ℝ] H => A x) h1

theorem flipOp_symm (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (x y : H) :
    ⟪h.flipOp x, y⟫_ℝ = ⟪x, h.flipOp y⟫_ℝ := by
  rw [← h.exists_flipOp.choose_spec.2 x (h.flipOp y)]
  change _ = ⟪h.flipOp x, h.flipOp (h.flipOp y)⟫_ℝ
  rw [h.flipOp_flipOp]

theorem flipOp_scaleOp (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (x : H) :
    h.flipOp (scaleOp Δ Ψ s x) = scaleOp Δ Ψ s (h.flipOp x) := by
  have h1 : h.flipOp ∘L scaleOp Δ Ψ s = scaleOp Δ Ψ s ∘L h.flipOp :=
    clm_ext_disjointList h.inputs h.correlations h.maps h.one fun k f hf => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h.flipOp_product hf.1,
        map_smul, h.scaleOp_product hs hs1 hf.1,
        h.flipOp_product fun i => h.scaleTest_ball hs hs1 (hf.1 i)]
  exact congrArg (fun A : H →L[ℝ] H => A x) h1

theorem spinOdd_iff (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {u : H} :
    IsSpinOdd vec u ↔ h.flipOp u = -u := by
  constructor
  · intro hu
    refine h.ext fun k f hf => ?_
    rw [h.flipOp_symm, h.flipOp_product hf.1, real_inner_smul_right, inner_neg_left]
    rcases Nat.even_or_odd k with hk | hk
    · have h1 := hu k (fun i => (f i).1) hk fun i => ballTest_of_subset _ (hf.1 i)
      rw [h.vec_eq f hf.1] at h1
      rw [h1, mul_zero, neg_zero]
    · rw [hk.neg_one_pow, neg_one_mul]
  · intro hu k f hk hf
    have h2 : f = fun i => (ballOff (f i) (hf i)).1 := rfl
    rw [h2, h.vec_eq _ fun i => tsupport_ballOff (hf i)]
    have h3 := h.flipOp_symm u (Ψ (spinProduct fun i => ballOff (f i) (hf i)))
    rw [hu, h.flipOp_product fun i => tsupport_ballOff (hf i), hk.neg_one_pow, one_smul,
      inner_neg_left] at h3
    linarith

theorem spinEven_iff (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {u : H} :
    IsSpinEven vec u ↔ h.flipOp u = u := by
  constructor
  · intro hu
    refine h.ext fun k f hf => ?_
    rw [h.flipOp_symm, h.flipOp_product hf.1, real_inner_smul_right]
    rcases Nat.even_or_odd k with hk | hk
    · rw [hk.neg_one_pow, one_mul]
    · have h1 := hu k (fun i => (f i).1) hk fun i => ballTest_of_subset _ (hf.1 i)
      rw [h.vec_eq f hf.1] at h1
      rw [h1, mul_zero]
  · intro hu k f hk hf
    have h2 : f = fun i => (ballOff (f i) (hf i)).1 := rfl
    rw [h2, h.vec_eq _ fun i => tsupport_ballOff (hf i)]
    have h3 := h.flipOp_symm u (Ψ (spinProduct fun i => ballOff (f i) (hf i)))
    rw [hu, h.flipOp_product fun i => tsupport_ballOff (hf i), hk.neg_one_pow, neg_one_smul,
      inner_neg_right] at h3
    linarith

/-! ### Rotations -/

theorem exists_rotOp (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (g : Space ≃ₗᵢ[ℝ] Space) : ∃ A : H →L[ℝ] H,
    (∀ U, InRegion unitBall U → A (Ψ U) = Ψ (mapTests (rotTest g) U)) ∧
      ∀ x y, ⟪A x, A y⟫_ℝ = ⟪x, y⟫_ℝ :=
  exists_isometry_of_testMap h.maps h.one (fun p hp => hp.rot h.maps fun x hx => by
      change ‖x‖ < 1
      rw [← g.norm_map]
      exact hx) (fun f => (rotTest_invTest h.maps g f).symm)
    fun p => (h.invariance 1 _ (Or.inr (Or.inr ⟨g, isRotationMap_rotTest h.maps g⟩)) p).1

/-- The composition of all tests with the rotation `g`. -/
noncomputable def rotOp (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (g : Space ≃ₗᵢ[ℝ] Space) : H →L[ℝ] H :=
  (h.exists_rotOp g).choose

theorem rotOp_apply (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (g : Space ≃ₗᵢ[ℝ] Space)
    {U : FieldPoly (Fin 1)} (hU : InRegion unitBall U) :
    h.rotOp g (Ψ U) = Ψ (mapTests (rotTest g) U) := (h.exists_rotOp g).choose_spec.1 U hU

theorem rotOp_product (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (g : Space ≃ₗᵢ[ℝ] Space) {k : ℕ}
    {f : Fin k → OffTest} (hf : ∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) :
    h.rotOp g (Ψ (spinProduct f)) = Ψ (spinProduct fun i => rotTest g (f i)) := by
  rw [h.rotOp_apply g (inRegion_spinProduct hf), mapTests_spinProduct]

omit [CompleteSpace H] in
theorem rotTest_ball (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (g : Space ≃ₗᵢ[ℝ] Space) {f : OffTest}
    (hf : tsupport (f.1 : Space → ℝ) ⊆ unitBall) :
    tsupport ((rotTest g f).1 : Space → ℝ) ⊆ unitBall := fun x hx => by
  have h1 : ‖g x‖ < 1 := hf (mem_tsupport_rotTest h.maps hx)
  rwa [g.norm_map] at h1

theorem rotOp_rotOp_symm (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (g : Space ≃ₗᵢ[ℝ] Space) (x : H) :
    h.rotOp g (h.rotOp g.symm x) = x := by
  have h1 : h.rotOp g ∘L h.rotOp g.symm = ContinuousLinearMap.id ℝ H :=
    clm_ext_disjointList h.inputs h.correlations h.maps h.one fun k f hf => by
      rw [ContinuousLinearMap.comp_apply, h.rotOp_product g.symm hf.1,
        h.rotOp_product g fun i => h.rotTest_ball g.symm (hf.1 i)]
      change Ψ (spinProduct _) = Ψ (spinProduct f)
      congr 2
      funext i
      refine offTest_ext fun x => ?_
      rw [rotTest_apply h.maps, rotTest_apply h.maps, g.symm_apply_apply]
  exact congrArg (fun A : H →L[ℝ] H => A x) h1

theorem rotOp_adjoint (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (g : Space ≃ₗᵢ[ℝ] Space) (x y : H) :
    ⟪h.rotOp g x, y⟫_ℝ = ⟪x, h.rotOp g.symm y⟫_ℝ := by
  rw [← (h.exists_rotOp g).choose_spec.2 x (h.rotOp g.symm y)]
  change _ = ⟪h.rotOp g x, h.rotOp g (h.rotOp g.symm y)⟫_ℝ
  rw [h.rotOp_rotOp_symm]

theorem rotOp_scaleOp (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (g : Space ≃ₗᵢ[ℝ] Space) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) (x : H) : h.rotOp g (scaleOp Δ Ψ s x) = scaleOp Δ Ψ s (h.rotOp g x) := by
  have h1 : h.rotOp g ∘L scaleOp Δ Ψ s = scaleOp Δ Ψ s ∘L h.rotOp g :=
    clm_ext_disjointList h.inputs h.correlations h.maps h.one fun k f hf => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h.rotOp_product g hf.1,
        h.scaleOp_product hs hs1 hf.1, h.scaleOp_product hs hs1 fun i => h.rotTest_ball g (hf.1 i),
        h.rotOp_product g fun i => h.scaleTest_ball hs hs1 (hf.1 i)]
      simp only [rotTest_scaleTest h.maps g hs]
  exact congrArg (fun A : H →L[ℝ] H => A x) h1

theorem rotOp_flipOp (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (g : Space ≃ₗᵢ[ℝ] Space) (x : H) :
    h.rotOp g (h.flipOp x) = h.flipOp (h.rotOp g x) := by
  have h1 : h.rotOp g ∘L h.flipOp = h.flipOp ∘L h.rotOp g :=
    clm_ext_disjointList h.inputs h.correlations h.maps h.one fun k f hf => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h.flipOp_product hf.1,
        map_smul, h.rotOp_product g hf.1, h.flipOp_product fun i => h.rotTest_ball g (hf.1 i)]
  exact congrArg (fun A : H →L[ℝ] H => A x) h1

theorem rotOp_of_invariant (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {v : H}
    (hv : IsProperRotationInvariant vec v) {g : Space ≃ₗᵢ[ℝ] Space}
    (hg : LinearMap.det (g.symm.toLinearEquiv : Space →ₗ[ℝ] Space) = 1) : h.rotOp g v = v := by
  refine h.ext fun k f hf => ?_
  rw [h.rotOp_adjoint, h.rotOp_product g.symm hf.1, ← h.vec_eq f hf.1,
    ← h.vec_eq _ fun i => h.rotTest_ball g.symm (hf.1 i)]
  exact hv g.symm hg k _ _ (fun i => ballTest_of_subset _ (hf.1 i))
    fun i x => rotTest_apply h.maps g.symm (f i) x

/-! ### Actions on the vectors of points -/

theorem scaleOp_pointVector (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {k : ℕ}
    {X : Fin k → Space} (hX : X ∈ pointSet k) :
    scaleOp Δ Ψ s (pointVector Ψ X) = (s ^ Δ) ^ k • pointVector Ψ fun i => s • X i := by
  have hX' : (fun i => s • X i) ∈ pointSet k := by
    refine ⟨fun i j hij => hX.1 (smul_right_injective _ hs.ne' hij), fun i =>
      ⟨smul_ne_zero hs.ne' (hX.2 i).1, ?_⟩⟩
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans_lt (hX.2 i).2
  rw [map_pointVector h.inputs h.correlations h.maps h.one (τ := scaleTest Δ s)
    (fun f hf => h.scaleOp_product hs hs1 hf) hX hX'
    ((concentrates_pointBumps hX).scale h.maps hs)]
  simp only [mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem flipOp_pointVector (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {k : ℕ} {X : Fin k → Space}
    (hX : X ∈ pointSet k) : h.flipOp (pointVector Ψ X) = (-1 : ℝ) ^ k • pointVector Ψ X := by
  have h1 := (h.flipOp.continuous.tendsto _).comp
    (tendsto_pointBumps h.inputs h.correlations h.maps h.one hX)
  refine tendsto_nhds_unique h1 (((tendsto_pointBumps h.inputs h.correlations h.maps h.one
    hX).const_smul ((-1 : ℝ) ^ k)).congr' ?_)
  filter_upwards [(concentrates_pointBumps hX).eventually_subset isOpen_puncturedBall hX.2] with n hn
  exact (h.flipOp_product fun i => (hn i).trans fun x hx => hx.2).symm

theorem rotOp_pointVector (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (g : Space ≃ₗᵢ[ℝ] Space) {k : ℕ}
    {X : Fin k → Space} (hX : X ∈ pointSet k) :
    h.rotOp g (pointVector Ψ X) = pointVector Ψ fun i => g.symm (X i) := by
  have hX' : (fun i => g.symm (X i)) ∈ pointSet k :=
    ⟨fun i j hij => hX.1 (g.symm.injective hij), fun i =>
      ⟨fun h0 => (hX.2 i).1 (g.symm.map_eq_zero_iff.mp h0), by
        rw [g.symm.norm_map]
        exact (hX.2 i).2⟩⟩
  rw [map_pointVector h.inputs h.correlations h.maps h.one (τ := rotTest g)
    (fun f hf => h.rotOp_product g hf) hX hX' ((concentrates_pointBumps hX).rot h.maps g),
    Finset.prod_const_one, one_smul]

end RadialSetup

end Setup

end IsingMag
