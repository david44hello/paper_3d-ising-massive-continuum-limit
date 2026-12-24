-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.FilterSpectral
public import IsingMag.Radial.FilterTensor

/-!
# The first even energy in two copies

Scalings, sign changes and the exchange as operators on the radial space and on its tensor square.  On
the vectors of two copies that are even in each copy and antisymmetric, the least energy is the first
even energy `E`, its eigenvectors are `v ⊗ Ω - Ω ⊗ v` with `v` even of energy `E`, and long scalings
divided by `s ^ E` tend to the projection on them.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

namespace OverlapFilter

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

/-- The operators of the scalings, of the sign changes and of the exchange of the copies. -/
structure Ops (Δ : ℝ) (Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H)
    (Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)) where
  /-- The scaling by `s` in one copy. -/
  S₁ : ℝ → H →L[ℝ] H
  /-- The scaling by `s` in two copies. -/
  S₂ : ℝ → UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)
  /-- The sign change in one copy. -/
  F : H →L[ℝ] H
  /-- The sign change of one of the two copies. -/
  F₂ : Fin 2 → UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)
  /-- The exchange of the two copies. -/
  W : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)
  S₁_apply : ∀ s, 0 < s → s ≤ 1 → ∀ U, InRegion unitBall U →
    S₁ s (Ψ U) = Ψ (mapTests (scaleMap Δ s) U)
  S₁_symm : ∀ s, 0 < s → s ≤ 1 → ∀ x y, ⟪S₁ s x, y⟫_ℝ = ⟪x, S₁ s y⟫_ℝ
  S₂_apply : ∀ s, 0 < s → s ≤ 1 → ∀ U, InRegion unitBall U →
    S₂ s (Ψ₂ U) = Ψ₂ (mapTests (scaleMap Δ s) U)
  S₂_symm : ∀ s, 0 < s → s ≤ 1 → ∀ x y, ⟪S₂ s x, y⟫_ℝ = ⟪x, S₂ s y⟫_ℝ
  F_apply : ∀ U, InRegion unitBall U → F (Ψ U) = Ψ (flipMap univ U)
  F_inner : ∀ x y, ⟪F x, F y⟫_ℝ = ⟪x, y⟫_ℝ
  F₂_apply : ∀ i U, InRegion unitBall U → F₂ i (Ψ₂ U) = Ψ₂ (flipMap {i} U)
  F₂_inner : ∀ i x y, ⟪F₂ i x, F₂ i y⟫_ℝ = ⟪x, y⟫_ℝ
  W_apply : ∀ U, InRegion unitBall U → W (Ψ₂ U) = Ψ₂ (swapMap U)
  W_inner : ∀ x y, ⟪W x, W y⟫_ℝ = ⟪x, y⟫_ℝ

theorem exists_ops (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) : Nonempty (Ops Δ Ψ Ψ₂) := by
  have h1 (s : ℝ) : ∃ T : H →L[ℝ] H, 0 < s → s ≤ 1 → (∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) ∧
      ∀ U, InRegion unitBall U → T (Ψ U) = Ψ (mapTests (scaleMap Δ s) U) := by
    by_cases h : 0 < s ∧ s ≤ 1
    · obtain ⟨T, -, h1, h2⟩ := hS.scaling 1 s h.1 h.2 H Ψ hS.one _ (scaleMap_spec Δ h.1)
      exact ⟨T, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  have h2 (s : ℝ) : ∃ T : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ]
      UniformSpace.Completion (H ⊗[ℝ] H), 0 < s → s ≤ 1 → (∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) ∧
      ∀ U, InRegion unitBall U → T (Ψ₂ U) = Ψ₂ (mapTests (scaleMap Δ s) U) := by
    by_cases h : 0 < s ∧ s ≤ 1
    · obtain ⟨T, -, h1, h2⟩ := hS.scaling 2 s h.1 h.2 _ Ψ₂ hS.two _ (scaleMap_spec Δ h.1)
      exact ⟨T, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose S₁ hS₁ using h1
  choose S₂ hS₂ using h2
  obtain ⟨F, hF, hF'⟩ := exists_symm_operator hS.one (isSymm_flip hS.inputs univ)
  choose F₂ hF₂ hF₂' using fun i : Fin 2 =>
    exists_symm_operator hS.two (isSymm_flip hS.inputs {i})
  obtain ⟨W, hW, hW'⟩ := exists_symm_operator hS.two (isSymm_swap hS.inputs)
  exact ⟨⟨S₁, S₂, F, F₂, W, fun s h h' => (hS₁ s h h').2, fun s h h' => (hS₁ s h h').1,
    fun s h h' => (hS₂ s h h').2, fun s h h' => (hS₂ s h h').1, hF, hF', hF₂, hF₂', hW, hW'⟩⟩

variable (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) (o : Ops Δ Ψ Ψ₂)

include hS

theorem first_pos : 0 < E := hS.least.1.1

/-! ### One copy -/

omit hS [CompleteSpace H] in
theorem flipMap_flipMap {n : ℕ} (A : Set (Fin n)) (p : FieldPoly (Fin n)) :
    flipMap A (flipMap A p) = p := by
  unfold flipMap twist
  rw [MvPolynomial.rename_rename]
  refine Eq.trans ?_ (MvPolynomial.rename_id_apply p)
  congr 1
  congr 1
  funext x
  refine Prod.ext rfl ?_
  simp only [Function.comp_apply, id]
  by_cases h : x.1 ∈ A
  · rw [flipTest_mem h]
    exact Subtype.ext (neg_neg x.2.1)
  · rw [flipTest_notMem h]; rfl

theorem F_F (x : H) : o.F (o.F x) = x := by
  have h : o.F ∘L o.F = ContinuousLinearMap.id ℝ H := operator_ext hS.one fun U hU => by
    rw [ContinuousLinearMap.comp_apply, o.F_apply U hU,
      o.F_apply _ ((isSymm_flip hS.inputs univ).ball U hU), flipMap_flipMap]
    rfl
  exact congrArg (fun T : H →L[ℝ] H => T x) h

theorem F_symm (x y : H) : ⟪o.F x, y⟫_ℝ = ⟪x, o.F y⟫_ℝ := by
  rw [← o.F_inner x (o.F y), F_F hS]

theorem S₁_F {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (x : H) : o.S₁ s (o.F x) = o.F (o.S₁ s x) := by
  have h : o.S₁ s ∘L o.F = o.F ∘L o.S₁ s := operator_ext hS.one fun U hU => by
    have h1 := isSymm_flip hS.inputs (univ : Set (Fin 1))
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, o.F_apply U hU,
      o.S₁_apply s hs hs1 _ (h1.ball U hU), o.S₁_apply s hs hs1 U hU,
      o.F_apply _ (scale_ball hs hs1 hU), h1.scale s U hs]
  exact congrArg (fun T : H →L[ℝ] H => T x) h

theorem vec_scaled {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {k : ℕ} {f f' : Fin k → 𝓢(Space, ℝ)}
    (hf : ∀ i, BallTest (f i)) (h : ∀ i, IsScaled Δ s (f i) (f' i)) :
    vec k f' = o.S₁ s (vec k f) := by
  have hball : InRegion unitBall
      (∏ i, MvPolynomial.X (0, offTest (f i) (hf i)) : FieldPoly (Fin 1)) :=
    region_prod fun i _ => region_X ((ballTest_iff _).mp (hf i))
  have h1 (i : Fin k) : (scaleMap Δ s (offTest (f i) (hf i))).1 = f' i :=
    SchwartzMap.ext fun x => (scaleMap_spec Δ hs _ x).trans (h i x).symm
  have h2 (i : Fin k) : BallTest (scaleMap Δ s (offTest (f i) (hf i))).1 := by
    refine (ballTest_iff _).mpr ?_
    obtain ⟨a, b, ha, hab, hb, hab'⟩ := exists_closedShell (offTest (f i) (hf i))
      ((ballTest_iff _).mp (hf i))
    refine (tsupport_scaled_subset hs (scaleMap_spec Δ hs) _ hab').trans (shell_subset_ball ?_)
    nlinarith
  rw [vec_eq hS f hf, o.S₁_apply s hs hs1 _ hball, map_prod]
  have h3 := hS.one_apply k (fun i => scaleMap Δ s (offTest (f i) (hf i))) h2
  simp only [h1] at h3
  rw [← h3]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (MvPolynomial.rename_X (R := ℝ) (fun x : Fin 1 × OffTest => (x.1, scaleMap Δ s x.2))
    (0, offTest (f i) (hf i))).symm

theorem energy_iff {lam : ℝ} {v : H} :
    HasEnergy Δ vec lam v ↔ ∀ s, 0 < s → s ≤ 1 → o.S₁ s v = s ^ lam • v := by
  constructor
  · intro h s hs hs1
    refine eq_of_vec hS fun k f hf => ?_
    have h2 := vec_scaled hS o hs hs1 hf
      (f' := fun i => (scaleMap Δ s (offTest (f i) (hf i))).1) fun i => scaleMap_spec Δ hs _
    rw [o.S₁_symm s hs hs1, ← h2, real_inner_smul_left]
    exact h s hs hs1 k f _ hf fun i => scaleMap_spec Δ hs _
  · intro h s hs hs1 k f f' hf hff'
    rw [vec_scaled hS o hs hs1 hf hff', ← o.S₁_symm s hs hs1, h s hs hs1, real_inner_smul_left]

theorem F_vec {k : ℕ} {f : Fin k → 𝓢(Space, ℝ)} (hf : ∀ i, BallTest (f i)) :
    o.F (vec k f) = (-1 : ℝ) ^ k • vec k f := by
  have hball : InRegion unitBall
      (∏ i, MvPolynomial.X (0, offTest (f i) (hf i)) : FieldPoly (Fin 1)) :=
    region_prod fun i _ => region_X ((ballTest_iff _).mp (hf i))
  rw [vec_eq hS f hf, o.F_apply _ hball, ← map_smul]
  refine psi_congr hS.one ((isSymm_flip hS.inputs univ).ball _ hball)
    (by rw [← MvPolynomial.C_mul']; exact region_mul (region_C _) hball) fun ω => ?_
  rw [← MvPolynomial.C_mul', eval_mul, eval_C, eval_prod, map_prod, eval_prod]
  simp only [flipMap, twist, MvPolynomial.rename_X, eval_X, id]
  rw [flipTest_mem (mem_univ _)]
  simp only [negTest_apply, map_neg]
  rw [Finset.prod_neg]
  simp

theorem even_iff {v : H} : IsSpinEven vec v ↔ o.F v = v := by
  constructor
  · intro h
    refine eq_of_vec hS fun k f hf => ?_
    rw [F_symm hS, F_vec hS o hf, real_inner_smul_right]
    rcases Nat.even_or_odd k with hk | hk
    · rw [hk.neg_one_pow, one_mul]
    · rw [h k f hk hf, mul_zero]
  · intro h k f hk hf
    have h1 := F_symm hS o v (vec k f)
    rw [h, F_vec hS o hf, real_inner_smul_right, hk.neg_one_pow] at h1
    linarith

theorem energy_orthogonal {lam lam' : ℝ} {v w : H} (hv : HasEnergy Δ vec lam v)
    (hw : HasEnergy Δ vec lam' w) (h : lam ≠ lam') : ⟪v, w⟫_ℝ = 0 := by
  obtain ⟨o⟩ := exists_ops hS
  have hs : (0 : ℝ) < 1 / 2 := by norm_num
  have hs1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have h1 := o.S₁_symm (1 / 2) hs hs1 v w
  rw [(energy_iff hS o).mp hv _ hs hs1, (energy_iff hS o).mp hw _ hs hs1, real_inner_smul_left,
    real_inner_smul_right] at h1
  by_contra h2
  have h3 := mul_right_cancel₀ h2 h1
  exact h ((Real.strictAnti_rpow_of_base_lt_one hs (by norm_num)).injective h3)

theorem S₁_vacuum {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : o.S₁ s (vacuum vec) = vacuum vec := by
  rw [vacuum_eq hS, o.S₁_apply s hs hs1 _ region_one, map_one]

theorem F_vacuum : o.F (vacuum vec) = vacuum vec := by
  rw [vacuum_eq hS, o.F_apply _ region_one, map_one]

theorem energy_vacuum : HasEnergy Δ vec 0 (vacuum vec) := by
  obtain ⟨o⟩ := exists_ops hS
  refine (energy_iff hS o).mpr fun s hs hs1 => ?_
  rw [S₁_vacuum hS o hs hs1, Real.rpow_zero, one_smul]

/-- Even vectors of energy at most `E`: zero, a multiple of the vacuum, or of energy `E`. -/
theorem even_low {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ E) {v : H} (hv : HasEnergy Δ vec lam v)
    (he : IsSpinEven vec v) : v = 0 ∨ (lam = 0 ∧ ∃ c : ℝ, v = c • vacuum vec) ∨ lam = E := by
  by_cases h2 : v = 0
  · exact Or.inl h2
  rcases h0.eq_or_lt with h3 | h3
  · refine Or.inr (Or.inl ⟨h3.symm, ?_⟩)
    rcases hS.first.even lam v h2 hv he with h4 | h4
    · exact h4.2
    · have := hS.inputs.limit.lower
      linarith
  · exact Or.inr (Or.inr (le_antisymm h1 (hS.least.2 ⟨h3, v, h2, hv, he⟩)))

omit hS [CompleteSpace H] in
variable (Δ E vec) in
/-- The even vectors of the first even energy. -/
def firstSpace : Submodule ℝ H where
  carrier := {v | HasEnergy Δ vec E v ∧ IsSpinEven vec v}
  add_mem' := by
    rintro v w ⟨h1, h2⟩ ⟨h3, h4⟩
    constructor
    · intro s hs hs1 k f f' hf hff'
      rw [inner_add_left, inner_add_left, h1 s hs hs1 k f f' hf hff', h3 s hs hs1 k f f' hf hff']
      ring
    · intro k f hk hf
      rw [inner_add_left, h2 k f hk hf, h4 k f hk hf, add_zero]
  zero_mem' := ⟨fun s hs hs1 k f f' hf hff' => by simp, fun k f hk hf => by simp⟩
  smul_mem' := by
    rintro c v ⟨h1, h2⟩
    constructor
    · intro s hs hs1 k f f' hf hff'
      rw [real_inner_smul_left, real_inner_smul_left, h1 s hs hs1 k f f' hf hff']
      ring
    · intro k f hk hf
      rw [real_inner_smul_left, h2 k f hk hf, mul_zero]

theorem firstSpace_finite : FiniteDimensional ℝ (firstSpace Δ E vec) := by
  obtain ⟨J, e, lam, -, he, hfin⟩ := hS.discrete
  haveI : Finite {j | lam j ≤ E} := hfin E
  let L : firstSpace Δ E vec →ₗ[ℝ] ({j | lam j ≤ E} → ℝ) :=
    LinearMap.pi fun j => (innerSL ℝ (e j)).toLinearMap ∘ₗ (firstSpace Δ E vec).subtype
  refine Module.Finite.of_injective L ((injective_iff_map_eq_zero L).mpr fun v hv => ?_)
  refine Subtype.ext ?_
  have h1 (j : J) : ⟪e j, (v : H)⟫_ℝ = 0 := by
    by_cases h : lam j ≤ E
    · exact congrFun hv ⟨j, h⟩
    · exact energy_orthogonal hS (he j) v.2.1 (by linarith [not_le.mp h] : E < lam j).ne'
  have h2 := hasSum_sq e (v : H)
  simp only [h1] at h2
  have h3 : ‖(v : H)‖ ^ 2 = 0 := h2.unique (by
    simpa using (hasSum_zero : HasSum (fun _ : J => (0 : ℝ)) 0))
  simpa using h3

/-! ### Two copies -/

theorem F₂_F₂ (i : Fin 2) (x) : o.F₂ i (o.F₂ i x) = x := by
  have h : o.F₂ i ∘L o.F₂ i = ContinuousLinearMap.id ℝ _ := operator_ext hS.two fun U hU => by
    rw [ContinuousLinearMap.comp_apply, o.F₂_apply i U hU,
      o.F₂_apply i _ ((isSymm_flip hS.inputs {i}).ball U hU), flipMap_flipMap]
    rfl
  exact congrArg (fun T : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] _ => T x) h

theorem W_pair (v w : H) : o.W (pair v w) = pair w v := pair_swap hS o.W_apply v w

theorem F₂_pair_zero (v w : H) : o.F₂ 0 (pair v w) = pair (o.F v) w := by
  refine pair_operator hS (A := o.F) (B := ContinuousLinearMap.id ℝ H) (fun p q hp hq => ?_) v w
  rw [o.F₂_apply 0 _ (region_mul (region_embed 0 hp) (region_embed 1 hq)), map_mul,
    flipMap_embed_same, flipMap_embed_ne (by decide), two_embed hS, o.F_apply p hp]
  rfl

theorem F₂_pair_one (v w : H) : o.F₂ 1 (pair v w) = pair v (o.F w) := by
  refine pair_operator hS (A := ContinuousLinearMap.id ℝ H) (B := o.F) (fun p q hp hq => ?_) v w
  rw [o.F₂_apply 1 _ (region_mul (region_embed 0 hp) (region_embed 1 hq)), map_mul,
    flipMap_embed_same, flipMap_embed_ne (by decide), two_embed hS, o.F_apply q hq]
  rfl

theorem S₂_pair {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (v w : H) :
    o.S₂ s (pair v w) = pair (o.S₁ s v) (o.S₁ s w) := by
  refine pair_operator hS (fun p q hp hq => ?_) v w
  rw [o.S₂_apply s hs hs1 _ (region_mul (region_embed 0 hp) (region_embed 1 hq)), map_mul,
    mapTests_embed, mapTests_embed, two_embed hS, o.S₁_apply s hs hs1 p hp,
    o.S₁_apply s hs hs1 q hq]

omit hS [CompleteSpace H] in
/-- The vectors that are even in each copy and antisymmetric. -/
def antiSpace : Submodule ℝ (UniformSpace.Completion (H ⊗[ℝ] H)) where
  carrier := {u | o.F₂ 0 u = u ∧ o.F₂ 1 u = u ∧ o.W u = -u}
  add_mem' := by
    rintro u w ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    exact ⟨by rw [map_add, h1, h4], by rw [map_add, h2, h5], by rw [map_add, h3, h6, neg_add]⟩
  zero_mem' := ⟨map_zero _, map_zero _, by rw [map_zero, neg_zero]⟩
  smul_mem' := by
    rintro c u ⟨h1, h2, h3⟩
    exact ⟨by rw [map_smul, h1], by rw [map_smul, h2], by rw [map_smul, h3, smul_neg]⟩

omit hS [CompleteSpace H] in
variable (Δ E vec) in
/-- The isometry `v ↦ (v ⊗ Ω - Ω ⊗ v) / √2` on the even vectors of the first even energy. -/
noncomputable def iotaL : firstSpace Δ E vec →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H) where
  toFun v := (√2)⁻¹ • (pair (v : H) (vacuum vec) - pair (vacuum vec) (v : H))
  map_add' v w := by
    rw [← smul_add]
    congr 1
    rw [Submodule.coe_add, pair_add_left, pair_add_right]
    abel
  map_smul' c v := by
    rw [RingHom.id_apply, smul_comm c, Submodule.coe_smul, pair_smul_left, pair_smul_right,
      ← smul_sub]

theorem inner_iotaL (v w : firstSpace Δ E vec) :
    ⟪iotaL Δ E vec v, iotaL Δ E vec w⟫_ℝ = ⟪v, w⟫_ℝ := by
  have h1 : ⟪(v : H), vacuum vec⟫_ℝ = 0 :=
    energy_orthogonal hS v.2.1 (energy_vacuum hS) (first_pos hS).ne'
  have h2 : ⟪vacuum vec, (w : H)⟫_ℝ = 0 :=
    energy_orthogonal hS (energy_vacuum hS) w.2.1 (first_pos hS).ne
  change ⟪(√2)⁻¹ • (pair (v : H) (vacuum vec) - pair (vacuum vec) (v : H)),
    (√2)⁻¹ • (pair (w : H) (vacuum vec) - pair (vacuum vec) (w : H))⟫_ℝ = _
  rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_pair, inner_pair, inner_pair, inner_pair, h1, h2, inner_vacuum hS, Submodule.coe_inner]
  have h3 : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [← mul_assoc, h3]
  ring

omit [CompleteSpace H] in
/-- The isometry as a bounded operator. -/
theorem norm_iotaL [CompleteSpace H] (v : firstSpace Δ E vec) : ‖iotaL Δ E vec v‖ = ‖v‖ := by
  have h := inner_iotaL hS v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem iotaL_mem (v : firstSpace Δ E vec) : iotaL Δ E vec v ∈ antiSpace o := by
  have h1 : o.F (v : H) = v := (even_iff hS o).mp v.2.2
  refine ⟨?_, ?_, ?_⟩
  · change o.F₂ 0 ((√2)⁻¹ • (pair (v : H) (vacuum vec) - pair (vacuum vec) (v : H)))
      = (√2)⁻¹ • (pair (v : H) (vacuum vec) - pair (vacuum vec) (v : H))
    rw [map_smul, map_sub, F₂_pair_zero hS, F₂_pair_zero hS, h1, F_vacuum hS]
  · change o.F₂ 1 ((√2)⁻¹ • (pair (v : H) (vacuum vec) - pair (vacuum vec) (v : H)))
      = (√2)⁻¹ • (pair (v : H) (vacuum vec) - pair (vacuum vec) (v : H))
    rw [map_smul, map_sub, F₂_pair_one hS, F₂_pair_one hS, h1, F_vacuum hS]
  · change o.W ((√2)⁻¹ • (pair (v : H) (vacuum vec) - pair (vacuum vec) (v : H)))
      = -((√2)⁻¹ • (pair (v : H) (vacuum vec) - pair (vacuum vec) (v : H)))
    rw [map_smul, map_sub, W_pair hS, W_pair hS, ← smul_neg, neg_sub]

theorem S₂_iotaL {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (v : firstSpace Δ E vec) :
    o.S₂ s (iotaL Δ E vec v) = s ^ E • iotaL Δ E vec v := by
  change o.S₂ s ((√2)⁻¹ • (pair (v : H) (vacuum vec) - pair (vacuum vec) (v : H)))
    = s ^ E • ((√2)⁻¹ • (pair (v : H) (vacuum vec) - pair (vacuum vec) (v : H)))
  rw [map_smul, map_sub, S₂_pair hS o hs hs1, S₂_pair hS o hs hs1, S₁_vacuum hS o hs hs1,
    (energy_iff hS o).mp v.2.1 s hs hs1, pair_smul_left, pair_smul_right, ← smul_sub, smul_comm]

/-- The components of an antisymmetric vector, even in each copy, at low energies. -/
theorem anti_component {u : UniformSpace.Completion (H ⊗[ℝ] H)} (hu : u ∈ antiSpace o)
    {lam lam' : ℝ} (h0 : 0 ≤ lam) (h0' : 0 ≤ lam') {v w : H} (hv : HasEnergy Δ vec lam v)
    (hw : HasEnergy Δ vec lam' w) (hle : lam + lam' ≤ E)
    (h : lam + lam' < E ∨ ∀ x : firstSpace Δ E vec, ⟪iotaL Δ E vec x, u⟫_ℝ = 0) :
    ⟪pair v w, u⟫_ℝ = 0 := by
  obtain ⟨hu0, hu1, huW⟩ := hu
  have hE := first_pos hS
  have hpart {lam : ℝ} {v : H} (hv : HasEnergy Δ vec lam v) :
      HasEnergy Δ vec lam ((1 / 2 : ℝ) • (v + o.F v)) ∧
        IsSpinEven vec ((1 / 2 : ℝ) • (v + o.F v)) := by
    constructor
    · refine (energy_iff hS o).mpr fun s hs hs1 => ?_
      rw [map_smul, map_add, S₁_F hS o hs hs1, (energy_iff hS o).mp hv s hs hs1, map_smul,
        ← smul_add, smul_comm]
    · refine (even_iff hS o).mpr ?_
      rw [map_smul, map_add, F_F hS, add_comm]
  set v' := (1 / 2 : ℝ) • (v + o.F v) with hv'
  set w' := (1 / 2 : ℝ) • (w + o.F w) with hw'
  have hv1 : HasEnergy Δ vec lam v' ∧ IsSpinEven vec v' := hpart hv
  have hw1 : HasEnergy Δ vec lam' w' ∧ IsSpinEven vec w' := hpart hw
  have hswap (x y : H) : ⟪pair x y, u⟫_ℝ = -⟪pair y x, u⟫_ℝ := by
    rw [← o.W_inner (pair x y) u, W_pair hS, huW, inner_neg_right]
  have h1 : ⟪pair v w, u⟫_ℝ = ⟪pair v' w', u⟫_ℝ := by
    have h2 (x y : H) : ⟪pair (o.F x) y, u⟫_ℝ = ⟪pair x y, u⟫_ℝ := by
      rw [← F₂_pair_zero hS]
      conv_lhs => rw [← hu0]
      exact o.F₂_inner 0 _ _
    have h3 (x y : H) : ⟪pair x (o.F y), u⟫_ℝ = ⟪pair x y, u⟫_ℝ := by
      rw [← F₂_pair_one hS]
      conv_lhs => rw [← hu1]
      exact o.F₂_inner 1 _ _
    rw [hv', hw', pair_smul_left, pair_smul_right, pair_add_left, pair_add_right, pair_add_right,
      real_inner_smul_left, real_inner_smul_left, inner_add_left, inner_add_left, inner_add_left,
      h2, h2, h3]
    ring
  rw [h1]
  rcases even_low hS h0 (by linarith) hv1.1 hv1.2 with h2 | ⟨h2, c, h3⟩ | h2
  · rw [h2, pair_zero_left, inner_zero_left]
  · rcases even_low hS h0' (by linarith) hw1.1 hw1.2 with h4 | ⟨h4, d, h5⟩ | h4
    · rw [h4, pair_zero_right, inner_zero_left]
    · have h6 : ⟪pair (vacuum vec) (vacuum vec), u⟫_ℝ = 0 := by
        have h7 := hswap (vacuum vec) (vacuum vec)
        linarith
      rw [h3, h5, pair_smul_left, pair_smul_right, real_inner_smul_left, real_inner_smul_left, h6,
        mul_zero, mul_zero]
    · have h5 := (h.resolve_left (by rw [h2, h4, zero_add]; exact lt_irrefl E))
        ⟨w', by rw [← h4]; exact hw1⟩
      change ⟪(√2)⁻¹ • (pair w' (vacuum vec) - pair (vacuum vec) w'), u⟫_ℝ = 0 at h5
      rw [real_inner_smul_left, inner_sub_left, hswap w' (vacuum vec)] at h5
      have h6 : (√2)⁻¹ ≠ 0 := by positivity
      have h7 := (mul_eq_zero.mp h5).resolve_left h6
      rw [h3, pair_smul_left, real_inner_smul_left]
      have h8 : ⟪pair (vacuum vec) w', u⟫_ℝ = 0 := by linarith
      rw [h8, mul_zero]
  · have h3 : lam' = 0 := le_antisymm (by linarith) h0'
    rcases even_low hS h0' (by linarith) hw1.1 hw1.2 with h4 | ⟨h4, d, h5⟩ | h4
    · rw [h4, pair_zero_right, inner_zero_left]
    · have h6 := (h.resolve_left (by rw [h2, h3, add_zero]; exact lt_irrefl E))
        ⟨v', by rw [← h2]; exact hv1⟩
      change ⟪(√2)⁻¹ • (pair v' (vacuum vec) - pair (vacuum vec) v'), u⟫_ℝ = 0 at h6
      rw [real_inner_smul_left, inner_sub_left, hswap (vacuum vec) v'] at h6
      have h7 : (√2)⁻¹ ≠ 0 := by positivity
      have h8 := (mul_eq_zero.mp h6).resolve_left h7
      rw [h5, pair_smul_right, real_inner_smul_left]
      have h9 : ⟪pair v' (vacuum vec), u⟫_ℝ = 0 := by linarith
      rw [h9, mul_zero]
    · linarith

/-- An orthonormal basis of the tensor square in which the scalings are diagonal. -/
theorem exists_scaling_basis : ∃ (I : Type) (b : HilbertBasis I ℝ (UniformSpace.Completion (H ⊗[ℝ] H)))
    (μ : I → ℝ), (∀ s, 0 < s → s ≤ 1 → ∀ i, o.S₂ s (b i) = s ^ μ i • b i) ∧
      ∀ u ∈ antiSpace o, ∀ i, (μ i < E ∨ (μ i ≤ E ∧
        ∀ x : firstSpace Δ E vec, ⟪iotaL Δ E vec x, u⟫_ℝ = 0)) → ⟪b i, u⟫_ℝ = 0 := by
  obtain ⟨J, e, lam, h0, he, -⟩ := hS.discrete
  obtain ⟨b, hb⟩ := exists_pair_basis e
  refine ⟨J × J, b, fun i => lam i.1 + lam i.2, fun s hs hs1 i => ?_, fun u hu i h => ?_⟩
  · rw [hb, S₂_pair hS o hs hs1, (energy_iff hS o).mp (he i.1) s hs hs1,
      (energy_iff hS o).mp (he i.2) s hs hs1, pair_smul_left, pair_smul_right, smul_smul,
      Real.rpow_add hs]
  · rw [hb]
    refine anti_component hS o hu (h0 _) (h0 _) (he i.1) (he i.2) ?_ (h.imp id fun h => h.2)
    exact h.elim le_of_lt fun h => h.1

theorem anti_norm_le {u : UniformSpace.Completion (H ⊗[ℝ] H)} (hu : u ∈ antiSpace o) {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) : ‖o.S₂ s u‖ ≤ s ^ E * ‖u‖ := by
  obtain ⟨I, b, μ, hb, h⟩ := exists_scaling_basis hS o
  exact norm_scaled_le b hs hs1 (hb s hs hs1) (o.S₂_symm s hs hs1) fun i hi => h u hu i (Or.inl hi)

theorem anti_tendsto_zero {u : UniformSpace.Completion (H ⊗[ℝ] H)} (hu : u ∈ antiSpace o)
    (h : ∀ x : firstSpace Δ E vec, ⟪iotaL Δ E vec x, u⟫_ℝ = 0) :
    Tendsto (fun s : ℝ => (s ^ E)⁻¹ • o.S₂ s u) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨I, b, μ, hb, h'⟩ := exists_scaling_basis hS o
  exact tendsto_scaled_zero b hb o.S₂_symm fun i hi => h' u hu i (Or.inr ⟨hi, h⟩)

end OverlapFilter

end IsingMag
