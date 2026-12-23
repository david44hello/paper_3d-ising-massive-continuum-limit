-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.FilterMatrix

/-!
# A rotation invariant common eigenvector

Rotations act on the radial space and on its tensor square and permute the matrices of the filters.  The
decomposition of a rotation invariant vector along the common eigenspaces gives a common eigenvector
that is invariant under the rotations of determinant one.  A vector orthogonal to it has vanishing
matrix elements for all filters, and also for products of an even number of overlaps.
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

/-- The operators of the rotations. -/
structure Rots (Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H)
    (Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)) where
  /-- The rotation in one copy. -/
  R₁ : (Space ≃ₗᵢ[ℝ] Space) → H →L[ℝ] H
  /-- The rotation of both copies. -/
  R₂ : (Space ≃ₗᵢ[ℝ] Space) →
    UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)
  R₁_apply : ∀ g U, InRegion unitBall U → R₁ g (Ψ U) = Ψ (mapTests (rotMap g) U)
  R₁_inner : ∀ g x y, ⟪R₁ g x, R₁ g y⟫_ℝ = ⟪x, y⟫_ℝ
  R₂_apply : ∀ g U, InRegion unitBall U → R₂ g (Ψ₂ U) = Ψ₂ (mapTests (rotMap g) U)

variable (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) (o : Ops Δ Ψ Ψ₂) (ρ : Rots Ψ Ψ₂)

include hS

theorem exists_rots : Nonempty (Rots Ψ Ψ₂) := by
  choose R₁ h₁ h₁' using fun g => exists_symm_operator hS.one (isSymm_rot hS.inputs g)
  choose R₂ h₂ _ using fun g => exists_symm_operator hS.two (isSymm_rot hS.inputs g)
  exact ⟨⟨R₁, R₂, h₁, h₁', h₂⟩⟩

theorem rot_ball (g : Space ≃ₗᵢ[ℝ] Space) {n : ℕ} {U : FieldPoly (Fin n)}
    (hU : InRegion unitBall U) : InRegion unitBall (mapTests (rotMap g) U) :=
  (isSymm_rot (Δ := Δ) hS.inputs g).ball U hU

theorem R₁_mul (g h : Space ≃ₗᵢ[ℝ] Space) (x : H) : ρ.R₁ g (ρ.R₁ h x) = ρ.R₁ (h * g) x := by
  have h1 : ρ.R₁ g ∘L ρ.R₁ h = ρ.R₁ (h * g) := operator_ext hS.one fun U hU => by
    rw [ContinuousLinearMap.comp_apply, ρ.R₁_apply h U hU, ρ.R₁_apply g _ (rot_ball hS h hU),
      ρ.R₁_apply _ U hU]
    congr 1
    unfold mapTests
    rw [MvPolynomial.rename_rename]
    congr 1
    congr 1
    funext x
    exact congrArg (Prod.mk x.1) (rotMap_trans g h x.2)
  exact congrArg (fun T : H →L[ℝ] H => T x) h1

theorem R₁_one (x : H) : ρ.R₁ 1 x = x := by
  have h1 : ρ.R₁ 1 = ContinuousLinearMap.id ℝ H := operator_ext hS.one fun U hU => by
    rw [ρ.R₁_apply _ U hU]
    change _ = Ψ U
    congr 1
    unfold mapTests
    refine Eq.trans ?_ (MvPolynomial.rename_id_apply U)
    congr 1
    congr 1
    funext x
    exact congrArg (Prod.mk x.1) (rotMap_refl x.2)
  exact congrArg (fun T : H →L[ℝ] H => T x) h1

theorem R₁_vacuum (g : Space ≃ₗᵢ[ℝ] Space) : ρ.R₁ g (vacuum vec) = vacuum vec := by
  rw [vacuum_eq hS, ρ.R₁_apply g _ region_one, map_one]

omit hS in
theorem rotMap_neg (g : Space ≃ₗᵢ[ℝ] Space) (f : OffTest) :
    rotMap g (negTest f) = negTest (rotMap g f) :=
  offTest_ext fun x _ => by
    rw [rotMap_spec g (negTest f) x, negTest_apply, negTest_apply, SchwartzMap.neg_apply,
      SchwartzMap.neg_apply, rotMap_spec g f x]

theorem R₁_first (g : Space ≃ₗᵢ[ℝ] Space) {v : H} (hv : v ∈ firstSpace Δ E vec) :
    ρ.R₁ g v ∈ firstSpace Δ E vec := by
  obtain ⟨o⟩ := exists_ops hS
  have hSR {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : o.S₁ s ∘L ρ.R₁ g = ρ.R₁ g ∘L o.S₁ s :=
    operator_ext hS.one fun U hU => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ρ.R₁_apply g U hU,
        o.S₁_apply s hs hs1 _ (rot_ball hS g hU), o.S₁_apply s hs hs1 U hU,
        ρ.R₁_apply g _ (scale_ball hs hs1 hU), (isSymm_rot hS.inputs g).scale s U hs]
  have hFR : o.F ∘L ρ.R₁ g = ρ.R₁ g ∘L o.F := operator_ext hS.one fun U hU => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ρ.R₁_apply g U hU,
      o.F_apply _ (rot_ball hS g hU), o.F_apply U hU,
      ρ.R₁_apply g _ ((isSymm_flip hS.inputs univ).ball U hU)]
    congr 1
    refine (twist_mapTests id (θ := flipTest univ) (fun i f => ?_) U).symm
    rw [flipTest_mem (mem_univ i)]
    exact rotMap_neg g f
  constructor
  · refine (energy_iff hS o).mpr fun s hs hs1 => ?_
    have h := congrArg (fun T : H →L[ℝ] H => T v) (hSR hs hs1)
    refine h.trans ?_
    change ρ.R₁ g (o.S₁ s v) = _
    rw [(energy_iff hS o).mp hv.1 s hs hs1, map_smul]
  · refine (even_iff hS o).mpr ?_
    refine (congrArg (fun T : H →L[ℝ] H => T v) hFR).trans ?_
    change ρ.R₁ g (o.F v) = _
    rw [(even_iff hS o).mp hv.2]

theorem R₂_pair (g : Space ≃ₗᵢ[ℝ] Space) (v w : H) :
    ρ.R₂ g (pair v w) = pair (ρ.R₁ g v) (ρ.R₁ g w) := by
  refine pair_operator hS (fun p q hp hq => ?_) v w
  rw [ρ.R₂_apply g _ (region_mul (region_embed 0 hp) (region_embed 1 hq)), map_mul,
    mapTests_embed, mapTests_embed, two_embed hS, ρ.R₁_apply g p hp, ρ.R₁_apply g q hq]

/-- The rotation of the first even energy as an isometry. -/
theorem exists_rotIso [FiniteDimensional ℝ (firstSpace Δ E vec)] (g : Space ≃ₗᵢ[ℝ] Space) :
    ∃ U : firstSpace Δ E vec ≃ₗᵢ[ℝ] firstSpace Δ E vec, ∀ v, (U v : H) = ρ.R₁ g v := by
  let L : firstSpace Δ E vec →ₗ[ℝ] firstSpace Δ E vec :=
    ((ρ.R₁ g).toLinearMap ∘ₗ (firstSpace Δ E vec).subtype).codRestrict (firstSpace Δ E vec)
      fun v => R₁_first hS ρ g v.2
  have hL (v) : ‖L v‖ = ‖v‖ := by
    have h := ρ.R₁_inner g v v
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  let I : firstSpace Δ E vec →ₗᵢ[ℝ] firstSpace Δ E vec := ⟨L, hL⟩
  exact ⟨I.toLinearIsometryEquiv rfl, fun v => rfl⟩

theorem R₂_iotaL (g : Space ≃ₗᵢ[ℝ] Space) {v w : firstSpace Δ E vec} (h : (w : H) = ρ.R₁ g v) :
    ρ.R₂ g (iotaL Δ E vec v) = iotaL Δ E vec w := by
  change ρ.R₂ g ((√2)⁻¹ • (pair (v : H) (vacuum vec) - pair (vacuum vec) (v : H)))
    = (√2)⁻¹ • (pair (w : H) (vacuum vec) - pair (vacuum vec) (w : H))
  rw [map_smul, map_sub, R₂_pair hS, R₂_pair hS, R₁_vacuum hS, h]

/-- A rotated product is the image of the product. -/
theorem vec_rotated (g : Space ≃ₗᵢ[ℝ] Space) {k : ℕ} {f f' : Fin k → 𝓢(Space, ℝ)}
    (hf : ∀ i, BallTest (f i)) (h : ∀ i x, f' i x = f i (g x)) :
    vec k f' = ρ.R₁ g (vec k f) := by
  have hball : InRegion unitBall
      (∏ i, MvPolynomial.X (0, offTest (f i) (hf i)) : FieldPoly (Fin 1)) :=
    region_prod fun i _ => region_X ((ballTest_iff _).mp (hf i))
  have h1 (i : Fin k) : (rotMap g (offTest (f i) (hf i))).1 = f' i :=
    SchwartzMap.ext fun x => (rotMap_spec g _ x).trans (h i x).symm
  have h2 (i : Fin k) : BallTest (rotMap g (offTest (f i) (hf i))).1 := by
    refine (ballTest_iff _).mpr ?_
    rw [tsupport_rotMap]
    intro x hx
    have h3 := (hf i).2 hx
    have h4 : ‖g x‖ < 1 := h3.2
    rwa [g.norm_map] at h4
  rw [vec_eq hS f hf, ρ.R₁_apply g _ hball, map_prod]
  have h3 := hS.one_apply k (fun i => rotMap g (offTest (f i) (hf i))) h2
  simp only [h1] at h3
  rw [← h3]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (MvPolynomial.rename_X (R := ℝ) (fun x : Fin 1 × OffTest => (x.1, rotMap g x.2))
    (0, offTest (f i) (hf i))).symm

theorem R₁_fix_iff (g : Space ≃ₗᵢ[ℝ] Space) (v : H) :
    (∀ (k : ℕ) (f f' : Fin k → 𝓢(Space, ℝ)), (∀ i, BallTest (f i)) →
      (∀ i x, f' i x = f i (g x)) → ⟪v, vec k f'⟫_ℝ = ⟪v, vec k f⟫_ℝ) ↔ ρ.R₁ g v = v := by
  have hinv (x : H) : ρ.R₁ g (ρ.R₁ g⁻¹ x) = x := by
    rw [R₁_mul hS, inv_mul_cancel, R₁_one hS]
  constructor
  · intro h
    have h1 : ρ.R₁ g⁻¹ v = v := by
      refine eq_of_vec hS fun k f hf => ?_
      rw [← ρ.R₁_inner g, hinv, ← vec_rotated hS ρ g hf
        (f' := fun i => (rotMap g (offTest (f i) (hf i))).1) fun i x => rotMap_spec g _ x]
      exact h k f _ hf fun i x => rotMap_spec g _ x
    calc ρ.R₁ g v = ρ.R₁ g (ρ.R₁ g⁻¹ v) := by rw [h1]
      _ = v := hinv v
  · intro h k f f' hf hff'
    rw [vec_rotated hS ρ g hf hff']
    conv_lhs => rw [← h]
    exact ρ.R₁_inner g _ _

/-- A common eigenvector of the filters that is invariant under proper rotations, with a prescribed
nonvanishing linear functional. -/
theorem exists_eigenvector {v₀ : H} (hv₀ : v₀ ∈ firstSpace Δ E vec)
    (hrot : IsRotationInvariant vec v₀) (c : H →ₗ[ℝ] ℝ) (hc : c v₀ ≠ 0) :
    ∃ v : firstSpace Δ E vec, c v ≠ 0 ∧ IsProperRotationInvariant vec (v : H) ∧
      ∀ M, IsFilterMatrix Δ E vec Ψ₂ Q M → ∃ m : ℝ, M v = m • v := by
  haveI := firstSpace_finite hS
  obtain ⟨ρ⟩ := exists_rots hS
  obtain ⟨hsymm, hcomm⟩ := filterMatrix_symmetric hS
  let 𝓤 : Set (firstSpace Δ E vec ≃ₗᵢ[ℝ] firstSpace Δ E vec) := {U | ∃ g : Space ≃ₗᵢ[ℝ] Space,
    LinearMap.det (g.toLinearEquiv : Space →ₗ[ℝ] Space) = 1 ∧ ∀ v, (U v : H) = ρ.R₁ g v}
  have hroot : ∀ U ∈ 𝓤, ∀ n : ℕ, 1 ≤ n → ∃ W ∈ 𝓤, W ^ n = U := by
    rintro U ⟨g, hg, hUg⟩ n hn
    obtain ⟨h, hh, hhn⟩ := exists_proper_root g hg hn
    obtain ⟨W, hW⟩ := exists_rotIso hS ρ h
    refine ⟨W, ⟨h, hh, hW⟩, ?_⟩
    have hpow (k : ℕ) (v : firstSpace Δ E vec) : ((W ^ k) v : H) = ρ.R₁ (h ^ k) v := by
      induction k generalizing v with
      | zero => rw [pow_zero, pow_zero, R₁_one hS]; rfl
      | succ k ih =>
        rw [pow_succ, pow_succ']
        change ((W ^ k) (W v) : H) = _
        rw [ih, hW, R₁_mul hS]
    refine LinearIsometryEquiv.ext fun v => Subtype.ext ?_
    rw [hpow, hhn, hUg]
  have hperm : ∀ U ∈ 𝓤, ∀ M ∈ {M | IsFilterMatrix Δ E vec Ψ₂ Q M},
      (U.toLinearEquiv : firstSpace Δ E vec →ₗ[ℝ] firstSpace Δ E vec) ∘ₗ M ∘ₗ
        (U.symm.toLinearEquiv : firstSpace Δ E vec →ₗ[ℝ] firstSpace Δ E vec)
          ∈ {M | IsFilterMatrix Δ E vec Ψ₂ Q M} := by
    rintro U ⟨g, hg, hUg⟩ M ⟨s, f, T, hs, hs1, hf, hT, h⟩
    obtain ⟨T', hT'⟩ := (f.rot g).exists_op hS.overlap hS.integrable hS.mixing hS.shell hS.two hs
    refine ⟨s, f.rot g, T', hs, hs1, fun y => hf y, hT', fun v w => ?_⟩
    have h1 (x : firstSpace Δ E vec) :
        ρ.R₂ g (iotaL Δ E vec (U.symm x)) = iotaL Δ E vec x :=
      R₂_iotaL hS ρ g (by rw [← hUg, U.apply_symm_apply])
    have h2 : ⟪w, U (M (U.symm v))⟫_ℝ = ⟪U.symm w, M (U.symm v)⟫_ℝ := by
      rw [← U.inner_map_map (U.symm w), U.apply_symm_apply]
    refine h2.trans ?_
    rw [h, ← Filt.rot_conj hS.inputs hS.overlap hS.integrable hS.two hs g hT hT' (ρ.R₂_apply g),
      h1, h1]
  have hfix : ∀ U ∈ 𝓤, U ⟨v₀, hv₀⟩ = (⟨v₀, hv₀⟩ : firstSpace Δ E vec) := by
    rintro U ⟨g, hg, hUg⟩
    refine Subtype.ext ?_
    rw [hUg]
    exact (R₁_fix_iff hS ρ g v₀).mp fun k f f' hf hff' => hrot g k f f' hf hff'
  obtain ⟨v, hv, hU, hM⟩ := exists_common_eigenvector {M | IsFilterMatrix Δ E vec Ψ₂ Q M}
    (fun M hM => hsymm M hM) (fun M hM N hN => hcomm M hM N hN) 𝓤 hroot hperm ⟨v₀, hv₀⟩ hfix
    (c ∘ₗ (firstSpace Δ E vec).subtype) hc
  refine ⟨v, hv, fun g hg => ?_, hM⟩
  refine (R₁_fix_iff hS ρ g v).mpr ?_
  obtain ⟨U, hU'⟩ := exists_rotIso hS ρ g
  rw [← hU', hU U ⟨g, hg, hU'⟩]

/-! ### Vanishing matrix elements -/

/-- Filters with values in `[0, 1]` do not connect a common eigenvector to an orthogonal vector. -/
theorem eigen_orthogonal {v w : firstSpace Δ E vec}
    (hv : ∀ M, IsFilterMatrix Δ E vec Ψ₂ Q M → ∃ m : ℝ, M v = m • v) (hvw : ⟪w, v⟫_ℝ = 0) {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) {f : Filt s} (hf : ∀ y, 0 ≤ f.Θ y ∧ f.Θ y ≤ 1)
    {T : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
    (hT : IsOp Δ Ψ₂ s (f.val Q) T) : ⟪iotaL Δ E vec w, T (iotaL Δ E vec v)⟫_ℝ = 0 := by
  obtain ⟨M, hM, h⟩ := exists_filterMatrix hS hs hs1 hf hT
  obtain ⟨m, hm⟩ := hv M hM
  have h1 := h v w
  rw [hm, real_inner_smul_right, hvw, mul_zero] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left (inv_ne_zero (Real.rpow_pos_of_pos hs E).ne')

end OverlapFilter

end IsingMag
