-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.FilterCone
public import IsingMag.Radial.FilterRotation

/-!
# Common eigenvectors of the overlap filters

The compressed operators of the overlap filters with values in `[0, 1]` commute and are symmetric, and
the rotations of determinant one permute them.  So there is a common eigenvector that is invariant under
these rotations and on which a given linear functional does not vanish.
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

variable (Δ E vec Ψ₂ Q) in
/-- `M` is the matrix of the operator of a filter with values in `[0, 1]` on the first even energy,
divided by the factor `s ^ E` of the scaling. -/
def IsFilterMatrix (M : firstSpace Δ E vec →ₗ[ℝ] firstSpace Δ E vec) : Prop :=
  ∃ (s : ℝ) (f : Filt s) (T : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ]
    UniformSpace.Completion (H ⊗[ℝ] H)), 0 < s ∧ s < 1 ∧ (∀ y, 0 ≤ f.Θ y ∧ f.Θ y ≤ 1) ∧
      IsOp Δ Ψ₂ s (f.val Q) T ∧
        ∀ v w, ⟪w, M v⟫_ℝ = (s ^ E)⁻¹ * ⟪iotaL Δ E vec w, T (iotaL Δ E vec v)⟫_ℝ

variable (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) (o : Ops Δ Ψ Ψ₂)

include hS

/-- Every filter with values in `[0, 1]` has a matrix. -/
theorem exists_filterMatrix {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {f : Filt s}
    (hf : ∀ y, 0 ≤ f.Θ y ∧ f.Θ y ≤ 1)
    {T : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
    (hT : IsOp Δ Ψ₂ s (f.val Q) T) :
    ∃ M : firstSpace Δ E vec →ₗ[ℝ] firstSpace Δ E vec, IsFilterMatrix Δ E vec Ψ₂ Q M ∧
      ∀ v w, ⟪w, M v⟫_ℝ = (s ^ E)⁻¹ * ⟪iotaL Δ E vec w, T (iotaL Δ E vec v)⟫_ℝ := by
  obtain ⟨K, hK⟩ := exists_iotaStar hS
  have h (v w) : ⟪w, ((s ^ E)⁻¹ • (K.toLinearMap ∘ₗ T.toLinearMap ∘ₗ iotaL Δ E vec)) v⟫_ℝ
      = (s ^ E)⁻¹ * ⟪iotaL Δ E vec w, T (iotaL Δ E vec v)⟫_ℝ := by
    rw [LinearMap.smul_apply, real_inner_smul_right]
    congr 1
    exact hK _ w
  exact ⟨_, ⟨s, f, T, hs, hs1, hf, hT, h⟩, h⟩

theorem filterMatrix_compl (M : firstSpace Δ E vec →ₗ[ℝ] firstSpace Δ E vec)
    (hM : IsFilterMatrix Δ E vec Ψ₂ Q M) : IsFilterMatrix Δ E vec Ψ₂ Q (1 - M) := by
  obtain ⟨o⟩ := exists_ops hS
  obtain ⟨s, f, T, hs, hs1, hf, hT, h⟩ := hM
  refine ⟨s, f.compl, o.S₂ s - T, hs, hs1, fun y => ⟨?_, ?_⟩,
    Filt.isOp_compl (isOp_one hS.integrable hS.two hs hs1.le (o.S₂_apply s hs hs1.le)) hT,
    fun v w => ?_⟩
  · change 0 ≤ 1 - f.Θ y
    linarith [(hf y).2]
  · change 1 - f.Θ y ≤ 1
    linarith [(hf y).1]
  · have h3 : s ^ E ≠ 0 := (Real.rpow_pos_of_pos hs E).ne'
    rw [LinearMap.sub_apply, inner_sub_right, h, ContinuousLinearMap.sub_apply, inner_sub_right,
      S₂_iotaL hS o hs hs1.le, real_inner_smul_right, inner_iotaL hS, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ h3, one_mul]
    rfl

theorem filterMatrix_adjoint [FiniteDimensional ℝ (firstSpace Δ E vec)]
    (M : firstSpace Δ E vec →ₗ[ℝ] firstSpace Δ E vec) (hM : IsFilterMatrix Δ E vec Ψ₂ Q M) :
    IsFilterMatrix Δ E vec Ψ₂ Q (LinearMap.adjoint M) := by
  obtain ⟨s, f, T, hs, hs1, hf, hT, h⟩ := hM
  refine ⟨s, f.adj Δ hs, ContinuousLinearMap.adjoint T, hs, hs1, fun y => hf y,
    Filt.isOp_adj hS.inputs hS.correlations hS.overlap hS.integrable hs hT, fun v w => ?_⟩
  rw [LinearMap.adjoint_inner_right, real_inner_comm, h, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm (T _)]

/-- Products of the matrices are limits of operators of nonnegative filters. -/
theorem exists_product_limit {K : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] firstSpace Δ E vec}
    (hK : ∀ u v, ⟪v, K u⟫_ℝ = ⟪iotaL Δ E vec v, u⟫_ℝ)
    (l : List (firstSpace Δ E vec →ₗ[ℝ] firstSpace Δ E vec))
    (hl : ∀ M ∈ l, IsFilterMatrix Δ E vec Ψ₂ Q M) :
    ∃ A : ℝ → UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H),
      (∀ r, 0 < r → r < 1 → ∃ (c s : ℝ) (f : Filt s)
        (T : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)),
          0 < c ∧ 0 < s ∧ s < 1 ∧ (∀ y, 0 ≤ f.Θ y) ∧ IsOp Δ Ψ₂ s (f.val Q) T ∧ A r = c • T) ∧
      ∀ u ∈ antiSpace o, (∀ r, 0 < r → r < 1 → A r u ∈ antiSpace o) ∧
        Tendsto (fun r => A r u) (𝓝[>] 0) (𝓝 (iotaL Δ E vec (l.prod (K u)))) := by
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs using ⟨hs.1, hs.2⟩
  have hSkeep {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {u} (hu : u ∈ antiSpace o) :
      (r ^ E)⁻¹ • o.S₂ r u ∈ antiSpace o :=
    (antiSpace o).smul_mem _ (filter_keeps hS o hr (isOp_scaling hS o hr hr1) hu)
  induction l with
  | nil =>
    refine ⟨fun r => (r ^ E)⁻¹ • o.S₂ r, fun r hr hr1 => ⟨(r ^ E)⁻¹, r, Filt.one hr1, o.S₂ r,
      inv_pos.mpr (Real.rpow_pos_of_pos hr E), hr, hr1, fun _ => zero_le_one,
      isOp_scaling hS o hr hr1, rfl⟩, fun u hu => ⟨fun r hr hr1 => hSkeep hr hr1 hu, ?_⟩⟩
    exact anti_tendsto hS o hK hu
  | cons M l ih =>
    obtain ⟨A, hA, hAu⟩ := ih fun N hN => hl N (List.mem_cons_of_mem M hN)
    obtain ⟨s, f, T, hs, hs1, hf, hT, h⟩ := hl M List.mem_cons_self
    refine ⟨fun r => (s ^ E)⁻¹ • (r ^ E)⁻¹ • (o.S₂ r ∘L (T ∘L A r)), fun r hr hr1 => ?_,
      fun u hu => ⟨fun r hr hr1 => ?_, ?_⟩⟩
    · obtain ⟨c, t, g, T', hc, ht, ht1, hg, hT', hAr⟩ := hA r hr hr1
      have h1 := Filt.isOp_comp hS.inputs hS.overlap hS.integrable hS.mixing hS.shell hS.two hs hs1
        ht ht1 hT hT'
      have hst1 : s * t < 1 := by nlinarith
      have h2 := Filt.isOp_comp hS.inputs hS.overlap hS.integrable hS.mixing hS.shell hS.two hr hr1
        (mul_pos hs ht) hst1 (isOp_scaling hS o hr hr1) h1
      refine ⟨(s ^ E)⁻¹ * (r ^ E)⁻¹ * c, r * (s * t), _, _, ?_, by positivity, by nlinarith [mul_pos hs ht],
        fun y => ?_, h2, ?_⟩
      · have := Real.rpow_pos_of_pos hs E
        have := Real.rpow_pos_of_pos hr E
        positivity
      · exact mul_nonneg zero_le_one (mul_nonneg (hf _).1 (hg _))
      · change (s ^ E)⁻¹ • (r ^ E)⁻¹ • (o.S₂ r ∘L (T ∘L A r)) = _
        rw [hAr]
        refine ContinuousLinearMap.ext fun x => ?_
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, map_smul,
          smul_smul]
    · exact (antiSpace o).smul_mem _ (hSkeep hr hr1
        (filter_keeps hS o hs hT ((hAu u hu).1 r hr hr1)))
    · set y := iotaL Δ E vec (l.prod (K u)) with hy
      have hy' : y ∈ antiSpace o := iotaL_mem hS o _
      have hTy : T y ∈ antiSpace o := filter_keeps hS o hs hT hy'
      have h1 := anti_tendsto hS o hK hTy
      have h2 : Tendsto (fun r => T (A r u) - T y) (𝓝[>] 0) (𝓝 0) := by
        have h3 := ((T.continuous.tendsto y).comp (hAu u hu).2).sub_const (T y)
        simpa using h3
      have h3 : Tendsto (fun r => (r ^ E)⁻¹ • o.S₂ r (T (A r u) - T y)) (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp h2)
        filter_upwards [hev] with r hr
        have h4 := anti_norm_le hS o ((antiSpace o).sub_mem
          (filter_keeps hS o hs hT ((hAu u hu).1 r hr.1 hr.2)) hTy) hr.1 hr.2.le
        have h5 : 0 < r ^ E := Real.rpow_pos_of_pos hr.1 E
        rw [norm_smul, norm_inv, Real.norm_of_nonneg h5.le]
        calc (r ^ E)⁻¹ * ‖o.S₂ r (T (A r u) - T y)‖
            ≤ (r ^ E)⁻¹ * (r ^ E * ‖T (A r u) - T y‖) :=
              mul_le_mul_of_nonneg_left h4 (inv_pos.mpr h5).le
          _ = ‖T (A r u) - T y‖ := by rw [← mul_assoc, inv_mul_cancel₀ h5.ne', one_mul]
      have h4 := (h3.add h1).const_smul (s ^ E)⁻¹
      have h5 : (s ^ E)⁻¹ • ((0 : UniformSpace.Completion (H ⊗[ℝ] H)) + iotaL Δ E vec (K (T y)))
          = iotaL Δ E vec ((M :: l).prod (K u)) := by
        rw [zero_add, ← map_smul, List.prod_cons]
        congr 1
        refine ext_inner_left ℝ fun w => ?_
        rw [real_inner_smul_right, hK]
        exact (h (l.prod (K u)) w).symm
      rw [h5] at h4
      refine h4.congr fun r => ?_
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, map_sub]
      rw [← smul_add, sub_add_cancel]

/-- The compressed filters commute and are symmetric. -/
theorem filterMatrix_symmetric [FiniteDimensional ℝ (firstSpace Δ E vec)] :
    (∀ M, IsFilterMatrix Δ E vec Ψ₂ Q M → M.IsSymmetric) ∧
      ∀ M, IsFilterMatrix Δ E vec Ψ₂ Q M → ∀ N, IsFilterMatrix Δ E vec Ψ₂ Q N → Commute M N := by
  obtain ⟨o⟩ := exists_ops hS
  obtain ⟨K, hK⟩ := exists_iotaStar hS
  let G : Set (firstSpace Δ E vec) := {g | ∃ (k : ℕ) (f : Fin k → OffTest), Even k ∧
    (∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) ∧ (∀ i x, 0 ≤ (f i).1 x) ∧
      g = K (Ψ₂ (wedgePoly f))}
  refine symmetric_and_commute_of_nonneg {M | IsFilterMatrix Δ E vec Ψ₂ Q M}
    (filterMatrix_compl hS) (filterMatrix_adjoint hS) G ?_ ?_
  · refine (Submodule.orthogonal_eq_bot_iff).mp ((Submodule.eq_bot_iff _).mpr fun v hv => ?_)
    refine Subtype.ext (eq_zero_of_nonneg hS v.2.2 fun k f hk hf hf0 => ?_)
    have h1 : ⟪K (Ψ₂ (wedgePoly f)), v⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ v).mp hv _ (Submodule.subset_span ⟨k, f, hk, hf, hf0, rfl⟩)
    rw [real_inner_comm, hK, inner_wedge hS hf] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by positivity)
  · rintro l hl _ ⟨k, f, hk, hf, hf0, rfl⟩ _ ⟨k', f', hk', hf', hf0', rfl⟩
    obtain ⟨A, hA, hAu⟩ := exists_product_limit hS o hK l hl
    have h1 := (hAu _ (wedge_mem hS o hk hf)).2
    have h2 : ⟪K (Ψ₂ (wedgePoly f')), l.prod (K (Ψ₂ (wedgePoly f)))⟫_ℝ
        = ⟪Ψ₂ (wedgePoly f'), iotaL Δ E vec (l.prod (K (Ψ₂ (wedgePoly f))))⟫_ℝ := by
      rw [real_inner_comm, hK, real_inner_comm]
    rw [h2]
    refine ge_of_tendsto (((continuous_const.inner continuous_id).tendsto _).comp h1) ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
    obtain ⟨c, s, g, T, hc, hs, hs1, hg, hT, hAr⟩ := hA r hr.1 hr.2
    change 0 ≤ ⟪Ψ₂ (wedgePoly f'), A r (Ψ₂ (wedgePoly f))⟫_ℝ
    rw [hAr, ContinuousLinearMap.smul_apply, real_inner_smul_right]
    exact mul_nonneg hc.le (Filt.nonneg hS.overlap hs hg hT hf hf' hf0 hf0')

end OverlapFilter

end IsingMag
