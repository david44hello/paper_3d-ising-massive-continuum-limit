-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Objects

/-!
# Roots of rotations

A linear isometry of the three-dimensional space with determinant one fixes an axis and is a rotation of
the plane orthogonal to it, so it has roots of every order with determinant one.
-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace

namespace IsingMag

namespace OverlapFilter

theorem det_adjoint_space (A : Space →ₗ[ℝ] Space) :
    LinearMap.det (LinearMap.adjoint A) = LinearMap.det A := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis,
    LinearMap.toMatrix_adjoint b b, Matrix.det_conjTranspose]
  simp

/-- The determinant of a linear isometry has square one. -/
theorem det_sq (g : Space ≃ₗᵢ[ℝ] Space) :
    LinearMap.det (g.toLinearEquiv : Space →ₗ[ℝ] Space)
      * LinearMap.det (g.toLinearEquiv : Space →ₗ[ℝ] Space) = 1 := by
  have h : (LinearMap.adjoint (g.toLinearEquiv : Space →ₗ[ℝ] Space))
      ∘ₗ (g.toLinearEquiv : Space →ₗ[ℝ] Space) = LinearMap.id := by
    refine LinearMap.ext fun x => ext_inner_left ℝ fun y => ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    exact g.inner_map_map y x
  have h2 := congrArg LinearMap.det h
  rw [LinearMap.det_comp, LinearMap.det_id, det_adjoint_space] at h2
  simpa using h2

/-- A linear isometry of determinant one fixes a unit vector. -/
theorem exists_axis (g : Space ≃ₗᵢ[ℝ] Space)
    (hg : LinearMap.det (g.toLinearEquiv : Space →ₗ[ℝ] Space) = 1) :
    ∃ u : Space, ‖u‖ = 1 ∧ g u = u := by
  set A : Space →ₗ[ℝ] Space := (g.toLinearEquiv : Space →ₗ[ℝ] Space) with hA
  have hadj : LinearMap.adjoint A ∘ₗ A = LinearMap.id := by
    refine LinearMap.ext fun x => ext_inner_left ℝ fun y => ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    exact g.inner_map_map y x
  have h1 : LinearMap.adjoint A ∘ₗ (A - LinearMap.id) = -LinearMap.adjoint (A - LinearMap.id) := by
    rw [LinearMap.comp_sub, hadj, map_sub, LinearMap.comp_id]
    have h2 : LinearMap.adjoint (LinearMap.id : Space →ₗ[ℝ] Space) = LinearMap.id :=
      LinearMap.adjoint_id
    rw [h2]
    abel
  have h2 : LinearMap.det (A - LinearMap.id) = 0 := by
    have h3 := congrArg LinearMap.det h1
    rw [LinearMap.det_comp, det_adjoint_space, ← neg_one_smul ℝ, LinearMap.det_smul,
      det_adjoint_space, hg, finrank_euclideanSpace_fin] at h3
    norm_num at h3
    linarith
  obtain ⟨u, hu, hu0⟩ := Submodule.ne_bot_iff _ |>.mp
    (LinearMap.bot_lt_ker_of_det_eq_zero h2).ne'
  refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
  · rw [map_smul]
    congr 1
    exact sub_eq_zero.mp hu

/-- The determinant of a map that fixes `U` pointwise and maps the complement `K` to itself. -/
theorem det_block {U K : Submodule ℝ Space} (hc : IsCompl U K) {A : Space →ₗ[ℝ] Space}
    {B : K →ₗ[ℝ] K} (hU : ∀ a : U, A a = a) (hK : ∀ b : K, A b = B b) :
    LinearMap.det A = LinearMap.det B := by
  let e : (U × K) ≃ₗ[ℝ] Space := Submodule.prodEquivOfIsCompl U K hc
  have h1 : A = (e : (U × K) →ₗ[ℝ] Space) ∘ₗ (LinearMap.prodMap LinearMap.id B) ∘ₗ
      (e.symm : Space →ₗ[ℝ] (U × K)) := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨p, rfl⟩ := e.surjective x
    change A (e p) = e (LinearMap.prodMap LinearMap.id B (e.symm (e p)))
    rw [e.symm_apply_apply]
    change A ((p.1 : Space) + (p.2 : Space)) = (p.1 : Space) + (B p.2 : Space)
    rw [map_add, hU, hK]
  rw [h1, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul]

/-- An isometry of the orthogonal complement extends by the identity. -/
theorem extend_isometry (U : Submodule ℝ Space) (r : Uᗮ ≃ₗᵢ[ℝ] Uᗮ) :
    ∃ h : Space ≃ₗᵢ[ℝ] Space, ∀ (a : U) (b : Uᗮ), h ((a : Space) + b) = (a : Space) + r b := by
  let e : (U × Uᗮ) ≃ₗ[ℝ] Space :=
    Submodule.prodEquivOfIsCompl U Uᗮ Submodule.isCompl_orthogonal_of_hasOrthogonalProjection
  let L : Space →ₗ[ℝ] Space := (e : (U × Uᗮ) →ₗ[ℝ] Space) ∘ₗ
    (LinearMap.prodMap LinearMap.id (r.toLinearEquiv : Uᗮ →ₗ[ℝ] Uᗮ)) ∘ₗ
      (e.symm : Space →ₗ[ℝ] (U × Uᗮ))
  have hL (a : U) (b : Uᗮ) : L ((a : Space) + b) = (a : Space) + r b := by
    change e (LinearMap.prodMap LinearMap.id (r.toLinearEquiv : Uᗮ →ₗ[ℝ] Uᗮ)
      (e.symm (e (a, b)))) = _
    rw [e.symm_apply_apply]
    rfl
  have hnorm (x : Space) : ‖L x‖ = ‖x‖ := by
    obtain ⟨p, rfl⟩ := e.surjective x
    change ‖L ((p.1 : Space) + (p.2 : Space))‖ = ‖(p.1 : Space) + (p.2 : Space)‖
    rw [hL]
    have horth (b : Uᗮ) : ⟪(p.1 : Space), (b : Space)⟫_ℝ = 0 := b.2 _ p.1.2
    have h1 : ‖(p.1 : Space) + (r p.2 : Space)‖ ^ 2 = ‖(p.1 : Space) + (p.2 : Space)‖ ^ 2 := by
      rw [norm_add_sq_real, norm_add_sq_real, horth, horth]
      have h2 : ‖(r p.2 : Space)‖ = ‖(p.2 : Space)‖ := r.norm_map p.2
      rw [h2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
  let hI : Space →ₗᵢ[ℝ] Space := ⟨L, hnorm⟩
  exact ⟨hI.toLinearIsometryEquiv rfl, hL⟩

/-- An isometry of a plane with positive determinant has roots of every order. -/
theorem plane_root {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [hK : Fact (Module.finrank ℝ K = 2)] (g : K ≃ₗᵢ[ℝ] K)
    (hg : 0 < LinearMap.det (g.toLinearEquiv : K →ₗ[ℝ] K)) {n : ℕ} (hn : 1 ≤ n) :
    ∃ r : K ≃ₗᵢ[ℝ] K, r ^ n = g := by
  haveI : Module.Finite ℝ K := Module.finite_of_finrank_eq_succ hK.out
  let o : Orientation ℝ K (Fin 2) := (Module.finBasisOfFinrankEq ℝ K hK.out).orientation
  obtain ⟨θ, hθ⟩ := o.exists_linearIsometryEquiv_eq_of_det_pos hg
  let α : Real.Angle := ((θ.toReal / n : ℝ) : Real.Angle)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hα : n • α = θ := by
    have h1 : ((n • (θ.toReal / n) : ℝ) : Real.Angle) = θ := by
      rw [nsmul_eq_mul, mul_div_cancel₀ _ hn0, Real.Angle.coe_toReal]
    rw [← h1]
    exact (Real.Angle.coe_nsmul n _).symm
  have hpow (k : ℕ) : (o.rotation α) ^ k = o.rotation (k • α) := by
    induction k with
    | zero => rw [pow_zero, zero_smul, o.rotation_zero]; rfl
    | succ k ih =>
      refine LinearIsometryEquiv.ext fun x => ?_
      rw [pow_succ', ih, succ_nsmul', ← o.rotation_rotation]
      rfl
  exact ⟨o.rotation α, by rw [hpow, hα, hθ]⟩

/-- A linear isometry of determinant one has roots of every order. -/
theorem exists_root (g : Space ≃ₗᵢ[ℝ] Space)
    (hg : LinearMap.det (g.toLinearEquiv : Space →ₗ[ℝ] Space) = 1) {n : ℕ} (hn : 1 ≤ n) :
    ∃ h : Space ≃ₗᵢ[ℝ] Space, h ^ n = g := by
  obtain ⟨u, hu, hgu⟩ := exists_axis g hg
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  obtain ⟨U, hUdef⟩ : ∃ U : Submodule ℝ Space, U = Submodule.span ℝ {u} := ⟨_, rfl⟩
  haveI : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
  haveI hK2 : Fact (Module.finrank ℝ Uᗮ = 2) :=
    ⟨by rw [hUdef]; exact Submodule.finrank_orthogonal_span_singleton hu0⟩
  have hfix (a : U) : g (a : Space) = a := by
    have ha : (a : Space) ∈ Submodule.span ℝ {u} := by rw [← hUdef]; exact a.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ha
    rw [← hc, map_smul, hgu]
  have hgK : ∀ x ∈ Uᗮ, (g.toLinearEquiv : Space →ₗ[ℝ] Space) x ∈ Uᗮ := fun x hx a ha => by
    change ⟪a, g x⟫_ℝ = 0
    have h : g a = a := hfix ⟨a, ha⟩
    rw [← h, g.inner_map_map]
    exact hx a ha
  let gL : Uᗮ →ₗᵢ[ℝ] Uᗮ :=
    ⟨(g.toLinearEquiv : Space →ₗ[ℝ] Space).restrict hgK, fun x => g.norm_map x⟩
  let gE : Uᗮ ≃ₗᵢ[ℝ] Uᗮ := gL.toLinearIsometryEquiv rfl
  have hgE (b : Uᗮ) : g (b : Space) = gE b := rfl
  have hdet : LinearMap.det (gE.toLinearEquiv : Uᗮ →ₗ[ℝ] Uᗮ) = 1 := by
    rw [← hg]
    exact (det_block Submodule.isCompl_orthogonal_of_hasOrthogonalProjection hfix hgE).symm
  obtain ⟨r, hr⟩ := plane_root gE (by rw [hdet]; norm_num) hn
  obtain ⟨h, hh⟩ := extend_isometry U r
  have hpow (k : ℕ) (a : U) (b : Uᗮ) :
      (h ^ k) ((a : Space) + b) = (a : Space) + (r ^ k) b := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      change h ((h ^ k) _) = _
      rw [ih, hh]
      rfl
  refine ⟨h, LinearIsometryEquiv.ext fun x => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ : ∃ a ∈ U, ∃ b ∈ Uᗮ, a + b = x :=
    Submodule.mem_sup.mp (by
      rw [(Submodule.isCompl_orthogonal_of_hasOrthogonalProjection (K := U)).sup_eq_top]
      exact Submodule.mem_top)
  rw [hpow n ⟨a, ha⟩ ⟨b, hb⟩, hr, map_add, ← hgE, hfix ⟨a, ha⟩]

/-- The roots can be chosen with determinant one. -/
theorem exists_proper_root (g : Space ≃ₗᵢ[ℝ] Space)
    (hg : LinearMap.det (g.toLinearEquiv : Space →ₗ[ℝ] Space) = 1) {n : ℕ} (hn : 1 ≤ n) :
    ∃ h : Space ≃ₗᵢ[ℝ] Space, LinearMap.det (h.toLinearEquiv : Space →ₗ[ℝ] Space) = 1 ∧
      h ^ n = g := by
  obtain ⟨h, hh⟩ := exists_root g hg (n := 2 * n) (by omega)
  refine ⟨h ^ 2, ?_, by rw [← pow_mul, hh]⟩
  have h1 : ((h ^ 2).toLinearEquiv : Space →ₗ[ℝ] Space)
      = (h.toLinearEquiv : Space →ₗ[ℝ] Space) ∘ₗ (h.toLinearEquiv : Space →ₗ[ℝ] Space) := by
    refine LinearMap.ext fun x => ?_
    change (h ^ 2) x = h (h x)
    rw [pow_two]
    rfl
  rw [h1, LinearMap.det_comp]
  exact det_sq h

end OverlapFilter

end IsingMag
