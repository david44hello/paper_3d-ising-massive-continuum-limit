-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.InsertionValues
public import IsingMag.Radial.PowerSum

/-!
# Vectors of two copies

Products of vectors of the two copies, their scalar products, the action of scalings on them, and the
orthonormal basis of products of eigenvectors.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

section Tensor

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The product of a vector of the first copy and a vector of the second copy. -/
noncomputable def pairVec (x y : H) : UniformSpace.Completion (H ⊗[ℝ] H) :=
  ((x ⊗ₜ[ℝ] y : H ⊗[ℝ] H) : UniformSpace.Completion (H ⊗[ℝ] H))

theorem inner_pairVec (x y x' y' : H) :
    ⟪pairVec x y, pairVec x' y'⟫_ℝ = ⟪x, x'⟫_ℝ * ⟪y, y'⟫_ℝ := by
  rw [pairVec, pairVec, UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul]

theorem norm_pairVec (x y : H) : ‖pairVec x y‖ = ‖x‖ * ‖y‖ := by
  rw [pairVec, UniformSpace.Completion.norm_coe, TensorProduct.norm_tmul]

/-- The product as a continuous bilinear map. -/
noncomputable def pairVecL : H →L[ℝ] H →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H) :=
  LinearMap.mkContinuous₂ ((TensorProduct.mk ℝ H H).compr₂
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := H ⊗[ℝ] H)).toLinearMap) 1 fun x y => by
      rw [one_mul]
      exact (norm_pairVec x y).le

theorem pairVecL_apply (x y : H) : pairVecL x y = pairVec x y := rfl

theorem pairVec_sub_left (x x' y : H) : pairVec (x - x') y = pairVec x y - pairVec x' y := by
  rw [← pairVecL_apply, map_sub]
  rfl

theorem pairVec_sub_right (x y y' : H) : pairVec x (y - y') = pairVec x y - pairVec x y' := by
  rw [← pairVecL_apply, map_sub]
  rfl

theorem pairVec_smul_left (c : ℝ) (x y : H) : pairVec (c • x) y = c • pairVec x y := by
  rw [← pairVecL_apply, map_smul]
  rfl

theorem pairVec_smul_right (c : ℝ) (x y : H) : pairVec x (c • y) = c • pairVec x y := by
  rw [← pairVecL_apply, map_smul]
  rfl

theorem continuous_pairVec : Continuous fun p : H × H => pairVec p.1 p.2 :=
  pairVecL.continuous₂

/-- The products of vectors span a dense subspace. -/
theorem dense_pairVec : (Submodule.span ℝ (range fun p : H × H => pairVec p.1 p.2)).topologicalClosure
    = ⊤ := by
  rw [eq_top_iff]
  intro ξ _
  refine UniformSpace.Completion.induction_on (p := fun ξ => ξ ∈ (Submodule.span ℝ
    (range fun p : H × H => pairVec p.1 p.2)).topologicalClosure) ξ
    (Submodule.isClosed_topologicalClosure _) fun t => ?_
  refine Submodule.le_topologicalClosure _ ?_
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [UniformSpace.Completion.coe_zero]
    exact Submodule.zero_mem _
  | tmul x y => exact Submodule.subset_span ⟨(x, y), rfl⟩
  | add s t hs ht =>
    rw [UniformSpace.Completion.coe_add]
    exact Submodule.add_mem _ hs ht

theorem clm_ext_pairVec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] F}
    (h : ∀ x y, A (pairVec x y) = B (pairVec x y)) : A = B := by
  refine ContinuousLinearMap.ext_on (s := range fun p : H × H => pairVec p.1 p.2) ?_ ?_
  · rw [dense_iff_closure_eq]
    exact congrArg (fun S : Submodule ℝ (UniformSpace.Completion (H ⊗[ℝ] H)) =>
      (S : Set (UniformSpace.Completion (H ⊗[ℝ] H)))) dense_pairVec
  · rintro - ⟨⟨x, y⟩, rfl⟩
    exact h x y

/-- The products of the vectors of a Hilbert basis form a Hilbert basis. -/
theorem exists_pairBasis [CompleteSpace H] {J : Type} (e : HilbertBasis J ℝ H) :
    ∃ b : HilbertBasis (J × J) ℝ (UniformSpace.Completion (H ⊗[ℝ] H)),
      ∀ p, b p = pairVec (e p.1) (e p.2) := by
  classical
  have ho : Orthonormal ℝ fun p : J × J => pairVec (e p.1) (e p.2) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, j⟩ ⟨k, l⟩
    rw [inner_pairVec, orthonormal_iff_ite.mp e.orthonormal i k,
      orthonormal_iff_ite.mp e.orthonormal j l]
    by_cases h1 : i = k
    · by_cases h2 : j = l
      · rw [if_pos h1, if_pos h2, if_pos (Prod.ext h1 h2), one_mul]
      · rw [if_neg h2, if_neg fun h => h2 (congrArg Prod.snd h), mul_zero]
    · rw [if_neg h1, if_neg fun h => h1 (congrArg Prod.fst h), zero_mul]
  have hsp : (Submodule.span ℝ (range fun p : J × J => pairVec (e p.1) (e p.2)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro ξ hξ
    have h1 : ∀ i j, ⟪pairVec (e i) (e j), ξ⟫_ℝ = 0 := fun i j =>
      (Submodule.mem_orthogonal _ _).mp hξ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
    have hdense : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : H →L[ℝ] F),
        (∀ i, A (e i) = 0) → A = 0 := fun {F} _ _ A hA => by
      refine ContinuousLinearMap.ext_on (s := range e) ?_ ?_
      · rw [dense_iff_closure_eq]
        exact congrArg (fun S : Submodule ℝ H => (S : Set H)) e.dense_span
      · rintro - ⟨i, rfl⟩
        exact hA i
    have h2 : ∀ i y, ⟪pairVec (e i) y, ξ⟫_ℝ = 0 := fun i y => by
      have h3 := hdense ((innerSL ℝ ξ) ∘L pairVecL (e i)) fun j => by
        change ⟪ξ, pairVec (e i) (e j)⟫_ℝ = 0
        rw [real_inner_comm]
        exact h1 i j
      rw [real_inner_comm]
      exact congrArg (fun A : H →L[ℝ] ℝ => A y) h3
    have h4 : ∀ x y, ⟪pairVec x y, ξ⟫_ℝ = 0 := fun x y => by
      have h3 := hdense ((innerSL ℝ ξ) ∘L pairVecL.flip y) fun i => by
        change ⟪ξ, pairVec (e i) y⟫_ℝ = 0
        rw [real_inner_comm]
        exact h2 i y
      rw [real_inner_comm]
      exact congrArg (fun A : H →L[ℝ] ℝ => A x) h3
    have h5 : innerSL ℝ ξ = 0 := clm_ext_pairVec fun x y => by
      change ⟪ξ, pairVec x y⟫_ℝ = 0
      rw [real_inner_comm]
      exact h4 x y
    exact inner_self_eq_zero.mp
      (congrArg (fun A : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] ℝ => A ξ) h5)
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot ho hsp, fun p =>
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot ho hsp) p⟩

end Tensor

/-! ### Polynomials of one of the copies -/

/-- A polynomial of one copy as a polynomial of the copy `i` of two. -/
noncomputable def copyPoly (i : Fin 2) (p : FieldPoly (Fin 1)) : FieldPoly (Fin 2) :=
  MvPolynomial.rename (fun x : Fin 1 × OffTest => (i, x.2)) p

theorem copyPoly_mul (i : Fin 2) (p q : FieldPoly (Fin 1)) :
    copyPoly i (p * q) = copyPoly i p * copyPoly i q := map_mul _ _ _

theorem copyPoly_one (i : Fin 2) : copyPoly i 1 = 1 := map_one _

theorem copyPoly_X (i : Fin 2) (f : OffTest) :
    copyPoly i (MvPolynomial.X (0, f)) = MvPolynomial.X (i, f) := MvPolynomial.rename_X _ _

theorem mapTests_copyPoly (θ : OffTest → OffTest) (i : Fin 2) (p : FieldPoly (Fin 1)) :
    mapTests θ (copyPoly i p) = copyPoly i (mapTests θ p) := by
  rw [mapTests, mapTests, copyPoly, copyPoly, MvPolynomial.rename_rename, MvPolynomial.rename_rename]
  rfl

theorem InRegion.copyPoly {U : Set Space} {p : FieldPoly (Fin 1)} (hp : InRegion U p) (i : Fin 2) :
    InRegion U (copyPoly i p) := hp.rename fun _ => i

theorem fieldEval_copyPoly (i : Fin 2) (p : FieldPoly (Fin 1)) (ω : Fin 2 → TemperedField) :
    fieldEval (copyPoly i p) ω = fieldEval p fun _ => ω i :=
  fieldEval_rename p (fun _ => i) ω

section Setup

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

namespace RadialSetup

omit [CompleteSpace H] in
theorem pairVec_eq (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (p q : FieldPoly (Fin 1)) :
    Ψ₂ (copyPoly 0 p * copyPoly 1 q) = pairVec (Ψ p) (Ψ q) := h.two_apply p q

/-- The scaling of two copies scales both vectors. -/
theorem scaleOp_pairVec (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (x y : H) :
    scaleOp Δ Ψ₂ s (pairVec x y) = pairVec (scaleOp Δ Ψ s x) (scaleOp Δ Ψ s y) := by
  have hc : ∀ y, Continuous fun x : H => pairVec x y := fun y =>
    continuous_pairVec.comp (continuous_id.prodMk continuous_const)
  have hc' : ∀ x, Continuous fun y : H => pairVec x y := fun x =>
    continuous_pairVec.comp (continuous_const.prodMk continuous_id)
  refine eq_of_eq_realization h.one (F := fun x => scaleOp Δ Ψ₂ s (pairVec x y))
    (G := fun x => pairVec (scaleOp Δ Ψ s x) (scaleOp Δ Ψ s y))
    ((scaleOp Δ Ψ₂ s).continuous.comp (hc y)) ((hc _).comp (scaleOp Δ Ψ s).continuous)
    (fun U hU => ?_) x
  refine eq_of_eq_realization h.one (F := fun y => scaleOp Δ Ψ₂ s (pairVec (Ψ U) y))
    (G := fun y => pairVec (scaleOp Δ Ψ s (Ψ U)) (scaleOp Δ Ψ s y))
    ((scaleOp Δ Ψ₂ s).continuous.comp (hc' _)) ((hc' _).comp (scaleOp Δ Ψ s).continuous)
    (fun V hV => ?_) y
  have h1 := scaleOp_spec h.scaling h.maps h.one hs hs1
  have h2 := scaleOp_spec h.scaling h.maps h.two hs hs1
  change scaleOp Δ Ψ₂ s (pairVec (Ψ U) (Ψ V)) = pairVec (scaleOp Δ Ψ s (Ψ U)) (scaleOp Δ Ψ s (Ψ V))
  rw [← h.pairVec_eq, h2.2.2 _ ((hU.copyPoly 0).mul (hV.copyPoly 1)), h1.2.2 U hU, h1.2.2 V hV,
    map_mul, mapTests_copyPoly, mapTests_copyPoly, h.pairVec_eq]

/-- The matrix elements of a scaling in an eigenbasis of products vanish on an interval only if the
matrix elements at the lowest exponent add up to zero. -/
theorem inner_eq_zero_of_scaleOp (h : RadialSetup Δ E vec Ψ Ψ₂ Q)
    {ζ ξ η : UniformSpace.Completion (H ⊗[ℝ] H)} {c M r₀ : ℝ} (hr0 : 0 ≤ r₀) (hr1 : r₀ < 1)
    (hzero : ∀ r ∈ Ioo r₀ 1, ⟪ζ, scaleOp Δ Ψ₂ r ξ⟫_ℝ = 0)
    (hlow : ∀ (l l' : ℝ) (x y : H), HasEnergy Δ vec l x → HasEnergy Δ vec l' y → l + l' ≤ M →
      ⟪pairVec x y, ξ⟫_ℝ = c * ⟪pairVec x y, η⟫_ℝ)
    (heta : ∀ (l l' : ℝ) (x y : H), HasEnergy Δ vec l x → HasEnergy Δ vec l' y → l + l' ≠ M →
      ⟪pairVec x y, η⟫_ℝ = 0) : c * ⟪ζ, η⟫_ℝ = 0 := by
  classical
  obtain ⟨J, e, lam, hlam0, hlamE, -⟩ := h.discrete
  obtain ⟨b, hb⟩ := exists_pairBasis e
  let μ : J × J → ℝ := fun p => lam p.1 + lam p.2
  let cf : J × J → ℝ := fun p => ⟪ζ, b p⟫_ℝ * ⟪b p, ξ⟫_ℝ
  have hsum : Summable fun p => |cf p| := (b.summable_inner_mul_inner ζ ξ).abs
  have hscale : ∀ r, 0 < r → r ≤ 1 → ∀ p, scaleOp Δ Ψ₂ r (b p) = r ^ μ p • b p := fun r hr hr' p => by
    rw [hb, h.scaleOp_pairVec hr hr', h.scaleOp_of_energy (hlamE p.1) hr hr',
      h.scaleOp_of_energy (hlamE p.2) hr hr', pairVec_smul_left, pairVec_smul_right, smul_smul,
      ← Real.rpow_add hr]
  have hval : ∀ r, 0 < r → r ≤ 1 → ⟪ζ, scaleOp Δ Ψ₂ r ξ⟫_ℝ = ∑' p, cf p * r ^ μ p :=
    fun r hr hr' => by
      rw [← b.tsum_inner_mul_inner]
      refine tsum_congr fun p => ?_
      rw [← (scaleOp_spec h.scaling h.maps h.two hr hr').2.1, hscale r hr hr', real_inner_smul_left]
      simp only [cf]
      ring
  have hlow' : ∀ p, μ p ≤ M → ⟪b p, ξ⟫_ℝ = c * ⟪b p, η⟫_ℝ := fun p hp => by
    rw [hb]
    exact hlow _ _ _ _ (hlamE p.1) (hlamE p.2) hp
  have heta' : ∀ p, μ p ≠ M → ⟪b p, η⟫_ℝ = 0 := fun p hp => by
    rw [hb]
    exact heta _ _ _ _ (hlamE p.1) (hlamE p.2) hp
  have h1 := tsum_exponent_eq_zero (c := cf) (μ := μ) (M := M) hsum
    (fun p => add_nonneg (hlam0 _) (hlam0 _)) hr0 hr1 (fun p hp => by
      simp only [cf]
      rw [hlow' p hp.le, heta' p hp.ne, mul_zero, mul_zero]) fun r hr => by
        rw [← hval r (hr0.trans_lt hr.1) hr.2.le]
        exact hzero r hr
  rw [← b.tsum_inner_mul_inner, ← tsum_mul_left, ← h1]
  refine tsum_congr fun p => ?_
  by_cases hp : μ p = M
  · rw [if_pos hp]
    simp only [cf]
    rw [hlow' p hp.le]
    ring
  · rw [if_neg hp, heta' p hp, mul_zero, mul_zero]

end RadialSetup

end Setup

end IsingMag
