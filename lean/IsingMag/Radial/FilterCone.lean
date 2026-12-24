-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.Cone
public import IsingMag.Radial.FilterEnergy
public import IsingMag.Radial.FilterFamily
public import IsingMag.Radial.FilterTests

/-!
# The matrices of the overlap filters at the first even energy

The operators of the filters with values in `[0, 1]`, compressed to the vectors `v ⊗ Ω - Ω ⊗ v` of the
first even energy, form a family that is closed under adjoints and under `1 - M`, and the products of
its members have nonnegative matrix elements between the vectors of nonnegative smears.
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

variable (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) (o : Ops Δ Ψ Ψ₂)

include hS

/-! ### Filters keep the antisymmetric vectors -/

omit hS in
/-- An operator that is invariant under conjugation by an isometric involution commutes with it. -/
theorem commute_of_conj {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    {R T : 𝓗 →L[ℝ] 𝓗} (hR : ∀ x y, ⟪R x, R y⟫_ℝ = ⟪x, y⟫_ℝ) (hRR : ∀ x, R (R x) = x)
    (h : ∀ x y, ⟪R x, T (R y)⟫_ℝ = ⟪x, T y⟫_ℝ) (y : 𝓗) : R (T y) = T (R y) := by
  refine ext_inner_left ℝ fun x => ?_
  rw [← hRR x, hR, h]

omit hS [CompleteSpace H] in
theorem swapMap_swapMap (U : FieldPoly (Fin 2)) : swapMap (swapMap U) = U := by
  unfold swapMap twist
  rw [MvPolynomial.rename_rename]
  refine Eq.trans ?_ (MvPolynomial.rename_id_apply U)
  congr 1
  congr 1
  funext x
  exact Prod.ext (Equiv.swap_apply_self _ _ _) rfl

theorem W_W (x) : o.W (o.W x) = x := by
  have h : o.W ∘L o.W = ContinuousLinearMap.id ℝ _ := operator_ext hS.two fun U hU => by
    rw [ContinuousLinearMap.comp_apply, o.W_apply U hU,
      o.W_apply _ ((isSymm_swap hS.inputs).ball U hU), swapMap_swapMap]
    rfl
  exact congrArg (fun T : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] _ => T x) h

theorem filter_keeps {s : ℝ} (hs : 0 < s) {f : Filt s}
    {T : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
    (hT : IsOp Δ Ψ₂ s (f.val Q) T) {u} (hu : u ∈ antiSpace o) : T u ∈ antiSpace o := by
  obtain ⟨h0, h1, h2⟩ := hu
  have hflip (i : Fin 2) := commute_of_conj (o.F₂_inner i) (F₂_F₂ hS o i)
    (Filt.flip_conj hS.inputs hS.overlap hS.integrable hS.two hs i hT (o.F₂_apply i))
  have hswap := commute_of_conj o.W_inner (W_W hS o)
    (Filt.swap_conj hS.inputs hS.overlap hS.integrable hS.two hs hT o.W_apply)
  refine ⟨?_, ?_, ?_⟩
  · rw [hflip, h0]
  · rw [hflip, h1]
  · rw [hswap, h2, map_neg]

theorem isOp_scaling {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    IsOp Δ Ψ₂ s ((Filt.one hs1).val Q) (o.S₂ s) :=
  isOp_one hS.integrable hS.two hs hs1.le (o.S₂_apply s hs hs1.le)

/-! ### The projection -/

/-- The adjoint of the isometry `iotaL`. -/
theorem exists_iotaStar : ∃ K : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] firstSpace Δ E vec,
    ∀ u v, ⟪v, K u⟫_ℝ = ⟪iotaL Δ E vec v, u⟫_ℝ := by
  haveI := firstSpace_finite hS
  haveI : CompleteSpace (firstSpace Δ E vec) := FiniteDimensional.complete ℝ _
  refine ⟨ContinuousLinearMap.adjoint (LinearMap.toContinuousLinearMap (iotaL Δ E vec)),
    fun u v => ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem anti_tendsto {K : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] firstSpace Δ E vec}
    (hK : ∀ u v, ⟪v, K u⟫_ℝ = ⟪iotaL Δ E vec v, u⟫_ℝ) {u} (hu : u ∈ antiSpace o) :
    Tendsto (fun s : ℝ => (s ^ E)⁻¹ • o.S₂ s u) (𝓝[>] 0) (𝓝 (iotaL Δ E vec (K u))) := by
  set y := iotaL Δ E vec (K u) with hy
  have h1 := anti_tendsto_zero hS o ((antiSpace o).sub_mem hu (iotaL_mem hS o (K u))) fun x => by
    rw [inner_sub_right, inner_iotaL hS, hK, sub_self]
  have h2 := h1.add_const y
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
  have h3 : s ^ E ≠ 0 := (Real.rpow_pos_of_pos hs.1 E).ne'
  rw [map_sub, S₂_iotaL hS o hs.1 hs.2.le, smul_sub, smul_smul, inv_mul_cancel₀ h3, one_smul,
    sub_add_cancel]

/-! ### Vectors of nonnegative smears -/

theorem vec_wedge {k : ℕ} {f : Fin k → OffTest}
    (hf : ∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) :
    Ψ₂ (wedgePoly f) = pair (vec k fun i => (f i).1) (vacuum vec)
      - pair (vacuum vec) (vec k fun i => (f i).1) := by
  have h1 (i : Fin 2) : embed i (∏ j, MvPolynomial.X (0, f j))
      = ∏ j, MvPolynomial.X (i, f j) := by
    unfold embed
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ => MvPolynomial.rename_X _ _
  have h2 : wedgePoly f = embed 0 (∏ j, MvPolynomial.X (0, f j)) * embed 1 1
      - embed 0 1 * embed 1 (∏ j, MvPolynomial.X (0, f j)) := by
    rw [h1, h1, map_one, map_one, mul_one, one_mul]
    rfl
  rw [h2, map_sub, two_embed hS, two_embed hS, ← vacuum_eq hS,
    hS.one_apply k f fun i => (ballTest_iff _).mpr (hf i)]

theorem wedge_mem {k : ℕ} (hk : Even k) {f : Fin k → OffTest}
    (hf : ∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) : Ψ₂ (wedgePoly f) ∈ antiSpace o := by
  have h1 : o.F (vec k fun i => (f i).1) = vec k fun i => (f i).1 := by
    rw [F_vec hS o fun i => (ballTest_iff _).mpr (hf i), hk.neg_one_pow, one_smul]
  rw [vec_wedge hS hf]
  refine ⟨?_, ?_, ?_⟩
  · rw [map_sub, F₂_pair_zero hS, F₂_pair_zero hS, h1, F_vacuum hS]
  · rw [map_sub, F₂_pair_one hS, F₂_pair_one hS, h1, F_vacuum hS]
  · rw [map_sub, W_pair hS, W_pair hS, neg_sub]

theorem inner_wedge {k : ℕ} {f : Fin k → OffTest}
    (hf : ∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) (v : firstSpace Δ E vec) :
    ⟪iotaL Δ E vec v, Ψ₂ (wedgePoly f)⟫_ℝ = √2 * ⟪(v : H), vec k fun i => (f i).1⟫_ℝ := by
  have h1 : ⟪(v : H), vacuum vec⟫_ℝ = 0 :=
    energy_orthogonal hS v.2.1 (energy_vacuum hS) (first_pos hS).ne'
  rw [vec_wedge hS hf]
  change ⟪(√2)⁻¹ • (pair (v : H) (vacuum vec) - pair (vacuum vec) (v : H)), _⟫_ℝ = _
  rw [real_inner_smul_left, inner_sub_left, inner_sub_right, inner_sub_right, inner_pair,
    inner_pair, inner_pair, inner_pair, h1, inner_vacuum hS]
  have h4 : √2 ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num)]
  ring

/-- A vector of the first even energy that is orthogonal to all products of an even number of
nonnegative smears vanishes. -/
theorem eq_zero_of_nonneg {v : H} (hv : IsSpinEven vec v)
    (h : ∀ (k : ℕ) (f : Fin k → OffTest), Even k →
      (∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) → (∀ i x, 0 ≤ (f i).1 x) →
        ⟪v, vec k fun i => (f i).1⟫_ℝ = 0) : v = 0 := by
  classical
  refine eq_of_vec hS fun k f hf => ?_
  rw [inner_zero_left]
  rcases Nat.even_or_odd k with hk | hk
  swap
  · exact hv k f hk hf
  choose g h' hball hg hh hfg using fun i =>
    nonneg_split (offTest (f i) (hf i)) ((ballTest_iff _).mp (hf i))
  let G : Fin 2 → Fin k → OffTest := ![g, h']
  let c : Fin 2 → ℝ := ![1, -1]
  have hG (j : Fin 2) (i : Fin k) : tsupport ((G j i).1 : Space → ℝ) ⊆ unitBall := by
    fin_cases j
    · exact (hball i).1
    · exact (hball i).2
  have hG0 (j : Fin 2) (i : Fin k) (x : Space) : 0 ≤ (G j i).1 x := by
    fin_cases j
    · exact hg i x
    · exact hh i x
  let q : FieldPoly (Fin 1) := ∑ σ : Fin k → Fin 2,
    MvPolynomial.C (∏ i, c (σ i)) * ∏ i, MvPolynomial.X (0, G (σ i) i)
  have hq : Ψ (∏ i, MvPolynomial.X (0, offTest (f i) (hf i))) = Ψ q := by
    refine psi_congr hS.one
      (region_prod fun i _ => region_X ((ballTest_iff _).mp (hf i)))
      (region_sum fun σ _ => region_mul (region_C _) (region_prod fun i _ => region_X (hG _ _)))
      fun ω => ?_
    have h1 (i : Fin k) : ω 0 (offTest (f i) (hf i)).1 = ∑ j : Fin 2, c j * ω 0 (G j i).1 := by
      have h2 : (offTest (f i) (hf i)).1 = (g i).1 - (h' i).1 := SchwartzMap.ext fun x => hfg i x
      rw [h2, map_sub, Fin.sum_univ_two]
      simp [c, G, sub_eq_add_neg]
    rw [eval_prod]
    simp only [eval_X, h1, q, eval_sum, eval_mul, eval_C, eval_prod]
    rw [Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]
  rw [vec_eq hS f hf, hq, map_sum, inner_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [MvPolynomial.C_mul', map_smul, real_inner_smul_right,
    hS.one_apply k (fun i => G (σ i) i) fun i => (ballTest_iff _).mpr (hG _ _),
    h k (fun i => G (σ i) i) hk (fun i => hG _ _) fun i x => hG0 _ _ x, mul_zero]

end OverlapFilter

end IsingMag
