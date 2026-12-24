-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.FilterEnergy
public import IsingMag.Radial.FilterVec

/-!
# Moving products along a segment

The special conformal generators annihilate the vectors of the first even energy, because the energy
would be lowered by one.  So the pairing of such a vector with a product does not change while the
product moves along a segment and its tests stay in the unit ball without its centre.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace BoundedContinuousFunction LineDeriv TensorProduct

namespace IsingMag

namespace OverlapFilter

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

theorem tsupport_dirDeriv (a : Space) (f : 𝓢(Space, ℝ)) :
    tsupport ((∂_{a} f : 𝓢(Space, ℝ)) : Space → ℝ) ⊆ tsupport (f : Space → ℝ) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closure
  by_contra h
  have h1 : fderiv ℝ (f : Space → ℝ) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h2 => h (tsupport_fderiv_subset ℝ h2)
  refine hx ?_
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, h1]
  rfl

theorem ballTest_dirDeriv (a : Space) {f : 𝓢(Space, ℝ)} (hf : BallTest f) :
    BallTest (∂_{a} f : 𝓢(Space, ℝ)) :=
  ⟨hf.1.of_isClosed_subset isClosed_closure (tsupport_dirDeriv a f),
    (tsupport_dirDeriv a f).trans hf.2⟩

theorem ballTest_update {k : ℕ} {f : Fin k → 𝓢(Space, ℝ)} (hf : ∀ i, BallTest (f i)) (l : Fin k)
    {g : 𝓢(Space, ℝ)} (hg : BallTest g) (i : Fin k) : BallTest (Function.update f l g i) := by
  by_cases h : i = l
  · subst h; rwa [Function.update_self]
  · rw [Function.update_of_ne h]; exact hf i

theorem prod_update_field {k : ℕ} (ω : TemperedField) (f : Fin k → 𝓢(Space, ℝ)) (l : Fin k)
    (g : 𝓢(Space, ℝ)) : ∏ i, ω (Function.update f l g i)
      = ω g * ∏ i ∈ Finset.univ \ {l}, ω (f i) := by
  have h : (fun i => ω (Function.update f l g i)) = Function.update (fun i => ω (f i)) l (ω g) := by
    funext i
    by_cases h : i = l
    · subst h; simp
    · simp [Function.update_of_ne h]
  rw [h, Finset.prod_update_of_mem (Finset.mem_univ l)]

theorem one_lt_first (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) : 1 < E := by
  obtain ⟨h0, w, hw, hE, he⟩ := hS.least.1
  have h1 := hS.inputs.limit.lower
  rcases hS.first.even E w hw hE he with h2 | h2
  · linarith [h2.1]
  · linarith

/-- The sum over the points of the derivatives of a product is orthogonal to the first even energy. -/
theorem sum_deriv_eq_zero (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) {v : H} (hv : HasEnergy Δ vec E v)
    (he : IsSpinEven vec v) (a : Space) {k : ℕ} {f : Fin k → 𝓢(Space, ℝ)}
    (hf : ∀ i, BallTest (f i)) :
    ∑ l, ⟪v, vec k (Function.update f l (∂_{a} (f l)))⟫_ℝ = 0 := by
  obtain ⟨P, K, J, h1, -, -, -, h2, -⟩ := hS.generators
  have hE := one_lt_first hS
  have hK (i : Fin 3) : K i v = 0 := by
    by_contra h0
    have h3 : IsSpinEven vec (K i v) := fun k f hk hf => by
      rw [h2 i E v hv k f (fun l => ∂_{EuclideanSpace.single i (1 : ℝ)} (f l)) hf fun l x => rfl,
        Finset.sum_eq_zero fun l _ => ?_, neg_zero]
      exact he k _ hk (ballTest_update hf l (ballTest_dirDeriv _ (hf l)))
    have h4 := hS.least.2 ⟨by linarith, K i v, h0, (h1 i E v hv).2, h3⟩
    linarith
  have h3 (i : Fin 3) :
      ∑ l, ⟪v, vec k (Function.update f l (∂_{EuclideanSpace.single i (1 : ℝ)} (f l)))⟫_ℝ = 0 := by
    have h4 := h2 i E v hv k f (fun l => ∂_{EuclideanSpace.single i (1 : ℝ)} (f l)) hf fun l x => rfl
    rw [hK, inner_zero_left] at h4
    linarith
  have h4 (l : Fin k) : vec k (Function.update f l (∂_{a} (f l)))
      = ∑ i : Fin 3, a i • vec k (Function.update f l (∂_{EuclideanSpace.single i (1 : ℝ)} (f l))) := by
    refine vec_combination hS Finset.univ (fun i => a i)
      (F := fun i => Function.update f l (∂_{EuclideanSpace.single i (1 : ℝ)} (f l)))
      (fun i => ballTest_update hf l (ballTest_dirDeriv _ (hf l)))
      (ballTest_update hf l (ballTest_dirDeriv _ (hf l))) fun ω => ?_
    have h5 : (∂_{a} (f l) : 𝓢(Space, ℝ))
        = ∑ i : Fin 3, a i • (∂_{EuclideanSpace.single i (1 : ℝ)} (f l) : 𝓢(Space, ℝ)) := by
      refine SchwartzMap.ext fun x => ?_
      have h6 : a = ∑ i : Fin 3, a i • EuclideanSpace.single i (1 : ℝ) := by
        ext j
        simp [Pi.single_apply]
      rw [SchwartzMap.sum_apply]
      simp only [SchwartzMap.smul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
      conv_lhs => rw [h6]
      rw [map_sum]
      simp only [map_smul]
    simp only [prod_update_field]
    rw [h5, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_assoc]
  simp only [h4, inner_sum, real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.mul_sum, h3, mul_zero]

/-- The test moved by `a`. -/
noncomputable def moveTest (a : Space) (f : 𝓢(Space, ℝ)) : 𝓢(Space, ℝ) :=
  f.compSubConstCLM ℝ a

theorem moveTest_apply (a : Space) (f : 𝓢(Space, ℝ)) (x : Space) : moveTest a f x = f (x - a) := rfl

theorem tsupport_moveTest (a : Space) (f : 𝓢(Space, ℝ)) {x : Space}
    (hx : x ∈ tsupport (moveTest a f : Space → ℝ)) : x - a ∈ tsupport (f : Space → ℝ) := by
  have hcl : IsClosed {x : Space | x - a ∈ tsupport (f : Space → ℝ)} :=
    isClosed_closure.preimage (continuous_id.sub continuous_const)
  exact closure_minimal (fun y hy => subset_closure (a := y - a) hy) hcl hx

/-- The second-order bound for a moved test. -/
theorem move_second_order {f : 𝓢(Space, ℝ)} (hf : HasCompactSupport f) (a : Space) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (s t : ℝ) (x : Space), |moveTest (s • a) f x - moveTest (t • a) f x
      - (s - t) * fderiv ℝ f (x - t • a) (-a)| ≤ L * |s - t| ^ 2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ (f : Space → ℝ)) :=
    (f.smooth (⊤ : ℕ∞)).fderiv_right (by norm_cast)
  obtain ⟨C, hC⟩ := h1.lipschitzWith_of_hasCompactSupport (hf.fderiv ℝ) one_ne_zero
  refine ⟨C * ‖a‖ ^ 2, by positivity, fun s t x => ?_⟩
  set y₀ := x - t • a with hy₀
  set y₁ := x - s • a with hy₁
  have hd : y₁ - y₀ = (s - t) • (-a) := by rw [hy₀, hy₁, smul_neg, sub_smul]; abel
  have hdn : ‖y₁ - y₀‖ = |s - t| * ‖a‖ := by rw [hd, norm_smul, norm_neg, Real.norm_eq_abs]
  have h2 := (convex_segment y₀ y₁).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := f)
    (φ := fderiv ℝ f y₀) (C := C * ‖y₁ - y₀‖) (fun z _ => f.differentiableAt) (fun z hz => ?_)
    (left_mem_segment ℝ y₀ y₁) (right_mem_segment ℝ y₀ y₁)
  · rw [hd, map_smul, smul_eq_mul, ← hd, hdn, Real.norm_eq_abs] at h2
    refine h2.trans (le_of_eq ?_)
    ring
  · have h3 := hC.dist_le_mul z y₀
    rw [dist_eq_norm, dist_eq_norm] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
    exact norm_sub_le_of_mem_segment hz

/-- The pairing with a vector of the first even energy does not change along a segment. -/
theorem move_straight (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) {v : H} (hv : HasEnergy Δ vec E v)
    (he : IsSpinEven vec v) (a : Space) {k : ℕ} {f : Fin k → 𝓢(Space, ℝ)}
    (hf : ∀ i, BallTest (f i))
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ x ∈ tsupport (f i : Space → ℝ), x + t • a ∈ puncturedBall) :
    ⟪v, vec k fun i => moveTest a (f i)⟫_ℝ = ⟪v, vec k f⟫_ℝ := by
  classical
  let K : Set Space := ⋃ i, (fun p : Space × ℝ => p.1 + p.2 • a) ''
    (tsupport (f i : Space → ℝ) ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_iUnion fun i =>
    ((show IsCompact (tsupport (f i : Space → ℝ)) from (hf i).1).prod isCompact_Icc).image
      (by fun_prop)
  have hKb : K ⊆ puncturedBall := by
    refine iUnion_subset fun i => ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hpath p.2 hp.2 i p.1 hp.1
  have hsupp {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin k) :
      tsupport (moveTest (t • a) (f i) : Space → ℝ) ⊆ K := fun x hx =>
    mem_iUnion.mpr ⟨i, (x - t • a, t), ⟨tsupport_moveTest _ _ hx, ht⟩, by simp⟩
  obtain ⟨B, hB⟩ := exists_multilinear hS hK hKb k v
  let c : ℝ → Fin k → TestS K := fun t i =>
    if h : t ∈ Icc (0 : ℝ) 1 then ofTest (moveTest (t • a) (f i)) (hsupp h i) else 0
  have hc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin k) :
      toTest (c t i) = moveTest (t • a) (f i) := by
    simp only [c, dif_pos ht, toTest_ofTest]
  have hG {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      B (c t) = ⟪v, vec k fun i => moveTest (t • a) (f i)⟫_ℝ := by
    rw [hB]
    simp only [hc ht]
  have hderiv {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s => B (c s)) 0 (Icc 0 1) t := by
    let c' : Fin k → TestS K := fun i =>
      ofTest (∂_{-a} (moveTest (t • a) (f i))) ((tsupport_dirDeriv _ _).trans (hsupp ht i))
    have h1 : HasDerivWithinAt c c' (Icc 0 1) t := by
      rw [hasDerivWithinAt_pi]
      intro i
      obtain ⟨L, hL, hLb⟩ := move_second_order (hf i).1 a
      rw [hasDerivWithinAt_iff_isLittleO]
      refine Asymptotics.IsBigO.trans_isLittleO (g := fun s : ℝ => ‖s - t‖ ^ 2)
        (Asymptotics.IsBigO.of_bound L ?_)
        ((Asymptotics.isLittleO_pow_sub_sub t one_lt_two).mono nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [norm_pow, norm_norm, Real.norm_eq_abs]
      rw [← norm_testFun]
      refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
      have h2 : testFun (c s i - c t i - (s - t) • c' i) x = moveTest (s • a) (f i) x
          - moveTest (t • a) (f i) x - (s - t) * fderiv ℝ (f i) (x - t • a) (-a) := by
        have h3 : testFun (c s i) x = moveTest (s • a) (f i) x := by rw [← toTest_apply, hc hs]
        have h4 : testFun (c t i) x = moveTest (t • a) (f i) x := by rw [← toTest_apply, hc ht]
        have h5 : testFun (c' i) x = fderiv ℝ (f i) (x - t • a) (-a) := by
          change (∂_{-a} (moveTest (t • a) (f i)) : 𝓢(Space, ℝ)) x = _
          rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
          have h6 : (moveTest (t • a) (f i) : Space → ℝ) = fun x => f i (x - t • a) := rfl
          rw [h6, fderiv_comp_sub]
        change testFun (c s i) x - testFun (c t i) x - (s - t) * testFun (c' i) x = _
        rw [h3, h4, h5]
      rw [h2, Real.norm_eq_abs]
      exact hLb s t x
    have h2 := (B.hasFDerivAt (c t)).comp_hasDerivWithinAt t h1
    have h3 : B.linearDeriv (c t) c' = 0 := by
      rw [ContinuousMultilinearMap.linearDeriv_apply]
      have h4 (i : Fin k) : B (Function.update (c t) i (c' i))
          = ⟪v, vec k (Function.update (fun j => moveTest (t • a) (f j)) i
            (∂_{-a} (moveTest (t • a) (f i))))⟫_ℝ := by
        rw [hB]
        congr 2
        funext j
        by_cases h : j = i
        · subst h
          rw [Function.update_self, Function.update_self]
          exact toTest_ofTest _ _
        · rw [Function.update_of_ne h, Function.update_of_ne h, hc ht]
      simp only [h4]
      exact sum_deriv_eq_zero hS hv he (-a) fun i =>
        ⟨hK.of_isClosed_subset isClosed_closure (hsupp ht i), (hsupp ht i).trans hKb⟩
    rw [h3] at h2
    exact h2
  have hconst := constant_of_derivWithin_zero (f := fun s => B (c s)) (a := 0) (b := 1)
    (fun t ht => (hderiv ht).differentiableWithinAt)
    (fun t ht => (hderiv ⟨ht.1, ht.2.le⟩).derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ⟨ht.1, ht.2.le⟩)) 1 ⟨zero_le_one, le_rfl⟩
  change B (c 1) = B (c 0) at hconst
  rw [hG ⟨zero_le_one, le_rfl⟩, hG ⟨le_rfl, zero_le_one⟩] at hconst
  have h0 (i : Fin k) : moveTest ((0 : ℝ) • a) (f i) = f i :=
    SchwartzMap.ext fun x => by rw [moveTest_apply, zero_smul, sub_zero]
  simpa only [one_smul, h0] using hconst

end OverlapFilter

end IsingMag
