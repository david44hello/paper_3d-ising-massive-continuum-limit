-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.FilterMaps

/-!
# The tensor square of the radial space

Tensor products of vectors of the radial space, the action of scalings, sign changes, the exchange and
rotations on them, and the density of the vectors of products of smeared spins.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

namespace OverlapFilter

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Tensor products of two vectors -/

/-- The tensor product of two vectors in the completed tensor square. -/
noncomputable def pair (v w : H) : UniformSpace.Completion (H ⊗[ℝ] H) :=
  ((v ⊗ₜ[ℝ] w : H ⊗[ℝ] H) : UniformSpace.Completion (H ⊗[ℝ] H))

theorem inner_pair (v w v' w' : H) : ⟪pair v w, pair v' w'⟫_ℝ = ⟪v, v'⟫_ℝ * ⟪w, w'⟫_ℝ := by
  unfold pair
  rw [UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul]

theorem pair_add_left (v v' w : H) : pair (v + v') w = pair v w + pair v' w := by
  unfold pair
  rw [TensorProduct.add_tmul, UniformSpace.Completion.coe_add]

theorem pair_add_right (v w w' : H) : pair v (w + w') = pair v w + pair v w' := by
  unfold pair
  rw [TensorProduct.tmul_add, UniformSpace.Completion.coe_add]

theorem pair_smul_left (c : ℝ) (v w : H) : pair (c • v) w = c • pair v w := by
  unfold pair
  rw [← TensorProduct.smul_tmul', UniformSpace.Completion.coe_smul]

theorem pair_smul_right (c : ℝ) (v w : H) : pair v (c • w) = c • pair v w := by
  unfold pair
  rw [TensorProduct.tmul_smul, UniformSpace.Completion.coe_smul]

theorem pair_zero_left (w : H) : pair 0 w = 0 := by
  have h := pair_smul_left 0 (0 : H) w
  simpa using h

theorem pair_zero_right (v : H) : pair v 0 = 0 := by
  have h := pair_smul_right 0 v (0 : H)
  simpa using h

theorem continuous_pair : Continuous fun x : H × H => pair x.1 x.2 :=
  (UniformSpace.Completion.continuous_coe _).comp TensorProduct.continuous_tmul

/-- A vector orthogonal to all tensor products vanishes. -/
theorem eq_zero_of_pair {x : UniformSpace.Completion (H ⊗[ℝ] H)}
    (h : ∀ v w : H, ⟪pair v w, x⟫_ℝ = 0) : x = 0 := by
  have h1 (t : H ⊗[ℝ] H) : ⟪(t : UniformSpace.Completion (H ⊗[ℝ] H)), x⟫_ℝ = 0 := by
    induction t using TensorProduct.induction_on with
    | zero => rw [UniformSpace.Completion.coe_zero, inner_zero_left]
    | tmul v w => exact h v w
    | add s t hs ht => rw [UniformSpace.Completion.coe_add, inner_add_left, hs, ht, add_zero]
  have h2 : ∀ y : UniformSpace.Completion (H ⊗[ℝ] H), ⟪y, x⟫_ℝ = 0 := fun y =>
    congrFun (Continuous.ext_on (UniformSpace.Completion.denseRange_coe (α := H ⊗[ℝ] H))
      (f := fun y => ⟪y, x⟫_ℝ) (g := fun _ => 0) (continuous_id.inner continuous_const)
      continuous_const (by rintro _ ⟨t, rfl⟩; exact h1 t)) y
  exact inner_self_eq_zero.mp (h2 x)

/-- The tensor products of an orthonormal basis. -/
theorem exists_pair_basis {J : Type} (e : HilbertBasis J ℝ H) :
    ∃ b : HilbertBasis (J × J) ℝ (UniformSpace.Completion (H ⊗[ℝ] H)),
      ∀ i, b i = pair (e i.1) (e i.2) := by
  classical
  have ho : Orthonormal ℝ fun i : J × J => pair (e i.1) (e i.2) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_pair, orthonormal_iff_ite.mp e.orthonormal, orthonormal_iff_ite.mp e.orthonormal]
    by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2 <;> simp [h1, h2, Prod.ext_iff]
  have hdense : ∀ (f g : H → ℝ), Continuous f → Continuous g → (∀ v w, f (v + w) = f v + f w) →
      (∀ (c : ℝ) v, f (c • v) = c * f v) → (∀ v w, g (v + w) = g v + g w) →
      (∀ (c : ℝ) v, g (c • v) = c * g v) → (∀ j, f (e j) = g (e j)) → ∀ v, f v = g v := by
    intro f g hf hg hfa hfs hga hgs h v
    have hd : Dense (Submodule.span ℝ (Set.range e) : Set H) :=
      Submodule.dense_iff_topologicalClosure_eq_top.mpr e.dense_span
    refine congrFun (Continuous.ext_on hd hf hg fun x hx => ?_) v
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact h j
    | zero =>
      have h1 := hfs 0 0
      have h2 := hgs 0 0
      simp only [zero_smul, zero_mul] at h1 h2
      rw [h1, h2]
    | add x y _ _ hx hy => rw [hfa, hga, hx, hy]
    | smul c x _ hx => rw [hfs, hgs, hx]
  have hbot : (Submodule.span ℝ (Set.range fun i : J × J => pair (e i.1) (e i.2)))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    have h1 (i j : J) : ⟪pair (e i) (e j), x⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ x).mp hx _ (Submodule.subset_span ⟨(i, j), rfl⟩)
    have h2 (v : H) (j : J) : ⟪pair v (e j), x⟫_ℝ = 0 := by
      refine hdense (fun v => ⟪pair v (e j), x⟫_ℝ) (fun _ => 0)
        ((continuous_pair.comp (continuous_id.prodMk continuous_const)).inner continuous_const)
        continuous_const (fun v w => ?_) (fun c v => ?_) (by simp) (by simp) (fun i => h1 i j) v
      · change ⟪pair (v + w) (e j), x⟫_ℝ = _
        rw [pair_add_left, inner_add_left]
      · change ⟪pair (c • v) (e j), x⟫_ℝ = _
        rw [pair_smul_left, real_inner_smul_left]
    refine eq_zero_of_pair fun v w => ?_
    refine hdense (fun w => ⟪pair v w, x⟫_ℝ) (fun _ => 0)
      ((continuous_pair.comp (continuous_const.prodMk continuous_id)).inner continuous_const)
      continuous_const (fun w w' => ?_) (fun c w => ?_) (by simp) (by simp) (fun j => h2 v j) w
    · change ⟪pair v (w + w'), x⟫_ℝ = _
      rw [pair_add_right, inner_add_left]
    · change ⟪pair v (c • w), x⟫_ℝ = _
      rw [pair_smul_right, real_inner_smul_left]
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot ho hbot, fun i => by
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]⟩

/-! ### Polynomials of one copy inside two copies -/

/-- A polynomial of one copy as a polynomial of the copy `i`. -/
noncomputable def embed (i : Fin 2) : FieldPoly (Fin 1) →ₐ[ℝ] FieldPoly (Fin 2) :=
  MvPolynomial.rename fun x => (i, x.2)

theorem region_embed {U : Set Space} (i : Fin 2) {p : FieldPoly (Fin 1)} (hp : InRegion U p) :
    InRegion U (embed i p) :=
  region_rename (fun x => (i, x.2)) (fun _ hx => hx) hp

theorem mapTests_embed (θ : OffTest → OffTest) (i : Fin 2) (p : FieldPoly (Fin 1)) :
    mapTests θ (embed i p) = embed i (mapTests θ p) := by
  unfold mapTests embed
  rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
  rfl

theorem flipMap_embed_same (i : Fin 2) (p : FieldPoly (Fin 1)) :
    flipMap {i} (embed i p) = embed i (flipMap univ p) := by
  unfold flipMap twist embed
  rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
  congr 1
  congr 1
  funext x
  simp only [Function.comp_apply, id]
  rw [flipTest_mem (by simp), flipTest_mem (by simp)]

theorem flipMap_embed_ne {i j : Fin 2} (h : j ≠ i) (p : FieldPoly (Fin 1)) :
    flipMap {i} (embed j p) = embed j p := by
  unfold flipMap twist embed
  rw [MvPolynomial.rename_rename]
  congr 1
  congr 1
  funext x
  simp only [Function.comp_apply, id]
  rw [flipTest_notMem (by simpa using h)]
  rfl

theorem swapMap_embed (i : Fin 2) (p : FieldPoly (Fin 1)) :
    swapMap (embed i p) = embed (Equiv.swap (0 : Fin 2) 1 i) p := by
  unfold swapMap twist embed
  rw [MvPolynomial.rename_rename]
  rfl

/-! ### One copy -/

theorem ballTest_iff (f : OffTest) : BallTest f.1 ↔ tsupport (f.1 : Space → ℝ) ⊆ unitBall := by
  constructor
  · exact fun h x hx => (h.2 hx).2
  · exact fun h => ⟨f.2.1, fun x hx => ⟨fun h0 => f.2.2 (h0 ▸ hx), h hx⟩⟩

/-- A test in the ball as a test off the origin. -/
def offTest (f : 𝓢(Space, ℝ)) (hf : BallTest f) : OffTest :=
  ⟨f, hf.1, fun h => (hf.2 h).1 rfl⟩

/-- The monomials of tests in the unit ball span the polynomials there. -/
theorem ball_span (p : FieldPoly (Fin 1)) (hp : InRegion unitBall p) :
    p ∈ Submodule.span ℝ {r : FieldPoly (Fin 1) | ∃ (k : ℕ) (f : Fin k → OffTest),
      (∀ i, BallTest (f i).1) ∧ r = ∏ i, MvPolynomial.X (0, f i)} := by
  have h1 : p ∈ Subalgebra.toSubmodule (MvPolynomial.supported ℝ
      {x : Fin 1 × OffTest | tsupport (x.2.1 : Space → ℝ) ⊆ unitBall}) := hp
  rw [MvPolynomial.supported, Algebra.adjoin_eq_span] at h1
  refine Submodule.span_mono ?_ h1
  intro r hr
  obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hr
  choose x hx hxr using fun i : Fin l.length => hl (l.get i) (l.get_mem i)
  refine ⟨l.length, fun i => (x i).2, fun i => (ballTest_iff _).mpr (hx i), ?_⟩
  rw [← List.prod_ofFn]
  congr 1
  refine (List.ofFn_get l).symm.trans ?_
  congr 1
  funext i
  rw [← hxr i]
  congr 1
  exact Prod.ext (Subsingleton.elim _ _) rfl

variable {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

theorem vec_eq (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) {k : ℕ} (f : Fin k → 𝓢(Space, ℝ))
    (hf : ∀ i, BallTest (f i)) :
    vec k f = Ψ (∏ i, MvPolynomial.X (0, offTest (f i) (hf i))) :=
  (hS.one_apply k (fun i => offTest (f i) (hf i)) hf).symm

/-- Two linear functions of the polynomials in the ball agree if they agree on the products of smeared
spins. -/
theorem ball_ext {G : Type*} [AddCommGroup G] [Module ℝ G] {L L' : FieldPoly (Fin 1) →ₗ[ℝ] G}
    (h : ∀ (k : ℕ) (f : Fin k → OffTest), (∀ i, BallTest (f i).1) →
      L (∏ i, MvPolynomial.X (0, f i)) = L' (∏ i, MvPolynomial.X (0, f i)))
    {p : FieldPoly (Fin 1)} (hp : InRegion unitBall p) : L p = L' p := by
  have h1 := ball_span p hp
  clear hp
  induction h1 using Submodule.span_induction with
  | mem x hx => obtain ⟨k, f, hf, rfl⟩ := hx; exact h k f hf
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

/-- A vector is determined by its pairings with the vectors of products. -/
theorem eq_of_vec (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) {v w : H}
    (h : ∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)), (∀ i, BallTest (f i)) →
      ⟪v, vec k f⟫_ℝ = ⟪w, vec k f⟫_ℝ) : v = w := by
  refine vector_ext hS.one fun W hW => ?_
  rw [real_inner_comm, real_inner_comm w]
  refine ball_ext (L := (innerSL ℝ v).toLinearMap ∘ₗ Ψ) (L' := (innerSL ℝ w).toLinearMap ∘ₗ Ψ)
    (fun k f hf => ?_) hW
  have h1 := h k (fun i => (f i).1) hf
  rw [← hS.one_apply k f hf] at h1
  exact h1

/-- The vector depends only on the values of the polynomial. -/
theorem psi_congr {n : ℕ} {𝓗 : Type} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    {Ψ : FieldPoly (Fin n) →ₗ[ℝ] 𝓗} (hΨ : IsRealization Δ n Ψ) {p q : FieldPoly (Fin n)}
    (hp : InRegion unitBall p) (hq : InRegion unitBall q) (h : ∀ ω, fieldEval p ω = fieldEval q ω) :
    Ψ p = Ψ q := by
  refine vector_ext hΨ fun W hW => ?_
  rw [hΨ.inner_eq _ (invMap_spec Δ) W p hW hp, hΨ.inner_eq _ (invMap_spec Δ) W q hW hq]
  unfold fieldMean
  simp only [eval_mul, h]

theorem vacuum_eq (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) : vacuum vec = Ψ 1 := by
  have h := hS.one_apply 0 Fin.elim0 fun i => i.elim0
  simp only [Finset.univ_eq_empty, Finset.prod_empty] at h
  rw [h]
  unfold vacuum
  congr 1
  funext i
  exact i.elim0

theorem inner_vacuum (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) : ⟪vacuum vec, vacuum vec⟫_ℝ = 1 := by
  rw [vacuum_eq hS, hS.one.inner_eq _ (invMap_spec Δ) 1 1 region_one region_one, map_one, mul_one]
  unfold fieldMean
  simp only [eval_one, integral_const, probReal_univ, smul_eq_mul, mul_one]

theorem two_embed (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) (p q : FieldPoly (Fin 1)) :
    Ψ₂ (embed 0 p * embed 1 q) = pair (Ψ p) (Ψ q) := hS.two_apply p q

/-- An operator on the tensor square that acts on products of polynomials like a tensor product of
operators is that tensor product. -/
theorem pair_operator (hS : RadialSetup Δ E vec Ψ Ψ₂ Q)
    {R : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
    {A B : H →L[ℝ] H}
    (h : ∀ p q, InRegion unitBall p → InRegion unitBall q →
      R (Ψ₂ (embed 0 p * embed 1 q)) = pair (A (Ψ p)) (B (Ψ q))) (v w : H) :
    R (pair v w) = pair (A v) (B w) := by
  have h1 (p) (hp : InRegion unitBall p) (w : H) : R (pair (Ψ p) w) = pair (A (Ψ p)) (B w) := by
    refine congrFun (Continuous.ext_on (dense_ball hS.one)
      (f := fun w => R (pair (Ψ p) w)) (g := fun w => pair (A (Ψ p)) (B w))
      (R.continuous.comp (continuous_pair.comp (continuous_const.prodMk continuous_id)))
      (continuous_pair.comp (continuous_const.prodMk B.continuous)) ?_) w
    rintro _ ⟨q, hq, rfl⟩
    change R (pair (Ψ p) (Ψ q)) = _
    rw [← two_embed hS, h p q hp hq]
  refine congrFun (Continuous.ext_on (dense_ball hS.one)
    (f := fun v => R (pair v w)) (g := fun v => pair (A v) (B w))
    (R.continuous.comp (continuous_pair.comp (continuous_id.prodMk continuous_const)))
    (continuous_pair.comp (A.continuous.prodMk continuous_const)) ?_) v
  rintro _ ⟨p, hp, rfl⟩
  exact h1 p hp w

/-- The operator that exchanges the factors. -/
theorem pair_swap (hS : RadialSetup Δ E vec Ψ Ψ₂ Q)
    {R : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
    (h : ∀ U, InRegion unitBall U → R (Ψ₂ U) = Ψ₂ (swapMap U)) (v w : H) :
    R (pair v w) = pair w v := by
  have h0 (p q) (hp : InRegion unitBall p) (hq : InRegion unitBall q) :
      R (pair (Ψ p) (Ψ q)) = pair (Ψ q) (Ψ p) := by
    rw [← two_embed hS, h _ (region_mul (region_embed 0 hp) (region_embed 1 hq)), map_mul,
      swapMap_embed, swapMap_embed, Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm,
      two_embed hS]
  have h1 (p) (hp : InRegion unitBall p) (w : H) : R (pair (Ψ p) w) = pair w (Ψ p) := by
    refine congrFun (Continuous.ext_on (dense_ball hS.one)
      (f := fun w => R (pair (Ψ p) w)) (g := fun w => pair w (Ψ p))
      (R.continuous.comp (continuous_pair.comp (continuous_const.prodMk continuous_id)))
      (continuous_pair.comp (continuous_id.prodMk continuous_const)) ?_) w
    rintro _ ⟨q, hq, rfl⟩
    exact h0 p q hp hq
  refine congrFun (Continuous.ext_on (dense_ball hS.one)
    (f := fun v => R (pair v w)) (g := fun v => pair w v)
    (R.continuous.comp (continuous_pair.comp (continuous_id.prodMk continuous_const)))
    (continuous_pair.comp (continuous_const.prodMk continuous_id)) ?_) v
  rintro _ ⟨p, hp, rfl⟩
  exact h1 p hp w

end OverlapFilter

end IsingMag
