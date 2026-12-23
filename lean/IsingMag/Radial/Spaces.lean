-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.Algebra

/-!
# The radial space exists, and it gives realizations for one and two copies
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

variable {Δ : ℝ}

private theorem spaces_ballTest_offZero {f : 𝓢(Space, ℝ)} (hf : BallTest f) :
    OffZero f := by
  refine ⟨hf.1, ?_⟩
  intro h0
  exact (hf.2 h0).1 rfl

private theorem spaces_inverted_unique {f g h : 𝓢(Space, ℝ)}
    (hg : IsInverted Δ f g) (hh : IsInverted Δ f h) :
    g = h := by
  have hsub : ({(0 : Space)}ᶜ : Set Space) ⊆ {x | g x = h x} := by
    intro x hx
    have hx0 : x ≠ 0 := by simpa using hx
    exact (hg x hx0).trans (hh x hx0).symm
  have hclosed : IsClosed {x : Space | g x = h x} :=
    isClosed_eq g.continuous h.continuous
  have hfull := closure_minimal hsub hclosed
  rw [(dense_compl_singleton (0 : Space)).closure_eq] at hfull
  ext x
  exact hfull (Set.mem_univ x)

private theorem spaces_stateCorr_reindex (β : ℝ) {k l : ℕ}
    (e : Fin k ≃ Fin l) (z : Fin l → Site) :
    stateCorr β k (fun i => z (e i)) = stateCorr β l z := by
  have hkl : k = l := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst l
  unfold stateCorr
  apply congrArg (fun F : ℕ → ℝ => limUnder atTop F)
  funext n
  apply congrArg (boxExpect β (cube n) 0)
  funext σ
  exact e.prod_comp (fun i => spin (σ (z i)))

private theorem spaces_latticeMoment_reindex (β R : ℝ) {k l : ℕ}
    (e : Fin k ≃ Fin l) (f : Fin l → Space → ℝ) :
    latticeMoment (stateCorr β) R (fun i => f (e i)) =
      latticeMoment (stateCorr β) R f := by
  have hkl : k = l := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst l
  let E : (Fin k → Site) ≃ (Fin k → Site) :=
    { toFun := fun z i => z (e i)
      invFun := fun z i => z (e.symm i)
      left_inv := by
        intro z
        funext i
        exact congrArg z (e.apply_symm_apply i)
      right_inv := by
        intro z
        funext i
        exact congrArg z (e.symm_apply_apply i) }
  unfold latticeMoment
  apply congrArg (fun t : ℝ => (blockScale (stateCorr β) R)⁻¹ ^ k * t)
  calc
    (∑' z : Fin k → Site,
        (∏ i, f (e i) (scaled R (z i))) * stateCorr β k z) =
        ∑' z : Fin k → Site,
          (∏ i, f (e i) (scaled R (E z i))) * stateCorr β k (E z) := by
      exact (E.tsum_eq (fun z : Fin k → Site =>
        (∏ i, f (e i) (scaled R (z i))) * stateCorr β k z)).symm
    _ = ∑' z : Fin k → Site,
        (∏ i, f i (scaled R (z i))) * stateCorr β k z := by
      apply tsum_congr
      intro z
      change
        (∏ i, f (e i) (scaled R (z (e i)))) *
            stateCorr β k (fun i => z (e i)) =
          (∏ i, f i (scaled R (z i))) * stateCorr β k z
      rw [spaces_stateCorr_reindex β e z]
      rw [e.prod_comp (fun i => f i (scaled R (z i)))]

private theorem spaces_criticalMoment_reindex {k l : ℕ}
    (e : Fin k ≃ Fin l) (f : Fin l → 𝓢(Space, ℝ)) :
    criticalMoment (fun i => f (e i)) = criticalMoment f := by
  unfold criticalMoment
  apply congrArg (fun F : ℝ → ℝ => limUnder atTop F)
  funext R
  exact spaces_latticeMoment_reindex criticalCoupling R e
    (fun i => (f i : Space → ℝ))

private theorem spaces_criticalMoment_append_comm {k l : ℕ}
    (f : Fin k → 𝓢(Space, ℝ)) (g : Fin l → 𝓢(Space, ℝ)) :
    criticalMoment (Fin.append f g) = criticalMoment (Fin.append g f) := by
  let e : Fin (k + l) ≃ Fin (l + k) :=
    { toFun := Fin.addCases
        (fun i : Fin k => Fin.natAdd l i)
        (fun i : Fin l => Fin.castAdd k i)
      invFun := Fin.addCases
        (fun i : Fin l => Fin.natAdd k i)
        (fun i : Fin k => Fin.castAdd l i)
      left_inv := by
        intro i
        refine Fin.addCases ?_ ?_ i
        · intro j
          simp
        · intro j
          simp
      right_inv := by
        intro i
        refine Fin.addCases ?_ ?_ i
        · intro j
          simp
        · intro j
          simp }
  have he : (fun i => Fin.append g f (e i)) = Fin.append f g := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [e, Fin.append]
    · intro j
      simp [e, Fin.append]
  simpa only [he] using spaces_criticalMoment_reindex e (Fin.append g f)

/-- The remaining abstract GNS construction, independent of the field and its tests. -/
private theorem spaces_exists_hilbert_of_kernel {I : Type} (K : I → I → ℝ)
    (hsymm : ∀ a b, K a b = K b a)
    (hpos : ∀ (n : ℕ) (c : Fin n → ℝ) (a : Fin n → I),
      0 ≤ ∑ i, ∑ j, c i * c j * K (a i) (a j)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (v : I → H),
      (∀ a b, ⟪v a, v b⟫_ℝ = K a b) ∧
        (Submodule.span ℝ (Set.range v)).topologicalClosure = ⊤ := by
  classical
  let B : (I →₀ ℝ) → (I →₀ ℝ) → ℝ :=
    fun u v => u.sum fun a x => v.sum fun b y => x * y * K a b
  have Bsymm (u v : I →₀ ℝ) : B u v = B v u := by
    dsimp [B]
    rw [Finsupp.sum_comm]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro a ha
    change u a * v b * K a b = v b * u a * K b a
    rw [hsymm a b]
    ring
  have Bnonneg (u : I →₀ ℝ) : 0 ≤ B u u := by
    let e : Fin (Fintype.card u.support) ≃ u.support :=
      (Fintype.equivFin u.support).symm
    have he (F : u.support → ℝ) :
        (∑ i : Fin (Fintype.card u.support), F (e i)) = ∑ a : u.support, F a :=
      e.sum_comp F
    have hp := hpos (Fintype.card u.support)
      (fun i => u (e i)) (fun i => (e i : I))
    have hsum :
        (∑ i : Fin (Fintype.card u.support),
          ∑ j : Fin (Fintype.card u.support),
            u (e i) * u (e j) * K (e i) (e j)) =
          ∑ a : u.support, ∑ b : u.support, u a * u b * K a b := by
      calc
        _ = ∑ i : Fin (Fintype.card u.support),
            ∑ b : u.support, u (e i) * u b * K (e i) b := by
          apply Finset.sum_congr rfl
          intro i hi
          exact he (fun b => u (e i) * u b * K (e i) b)
        _ = _ := he (fun a => ∑ b : u.support, u a * u b * K a b)
    have hp' : 0 ≤ ∑ a : u.support, ∑ b : u.support, u a * u b * K a b := by
      rw [← hsum]
      exact hp
    change 0 ≤ ∑ a ∈ u.support, ∑ b ∈ u.support, u a * u b * K a b
    calc
      0 ≤ ∑ a : u.support, ∑ b : u.support, u a * u b * K a b := hp'
      _ = ∑ a : u.support, ∑ b ∈ u.support, u a * u b * K a b := by
        apply Finset.sum_congr rfl
        intro a ha
        exact Finset.sum_attach u.support (fun b => u a * u b * K a b)
      _ = ∑ a ∈ u.support, ∑ b ∈ u.support, u a * u b * K a b :=
        Finset.sum_attach u.support
          (fun a => ∑ b ∈ u.support, u a * u b * K a b)
  letI : PreInnerProductSpace.Core ℝ (I →₀ ℝ) :=
    { inner := B
      conj_inner_symm := by
        intro u v
        first
        | simpa using Bsymm u v
        | simpa using Bsymm v u
      add_left := by
        intro u v w
        dsimp [B]
        rw [Finsupp.sum_add_index'] <;>
          simp [← Finsupp.sum_add, add_mul]
      smul_left := by
        intro u v r
        dsimp [B]
        rw [Finsupp.sum_smul_index] <;>
          simp [smul_eq_mul, Finsupp.mul_sum, ← mul_assoc]
      re_inner_nonneg := by
        intro u
        simpa using Bnonneg u }
  letI : SeminormedAddCommGroup (I →₀ ℝ) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ (I →₀ ℝ) := .ofCore _
  let H := UniformSpace.Completion (I →₀ ℝ)
  let v : I → H := fun a => ((Finsupp.single a 1 : I →₀ ℝ) : H)
  refine ⟨H, inferInstance, inferInstance, inferInstance, v, ?_, ?_⟩
  · intro a b
    change
      ⟪((Finsupp.single a 1 : I →₀ ℝ) : H),
        ((Finsupp.single b 1 : I →₀ ℝ) : H)⟫_ℝ = K a b
    rw [UniformSpace.Completion.inner_coe]
    change B (Finsupp.single a 1) (Finsupp.single b 1) = K a b
    simp [B]
  · let S : Submodule ℝ H := Submodule.span ℝ (Set.range v)
    have hsingle (a : I) (r : ℝ) :
        ((Finsupp.single a r : I →₀ ℝ) : H) ∈ S := by
      have ha : v a ∈ S := Submodule.subset_span ⟨a, rfl⟩
      have hs : (Finsupp.single a r : I →₀ ℝ) =
          r • Finsupp.single a (1 : ℝ) := by
        simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs, UniformSpace.Completion.coe_smul]
      exact S.smul_mem r ha
    have hmem (u : I →₀ ℝ) : (u : H) ∈ S := by
      induction u using Finsupp.induction with
      | zero =>
          simpa only [UniformSpace.Completion.coe_zero] using S.zero_mem
      | @single_add a r u ha hr hu =>
          simpa only [UniformSpace.Completion.coe_add] using
            S.add_mem (hsingle a r) hu
    have hsub :
        Set.range (fun u : I →₀ ℝ => (u : H)) ⊆ (S : Set H) := by
      rintro _ ⟨u, rfl⟩
      exact hmem u
    change S.topologicalClosure = ⊤
    apply top_unique
    intro x hx
    change x ∈ closure (S : Set H)
    exact closure_mono hsub (UniformSpace.Completion.denseRange_coe x)

/-- The radial space exists, by the positivity of radial reflection. -/
theorem exists_radialSpace (hmaps : TestMaps Δ) (hcorr : CriticalCorrelations Δ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H), IsRadialSpace Δ vec := by
  classical
  obtain ⟨θ, hθ, hθθ⟩ := hmaps.1
  let I : Type :=
    Σ k : ℕ, {f : Fin k → 𝓢(Space, ℝ) // ∀ i, BallTest (f i)}
  let off : (a : I) → Fin a.1 → OffTest :=
    fun a i => ⟨a.2.1 i, spaces_ballTest_offZero (a.2.2 i)⟩
  let inv : (a : I) → Fin a.1 → 𝓢(Space, ℝ) :=
    fun a i => (θ (off a i)).1
  let K : I → I → ℝ :=
    fun a b => criticalMoment (Fin.append (inv a) b.2.1)
  have hinv (a : I) (i : Fin a.1) :
      IsInverted Δ (a.2.1 i) (inv a i) :=
    hθ (off a i)
  have hinv_inv (a : I) (i : Fin a.1) :
      IsInverted Δ (inv a i) (a.2.1 i) := by
    change IsInverted Δ (θ (off a i)).1 (off a i).1
    simpa only [hθθ] using hθ (θ (off a i))
  have hsymm : ∀ a b : I, K a b = K b a := by
    intro a b
    have hoff : ∀ i : Fin (a.1 + b.1),
        OffZero (Fin.append (inv a) b.2.1 i) := by
      intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simpa using (θ (off a j)).2
      · intro j
        simpa using (off b j).2
    have hflip : ∀ i : Fin (a.1 + b.1),
        IsInverted Δ (Fin.append (inv a) b.2.1 i)
          (Fin.append a.2.1 (inv b) i) := by
      intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simpa using hinv_inv a j
      · intro j
        simpa using hinv b j
    have heq := hcorr.inversion (a.1 + b.1)
      (Fin.append (inv a) b.2.1) (Fin.append a.2.1 (inv b)) hoff hflip
    change criticalMoment (Fin.append (inv a) b.2.1) =
      criticalMoment (Fin.append (inv b) a.2.1)
    exact heq.symm.trans (spaces_criticalMoment_append_comm a.2.1 (inv b))
  have hpos : ∀ (n : ℕ) (c : Fin n → ℝ) (a : Fin n → I),
      0 ≤ ∑ i, ∑ j, c i * c j * K (a i) (a j) := by
    intro n c a
    exact hcorr.radial_nonneg n c (fun j => (a j).1)
      (fun j => (a j).2.1) (fun j => inv (a j))
      (fun j i => (a j).2.2 i)
      (fun j i => hinv (a j) i)
  obtain ⟨H, hH, hIH, hCH, v, hinner, hdense⟩ :=
    spaces_exists_hilbert_of_kernel K hsymm hpos
  letI : NormedAddCommGroup H := hH
  letI : InnerProductSpace ℝ H := hIH
  letI : CompleteSpace H := hCH
  let vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H :=
    fun k f => if hf : ∀ i, BallTest (f i) then v ⟨k, ⟨f, hf⟩⟩ else 0
  refine ⟨H, hH, hIH, hCH, vec, ?_⟩
  constructor
  · intro k l f f' g hf hff' hg
    have hff : f' = inv (⟨k, ⟨f, hf⟩⟩ : I) := by
      funext i
      exact spaces_inverted_unique (hff' i) (hinv (⟨k, ⟨f, hf⟩⟩ : I) i)
    rw [hff]
    simpa only [vec, dif_pos hf, dif_pos hg, K] using
      hinner (⟨k, ⟨f, hf⟩⟩ : I) (⟨l, ⟨g, hg⟩⟩ : I)
  · have hrange :
        {w : H | ∃ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
          (∀ i, BallTest (f i)) ∧ w = vec k f} = Set.range v := by
      ext w
      constructor
      · rintro ⟨k, f, hf, rfl⟩
        refine ⟨(⟨k, ⟨f, hf⟩⟩ : I), ?_⟩
        simp only [vec, dif_pos hf]
      · rintro ⟨a, rfl⟩
        rcases a with ⟨k, f, hf⟩
        refine ⟨k, f, hf, ?_⟩
        simp only [vec, dif_pos hf]
    rw [hrange]
    exact hdense

/-- Pointwise equality of products can be used inside any appended moment. -/
private theorem spaces_criticalMoment_append_eq_of_products_eq
    (hmom : ∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
      criticalMoment f = ∫ ω : TemperedField, ∏ i, ω (f i) ∂criticalFieldLaw)
    {k l : ℕ} (f : Fin k → 𝓢(Space, ℝ)) (g : Fin l → 𝓢(Space, ℝ))
    (hfg : ∀ ω : TemperedField, (∏ i, ω (f i)) = ∏ j, ω (g j))
    {m : ℕ} (a : Fin m → 𝓢(Space, ℝ)) :
    criticalMoment (Fin.append a f) = criticalMoment (Fin.append a g) := by
  rw [hmom, hmom]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω => by
    simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]
    rw [hfg ω]

/-- Equality of the products implies equality of their radial vectors.
The proof uses the norm of the difference, so no completeness assumption is needed. -/
private theorem spaces_vec_eq_of_products_eq
    (hmaps : TestMaps Δ)
    (hmom : ∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
      criticalMoment f = ∫ ω : TemperedField, ∏ i, ω (f i) ∂criticalFieldLaw)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H}
    (hvec : IsRadialSpace Δ vec)
    {k l : ℕ} (f : Fin k → 𝓢(Space, ℝ)) (g : Fin l → 𝓢(Space, ℝ))
    (hf : ∀ i, BallTest (f i)) (hg : ∀ j, BallTest (g j))
    (hfg : ∀ ω : TemperedField, (∏ i, ω (f i)) = ∏ j, ω (g j)) :
    vec k f = vec l g := by
  obtain ⟨θ, hθ, _⟩ := hmaps.1
  have hpair (m : ℕ) (a : Fin m → 𝓢(Space, ℝ))
      (ha : ∀ i, BallTest (a i)) :
      ⟪vec m a, vec k f⟫_ℝ = ⟪vec m a, vec l g⟫_ℝ := by
    let a' : Fin m → 𝓢(Space, ℝ) :=
      fun i => (θ ⟨a i, spaces_ballTest_offZero (ha i)⟩).1
    have ha' : ∀ i, IsInverted Δ (a i) (a' i) :=
      fun i => hθ ⟨a i, spaces_ballTest_offZero (ha i)⟩
    calc
      ⟪vec m a, vec k f⟫_ℝ = criticalMoment (Fin.append a' f) :=
        hvec.inner_vec m k a a' f ha ha' hf
      _ = criticalMoment (Fin.append a' g) :=
        spaces_criticalMoment_append_eq_of_products_eq hmom f g hfg a'
      _ = ⟪vec m a, vec l g⟫_ℝ :=
        (hvec.inner_vec m l a a' g ha ha' hg).symm
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  simp only [inner_sub_left, inner_sub_right,
    hpair k f hf, hpair l g hg, sub_self]

/-- The proposed value of the one-copy realization on a product is independent
of its presentation as a list of variables. -/
private theorem spaces_vec_eq_of_monomial_eq
    (hmaps : TestMaps Δ)
    (hmom : ∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
      criticalMoment f = ∫ ω : TemperedField, ∏ i, ω (f i) ∂criticalFieldLaw)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H}
    (hvec : IsRadialSpace Δ vec)
    {k l : ℕ} (f : Fin k → OffTest) (g : Fin l → OffTest)
    (hf : ∀ i, BallTest (f i).1) (hg : ∀ j, BallTest (g j).1)
    (heq : (∏ i, MvPolynomial.X ((0 : Fin 1), f i) : FieldPoly (Fin 1)) =
      ∏ j, MvPolynomial.X ((0 : Fin 1), g j)) :
    vec k (fun i => (f i).1) = vec l (fun j => (g j).1) := by
  apply spaces_vec_eq_of_products_eq hmaps hmom hvec
    (fun i => (f i).1) (fun j => (g j).1) hf hg
  intro ω
  have h := congrArg
    (MvPolynomial.eval (fun x : Fin 1 × OffTest => ω x.2.1)) heq
  simpa only [map_prod, MvPolynomial.eval_X] using h

/-- A finite product of variables is a monomial with coefficient one. -/
private theorem spaces_prod_X_is_monomial {σ ι : Type}
    (s : Finset ι) (f : ι → σ) :
    ∃ d : σ →₀ ℕ,
      (∏ i ∈ s, MvPolynomial.X (f i) : MvPolynomial σ ℝ) =
        MvPolynomial.monomial d 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨0, ?_⟩
      simp only [Finset.prod_empty]
      rfl
  | @insert a s ha ih =>
      obtain ⟨d, hd⟩ := ih
      refine ⟨Finsupp.single (f a) 1 + d, ?_⟩
      rw [Finset.prod_insert ha, hd]
      change
        MvPolynomial.monomial (Finsupp.single (f a) 1) (1 : ℝ) *
            MvPolynomial.monomial d 1 =
          MvPolynomial.monomial (Finsupp.single (f a) 1 + d) 1
      rw [MvPolynomial.monomial_mul, one_mul]

/-- A presentation of a polynomial as a product of variables from ball tests. -/
private structure SpacesBallProduct (p : FieldPoly (Fin 1)) where
  k : ℕ
  f : Fin k → OffTest
  ball : ∀ i, BallTest (f i).1
  eq_poly : (∏ i, MvPolynomial.X ((0 : Fin 1), f i) : FieldPoly (Fin 1)) = p

/-- Choose the vector of a ball-product presentation, or zero if none exists.
This auxiliary function is not asserted to be linear. -/
private noncomputable def spaces_productVector
    {H : Type} [Zero H]
    (vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H)
    (p : FieldPoly (Fin 1)) : H := by
  classical
  exact if h : Nonempty (SpacesBallProduct p) then
    let a := Classical.choice h
    vec a.k (fun i => (a.f i).1)
  else 0

private theorem spaces_productVector_product
    (hmaps : TestMaps Δ)
    (hmom : ∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
      criticalMoment f = ∫ ω : TemperedField, ∏ i, ω (f i) ∂criticalFieldLaw)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H}
    (hvec : IsRadialSpace Δ vec)
    (k : ℕ) (f : Fin k → OffTest) (hf : ∀ i, BallTest (f i).1) :
    spaces_productVector vec (∏ i, MvPolynomial.X ((0 : Fin 1), f i)) =
      vec k (fun i => (f i).1) := by
  classical
  have hp :
      Nonempty (SpacesBallProduct
        (∏ i, MvPolynomial.X ((0 : Fin 1), f i))) :=
    ⟨⟨k, f, hf, rfl⟩⟩
  rw [spaces_productVector, dif_pos hp]
  exact spaces_vec_eq_of_monomial_eq hmaps hmom hvec
    (Classical.choice hp).f f (Classical.choice hp).ball hf
    (Classical.choice hp).eq_poly

/-- Prescribe the values on the monomial basis by choosing ball-product
presentations. Independence of presentations gives the required interpolation. -/
private theorem spaces_exists_linear_one
    (hmaps : TestMaps Δ)
    (hmom : ∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
      criticalMoment f = ∫ ω : TemperedField, ∏ i, ω (f i) ∂criticalFieldLaw)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H}
    (hvec : IsRadialSpace Δ vec) :
    ∃ Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H,
      ∀ (k : ℕ) (f : Fin k → OffTest), (∀ i, BallTest (f i).1) →
        Ψ (∏ i, MvPolynomial.X (0, f i)) =
          vec k (fun i => (f i).1) := by
  classical
  let b : Module.Basis ((Fin 1 × OffTest) →₀ ℕ) ℝ (FieldPoly (Fin 1)) := by
    first
    | exact MvPolynomial.basisMonomials
    | exact MvPolynomial.basisMonomials _
    | exact MvPolynomial.basisMonomials _ _
  let Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H :=
    b.constr ℝ (fun d => spaces_productVector vec (b d))
  refine ⟨Ψ, ?_⟩
  intro k f hf
  obtain ⟨d, hd⟩ :=
    spaces_prod_X_is_monomial (Finset.univ : Finset (Fin k))
      (fun i => ((0 : Fin 1), f i))
  have hb : b d = MvPolynomial.monomial d (1 : ℝ) := by
    rfl
  have hbd :
      (∏ i, MvPolynomial.X ((0 : Fin 1), f i) : FieldPoly (Fin 1)) = b d :=
    hd.trans hb.symm
  calc
    Ψ (∏ i, MvPolynomial.X ((0 : Fin 1), f i)) = Ψ (b d) :=
      congrArg Ψ hbd
    _ = spaces_productVector vec (b d) := by
      exact b.constr_basis ℝ (fun d => spaces_productVector vec (b d)) d
    _ = spaces_productVector vec
        (∏ i, MvPolynomial.X ((0 : Fin 1), f i)) :=
      congrArg (spaces_productVector vec) hbd.symm
    _ = vec k (fun i => (f i).1) :=
      spaces_productVector_product hmaps hmom hvec k f hf

/-- Interpolation on ball products already implies the density requirement. -/
private theorem spaces_one_dense_of_products
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H}
    (hvec : IsRadialSpace Δ vec)
    (Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H)
    (hprod : ∀ (k : ℕ) (f : Fin k → OffTest), (∀ i, BallTest (f i).1) →
      Ψ (∏ i, MvPolynomial.X (0, f i)) = vec k (fun i => (f i).1)) :
    (Submodule.map Ψ (Subalgebra.toSubmodule (MvPolynomial.supported ℝ
      {x : Fin 1 × OffTest | tsupport (x.2.1 : Space → ℝ) ⊆ unitBall}))).topologicalClosure =
        ⊤ := by
  classical
  let S : Submodule ℝ (FieldPoly (Fin 1)) :=
    (MvPolynomial.supported ℝ
      {x : Fin 1 × OffTest | tsupport (x.2.1 : Space → ℝ) ⊆ unitBall}).toSubmodule
  have hsub :
      Submodule.span ℝ {w : H | ∃ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
        (∀ i, BallTest (f i)) ∧ w = vec k f} ≤ Submodule.map Ψ S := by
    apply Submodule.span_le.mpr
    rintro w ⟨k, f, hf, rfl⟩
    let g : Fin k → OffTest :=
      fun i => ⟨f i, spaces_ballTest_offZero (hf i)⟩
    have hg : ∀ i, BallTest (g i).1 := fun i => hf i
    have hp :
        (∏ i, MvPolynomial.X ((0 : Fin 1), g i) : FieldPoly (Fin 1)) ∈ S := by
      change
        (∏ i, MvPolynomial.X ((0 : Fin 1), g i) : FieldPoly (Fin 1)) ∈
          MvPolynomial.supported ℝ
            {x : Fin 1 × OffTest | tsupport (x.2.1 : Space → ℝ) ⊆ unitBall}
      apply (MvPolynomial.supported ℝ _).prod_mem
      intro i hi
      apply MvPolynomial.X_mem_supported.mpr
      intro x hx
      exact ((hf i).2 hx).2
    exact Submodule.mem_map.mpr ⟨_, hp, hprod k g hg⟩
  have hc :
      (Submodule.span ℝ {w : H | ∃ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
        (∀ i, BallTest (f i)) ∧ w = vec k f}).topologicalClosure ≤
          (Submodule.map Ψ S).topologicalClosure := by
    intro x hx
    exact closure_mono hsub hx
  rw [hvec.dense] at hc
  exact top_unique hc

/-- Supported one-copy polynomials are linear combinations of ball products. -/
private theorem spaces_one_mem_span_ballProducts
    {p : FieldPoly (Fin 1)} (hp : InRegion unitBall p) :
    p ∈ Submodule.span ℝ
      {q : FieldPoly (Fin 1) | Nonempty (SpacesBallProduct q)} := by
  classical
  let M : Submonoid (FieldPoly (Fin 1)) :=
    { carrier := {q | Nonempty (SpacesBallProduct q)}
      one_mem' := by
        refine ⟨⟨0, Fin.elim0, ?_, ?_⟩⟩
        · intro i
          exact Fin.elim0 i
        · simp
      mul_mem' := by
        rintro p q ⟨a⟩ ⟨b⟩
        refine ⟨⟨a.k + b.k, Fin.append a.f b.f, ?_, ?_⟩⟩
        · intro i
          refine Fin.addCases ?_ ?_ i
          · intro j
            simpa using a.ball j
          · intro j
            simpa using b.ball j
        · simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]
          rw [a.eq_poly, b.eq_poly] }
  let s : Set (Fin 1 × OffTest) :=
    {x | tsupport (x.2.1 : Space → ℝ) ⊆ unitBall}
  have hgen :
      (MvPolynomial.X '' s : Set (FieldPoly (Fin 1))) ⊆ M := by
    rintro p ⟨⟨i, f⟩, hf, rfl⟩
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    have hball : BallTest f.1 := by
      refine ⟨f.2.1, ?_⟩
      intro x hx
      refine ⟨?_, hf hx⟩
      intro hx0
      apply f.2.2
      simpa only [hx0] using hx
    refine ⟨⟨1, fun _ => f, fun _ => hball, ?_⟩⟩
    simp
  have hcl :
      Submonoid.closure (MvPolynomial.X '' s : Set (FieldPoly (Fin 1))) ≤ M :=
    Submonoid.closure_le.mpr hgen
  have hle :
      (MvPolynomial.supported ℝ s).toSubmodule ≤
        Submodule.span ℝ (M : Set (FieldPoly (Fin 1))) := by
    change (Algebra.adjoin ℝ (MvPolynomial.X '' s)).toSubmodule ≤ _
    rw [Algebra.adjoin_eq_span]
    exact Submodule.span_mono hcl
  exact hle hp

/-- Polynomial integrability makes the mean additive. -/
private theorem spaces_fieldMean_add
    (hint : PolyIntegrable) {n : ℕ} (p q : FieldPoly (Fin n)) :
    fieldMean (p + q) = fieldMean p + fieldMean q := by
  have hp : Integrable (fieldEval p) (copiesLaw (Fin n)) :=
    memLp_one_iff_integrable.mp ((hint n p).2 1 (by simp))
  have hq : Integrable (fieldEval q) (copiesLaw (Fin n)) :=
    memLp_one_iff_integrable.mp ((hint n q).2 1 (by simp))
  simp only [fieldMean, fieldEval, map_add]
  exact integral_add hp hq

/-- Homogeneity of the mean does not require an integrability hypothesis. -/
private theorem spaces_fieldMean_smul
    {n : ℕ} (r : ℝ) (p : FieldPoly (Fin n)) :
    fieldMean (r • p) = r * fieldMean p := by
  have he : ∀ ω, fieldEval (r • p) ω = r * fieldEval p ω := by
    intro ω
    simp [fieldEval, Algebra.smul_def]
  unfold fieldMean
  simp_rw [he]
  exact integral_const_mul r _

/-- A one-point family of independent copies has the original field law. -/
private theorem spaces_fieldMean_one (p : FieldPoly (Fin 1)) :
    fieldMean p =
      ∫ ω : TemperedField, fieldEval p (fun _ => ω) ∂criticalFieldLaw := by
  let e : (Fin 1 → TemperedField) ≃ᵐ TemperedField :=
    MeasurableEquiv.funUnique (Fin 1) TemperedField
  have he : MeasurePreserving e (copiesLaw (Fin 1)) criticalFieldLaw :=
    measurePreserving_funUnique criticalFieldLaw (Fin 1)
  have hconst (ω : Fin 1 → TemperedField) :
      (fun _ : Fin 1 => e ω) = ω := by
    funext i
    change ω default = ω i
    exact congrArg ω (Subsingleton.elim _ _)
  unfold fieldMean
  calc
    (∫ ω, fieldEval p ω ∂copiesLaw (Fin 1)) =
        ∫ ω, fieldEval p (fun _ => e ω) ∂copiesLaw (Fin 1) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω =>
        congrArg (fieldEval p) (hconst ω).symm
    _ = ∫ ω : TemperedField, fieldEval p (fun _ => ω) ∂criticalFieldLaw := by
      exact he.integral_comp'
        (fun ω : TemperedField => fieldEval p (fun _ : Fin 1 => ω))

/-- The remaining one-copy step is the extension of the product pairing
identity to arbitrary supported polynomials. -/
private theorem spaces_one_inner_eq_of_products
    (hint : PolyIntegrable)
    (hmom : ∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
      criticalMoment f = ∫ ω : TemperedField, ∏ i, ω (f i) ∂criticalFieldLaw)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H}
    (hvec : IsRadialSpace Δ vec)
    (Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H)
    (hprod : ∀ (k : ℕ) (f : Fin k → OffTest), (∀ i, BallTest (f i).1) →
      Ψ (∏ i, MvPolynomial.X (0, f i)) = vec k (fun i => (f i).1)) :
    ∀ θ, IsInversionMap Δ θ → ∀ U W : FieldPoly (Fin 1),
      InRegion unitBall U → InRegion unitBall W →
        ⟪Ψ U, Ψ W⟫_ℝ = fieldMean (mapTests θ U * W) := by
  classical
  intro θ hθ U W hU hW
  let P : Set (FieldPoly (Fin 1)) :=
    {p | Nonempty (SpacesBallProduct p)}
  have hproducts :
      ∀ p ∈ P, ∀ q ∈ P,
        ⟪Ψ p, Ψ q⟫_ℝ = fieldMean (mapTests θ p * q) := by
    rintro p ⟨a⟩ q ⟨b⟩
    rw [← a.eq_poly, ← b.eq_poly]
    rw [hprod a.k a.f a.ball, hprod b.k b.f b.ball]
    rw [hvec.inner_vec a.k b.k
      (fun i => (a.f i).1)
      (fun i => (θ (a.f i)).1)
      (fun j => (b.f j).1)
      a.ball (fun i => hθ (a.f i)) b.ball]
    rw [hmom, spaces_fieldMean_one]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ω => by
      simp [fieldEval, mapTests, Fin.prod_univ_add]
  have hspan :
      ∀ p ∈ Submodule.span ℝ P, ∀ q ∈ Submodule.span ℝ P,
        ⟪Ψ p, Ψ q⟫_ℝ = fieldMean (mapTests θ p * q) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
        intro q hq
        induction hq using Submodule.span_induction with
        | mem q hq =>
            exact hproducts p hp q hq
        | zero =>
            simp [fieldMean, fieldEval]
        | add q r hq hr ihq ihr =>
            rw [map_add, inner_add_right, mul_add,
              spaces_fieldMean_add hint, ihq, ihr]
        | smul r q hq ihq =>
            simpa only [map_smul, RingHom.id_apply, real_inner_smul_right,
              mul_smul_comm, spaces_fieldMean_smul] using
              congrArg (fun z : ℝ => r * z) ihq
    | zero =>
        intro q hq
        simp [fieldMean, fieldEval]
    | add p r hp hr ihp ihr =>
        intro q hq
        rw [map_add, inner_add_left, map_add, add_mul,
          spaces_fieldMean_add hint, ihp q hq, ihr q hq]
    | smul r p hp ihp =>
        intro q hq
        simpa only [map_smul, RingHom.id_apply, real_inner_smul_left,
          smul_mul_assoc, spaces_fieldMean_smul] using
          congrArg (fun z : ℝ => r * z) (ihp q hq)
  exact hspan U (spaces_one_mem_span_ballProducts hU)
    W (spaces_one_mem_span_ballProducts hW)

/-- The vectors of products extend to a linear map on polynomials of one copy. -/
theorem exists_realization_one (hmaps : TestMaps Δ) (hint : PolyIntegrable)
    (hmom : ∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
      criticalMoment f = ∫ ω : TemperedField, ∏ i, ω (f i) ∂criticalFieldLaw)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} (hvec : IsRadialSpace Δ vec) :
    ∃ Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H, IsRealization Δ 1 Ψ ∧
      ∀ (k : ℕ) (f : Fin k → OffTest), (∀ i, BallTest (f i).1) →
        Ψ (∏ i, MvPolynomial.X (0, f i)) = vec k fun i => (f i).1 := by
  obtain ⟨Ψ, hprod⟩ := spaces_exists_linear_one hmaps hmom hvec
  refine ⟨Ψ, ?_, hprod⟩
  constructor
  · exact spaces_one_inner_eq_of_products hint hmom hvec Ψ hprod
  · exact spaces_one_dense_of_products hvec Ψ hprod

/-- Separate the variables of the two copies into the two tensor factors,
then apply the prescribed one-copy linear maps and the completion map. -/
private theorem spaces_exists_linear_two
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H) :
    ∃ Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H),
      ∀ p q : FieldPoly (Fin 1),
        Ψ₂ (MvPolynomial.rename (fun x => ((0 : Fin 2), x.2)) p
          * MvPolynomial.rename (fun x => ((1 : Fin 2), x.2)) q)
          = ((Ψ p ⊗ₜ[ℝ] Ψ q : H ⊗[ℝ] H) :
              UniformSpace.Completion (H ⊗[ℝ] H)) := by
  classical
  let A : Type := FieldPoly (Fin 1)
  let T : FieldPoly (Fin 2) →ₐ[ℝ] A ⊗[ℝ] A :=
    MvPolynomial.aeval fun x : Fin 2 × OffTest =>
      if x.1 = 0 then
        (MvPolynomial.X ((0 : Fin 1), x.2) : A) ⊗ₜ[ℝ] (1 : A)
      else
        (1 : A) ⊗ₜ[ℝ] (MvPolynomial.X ((0 : Fin 1), x.2) : A)
  have hleft (p : FieldPoly (Fin 1)) :
      T (MvPolynomial.rename
        (fun x : Fin 1 × OffTest => ((0 : Fin 2), x.2)) p) =
          p ⊗ₜ[ℝ] (1 : A) := by
    have hh :
        T.comp (MvPolynomial.rename
          (fun x : Fin 1 × OffTest => ((0 : Fin 2), x.2))) =
            (Algebra.TensorProduct.includeLeft : A →ₐ[ℝ] A ⊗[ℝ] A) := by
      ext x
      rcases x with ⟨i, f⟩
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      simp [T]
    simpa using DFunLike.congr_fun hh p
  have hright (q : FieldPoly (Fin 1)) :
      T (MvPolynomial.rename
        (fun x : Fin 1 × OffTest => ((1 : Fin 2), x.2)) q) =
          (1 : A) ⊗ₜ[ℝ] q := by
    have hh :
        T.comp (MvPolynomial.rename
          (fun x : Fin 1 × OffTest => ((1 : Fin 2), x.2))) =
            (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] A ⊗[ℝ] A) := by
      ext x
      rcases x with ⟨i, f⟩
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      simp [T]
    simpa using DFunLike.congr_fun hh q
  let Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H) :=
    { toFun := fun p =>
        ((TensorProduct.map Ψ Ψ (T p) : H ⊗[ℝ] H) :
          UniformSpace.Completion (H ⊗[ℝ] H))
      map_add' := by
        intro p q
        simp only [map_add, UniformSpace.Completion.coe_add]
      map_smul' := by
        intro r p
        simp only [map_smul, UniformSpace.Completion.coe_smul, RingHom.id_apply] }
  refine ⟨Ψ₂, ?_⟩
  intro p q
  change
    ((TensorProduct.map Ψ Ψ
      (T (MvPolynomial.rename (fun x => ((0 : Fin 2), x.2)) p
        * MvPolynomial.rename (fun x => ((1 : Fin 2), x.2)) q)) :
        H ⊗[ℝ] H) : UniformSpace.Completion (H ⊗[ℝ] H)) =
      ((Ψ p ⊗ₜ[ℝ] Ψ q : H ⊗[ℝ] H) :
        UniformSpace.Completion (H ⊗[ℝ] H))
  rw [map_mul, hleft p, hright q]
  simp

/-- Moving a one-copy polynomial to either of two copies preserves its region. -/
private theorem spaces_two_inRegion_rename (i : Fin 2)
    {p : FieldPoly (Fin 1)} (hp : InRegion unitBall p) :
    InRegion unitBall
      (MvPolynomial.rename (fun x : Fin 1 × OffTest => (i, x.2)) p) := by
  classical
  have hp' :
      ↑p.vars ⊆
        {x : Fin 1 × OffTest | tsupport (x.2.1 : Space → ℝ) ⊆ unitBall} :=
    MvPolynomial.mem_supported.mp hp
  apply MvPolynomial.mem_supported.mpr
  intro x hx
  obtain ⟨y, hy, rfl⟩ :=
    Finset.mem_image.mp ((MvPolynomial.vars_rename _ _) hx)
  exact hp' hy

/-- Density of the one-copy realization and interpolation on separated products
imply density in the completed tensor square. -/
private theorem spaces_two_dense_of_products
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H)
    (hΨ : IsRealization Δ 1 Ψ)
    (Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H))
    (hprod : ∀ p q : FieldPoly (Fin 1),
      Ψ₂ (MvPolynomial.rename (fun x => ((0 : Fin 2), x.2)) p
        * MvPolynomial.rename (fun x => ((1 : Fin 2), x.2)) q)
        = ((Ψ p ⊗ₜ[ℝ] Ψ q : H ⊗[ℝ] H) :
            UniformSpace.Completion (H ⊗[ℝ] H))) :
    (Submodule.map Ψ₂ (Subalgebra.toSubmodule (MvPolynomial.supported ℝ
      {x : Fin 2 × OffTest | tsupport (x.2.1 : Space → ℝ) ⊆ unitBall}))).topologicalClosure =
        ⊤ := by
  classical
  let A : Subalgebra ℝ (FieldPoly (Fin 1)) :=
    MvPolynomial.supported ℝ
      {x : Fin 1 × OffTest | tsupport (x.2.1 : Space → ℝ) ⊆ unitBall}
  let B : Subalgebra ℝ (FieldPoly (Fin 2)) :=
    MvPolynomial.supported ℝ
      {x : Fin 2 × OffTest | tsupport (x.2.1 : Space → ℝ) ⊆ unitBall}
  let S : Submodule ℝ (UniformSpace.Completion (H ⊗[ℝ] H)) :=
    (Submodule.map Ψ₂ B.toSubmodule).topologicalClosure
  have hSclosed :
      IsClosed (S : Set (UniformSpace.Completion (H ⊗[ℝ] H))) :=
    isClosed_closure
  have hd :
      (Submodule.map Ψ A.toSubmodule).topologicalClosure = ⊤ :=
    hΨ.dense
  have hdense (x : H) :
      x ∈ closure ((Submodule.map Ψ A.toSubmodule : Submodule ℝ H) : Set H) := by
    change x ∈ (Submodule.map Ψ A.toSubmodule).topologicalClosure
    rw [hd]
    trivial
  have hbase (p : FieldPoly (Fin 1)) (hp : p ∈ A)
      (q : FieldPoly (Fin 1)) (hq : q ∈ A) :
      ((Ψ p ⊗ₜ[ℝ] Ψ q : H ⊗[ℝ] H) :
        UniformSpace.Completion (H ⊗[ℝ] H)) ∈ S := by
    have hpq :
        MvPolynomial.rename (fun x => ((0 : Fin 2), x.2)) p *
          MvPolynomial.rename (fun x => ((1 : Fin 2), x.2)) q ∈ B :=
      B.mul_mem
        (spaces_two_inRegion_rename 0 hp)
        (spaces_two_inRegion_rename 1 hq)
    have hmem :
        Ψ₂ (MvPolynomial.rename (fun x => ((0 : Fin 2), x.2)) p *
          MvPolynomial.rename (fun x => ((1 : Fin 2), x.2)) q) ∈
            Submodule.map Ψ₂ B.toSubmodule :=
      Submodule.mem_map.mpr ⟨_, hpq, rfl⟩
    have hmem' :
        Ψ₂ (MvPolynomial.rename (fun x => ((0 : Fin 2), x.2)) p *
          MvPolynomial.rename (fun x => ((1 : Fin 2), x.2)) q) ∈ S :=
      subset_closure hmem
    simpa only [hprod] using hmem'
  have hfirst (p : FieldPoly (Fin 1)) (hp : p ∈ A) (y : H) :
      ((Ψ p ⊗ₜ[ℝ] y : H ⊗[ℝ] H) :
        UniformSpace.Completion (H ⊗[ℝ] H)) ∈ S := by
    have hc : IsClosed {y : H |
        ((Ψ p ⊗ₜ[ℝ] y : H ⊗[ℝ] H) :
          UniformSpace.Completion (H ⊗[ℝ] H)) ∈ S} := by
      apply hSclosed.preimage
      have hcoe : Continuous
          (fun t : H ⊗[ℝ] H =>
            (t : UniformSpace.Completion (H ⊗[ℝ] H))) := by
        first
        | exact UniformSpace.Completion.continuous_coe
        | exact UniformSpace.Completion.continuous_coe _
        | fun_prop
      have ht : Continuous (fun y : H => (Ψ p ⊗ₜ[ℝ] y : H ⊗[ℝ] H)) := by
        exact
          (show Continuous (fun z : H × H => (z.1 ⊗ₜ[ℝ] z.2 : H ⊗[ℝ] H)) from
            TensorProduct.continuous_tmul).comp
              (continuous_const.prodMk continuous_id)
      exact hcoe.comp ht
    have hs :
        ((Submodule.map Ψ A.toSubmodule : Submodule ℝ H) : Set H) ⊆
          {y : H |
            ((Ψ p ⊗ₜ[ℝ] y : H ⊗[ℝ] H) :
              UniformSpace.Completion (H ⊗[ℝ] H)) ∈ S} := by
      intro y hy
      obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp hy
      exact hbase p hp q hq
    exact closure_minimal hs hc (hdense y)
  have htmul (x y : H) :
      ((x ⊗ₜ[ℝ] y : H ⊗[ℝ] H) :
        UniformSpace.Completion (H ⊗[ℝ] H)) ∈ S := by
    have hc : IsClosed {x : H |
        ((x ⊗ₜ[ℝ] y : H ⊗[ℝ] H) :
          UniformSpace.Completion (H ⊗[ℝ] H)) ∈ S} := by
      apply hSclosed.preimage
      have hcoe : Continuous
          (fun t : H ⊗[ℝ] H =>
            (t : UniformSpace.Completion (H ⊗[ℝ] H))) := by
        first
        | exact UniformSpace.Completion.continuous_coe
        | exact UniformSpace.Completion.continuous_coe _
        | fun_prop
      have ht : Continuous (fun x : H => (x ⊗ₜ[ℝ] y : H ⊗[ℝ] H)) := by
        exact
          (show Continuous (fun z : H × H => (z.1 ⊗ₜ[ℝ] z.2 : H ⊗[ℝ] H)) from
            TensorProduct.continuous_tmul).comp
              (continuous_id.prodMk continuous_const)
      exact hcoe.comp ht
    have hs :
        ((Submodule.map Ψ A.toSubmodule : Submodule ℝ H) : Set H) ⊆
          {x : H |
            ((x ⊗ₜ[ℝ] y : H ⊗[ℝ] H) :
              UniformSpace.Completion (H ⊗[ℝ] H)) ∈ S} := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hx
      exact hfirst p hp y
    exact closure_minimal hs hc (hdense x)
  have htensor (t : H ⊗[ℝ] H) :
      (t : UniformSpace.Completion (H ⊗[ℝ] H)) ∈ S := by
    induction t using TensorProduct.induction_on with
    | zero =>
        simpa only [UniformSpace.Completion.coe_zero] using S.zero_mem
    | tmul x y =>
        exact htmul x y
    | add t u ht hu =>
        simpa only [UniformSpace.Completion.coe_add] using S.add_mem ht hu
  change (Submodule.map Ψ₂ B.toSubmodule).topologicalClosure = ⊤
  apply top_unique
  intro x hx
  change x ∈ S
  have hs :
      Set.range (fun t : H ⊗[ℝ] H =>
        (t : UniformSpace.Completion (H ⊗[ℝ] H))) ⊆
          (S : Set (UniformSpace.Completion (H ⊗[ℝ] H))) := by
    rintro _ ⟨t, rfl⟩
    exact htensor t
  exact closure_minimal hs hSclosed (UniformSpace.Completion.denseRange_coe x)

/-- Put a one-copy polynomial in the specified copy. -/
private noncomputable def spaces_copyPoly (i : Fin 2) :
    FieldPoly (Fin 1) →ₐ[ℝ] FieldPoly (Fin 2) :=
  MvPolynomial.rename (fun x : Fin 1 × OffTest => (i, x.2))

private theorem spaces_mapTests_copyPoly (θ : OffTest → OffTest)
    (i : Fin 2) (p : FieldPoly (Fin 1)) :
    mapTests θ (spaces_copyPoly i p) =
      spaces_copyPoly i (mapTests θ p) := by
  have h :
      (mapTests (ι := Fin 2) θ).comp (spaces_copyPoly i) =
        (spaces_copyPoly i).comp (mapTests (ι := Fin 1) θ) := by
    ext x
    simp [mapTests, spaces_copyPoly]
  exact DFunLike.congr_fun h p

/-- The mean of a product belonging to independent copies factors.
The remaining step is transport from `Measure.pi` on `Fin 2` to the product measure. -/
private theorem spaces_fieldMean_two_mul (p q : FieldPoly (Fin 1)) :
    fieldMean (spaces_copyPoly 0 p * spaces_copyPoly 1 q) =
      fieldMean p * fieldMean q := by
  have hprod : ∀ (n : ℕ) (F : Fin n → TemperedField → ℝ),
      ∫ ω : Fin n → TemperedField, ∏ i, F i (ω i) ∂copiesLaw (Fin n)
        = ∏ i, ∫ φ, F i φ ∂criticalFieldLaw := fun n F => by
    unfold copiesLaw
    exact MeasureTheory.integral_fintype_prod_eq_prod F
  have hone : ∀ r : FieldPoly (Fin 1),
      fieldMean r = ∫ φ, fieldEval r (fun _ => φ) ∂criticalFieldLaw := fun r => by
    have h := hprod 1 fun _ φ => fieldEval r fun _ => φ
    simp only [Fin.prod_univ_one] at h
    rw [fieldMean, ← h]
    congr 1
    funext ω
    have h1 : (fun _ : Fin 1 => ω 0) = ω := funext fun i => by rw [Subsingleton.elim i 0]
    rw [h1]
  have hcopy : ∀ (i : Fin 2) (r : FieldPoly (Fin 1)) (ω : Fin 2 → TemperedField),
      fieldEval (spaces_copyPoly i r) ω = fieldEval r fun _ => ω i := fun i r ω => by
    rw [fieldEval, spaces_copyPoly, MvPolynomial.eval_rename]
    rfl
  have h := hprod 2 fun i φ => if i = 0 then fieldEval p fun _ => φ else fieldEval q fun _ => φ
  simp only [Fin.prod_univ_two, if_true, one_ne_zero, if_false] at h
  rw [hone p, hone q, ← h, fieldMean]
  congr 1
  funext ω
  rw [← hcopy 0 p ω, ← hcopy 1 q ω]
  exact map_mul (MvPolynomial.eval _) _ _

/-- A separated product of two supported one-copy polynomials. -/
private structure SpacesTwoProduct (p : FieldPoly (Fin 2)) where
  leftPoly : FieldPoly (Fin 1)
  rightPoly : FieldPoly (Fin 1)
  left_region : InRegion unitBall leftPoly
  right_region : InRegion unitBall rightPoly
  eq_poly : spaces_copyPoly 0 leftPoly * spaces_copyPoly 1 rightPoly = p

/-- Supported two-copy polynomials are spanned by separated supported products. -/
private theorem spaces_two_mem_span_separatedProducts
    {p : FieldPoly (Fin 2)} (hp : InRegion unitBall p) :
    p ∈ Submodule.span ℝ
      {q : FieldPoly (Fin 2) | Nonempty (SpacesTwoProduct q)} := by
  classical
  let M : Submonoid (FieldPoly (Fin 2)) :=
    { carrier := {q | Nonempty (SpacesTwoProduct q)}
      one_mem' := by
        refine ⟨⟨1, 1, ?_, ?_, ?_⟩⟩
        · exact (MvPolynomial.supported ℝ _).one_mem
        · exact (MvPolynomial.supported ℝ _).one_mem
        · simp
      mul_mem' := by
        rintro p q ⟨a⟩ ⟨b⟩
        refine ⟨⟨a.leftPoly * b.leftPoly, a.rightPoly * b.rightPoly,
          ?_, ?_, ?_⟩⟩
        · exact (MvPolynomial.supported ℝ _).mul_mem a.left_region b.left_region
        · exact (MvPolynomial.supported ℝ _).mul_mem a.right_region b.right_region
        · calc
            spaces_copyPoly 0 (a.leftPoly * b.leftPoly) *
                spaces_copyPoly 1 (a.rightPoly * b.rightPoly) =
                (spaces_copyPoly 0 a.leftPoly * spaces_copyPoly 1 a.rightPoly) *
                  (spaces_copyPoly 0 b.leftPoly * spaces_copyPoly 1 b.rightPoly) := by
                    simp only [map_mul]
                    ring
            _ = p * q := by rw [a.eq_poly, b.eq_poly] }
  let s : Set (Fin 2 × OffTest) :=
    {x | tsupport (x.2.1 : Space → ℝ) ⊆ unitBall}
  have hgen :
      (MvPolynomial.X '' s : Set (FieldPoly (Fin 2))) ⊆ M := by
    rintro p ⟨⟨i, f⟩, hf, rfl⟩
    have hf' : InRegion unitBall
        (MvPolynomial.X ((0 : Fin 1), f) : FieldPoly (Fin 1)) :=
      MvPolynomial.X_mem_supported.mpr hf
    have h1 : InRegion unitBall (1 : FieldPoly (Fin 1)) :=
      (MvPolynomial.supported ℝ _).one_mem
    fin_cases i
    · refine ⟨⟨MvPolynomial.X ((0 : Fin 1), f), 1, hf', h1, ?_⟩⟩
      simp [spaces_copyPoly]
    · refine ⟨⟨1, MvPolynomial.X ((0 : Fin 1), f), h1, hf', ?_⟩⟩
      simp [spaces_copyPoly]
  have hcl :
      Submonoid.closure (MvPolynomial.X '' s : Set (FieldPoly (Fin 2))) ≤ M :=
    Submonoid.closure_le.mpr hgen
  have hle :
      (MvPolynomial.supported ℝ s).toSubmodule ≤
        Submodule.span ℝ (M : Set (FieldPoly (Fin 2))) := by
    change (Algebra.adjoin ℝ (MvPolynomial.X '' s)).toSubmodule ≤ _
    rw [Algebra.adjoin_eq_span]
    exact Submodule.span_mono hcl
  exact hle hp

/-- Once the interpolation map is constructed, the remaining two-copy
requirements are the factorization of its pairing and density of its image. -/
private theorem spaces_two_realization_of_products
    (hint : PolyIntegrable) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H)
    (hΨ : IsRealization Δ 1 Ψ)
    (Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H))
    (hprod : ∀ p q : FieldPoly (Fin 1),
      Ψ₂ (MvPolynomial.rename (fun x => ((0 : Fin 2), x.2)) p
        * MvPolynomial.rename (fun x => ((1 : Fin 2), x.2)) q)
        = ((Ψ p ⊗ₜ[ℝ] Ψ q : H ⊗[ℝ] H) :
            UniformSpace.Completion (H ⊗[ℝ] H))) :
    IsRealization Δ 2 Ψ₂ := by
  constructor
  · intro θ hθ U W hU hW
    let P : Set (FieldPoly (Fin 2)) :=
      {p | Nonempty (SpacesTwoProduct p)}
    have hprod' (p q : FieldPoly (Fin 1)) :
        Ψ₂ (spaces_copyPoly 0 p * spaces_copyPoly 1 q) =
          ((Ψ p ⊗ₜ[ℝ] Ψ q : H ⊗[ℝ] H) :
            UniformSpace.Completion (H ⊗[ℝ] H)) :=
      hprod p q
    have hproducts :
        ∀ p ∈ P, ∀ q ∈ P,
          ⟪Ψ₂ p, Ψ₂ q⟫_ℝ = fieldMean (mapTests θ p * q) := by
      rintro p ⟨a⟩ q ⟨b⟩
      rw [← a.eq_poly, ← b.eq_poly]
      calc
        ⟪Ψ₂ (spaces_copyPoly 0 a.leftPoly * spaces_copyPoly 1 a.rightPoly),
            Ψ₂ (spaces_copyPoly 0 b.leftPoly * spaces_copyPoly 1 b.rightPoly)⟫_ℝ =
            ⟪Ψ a.leftPoly, Ψ b.leftPoly⟫_ℝ *
              ⟪Ψ a.rightPoly, Ψ b.rightPoly⟫_ℝ := by
                rw [hprod', hprod', UniformSpace.Completion.inner_coe,
                  TensorProduct.inner_tmul]
        _ = fieldMean (mapTests θ a.leftPoly * b.leftPoly) *
              fieldMean (mapTests θ a.rightPoly * b.rightPoly) := by
                rw [hΨ.inner_eq θ hθ a.leftPoly b.leftPoly
                  a.left_region b.left_region,
                  hΨ.inner_eq θ hθ a.rightPoly b.rightPoly
                    a.right_region b.right_region]
        _ = fieldMean
              (spaces_copyPoly 0 (mapTests θ a.leftPoly * b.leftPoly) *
                spaces_copyPoly 1 (mapTests θ a.rightPoly * b.rightPoly)) :=
                  (spaces_fieldMean_two_mul _ _).symm
        _ = fieldMean
              (mapTests θ
                  (spaces_copyPoly 0 a.leftPoly * spaces_copyPoly 1 a.rightPoly) *
                (spaces_copyPoly 0 b.leftPoly * spaces_copyPoly 1 b.rightPoly)) := by
                  congr 1
                  simp only [map_mul, spaces_mapTests_copyPoly]
                  ring
    have hspan :
        ∀ p ∈ Submodule.span ℝ P, ∀ q ∈ Submodule.span ℝ P,
          ⟪Ψ₂ p, Ψ₂ q⟫_ℝ = fieldMean (mapTests θ p * q) := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem p hp =>
          intro q hq
          induction hq using Submodule.span_induction with
          | mem q hq =>
              exact hproducts p hp q hq
          | zero =>
              simp [fieldMean, fieldEval]
          | add q r hq hr ihq ihr =>
              rw [map_add, inner_add_right, mul_add,
                spaces_fieldMean_add hint, ihq, ihr]
          | smul r q hq ihq =>
              simpa only [map_smul, RingHom.id_apply, real_inner_smul_right,
                mul_smul_comm, spaces_fieldMean_smul] using
                congrArg (fun z : ℝ => r * z) ihq
      | zero =>
          intro q hq
          simp [fieldMean, fieldEval]
      | add p r hp hr ihp ihr =>
          intro q hq
          rw [map_add, inner_add_left, map_add, add_mul,
            spaces_fieldMean_add hint, ihp q hq, ihr q hq]
      | smul r p hp ihp =>
          intro q hq
          simpa only [map_smul, RingHom.id_apply, real_inner_smul_left,
            smul_mul_assoc, spaces_fieldMean_smul] using
            congrArg (fun z : ℝ => r * z) (ihp q hq)
    exact hspan U (spaces_two_mem_span_separatedProducts hU)
      W (spaces_two_mem_span_separatedProducts hW)
  · exact spaces_two_dense_of_products Ψ hΨ Ψ₂ hprod

/-- The completed tensor square carries a realization of two copies. -/
theorem exists_realization_two (hint : PolyIntegrable) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H) (hΨ : IsRealization Δ 1 Ψ) :
    ∃ Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H), IsRealization Δ 2 Ψ₂ ∧
      ∀ p q : FieldPoly (Fin 1), Ψ₂ (MvPolynomial.rename (fun x => ((0 : Fin 2), x.2)) p
          * MvPolynomial.rename (fun x => ((1 : Fin 2), x.2)) q)
        = ((Ψ p ⊗ₜ[ℝ] Ψ q : H ⊗[ℝ] H) : UniformSpace.Completion (H ⊗[ℝ] H)) := by
  obtain ⟨Ψ₂, hprod⟩ := spaces_exists_linear_two Ψ
  exact ⟨Ψ₂, spaces_two_realization_of_products hint Ψ hΨ Ψ₂ hprod, hprod⟩

end IsingMag
