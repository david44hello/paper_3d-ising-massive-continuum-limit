-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.FilterTensor
public import IsingMag.Radial.FilterTests

/-!
# The vectors of products as functions of the tests

The vector of a product of smeared spins is linear in every test, and for tests supported in a compact
subset of the unit ball without its centre its norm is at most a constant times the product of the
maxima of the tests.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace BoundedContinuousFunction TensorProduct

namespace IsingMag

namespace OverlapFilter

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

/-- The unit ball without its centre. -/
def puncturedBall : Set Space := {x | x ≠ 0 ∧ ‖x‖ < 1}

theorem isOpen_puncturedBall : IsOpen puncturedBall :=
  isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)

/-- A product of smeared spins that is a combination of others has the combination of their vectors. -/
theorem vec_combination (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) {k : ℕ} {κ : Type*} (s : Finset κ)
    (c : κ → ℝ) {F : κ → Fin k → 𝓢(Space, ℝ)} {f : Fin k → 𝓢(Space, ℝ)}
    (hF : ∀ j i, BallTest (F j i)) (hf : ∀ i, BallTest (f i))
    (h : ∀ ω : TemperedField, ∏ i, ω (f i) = ∑ j ∈ s, c j * ∏ i, ω (F j i)) :
    vec k f = ∑ j ∈ s, c j • vec k (F j) := by
  have h1 : vec k f = Ψ (∑ j ∈ s, MvPolynomial.C (c j) *
      ∏ i, MvPolynomial.X (0, offTest (F j i) (hF j i))) := by
    rw [vec_eq hS f hf]
    refine psi_congr hS.one (region_prod fun i _ => region_X ((ballTest_iff _).mp (hf i)))
      (region_sum fun j _ => region_mul (region_C _)
        (region_prod fun i _ => region_X ((ballTest_iff _).mp (hF j i)))) fun ω => ?_
    simp only [eval_prod, eval_X, eval_sum, eval_mul, eval_C]
    exact h (ω 0)
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MvPolynomial.C_mul', map_smul, vec_eq hS (F j) (hF j)]

/-- The bound by the maxima of the tests. -/
theorem vec_bound (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) {K : Set Space} (hK : IsCompact K)
    (hKb : K ⊆ puncturedBall) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Fin k → 𝓢(Space, ℝ)) (M : Fin k → ℝ),
      (∀ i, HasCompactSupport (f i) ∧ tsupport (f i : Space → ℝ) ⊆ K) → (∀ i x, |f i x| ≤ M i) →
        ‖vec k f‖ ≤ C * ∏ i, M i := by
  obtain ⟨χ, hχc, hχU, hχ1, hχ0⟩ := exists_cutoff hK isOpen_puncturedBall hKb
  let χ' : OffTest := ⟨χ, hχc, fun h => (hχU h).1 rfl⟩
  obtain ⟨S, -, hS'⟩ := hS.correlations.density (k + k)
  let G : Fin (k + k) → 𝓢(Space, ℝ) :=
    Fin.append (fun _ : Fin k => (invMap Δ χ').1) fun _ : Fin k => χ
  have hGc (i : Fin (k + k)) : HasCompactSupport (G i) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [G, Fin.append_left]; exact (invMap Δ χ').2.1
    · simp only [G, Fin.append_right]; exact hχc
  have hG0 (i : Fin (k + k)) (x : Space) : 0 ≤ G i x := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [G, Fin.append_left]; exact invMap_nonneg (fun x => (hχ0 x).1) x
    · simp only [G, Fin.append_right]; exact (hχ0 x).1
  have hGi := (hS' G hGc).1
  set D := ∫ x : Fin (k + k) → Space, |(∏ i, G i (x i)) * S x| with hD
  have hD0 : 0 ≤ D := integral_nonneg fun x => abs_nonneg _
  refine ⟨√D, Real.sqrt_nonneg _, fun f M hf hM => ?_⟩
  have hball (i : Fin k) : BallTest (f i) := ⟨(hf i).1, (hf i).2.trans hKb⟩
  have hM0 (i : Fin k) : 0 ≤ M i := (abs_nonneg _).trans (hM i 0)
  have hfχ (i : Fin k) (x : Space) : |f i x| ≤ M i * χ x := by
    by_cases hx : x ∈ tsupport (f i : Space → ℝ)
    · rw [hχ1 x ((hf i).2 hx), mul_one]; exact hM i x
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact mul_nonneg (hM0 i) (hχ0 x).1
  let f' : Fin k → OffTest := fun i => invMap Δ (offTest (f i) (hball i))
  have hfχ' (i : Fin k) (x : Space) : |(f' i).1 x| ≤ M i * (invMap Δ χ').1 x := by
    by_cases hx : x = 0
    · rw [hx, offTest_zero, offTest_zero, abs_zero, mul_zero]
    · rw [invMap_spec Δ _ x hx, invMap_spec Δ _ x hx, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hfχ i _) (Real.rpow_nonneg (norm_nonneg x) _)
  let F : Fin (k + k) → 𝓢(Space, ℝ) := Fin.append (fun i => (f' i).1) f
  have hFc (i : Fin (k + k)) : HasCompactSupport (F i) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [F, Fin.append_left]; exact (f' j).2.1
    · simp only [F, Fin.append_right]; exact (hf j).1
  have hFG (x : Fin (k + k) → Space) :
      |∏ i, F i (x i)| ≤ (∏ i, M i) ^ 2 * ∏ i, G i (x i) := by
    rw [Finset.abs_prod, Fin.prod_univ_add, Fin.prod_univ_add, sq]
    simp only [F, G, Fin.append_left, Fin.append_right]
    have h1 : ∏ i : Fin k, |(f' i).1 (x (Fin.castAdd k i))|
        ≤ (∏ i, M i) * ∏ i : Fin k, (invMap Δ χ').1 (x (Fin.castAdd k i)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => hfχ' i _
    have h2 : ∏ i : Fin k, |f i (x (Fin.natAdd k i))|
        ≤ (∏ i, M i) * ∏ i : Fin k, χ (x (Fin.natAdd k i)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => hfχ i _
    refine (mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ => abs_nonneg _) ?_).trans (le_of_eq ?_)
    · exact mul_nonneg (Finset.prod_nonneg fun i _ => hM0 i)
        (Finset.prod_nonneg fun i _ => invMap_nonneg (fun x => (hχ0 x).1) _)
    · ring
  have h1 : ‖vec k f‖ ^ 2 ≤ (∏ i, M i) ^ 2 * D := by
    rw [← real_inner_self_eq_norm_sq, hS.space.inner_vec k k f (fun i => (f' i).1) f hball
      (fun i => invMap_spec Δ _) hball, (hS' F hFc).2, hD, ← integral_const_mul]
    refine (le_abs_self _).trans ((abs_integral_le_integral_abs).trans ?_)
    refine integral_mono (hS' F hFc).1.abs (hGi.abs.const_mul _) fun x => ?_
    change |(∏ i, F i (x i)) * S x| ≤ (∏ i, M i) ^ 2 * |(∏ i, G i (x i)) * S x|
    rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => hG0 i (x i)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hFG x) (abs_nonneg _)
  have h2 : 0 ≤ ∏ i, M i := Finset.prod_nonneg fun i _ => hM0 i
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) h2)).mp ?_
  rw [mul_pow, Real.sq_sqrt hD0]
  linarith

/-! ### Tests supported in a compact set, with the maximum norm -/

/-- The bounded continuous functions that are Schwartz functions supported in `K`. -/
def testSpace (K : Set Space) : Submodule ℝ (Space →ᵇ ℝ) where
  carrier := {g | ∃ f : 𝓢(Space, ℝ), tsupport (f : Space → ℝ) ⊆ K ∧ ∀ x, f x = g x}
  add_mem' := by
    rintro g g' ⟨f, hf, h⟩ ⟨f', hf', h'⟩
    refine ⟨f + f', (tsupport_add _ _).trans (union_subset hf hf'), fun x => ?_⟩
    rw [SchwartzMap.add_apply, h, h']
    rfl
  zero_mem' := ⟨0, by
    have h : ((0 : 𝓢(Space, ℝ)) : Space → ℝ) = 0 := rfl
    rw [h, tsupport_zero]
    exact empty_subset _, fun x => rfl⟩
  smul_mem' := by
    rintro c g ⟨f, hf, h⟩
    refine ⟨c • f, (closure_mono fun x hx => ?_).trans hf, fun x => ?_⟩
    · rw [Function.mem_support, SchwartzMap.smul_apply] at hx
      exact fun h0 => hx (by rw [h0, smul_zero])
    · rw [SchwartzMap.smul_apply, h]
      rfl

variable {K : Set Space}

/-- The space `testSpace K` as a normed space. -/
def TestS (K : Set Space) : Type := testSpace K

noncomputable instance : NormedAddCommGroup (TestS K) :=
  inferInstanceAs (NormedAddCommGroup (testSpace K))

noncomputable instance : NormedSpace ℝ (TestS K) := inferInstanceAs (NormedSpace ℝ (testSpace K))

/-- The function of an element of `TestS`. -/
def testFun (g : TestS K) : Space →ᵇ ℝ := Subtype.val (p := fun g => g ∈ testSpace K) g

theorem norm_testFun (g : TestS K) : ‖testFun g‖ = ‖g‖ := rfl

/-- The Schwartz function of an element of `TestS`. -/
noncomputable def toTest (g : TestS K) : 𝓢(Space, ℝ) := Classical.choose g.2

theorem toTest_support (g : TestS K) : tsupport (toTest g : Space → ℝ) ⊆ K :=
  (Classical.choose_spec g.2).1

theorem toTest_apply (g : TestS K) (x : Space) : toTest g x = testFun g x :=
  (Classical.choose_spec g.2).2 x

/-- A Schwartz function supported in `K` as an element of `TestS`. -/
noncomputable def ofTest (f : 𝓢(Space, ℝ)) (hf : tsupport (f : Space → ℝ) ⊆ K) : TestS K :=
  ⟨f.toBoundedContinuousFunction, f, hf, fun _ => rfl⟩

theorem toTest_ofTest (f : 𝓢(Space, ℝ)) (hf : tsupport (f : Space → ℝ) ⊆ K) :
    toTest (ofTest f hf) = f := SchwartzMap.ext fun x => toTest_apply _ x

theorem toTest_add (g g' : TestS K) : toTest (g + g') = toTest g + toTest g' :=
  SchwartzMap.ext fun x => by
    rw [SchwartzMap.add_apply, toTest_apply, toTest_apply, toTest_apply]; rfl

theorem toTest_smul (c : ℝ) (g : TestS K) : toTest (c • g) = c • toTest g :=
  SchwartzMap.ext fun x => by
    rw [SchwartzMap.smul_apply, toTest_apply, toTest_apply]; rfl

theorem toTest_ball (hK : IsCompact K) (hKb : K ⊆ puncturedBall) (g : TestS K) :
    BallTest (toTest g) :=
  ⟨hK.of_isClosed_subset isClosed_closure (toTest_support g), (toTest_support g).trans hKb⟩

/-- The pairing of a vector with products of tests supported in `K`, as a continuous multilinear map. -/
theorem exists_multilinear (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) (hK : IsCompact K)
    (hKb : K ⊆ puncturedBall) (k : ℕ) (v : H) :
    ∃ B : ContinuousMultilinearMap ℝ (fun _ : Fin k => TestS K) ℝ,
      ∀ g, B g = ⟪v, vec k fun i => toTest (g i)⟫_ℝ := by
  classical
  obtain ⟨C, hC, hb⟩ := vec_bound hS hK hKb k
  have hball (g : Fin k → TestS K) (i : Fin k) : BallTest (toTest (g i)) :=
    toTest_ball hK hKb (g i)
  let L : TemperedField → MultilinearMap ℝ (fun _ : Fin k => 𝓢(Space, ℝ)) ℝ := fun ω =>
    (MultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compLinearMap fun _ =>
      { toFun := fun f => ω f, map_add' := map_add ω, map_smul' := map_smul ω }
  have hL (ω : TemperedField) (f : Fin k → 𝓢(Space, ℝ)) : L ω f = ∏ i, ω (f i) := by
    simp [L]
  have hup (g : Fin k → TestS K) (l : Fin k) (x : TestS K) :
      (fun i => toTest (Function.update g l x i))
        = Function.update (fun i => toTest (g i)) l (toTest x) := by
    funext i
    by_cases h : i = l
    · subst h; simp
    · simp [Function.update_of_ne h]
  let M : MultilinearMap ℝ (fun _ : Fin k => TestS K) ℝ :=
    { toFun := fun g => ⟪v, vec k fun i => toTest (g i)⟫_ℝ
      map_update_add' := by
        intro inst g l x y
        have hinst : inst = instDecidableEqFin k := Subsingleton.elim _ _
        subst hinst
        have h := vec_combination hS (Finset.univ : Finset (Fin 2)) (fun _ => 1)
          (F := fun j i => toTest (Function.update g l (![x, y] j) i))
          (f := fun i => toTest (Function.update g l (x + y) i)) (fun j => hball _) (hball _)
          fun ω => by
            rw [← hL, hup, toTest_add, (L ω).map_update_add, Fin.sum_univ_two, one_mul, one_mul,
              ← hL, ← hL, hup, hup]
            rfl
        rw [h, Fin.sum_univ_two, one_smul, one_smul, inner_add_right]
        rfl
      map_update_smul' := by
        intro inst g l c x
        have hinst : inst = instDecidableEqFin k := Subsingleton.elim _ _
        subst hinst
        have h := vec_combination hS (Finset.univ : Finset (Fin 1)) (fun _ => c)
          (F := fun _ i => toTest (Function.update g l x i))
          (f := fun i => toTest (Function.update g l (c • x) i)) (fun _ => hball _) (hball _)
          fun ω => by
            rw [← hL, hup, toTest_smul, (L ω).map_update_smul, Fin.sum_univ_one, ← hL, hup]
            rfl
        rw [h, Fin.sum_univ_one, real_inner_smul_right]
        rfl }
  have hle : ∀ g, ‖M g‖ ≤ ‖v‖ * C * ∏ i, ‖g i‖ := by
    intro g
    change |⟪v, vec k fun i => toTest (g i)⟫_ℝ| ≤ _
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hb _ (fun i => ‖g i‖)
      (fun i => ⟨(hball g i).1, toTest_support _⟩) fun i x => ?_) (norm_nonneg v)
    rw [toTest_apply]
    exact (testFun (g i)).norm_coe_le_norm x
  have hcont : Continuous M := MultilinearMap.continuous_of_bound (𝕜 := ℝ)
    (E := fun _ : Fin k => TestS K) (G := ℝ) M (‖v‖ * C) hle
  exact ⟨⟨M, hcont⟩, fun g => rfl⟩

end OverlapFilter

end IsingMag
