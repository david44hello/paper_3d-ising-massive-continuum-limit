-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.PointVector

/-!
# Products of tests with disjoint supports are dense

A partition of unity with small supports splits a product of tests into products whose supports are
disjoint and products with two factors that are close.  The second part tends to zero in the radial
space, because the correlation functions are locally integrable.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace

namespace IsingMag

/-- The tests of the list have disjoint supports in the open unit ball. -/
def IsDisjointList {k : ℕ} (f : Fin k → OffTest) : Prop :=
  (∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) ∧
    ∀ i j, i ≠ j → Disjoint (tsupport ((f i).1 : Space → ℝ)) (tsupport ((f j).1 : Space → ℝ))

/-- Almost every list consists of distinct points. -/
theorem point_ae_injective (k : ℕ) : ∀ᵐ Z : Fin k → Space, Function.Injective Z := by
  have h : ∀ i j : Fin k, i ≠ j → ∀ᵐ Z : Fin k → Space, Z i ≠ Z j := fun i j hij => by
    let L : (Fin k → Space) →ₗ[ℝ] Space :=
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Space) i
        - LinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Space) j
    have hL : LinearMap.ker L ≠ ⊤ := fun htop => by
      have h1 : (Pi.single i (EuclideanSpace.single 0 1) : Fin k → Space) ∈ LinearMap.ker L := by
        rw [htop]
        exact Submodule.mem_top
      rw [LinearMap.mem_ker] at h1
      change (Pi.single i (EuclideanSpace.single 0 1) : Fin k → Space) i
        - (Pi.single i (EuclideanSpace.single 0 1) : Fin k → Space) j = 0 at h1
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, sub_zero] at h1
      have h2 := congrArg (fun x : Space => x 0) h1
      simp at h2
    have h0 := Measure.addHaar_submodule volume (LinearMap.ker L) hL
    refine measure_mono_null (fun Z hZ => ?_) h0
    have h1 : Z i = Z j := not_not.mp hZ
    change L Z = 0
    change Z i - Z j = 0
    rw [h1, sub_self]
  have h' : ∀ᵐ Z : Fin k → Space, ∀ i j : Fin k, i ≠ j → Z i ≠ Z j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => by
      by_cases hij : i = j
      · exact Eventually.of_forall fun Z h => absurd hij h
      · exact (h i j hij).mono fun Z hZ _ => hZ
  filter_upwards [h'] with Z hZ i j hij
  by_contra hne
  exact hZ i j hne hij

/-- A partial sum of products of weights with sum at most one. -/
theorem abs_sum_prod_le {k N : ℕ} (c : Fin N → Fin k → ℝ) (t : Fin k → ℝ) (h0 : ∀ a i, 0 ≤ c a i)
    (h1 : ∀ i, ∑ a, c a i ≤ 1) (B : Finset (Fin k → Fin N)) :
    |∑ α ∈ B, ∏ i, (c (α i) i * t i)| ≤ ∏ i, |t i| := by
  calc |∑ α ∈ B, ∏ i, (c (α i) i * t i)| ≤ ∑ α ∈ B, |∏ i, (c (α i) i * t i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ α ∈ B, (∏ i, c (α i) i) * ∏ i, |t i| := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.prod_mul_distrib, abs_mul, Finset.abs_prod, Finset.abs_prod]
        simp only [abs_of_nonneg (h0 _ _)]
    _ ≤ ∑ α : Fin k → Fin N, (∏ i, c (α i) i) * ∏ i, |t i| :=
        Finset.sum_le_univ_sum_of_nonneg fun α => mul_nonneg
          (Finset.prod_nonneg fun i _ => h0 _ _) (Finset.prod_nonneg fun i _ => abs_nonneg _)
    _ = (∏ i, ∑ a, c a i) * ∏ i, |t i| := by
        rw [← Finset.sum_mul, Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ ≤ 1 * ∏ i, |t i| := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => abs_nonneg _)
        exact Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun a _ => h0 _ _) fun i _ => h1 i
    _ = ∏ i, |t i| := one_mul _

section Dense

variable {Δ : ℝ} (hin : CriticalInputs Δ) (hc : CriticalCorrelations Δ) (hm : TestMaps Δ)
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  (hR : IsRealization Δ 1 Ψ)

/-- Every polynomial of one copy in the ball is a combination of products of tests. -/
theorem mem_span_spinProduct {p : FieldPoly (Fin 1)} (hp : InRegion unitBall p) :
    p ∈ Submodule.span ℝ {q : FieldPoly (Fin 1) | ∃ (k : ℕ) (f : Fin k → OffTest),
      (∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) ∧ q = spinProduct f} := by
  have h : p ∈ Subalgebra.toSubmodule (MvPolynomial.supported ℝ
    {x : Fin 1 × OffTest | tsupport (x.2.1 : Space → ℝ) ⊆ unitBall}) := hp
  rw [MvPolynomial.supported, Algebra.adjoin_eq_span] at h
  refine Submodule.span_mono (fun q hq => ?_) h
  refine Submonoid.closure_induction (motive := fun q _ => ∃ (k : ℕ) (f : Fin k → OffTest),
    (∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) ∧ q = spinProduct f) ?_ ?_ ?_ hq
  · rintro - ⟨⟨i, f⟩, hf, rfl⟩
    refine ⟨1, fun _ => f, fun _ => hf, ?_⟩
    rw [spinProduct, Fin.prod_univ_one, Subsingleton.elim i 0]
  · refine ⟨0, Fin.elim0, fun i => i.elim0, ?_⟩
    rw [spinProduct, Fin.prod_univ_zero]
  · rintro q q' - - ⟨k, f, hf, rfl⟩ ⟨l, g, hg, rfl⟩
    refine ⟨k + l, Fin.append f g, fun i => ?_, (spinProduct_append f g).symm⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact hf i
    · rw [Fin.append_right]
      exact hg i

include hin hc hm hR

theorem spinProduct_mem_closure {k : ℕ} {f : Fin k → OffTest}
    (hf : ∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) :
    Ψ (spinProduct f) ∈ (Submodule.span ℝ {v | ∃ (k : ℕ) (f : Fin k → OffTest),
      IsDisjointList f ∧ v = Ψ (spinProduct f)}).topologicalClosure := by
  classical
  have hK : IsCompact (⋃ i, tsupport ((f i).1 : Space → ℝ)) := isCompact_iUnion fun i => (f i).2.1
  have hδ : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose N x χ hχs hχ0 hχ1 hχK hχx using fun n : ℕ => exists_partition hK (hδ n)
  let piece : (n : ℕ) → (Fin k → Fin (N n)) → Fin k → OffTest := fun n α i =>
    mulOff (χ n (α i)) (hχs n (α i)) (f i)
  have hpball : ∀ n α i, tsupport ((piece n α i).1 : Space → ℝ) ⊆ unitBall := fun n α i =>
    ((tsupport_mulOff_subset _ _).trans inter_subset_right).trans (hf i)
  have hsum : ∀ n, Ψ (spinProduct f) = ∑ α, Ψ (spinProduct (piece n α)) := fun n => by
    rw [← map_sum]
    refine realization_congr hm hR (inRegion_spinProduct hf)
      (InRegion.sum fun α _ => inRegion_spinProduct (hpball n α)) fun ω => ?_
    rw [point_fieldEval_sum]
    simp only [spinProduct, point_fieldEval_prod, point_fieldEval_X]
    have h1 : ∀ i, ω 0 (f i).1 = ∑ a, ω 0 (mulOff (χ n a) (hχs n a) (f i)).1 := fun i => by
      rw [← map_sum, ← offTest_sum, sum_mulOff (hχs n) (f i) fun y hy =>
        hχK n y (mem_iUnion.mpr ⟨i, hy⟩)]
    simp only [h1]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  let bad : (n : ℕ) → Finset (Fin k → Fin (N n)) := fun n =>
    Finset.univ.filter fun α => ¬ IsDisjointList (piece n α)
  let good : ℕ → H := fun n =>
    ∑ α ∈ Finset.univ.filter fun α => IsDisjointList (piece n α), Ψ (spinProduct (piece n α))
  let rest : ℕ → H := fun n => ∑ α ∈ bad n, Ψ (spinProduct (piece n α))
  have hsplit : ∀ n, Ψ (spinProduct f) = good n + rest n := fun n => by
    rw [hsum n]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  let G : ℕ → (Fin (k + k) → Space) → ℝ := fun n Z =>
    (∑ α ∈ bad n, ∏ i, (invTest Δ (piece n α i)).1 (Z (Fin.castAdd k i)))
      * (∑ β ∈ bad n, ∏ i, (piece n β i).1 (Z (Fin.natAdd k i))) * pointCorr Δ (k + k) Z
  have hGeq : ∀ n Z, G n Z = ∑ α ∈ bad n, ∑ β ∈ bad n,
      (∏ i, (Fin.append (fun i => invTest Δ (piece n α i)) (piece n β) i).1 (Z i))
        * pointCorr Δ (k + k) Z := fun n Z => by
    simp only [G, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_mul _ _ _
  have hGint : ∀ n, Integrable (G n) := fun n => by
    refine (integrable_finset_sum (bad n) fun α _ => integrable_finset_sum (bad n) fun β _ =>
      (pointCorr_spec hc (Fin.append (fun i => invTest Δ (piece n α i)) (piece n β))).1).congr ?_
    exact Eventually.of_forall fun Z => (hGeq n Z).symm
  have hnorm : ∀ n, ‖rest n‖ ^ 2 = ∫ Z, G n Z := fun n => by
    rw [← real_inner_self_eq_norm_sq]
    simp only [rest]
    rw [sum_inner, integral_congr_ae (Eventually.of_forall (hGeq n)),
      integral_finset_sum _ fun α _ => integrable_finset_sum _ fun β _ => (pointCorr_spec hc _).1]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [inner_sum, integral_finset_sum _ fun β _ => (pointCorr_spec hc _).1]
    refine Finset.sum_congr rfl fun β _ => ?_
    exact inner_spinProduct hin hc hm hR (hpball n α) (hpball n β)
  have hlim : Tendsto (fun n => ∫ Z, G n Z) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ Z : Fin (k + k) → Space, (0 : ℝ) := by rw [integral_zero]
    rw [h0]
    have hF := (pointCorr_spec hc (Fin.append (fun i => invTest Δ (f i)) f)).1
    refine tendsto_integral_of_dominated_convergence
      (fun Z => |(∏ i, (Fin.append (fun i => invTest Δ (f i)) f i).1 (Z i)) * pointCorr Δ (k + k) Z|)
      (fun n => (hGint n).aestronglyMeasurable) hF.abs (fun n => Eventually.of_forall fun Z => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, Fin.prod_univ_add, abs_mul]
      simp only [Fin.append_left, Fin.append_right]
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (abs_nonneg _) (abs_nonneg _))
        (abs_nonneg _)
      · simp only [piece, invTest_mulOff hm]
        rw [Finset.abs_prod]
        exact abs_sum_prod_le (fun a i => χ n a (invPoint (Z (Fin.castAdd k i))))
          (fun i => (invTest Δ (f i)).1 (Z (Fin.castAdd k i))) (fun a i => hχ0 n a _)
          (fun i => hχ1 n _) (bad n)
      · simp only [piece, mulOff_apply]
        rw [Finset.abs_prod]
        exact abs_sum_prod_le (fun a i => χ n a (Z (Fin.natAdd k i)))
          (fun i => (f i).1 (Z (Fin.natAdd k i))) (fun a i => hχ0 n a _) (fun i => hχ1 n _) (bad n)
    · filter_upwards [point_ae_injective (k + k)] with Z hZ
      have hX : ∀ᶠ n : ℕ in atTop, ∀ i j : Fin k, i ≠ j →
          4 * (1 / ((n : ℝ) + 1)) < dist (Z (Fin.natAdd k i)) (Z (Fin.natAdd k j)) := by
        refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
        by_cases hij : i = j
        · exact Eventually.of_forall fun n h => absurd hij h
        · have hpos : 0 < dist (Z (Fin.natAdd k i)) (Z (Fin.natAdd k j)) :=
            dist_pos.mpr fun h => hij (Fin.natAdd_injective _ _ (hZ h))
          have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4
          rw [mul_zero] at h1
          exact (h1.eventually_lt_const hpos).mono fun n hn _ => hn
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hX] with n hn
      have hz : ∑ β ∈ bad n, ∏ i, (piece n β i).1 (Z (Fin.natAdd k i)) = 0 := by
        refine Finset.sum_eq_zero fun β hβ => ?_
        by_contra hne
        refine (Finset.mem_filter.mp hβ).2 ⟨hpball n β, fun i j hij => ?_⟩
        by_contra hnd
        obtain ⟨z, hz1, hz2⟩ := not_disjoint_iff.mp hnd
        have hin' : ∀ l, Z (Fin.natAdd k l) ∈ Metric.ball (x n (β l)) (1 / ((n : ℝ) + 1)) := fun l => by
          refine (hχx n (β l)).1 (subset_tsupport _ ?_)
          have h2 := Finset.prod_ne_zero_iff.mp hne l (Finset.mem_univ l)
          exact left_ne_zero_of_mul h2
        have h3 := (hχx n (β i)).1 ((tsupport_mulOff_subset _ _) hz1).1
        have h4 := (hχx n (β j)).1 ((tsupport_mulOff_subset _ _) hz2).1
        have h5 := hin' i
        have h6 := hin' j
        rw [Metric.mem_ball] at h3 h4 h5 h6
        have h7 := hn i j hij
        have h8 := dist_triangle4 (Z (Fin.natAdd k i)) (x n (β i)) z (x n (β j))
        have h9 := dist_triangle (Z (Fin.natAdd k i)) (x n (β j)) (Z (Fin.natAdd k j))
        rw [dist_comm z] at h3
        rw [dist_comm (Z (Fin.natAdd k j))] at h6
        linarith
      simp only [G, hz, mul_zero, zero_mul]
  have hrest : Tendsto rest atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hlim
    rw [Real.sqrt_zero] at h1
    refine h1.congr fun n => ?_
    rw [Function.comp_apply, ← hnorm, Real.sqrt_sq (norm_nonneg _)]
  have hgood : Tendsto good atTop (𝓝 (Ψ (spinProduct f))) := by
    have h1 := (tendsto_const_nhds (x := Ψ (spinProduct f))).sub hrest
    rw [sub_zero] at h1
    exact h1.congr fun n => by rw [hsplit n, add_sub_cancel_right]
  refine mem_closure_of_tendsto hgood (Eventually.of_forall fun n => ?_)
  exact Submodule.sum_mem _ fun α hα => Submodule.subset_span
    ⟨k, piece n α, (Finset.mem_filter.mp hα).2, rfl⟩

/-- The products of tests with disjoint supports span a dense subspace. -/
theorem dense_disjointList : (Submodule.span ℝ {v | ∃ (k : ℕ) (f : Fin k → OffTest),
    IsDisjointList f ∧ v = Ψ (spinProduct f)}).topologicalClosure = ⊤ := by
  rw [eq_top_iff, ← hR.dense]
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
  rintro - ⟨p, hp, rfl⟩
  have h := mem_span_spinProduct (show InRegion unitBall p from hp)
  refine Submodule.span_induction (p := fun q _ => Ψ q ∈ _) ?_ ?_ ?_ ?_ h
  · rintro - ⟨k, f, hf, rfl⟩
    exact spinProduct_mem_closure hin hc hm hR hf
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro q q' _ _ h1 h2
    rw [map_add]
    exact Submodule.add_mem _ h1 h2
  · intro c q _ h1
    rw [map_smul]
    exact Submodule.smul_mem _ c h1

/-- Two vectors with the same pairings with all products of tests with disjoint supports agree. -/
theorem ext_disjointList {x y : H} (h : ∀ (k : ℕ) (f : Fin k → OffTest), IsDisjointList f →
    ⟪Ψ (spinProduct f), x⟫_ℝ = ⟪Ψ (spinProduct f), y⟫_ℝ) : x = y := by
  have h1 : x - y ∈ (Submodule.span ℝ {v | ∃ (k : ℕ) (f : Fin k → OffTest),
      IsDisjointList f ∧ v = Ψ (spinProduct f)}).topologicalClosureᗮ := by
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction (p := fun v _ => ⟪v, x - y⟫_ℝ = 0) ?_ ?_ ?_ ?_ hv
    · rintro - ⟨k, f, hf, rfl⟩
      rw [inner_sub_right, h k f hf, sub_self]
    · exact inner_zero_left _
    · intro v w _ _ h1 h2
      rw [inner_add_left, h1, h2, add_zero]
    · intro c v _ h1
      rw [real_inner_smul_left, h1, mul_zero]
  rw [dense_disjointList hin hc hm hR, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at h1
  exact sub_eq_zero.mp h1

/-- Two continuous linear maps agree if they agree on the products of tests with disjoint supports. -/
theorem clm_ext_disjointList {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {A B : H →L[ℝ] F}
    (h : ∀ (k : ℕ) (f : Fin k → OffTest), IsDisjointList f →
      A (Ψ (spinProduct f)) = B (Ψ (spinProduct f))) : A = B := by
  refine ContinuousLinearMap.ext_on (s := {v | ∃ (k : ℕ) (f : Fin k → OffTest),
    IsDisjointList f ∧ v = Ψ (spinProduct f)}) ?_ ?_
  · have h1 := dense_disjointList hin hc hm hR
    rw [dense_iff_closure_eq]
    exact congrArg (fun S : Submodule ℝ H => (S : Set H)) h1
  · rintro - ⟨k, f, hf, rfl⟩
    exact h k f hf

end Dense

end IsingMag
