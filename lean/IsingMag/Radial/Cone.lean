-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Positive matrix elements force a common orthogonal eigenbasis
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace IsingMag

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Word positivity also gives nonnegative inner products between two word orbits. -/
private theorem nonneg_inner_list_products
    (𝓜 : Set (V →ₗ[ℝ] V))
    (hadj : ∀ M ∈ 𝓜, LinearMap.adjoint M ∈ 𝓜)
    (G : Set V)
    (hpos : ∀ l : List (V →ₗ[ℝ] V), (∀ M ∈ l, M ∈ 𝓜) →
      ∀ u ∈ G, ∀ w ∈ G, 0 ≤ ⟪w, l.prod u⟫_ℝ)
    (l k : List (V →ₗ[ℝ] V)) :
    (∀ M ∈ l, M ∈ 𝓜) →
    (∀ M ∈ k, M ∈ 𝓜) →
    ∀ u ∈ G, ∀ w ∈ G, 0 ≤ ⟪k.prod w, l.prod u⟫_ℝ := by
  induction k generalizing l with
  | nil =>
      intro hl hk u hu w hw
      simpa using hpos l hl u hu w hw
  | cons A k ih =>
      intro hl hk u hu w hw
      have hA : A ∈ 𝓜 := hk A (by simp)
      have hk' : ∀ B ∈ k, B ∈ 𝓜 := by
        intro B hB
        exact hk B (by simp [hB])
      have hl' : ∀ B ∈ LinearMap.adjoint A :: l, B ∈ 𝓜 := by
        intro B hB
        rcases List.mem_cons.mp hB with hB | hB
        · subst B
          exact hadj A hA
        · exact hl B hB
      have h :=
        ih (LinearMap.adjoint A :: l) hl' hk' u hu w hw
      change 0 ≤ ⟪k.prod w, LinearMap.adjoint A (l.prod u)⟫_ℝ at h
      change 0 ≤ ⟪A (k.prod w), l.prod u⟫_ℝ
      calc
        0 ≤ ⟪k.prod w, LinearMap.adjoint A (l.prod u)⟫_ℝ := h
        _ = ⟪LinearMap.adjoint A (l.prod u), k.prod w⟫_ℝ :=
          real_inner_comm _ _
        _ = ⟪l.prod u, A (k.prod w)⟫_ℝ :=
          LinearMap.adjoint_inner_left A (k.prod w) (l.prod u)
        _ = ⟪A (k.prod w), l.prod u⟫_ℝ := real_inner_comm _ _

/-- The real linear functional associated with the second argument of the inner product. -/
private def coneInnerFunctional (x : V) : V →ₗ[ℝ] ℝ where
  toFun := fun y => ⟪x, y⟫_ℝ
  map_add' := by
    intro y z
    simp only [inner_add_right]
  map_smul' := by
    intro a y
    simp only [real_inner_smul_right, RingHom.id_apply, smul_eq_mul]

/-- A spanning set in finite dimension has a finite spanning subset. -/
private theorem exists_finset_spanning_subset
    (C : Set V) (hspan : Submodule.span ℝ C = ⊤) :
    ∃ s : Finset V, (↑s : Set V) ⊆ C ∧
      Submodule.span ℝ (↑s : Set V) = ⊤ := by
  classical
  have hfinite : ∀ x ∈ Submodule.span ℝ C,
      ∃ s : Finset V, (↑s : Set V) ⊆ C ∧
        x ∈ Submodule.span ℝ (↑s : Set V) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
        refine ⟨{x}, ?_, ?_⟩
        · intro y hy
          have hyx : y = x := Finset.mem_singleton.mp hy
          simpa only [hyx] using hx
        · exact Submodule.subset_span (by simp)
    | zero =>
        exact ⟨∅, by simp, Submodule.zero_mem _⟩
    | add x y hx hy ihx ihy =>
        rcases ihx with ⟨s, hsC, hs⟩
        rcases ihy with ⟨t, htC, ht⟩
        refine ⟨s ∪ t, ?_, ?_⟩
        · intro z hz
          rcases Finset.mem_union.mp hz with hz | hz
          · exact hsC hz
          · exact htC hz
        · apply Submodule.add_mem
          · exact Submodule.span_mono
              (by
                intro z hz
                exact Finset.mem_union.mpr (Or.inl hz)) hs
          · exact Submodule.span_mono
              (by
                intro z hz
                exact Finset.mem_union.mpr (Or.inr hz)) ht
    | smul a x hx ih =>
        rcases ih with ⟨s, hsC, hs⟩
        exact ⟨s, hsC, Submodule.smul_mem _ a hs⟩
  let b := Module.finBasis ℝ V
  have hb : ∀ i, ∃ s : Finset V, (↑s : Set V) ⊆ C ∧
      b i ∈ Submodule.span ℝ (↑s : Set V) := by
    intro i
    apply hfinite
    rw [hspan]
    exact Submodule.mem_top
  choose s hsC hs using hb
  let t : Finset V := Finset.univ.biUnion s
  refine ⟨t, ?_, ?_⟩
  · intro z hz
    change z ∈ Finset.univ.biUnion s at hz
    rcases Finset.mem_biUnion.mp hz with ⟨i, hi, hzi⟩
    exact hsC i hzi
  · apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro y ⟨i, rfl⟩
    exact Submodule.span_mono
      (by
        intro z hz
        change z ∈ Finset.univ.biUnion s
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩) (hs i)

/-- The sum of a finite acute spanning subset gives a strictly positive functional on the
nonzero vectors of the acute set. -/
private theorem exists_strictly_positive_inner_of_acute_spanning
    (C : Set V)
    (hacute : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ ⟪x, y⟫_ℝ)
    (hspan : Submodule.span ℝ C = ⊤) :
    ∃ e : V, ∀ x ∈ C, x ≠ 0 → 0 < ⟪e, x⟫_ℝ := by
  classical
  obtain ⟨s, hsC, hs⟩ := exists_finset_spanning_subset C hspan
  refine ⟨∑ g ∈ s, g, ?_⟩
  intro x hx hx0
  let f : V →ₗ[ℝ] ℝ := coneInnerFunctional x
  have hf : ∀ g ∈ s, 0 ≤ f g := by
    intro g hg
    exact hacute x hx g (hsC hg)
  have hsum_pos : 0 < ∑ g ∈ s, f g := by
    by_contra h
    have hsum_nonpos : (∑ g ∈ s, f g) ≤ 0 := le_of_not_gt h
    have hker : Submodule.span ℝ (↑s : Set V) ≤ f.ker := by
      apply Submodule.span_le.mpr
      intro g hg
      change f g = 0
      exact le_antisymm
        (le_trans (Finset.single_le_sum hf hg) hsum_nonpos) (hf g hg)
    have hfx : f x = 0 :=
      hker (by simp only [hs, Submodule.mem_top])
    exact hx0 (inner_self_eq_zero.mp hfx)
  calc
    0 < ∑ g ∈ s, f g := hsum_pos
    _ = f (∑ g ∈ s, g) := (map_sum f (fun g => g) s).symm
    _ = ⟪∑ g ∈ s, g, x⟫_ℝ := real_inner_comm _ _

/-- The compact-convex consequence of Krein–Milman needed below, with extremality written
directly in terms of strict convex combinations. -/
private theorem span_convex_combination_extremePoints_of_isCompact
    (B : Set V)
    (hcompact : IsCompact B)
    (hconvex : Convex ℝ B) :
    Submodule.span ℝ
      {x : V | x ∈ B ∧
        ∀ y ∈ B, ∀ z ∈ B, ∀ a b : ℝ,
          0 < a → 0 < b → a + b = 1 →
            a • y + b • z = x → y = x} =
      Submodule.span ℝ B := by
  let E : Set V :=
    {x : V | x ∈ B ∧
      ∀ y ∈ B, ∀ z ∈ B, ∀ a b : ℝ,
        0 < a → 0 < b → a + b = 1 →
          a • y + b • z = x → y = x}
  change Submodule.span ℝ E = Submodule.span ℝ B
  have hEP : B.extremePoints ℝ ⊆ E := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    intro y hy z hz a b ha hb hab hcomb
    have hseg : x ∈ openSegment ℝ y z := by
      exact ⟨a, b, ha, hb, hab, hcomb⟩
    first
    | exact hx.2 hy hz hseg
    | exact hx.2 y hy z hz hseg
    | exact (hx.2 hy hz hseg).1
    | exact (hx.2 y hy z hz hseg).1
    | exact (hx.2 hy hz hseg).symm
    | exact (hx.2 y hy z hz hseg).symm
  apply le_antisymm
  · exact Submodule.span_mono (fun x hx => hx.1)
  · apply Submodule.span_le.mpr
    have hHull : convexHull ℝ (B.extremePoints ℝ) ⊆
        (Submodule.span ℝ E : Set V) :=
      convexHull_min
        (fun x hx => Submodule.subset_span (hEP hx))
        (Submodule.span ℝ E).convex
    have hclosure : closure (convexHull ℝ (B.extremePoints ℝ)) ⊆
        (Submodule.span ℝ E : Set V) :=
      closure_minimal hHull
        (Submodule.span ℝ E).closed_of_finiteDimensional
    rw [closure_convexHull_extremePoints hcompact hconvex] at hclosure
    exact hclosure

/-- The remaining convex-geometric fact: the extreme directions of a closed acute generating
cone span the ambient finite-dimensional space. The formulation includes zero harmlessly and
expresses extremality using decompositions into two cone vectors. -/
private theorem span_extreme_directions_of_closed_acute_cone
    (C : Set V)
    (hclosed : IsClosed C)
    (hconvex : Convex ℝ C)
    (hscale : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ C, a • x ∈ C)
    (hacute : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ ⟪x, y⟫_ℝ)
    (hspan : Submodule.span ℝ C = ⊤) :
    Submodule.span ℝ
      {x : V | x ∈ C ∧
        ∀ y ∈ C, ∀ z ∈ C, y + z = x → ∃ a : ℝ, y = a • x} = ⊤ := by
  classical
  by_cases hV : Subsingleton V
  · letI : Subsingleton V := hV
    exact Subsingleton.elim _ _
  · letI : Nontrivial V := not_subsingleton_iff_nontrivial.mp hV
    have hpointed : ∀ x ∈ C, -x ∈ C → x = 0 := by
      intro x hx hneg
      have hnonneg : 0 ≤ ⟪x, x⟫_ℝ := hacute x hx x hx
      have hnonpos : 0 ≤ -⟪x, x⟫_ℝ := by
        simpa only [inner_neg_right] using hacute x hx (-x) hneg
      have hzero : ⟪x, x⟫_ℝ = 0 := by
        linarith
      exact inner_self_eq_zero.mp hzero
    obtain ⟨e, he⟩ :=
      exists_strictly_positive_inner_of_acute_spanning C hacute hspan
    let B : Set V := {x | x ∈ C ∧ ⟪e, x⟫_ℝ = 1}
    have hclosedB : IsClosed B :=
      hclosed.inter
        (isClosed_eq
          (coneInnerFunctional e).continuous_of_finiteDimensional continuous_const)
    have hconvexB : Convex ℝ B := by
      intro x hx y hy a b ha hb hab
      refine ⟨hconvex hx.1 hy.1 ha hb hab, ?_⟩
      change ⟪e, a • x + b • y⟫_ℝ = 1
      simpa only [inner_add_right, real_inner_smul_right, hx.2, hy.2, mul_one]
        using hab
    have hnormalize : ∀ x ∈ C, x ≠ 0 →
        (⟪e, x⟫_ℝ)⁻¹ • x ∈ B := by
      intro x hx hx0
      refine ⟨hscale _ (le_of_lt (inv_pos.mpr (he x hx hx0))) x hx, ?_⟩
      change ⟪e, (⟪e, x⟫_ℝ)⁻¹ • x⟫_ℝ = 1
      rw [real_inner_smul_right]
      exact inv_mul_cancel₀ (ne_of_gt (he x hx hx0))
    have hspanB : Submodule.span ℝ B = ⊤ := by
      have hle : Submodule.span ℝ C ≤ Submodule.span ℝ B := by
        apply Submodule.span_le.mpr
        intro x hx
        by_cases hx0 : x = 0
        · subst x
          exact Submodule.zero_mem _
        · change x ∈ Submodule.span ℝ B
          have hm := (Submodule.span ℝ B).smul_mem ⟪e, x⟫_ℝ
            (Submodule.subset_span (hnormalize x hx hx0))
          rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (he x hx hx0)),
            one_smul] at hm
          exact hm
      rw [hspan] at hle
      exact top_unique hle
    have hBne : B.Nonempty := by
      by_contra h
      have hBempty : B = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      rw [hBempty, Submodule.span_empty] at hspanB
      exact bot_ne_top hspanB
    have hB_ne_zero : ∀ x ∈ B, x ≠ 0 := by
      intro x hx hx0
      have h := hx.2
      simpa [hx0] using h
    have hnormalize_norm : ∀ x ∈ C, x ≠ 0 →
        ‖x‖⁻¹ • x ∈ C ∩ Metric.sphere (0 : V) 1 := by
      intro x hx hx0
      have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      refine ⟨hscale _ (le_of_lt (inv_pos.mpr hnorm_pos)) x hx, ?_⟩
      change dist (‖x‖⁻¹ • x) 0 = 1
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnorm_pos),
        inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
    have hcompact_unit : IsCompact (C ∩ Metric.sphere (0 : V) 1) :=
      (isCompact_sphere (0 : V) 1).inter_left hclosed
    have hunit_nonempty : (C ∩ Metric.sphere (0 : V) 1).Nonempty := by
      obtain ⟨x, hx⟩ := hBne
      exact ⟨‖x‖⁻¹ • x, hnormalize_norm x hx.1 (hB_ne_zero x hx)⟩
    have hcont : Continuous (fun x : V => ⟪e, x⟫_ℝ) :=
      (coneInnerFunctional e).continuous_of_finiteDimensional
    obtain ⟨z, hz, hzmin⟩ :=
      hcompact_unit.exists_isMinOn hunit_nonempty hcont.continuousOn
    have hz_norm : ‖z‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hz.2
    have hz_ne_zero : z ≠ 0 := by
      intro hz0
      simpa [hz0] using hz_norm
    have hz_pos : 0 < ⟪e, z⟫_ℝ := he z hz.1 hz_ne_zero
    have hnorm_bound : ∀ x ∈ B, ‖x‖ ≤ (⟪e, z⟫_ℝ)⁻¹ := by
      intro x hx
      have hx0 : x ≠ 0 := hB_ne_zero x hx
      have hmin : ⟪e, z⟫_ℝ ≤ ‖x‖⁻¹ := by
        have h := hzmin (hnormalize_norm x hx.1 hx0)
        change ⟪e, z⟫_ℝ ≤ ⟪e, ‖x‖⁻¹ • x⟫_ℝ at h
        simpa only [real_inner_smul_right, hx.2, mul_one] using h
      have hmul : ⟪e, z⟫_ℝ * ‖x‖ ≤ 1 := by
        have h := mul_le_mul_of_nonneg_right hmin (norm_nonneg x)
        simpa only [inv_mul_cancel₀ (ne_of_gt (norm_pos_iff.mpr hx0))] using h
      rw [← one_div]
      apply (le_div_iff₀ hz_pos).2
      calc
        ‖x‖ * ⟪e, z⟫_ℝ = ⟪e, z⟫_ℝ * ‖x‖ := mul_comm _ _
        _ ≤ 1 := hmul
    have hcompactB : IsCompact B := by
      apply (isCompact_closedBall (0 : V) ((⟪e, z⟫_ℝ)⁻¹)).of_isClosed_subset
        hclosedB
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hnorm_bound x hx
    let E : Set V :=
      {x : V | x ∈ B ∧
        ∀ y ∈ B, ∀ z ∈ B, ∀ a b : ℝ,
          0 < a → 0 < b → a + b = 1 →
            a • y + b • z = x → y = x}
    have hspanE : Submodule.span ℝ E = ⊤ := by
      calc
        Submodule.span ℝ E = Submodule.span ℝ B :=
          span_convex_combination_extremePoints_of_isCompact B hcompactB hconvexB
        _ = ⊤ := hspanB
    have hED : E ⊆
        {x : V | x ∈ C ∧
          ∀ y ∈ C, ∀ z ∈ C, y + z = x → ∃ a : ℝ, y = a • x} := by
      intro x hx
      refine ⟨hx.1.1, ?_⟩
      intro y hy z hz hyz
      by_cases hy0 : y = 0
      · exact ⟨0, by simpa only [zero_smul] using hy0⟩
      by_cases hz0 : z = 0
      · refine ⟨1, ?_⟩
        simpa only [hz0, add_zero, one_smul] using hyz
      have ha : 0 < ⟪e, y⟫_ℝ := he y hy hy0
      have hb : 0 < ⟪e, z⟫_ℝ := he z hz hz0
      have hab : ⟪e, y⟫_ℝ + ⟪e, z⟫_ℝ = 1 := by
        rw [← inner_add_right, hyz]
        exact hx.1.2
      have hcomb :
          ⟪e, y⟫_ℝ • ((⟪e, y⟫_ℝ)⁻¹ • y) +
            ⟪e, z⟫_ℝ • ((⟪e, z⟫_ℝ)⁻¹ • z) = x := by
        simpa only [smul_smul, mul_inv_cancel₀ (ne_of_gt ha),
          mul_inv_cancel₀ (ne_of_gt hb), one_smul] using hyz
      have hext : (⟪e, y⟫_ℝ)⁻¹ • y = x :=
        hx.2 _ (hnormalize y hy hy0) _ (hnormalize z hz hz0)
          _ _ ha hb hab hcomb
      refine ⟨⟪e, y⟫_ℝ, ?_⟩
      calc
        y = ⟪e, y⟫_ℝ • ((⟪e, y⟫_ℝ)⁻¹ • y) := by
          rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ha), one_smul]
        _ = ⟪e, y⟫_ℝ • x :=
          congrArg (fun v : V => ⟪e, y⟫_ℝ • v) hext
    apply top_unique
    rw [← hspanE]
    exact Submodule.span_mono hED

/-- The geometric step for an acute generating set preserved by both `M` and `1 - M`. -/
private theorem exists_spanning_common_eigenvectors_of_acute_invariant
    (𝓜 : Set (V →ₗ[ℝ] V)) (G : Set V)
    (hspan : Submodule.span ℝ G = ⊤)
    (hacute : ∀ x ∈ G, ∀ y ∈ G, 0 ≤ ⟪x, y⟫_ℝ)
    (hstable : ∀ M ∈ 𝓜, ∀ x ∈ G, M x ∈ G)
    (hcomplement : ∀ M ∈ 𝓜, ∀ x ∈ G, (1 - M) x ∈ G) :
    ∃ S : Set V, Submodule.span ℝ S = ⊤ ∧
      ∀ x ∈ S, ∀ M ∈ 𝓜, ∃ a : ℝ, M x = a • x := by
  classical
  -- Use the intersection of all closed linear half-spaces containing `G`.
  -- Preservation follows by precomposing a nonnegative functional with an operator.
  let C : Set V :=
    {x | ∀ f : V →ₗ[ℝ] ℝ, (∀ g ∈ G, 0 ≤ f g) → 0 ≤ f x}
  have hGC : G ⊆ C := by
    intro x hx f hf
    exact hf x hx
  have hspanC : Submodule.span ℝ C = ⊤ := by
    have hle : Submodule.span ℝ G ≤ Submodule.span ℝ C :=
      Submodule.span_mono hGC
    rw [hspan] at hle
    exact top_unique hle
  have hclosedC : IsClosed C := by
    simp only [C, Set.setOf_forall]
    exact isClosed_iInter fun f =>
      isClosed_iInter fun _ =>
        isClosed_le continuous_const f.continuous_of_finiteDimensional
  have hconvexC : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    intro f hf
    change 0 ≤ f (a • x + b • y)
    simpa only [map_add, map_smul, smul_eq_mul] using
      add_nonneg (mul_nonneg ha (hx f hf)) (mul_nonneg hb (hy f hf))
  have hscaleC : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ C, a • x ∈ C := by
    intro a ha x hx f hf
    change 0 ≤ f (a • x)
    simpa only [map_smul, smul_eq_mul] using mul_nonneg ha (hx f hf)
  have hacuteC : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ ⟪x, y⟫_ℝ := by
    intro x hx y hy
    have hydual : ∀ g ∈ G, 0 ≤ ⟪y, g⟫_ℝ := by
      intro g hg
      have hgy : 0 ≤ ⟪g, y⟫_ℝ :=
        hy (coneInnerFunctional g) (fun z hz => hacute g hg z hz)
      calc
        0 ≤ ⟪g, y⟫_ℝ := hgy
        _ = ⟪y, g⟫_ℝ := real_inner_comm _ _
    calc
      0 ≤ ⟪y, x⟫_ℝ := hx (coneInnerFunctional y) hydual
      _ = ⟪x, y⟫_ℝ := real_inner_comm _ _
  have hmapC : ∀ A : V →ₗ[ℝ] V,
      (∀ g ∈ G, A g ∈ G) → ∀ x ∈ C, A x ∈ C := by
    intro A hA x hx f hf
    change 0 ≤ f (A x)
    exact hx (f.comp A) (fun g hg => hf (A g) (hA g hg))
  let S : Set V :=
    {x : V | x ∈ C ∧
      ∀ y ∈ C, ∀ z ∈ C, y + z = x → ∃ a : ℝ, y = a • x}
  refine ⟨S, ?_, ?_⟩
  · exact span_extreme_directions_of_closed_acute_cone
      C hclosedC hconvexC hscaleC hacuteC hspanC
  · intro x hx M hM
    apply hx.2 (M x) (hmapC M (hstable M hM) x hx.1)
      ((1 - M) x) (hmapC (1 - M) (hcomplement M hM) x hx.1)
    change M x + (x - M x) = x
    abel

/-- The remaining geometric step: the nonnegative matrix elements yield a spanning set of
simultaneous real eigenvectors. -/
private theorem exists_spanning_common_eigenvectors_of_nonneg
    (𝓜 : Set (V →ₗ[ℝ] V)) (hsub : ∀ M ∈ 𝓜, (1 - M) ∈ 𝓜)
    (hadj : ∀ M ∈ 𝓜, LinearMap.adjoint M ∈ 𝓜) (G : Set V)
    (hspan : Submodule.span ℝ G = ⊤)
    (hpos : ∀ l : List (V →ₗ[ℝ] V), (∀ M ∈ l, M ∈ 𝓜) →
      ∀ u ∈ G, ∀ w ∈ G, 0 ≤ ⟪w, l.prod u⟫_ℝ) :
    ∃ S : Set V, Submodule.span ℝ S = ⊤ ∧
      ∀ x ∈ S, ∀ M ∈ 𝓜, ∃ a : ℝ, M x = a • x := by
  classical
  let S : Set V :=
    {x | ∃ l : List (V →ₗ[ℝ] V),
      (∀ M ∈ l, M ∈ 𝓜) ∧ ∃ u ∈ G, l.prod u = x}
  have hGS : G ⊆ S := by
    intro u hu
    exact ⟨[], by simp, u, hu, by simp⟩
  have hspanS : Submodule.span ℝ S = ⊤ := by
    have hle : Submodule.span ℝ G ≤ Submodule.span ℝ S :=
      Submodule.span_mono hGS
    rw [hspan] at hle
    exact top_unique hle
  have hacute : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ ⟪x, y⟫_ℝ := by
    intro x hx y hy
    rcases hx with ⟨l, hl, u, hu, rfl⟩
    rcases hy with ⟨k, hk, w, hw, rfl⟩
    exact nonneg_inner_list_products 𝓜 hadj G hpos k l hk hl w hw u hu
  have hstable : ∀ M ∈ 𝓜, ∀ x ∈ S, M x ∈ S := by
    intro M hM x hx
    rcases hx with ⟨l, hl, u, hu, rfl⟩
    refine ⟨M :: l, ?_, u, hu, ?_⟩
    · intro N hN
      rcases List.mem_cons.mp hN with hN | hN
      · subst N
        exact hM
      · exact hl N hN
    · rfl
  exact exists_spanning_common_eigenvectors_of_acute_invariant
    𝓜 S hspanS hacute hstable
    (fun M hM => hstable (1 - M) (hsub M hM))

/-- An adjoint-closed family diagonal on a spanning set is symmetric and commuting. -/
private theorem symmetric_and_commute_of_spanning_eigenvectors
    (𝓜 : Set (V →ₗ[ℝ] V))
    (hadj : ∀ M ∈ 𝓜, LinearMap.adjoint M ∈ 𝓜)
    (S : Set V) (hS : Submodule.span ℝ S = ⊤)
    (hdiag : ∀ x ∈ S, ∀ M ∈ 𝓜, ∃ a : ℝ, M x = a • x) :
    (∀ M ∈ 𝓜, M.IsSymmetric) ∧
      ∀ M ∈ 𝓜, ∀ N ∈ 𝓜, Commute M N := by
  constructor
  · intro M hM
    have hle : Submodule.span ℝ S ≤ (LinearMap.adjoint M - M).ker := by
      apply Submodule.span_le.mpr
      intro x hx
      change LinearMap.adjoint M x - M x = 0
      by_cases hx0 : x = 0
      · simp [hx0]
      obtain ⟨a, ha⟩ := hdiag x hx M hM
      obtain ⟨b, hb⟩ := hdiag x hx (LinearMap.adjoint M) (hadj M hM)
      have hxx : ⟪x, x⟫_ℝ ≠ 0 := by
        intro h
        exact hx0 (inner_self_eq_zero.mp h)
      have hab : b * ⟪x, x⟫_ℝ = a * ⟪x, x⟫_ℝ := by
        first
        | simpa only [hb, ha, real_inner_smul_left, real_inner_smul_right]
            using (LinearMap.adjoint_inner_left M x x)
        | simpa only [hb, ha, real_inner_smul_left, real_inner_smul_right]
            using (LinearMap.adjoint_inner_left M x x).symm
        | simpa only [hb, ha, real_inner_smul_left, real_inner_smul_right]
            using (LinearMap.adjoint_inner_right M x x)
        | simpa only [hb, ha, real_inner_smul_left, real_inner_smul_right]
            using (LinearMap.adjoint_inner_right M x x).symm
      have hdiff : (b - a) * ⟪x, x⟫_ℝ = 0 := by
        rw [sub_mul, hab, sub_self]
      have hba : b = a := by
        rcases mul_eq_zero.mp hdiff with h | h
        · exact sub_eq_zero.mp h
        · exact (hxx h).elim
      rw [hb, ha, hba, sub_self]
    have heq : LinearMap.adjoint M = M := by
      apply LinearMap.ext
      intro x
      have hx : x ∈ (LinearMap.adjoint M - M).ker :=
        hle (by simp only [hS, Submodule.mem_top])
      change LinearMap.adjoint M x - M x = 0 at hx
      exact sub_eq_zero.mp hx
    intro x y
    first
    | simpa only [heq] using (LinearMap.adjoint_inner_left M x y)
    | simpa only [heq] using (LinearMap.adjoint_inner_left M x y).symm
    | simpa only [heq] using (LinearMap.adjoint_inner_right M x y)
    | simpa only [heq] using (LinearMap.adjoint_inner_right M x y).symm
  · intro M hM N hN
    have hle : Submodule.span ℝ S ≤ (M * N - N * M).ker := by
      apply Submodule.span_le.mpr
      intro x hx
      obtain ⟨a, ha⟩ := hdiag x hx M hM
      obtain ⟨b, hb⟩ := hdiag x hx N hN
      change M (N x) - N (M x) = 0
      simp [ha, hb, smul_smul, mul_comm]
    change M * N = N * M
    apply LinearMap.ext
    intro x
    have hx : x ∈ (M * N - N * M).ker :=
      hle (by simp only [hS, Submodule.mem_top])
    change (M * N - N * M) x = 0 at hx
    exact sub_eq_zero.mp hx

/-- A set of operators on a finite-dimensional real space that is closed under adjoints and under
`M ↦ 1 - M`, and whose products have nonnegative matrix elements between the vectors of a spanning
set, consists of commuting symmetric operators. -/
theorem symmetric_and_commute_of_nonneg (𝓜 : Set (V →ₗ[ℝ] V)) (hsub : ∀ M ∈ 𝓜, (1 - M) ∈ 𝓜)
    (hadj : ∀ M ∈ 𝓜, LinearMap.adjoint M ∈ 𝓜) (G : Set V) (hspan : Submodule.span ℝ G = ⊤)
    (hpos : ∀ l : List (V →ₗ[ℝ] V), (∀ M ∈ l, M ∈ 𝓜) → ∀ u ∈ G, ∀ w ∈ G, 0 ≤ ⟪w, l.prod u⟫_ℝ) :
    (∀ M ∈ 𝓜, M.IsSymmetric) ∧ ∀ M ∈ 𝓜, ∀ N ∈ 𝓜, Commute M N := by
  obtain ⟨S, hS, hdiag⟩ :=
    exists_spanning_common_eigenvectors_of_nonneg 𝓜 hsub hadj G hspan hpos
  exact symmetric_and_commute_of_spanning_eigenvectors 𝓜 hadj S hS hdiag

/-- A root-rich family of injective transformations fixes every point of any finite invariant set. -/
private theorem fixes_of_preserves_finset_with_roots
    (𝓤 : Set (V ≃ₗᵢ[ℝ] V))
    (hroot : ∀ U ∈ 𝓤, ∀ n : ℕ, 1 ≤ n → ∃ W ∈ 𝓤, W ^ n = U)
    (s : Finset V)
    (hinv : ∀ U ∈ 𝓤, ∀ v ∈ s, U v ∈ s)
    {v : V} (hv : v ∈ s) :
    ∀ U ∈ 𝓤, U v = v := by
  classical
  intro U hU
  let n : ℕ := Fintype.card (Equiv.Perm ↥s)
  have hn : 1 ≤ n := by
    haveI : Nonempty (Equiv.Perm ↥s) := ⟨1⟩
    change 1 ≤ Fintype.card (Equiv.Perm ↥s)
    exact Nat.succ_le_of_lt Fintype.card_pos
  obtain ⟨W, hW, hWU⟩ := hroot U hU n hn
  let f : ↥s → ↥s := fun x => ⟨W x, hinv W hW x x.property⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply W.injective
    exact congrArg Subtype.val hxy
  have hf_surj : Function.Surjective f :=
    Finite.surjective_of_injective hf
  let p : Equiv.Perm ↥s := Equiv.ofBijective f ⟨hf, hf_surj⟩
  have hp : p ^ n = 1 := by
    change p ^ Fintype.card (Equiv.Perm ↥s) = 1
    first
    | exact pow_card_eq_one p
    | exact pow_card_eq_one
  have hpow_apply : ∀ k : ℕ, ∀ x : ↥s,
      (((p ^ k) x : ↥s) : V) = (W ^ k) (x : V) := by
    intro k
    induction k with
    | zero =>
        intro x
        simp
    | succ k hk =>
        intro x
        rw [pow_succ', pow_succ']
        change W (((p ^ k) x : ↥s) : V) = W ((W ^ k) (x : V))
        exact congrArg (fun z : V => W z) (hk x)
  have hvn := hpow_apply n ⟨v, hv⟩
  rw [hp, hWU] at hvn
  exact hvn.symm

/-- One-sided preservation of a family by conjugation implies two-sided preservation of its
linear span. The restriction of conjugation to that span is an injective endomorphism of a
finite-dimensional space. -/
private theorem conjugation_preserves_operator_span
    (𝓜 : Set (V →ₗ[ℝ] V)) (U : V ≃ₗᵢ[ℝ] V)
    (hperm : ∀ M ∈ 𝓜,
      (U.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ M ∘ₗ
        (U.symm.toLinearEquiv : V →ₗ[ℝ] V) ∈ 𝓜) :
    (∀ M ∈ Submodule.span ℝ 𝓜,
      (U.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ M ∘ₗ
        (U.symm.toLinearEquiv : V →ₗ[ℝ] V) ∈ Submodule.span ℝ 𝓜) ∧
    (∀ M ∈ Submodule.span ℝ 𝓜,
      (U.symm.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ M ∘ₗ
        (U.toLinearEquiv : V →ₗ[ℝ] V) ∈ Submodule.span ℝ 𝓜) := by
  let A : Submodule ℝ (V →ₗ[ℝ] V) := Submodule.span ℝ 𝓜
  let C : (V →ₗ[ℝ] V) →ₗ[ℝ] (V →ₗ[ℝ] V) :=
    { toFun := fun M =>
        (U.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ M ∘ₗ
          (U.symm.toLinearEquiv : V →ₗ[ℝ] V)
      map_add' := by
        intro M N
        ext x
        simp
      map_smul' := by
        intro a M
        ext x
        simp }
  have hCA : ∀ M ∈ A, C M ∈ A := by
    have hle : A ≤ A.comap C := by
      apply Submodule.span_le.mpr
      intro M hM
      change C M ∈ A
      exact Submodule.subset_span (hperm M hM)
    intro M hM
    exact hle hM
  let F : A →ₗ[ℝ] A :=
    { toFun := fun M => ⟨C (M : V →ₗ[ℝ] V), hCA M M.property⟩
      map_add' := by
        intro M N
        apply Subtype.ext
        exact C.map_add (M : V →ₗ[ℝ] V) (N : V →ₗ[ℝ] V)
      map_smul' := by
        intro a M
        apply Subtype.ext
        exact C.map_smul a (M : V →ₗ[ℝ] V) }
  have hF_injective : Function.Injective F := by
    intro M N h
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have hval : C (M : V →ₗ[ℝ] V) = C (N : V →ₗ[ℝ] V) :=
      congrArg Subtype.val h
    have hx := congrArg
      (fun P : V →ₗ[ℝ] V => U.symm (P (U x))) hval
    change U.symm (U ((M : V →ₗ[ℝ] V) (U.symm (U x)))) =
      U.symm (U ((N : V →ₗ[ℝ] V) (U.symm (U x)))) at hx
    simpa using hx
  have hF_surjective : Function.Surjective F := by
    first
    | exact (LinearMap.injective_iff_surjective).mp hF_injective
    | exact (LinearMap.injective_iff_surjective F).mp hF_injective
    | exact LinearMap.surjective_of_injective hF_injective
    | exact F.surjective_of_injective hF_injective
  refine ⟨hCA, ?_⟩
  intro M hM
  obtain ⟨N, hN⟩ := hF_surjective ⟨M, hM⟩
  have hval : C (N : V →ₗ[ℝ] V) = M :=
    congrArg Subtype.val hN
  have hEq :
      (U.symm.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ M ∘ₗ
        (U.toLinearEquiv : V →ₗ[ℝ] V) = (N : V →ₗ[ℝ] V) := by
    apply LinearMap.ext
    intro x
    have hx := congrArg
      (fun P : V →ₗ[ℝ] V => U.symm (P (U x))) hval
    change U.symm (U ((N : V →ₗ[ℝ] V) (U.symm (U x)))) =
      U.symm (M (U x)) at hx
    change U.symm (M (U x)) = (N : V →ₗ[ℝ] V) x
    simpa using hx.symm
  rw [hEq]
  exact N.property

/-- Every operator in the linear span acts by one scalar on an entire joint eigenspace. -/
private theorem exists_scalar_on_joint_eigenvectors_of_mem_span
    (𝓜 : Set (V →ₗ[ℝ] V)) (χ : 𝓜 → ℝ)
    (N : V →ₗ[ℝ] V) (hN : N ∈ Submodule.span ℝ 𝓜) :
    ∃ a : ℝ, ∀ x : V,
      (∀ M : 𝓜, (M : V →ₗ[ℝ] V) x = χ M • x) →
        N x = a • x := by
  let P : Submodule ℝ (V →ₗ[ℝ] V) :=
    { carrier := {N | ∃ a : ℝ, ∀ x : V,
        (∀ M : 𝓜, (M : V →ₗ[ℝ] V) x = χ M • x) →
          N x = a • x}
      zero_mem' := by
        refine ⟨0, ?_⟩
        intro x hx
        simp
      add_mem' := by
        intro A B hA hB
        rcases hA with ⟨a, ha⟩
        rcases hB with ⟨b, hb⟩
        refine ⟨a + b, ?_⟩
        intro x hx
        change A x + B x = (a + b) • x
        rw [ha x hx, hb x hx, add_smul]
      smul_mem' := by
        intro a A hA
        rcases hA with ⟨b, hb⟩
        refine ⟨a * b, ?_⟩
        intro x hx
        change a • A x = (a * b) • x
        rw [hb x hx, smul_smul] }
  have hle : Submodule.span ℝ 𝓜 ≤ P := by
    apply Submodule.span_le.mpr
    intro M hM
    refine ⟨χ ⟨M, hM⟩, ?_⟩
    intro x hx
    exact hx ⟨M, hM⟩
  exact hle hN

/-- Inverse conjugation preserving the operator span sends each whole joint eigenspace
into another joint eigenspace. -/
private theorem exists_joint_character_image_of_conjugation
    (𝓜 : Set (V →ₗ[ℝ] V)) (U : V ≃ₗᵢ[ℝ] V)
    (hconj_inv : ∀ M ∈ Submodule.span ℝ 𝓜,
      (U.symm.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ M ∘ₗ
        (U.toLinearEquiv : V →ₗ[ℝ] V) ∈ Submodule.span ℝ 𝓜)
    (χ : 𝓜 → ℝ) :
    ∃ ψ : 𝓜 → ℝ, ∀ x : V,
      (∀ M : 𝓜, (M : V →ₗ[ℝ] V) x = χ M • x) →
        ∀ M : 𝓜, (M : V →ₗ[ℝ] V) (U x) = ψ M • U x := by
  classical
  have hscalar : ∀ M : 𝓜, ∃ a : ℝ, ∀ x : V,
      (∀ N : 𝓜, (N : V →ₗ[ℝ] V) x = χ N • x) →
        ((U.symm.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ
          (M : V →ₗ[ℝ] V) ∘ₗ
          (U.toLinearEquiv : V →ₗ[ℝ] V)) x = a • x := by
    intro M
    exact exists_scalar_on_joint_eigenvectors_of_mem_span 𝓜 χ _
      (hconj_inv (M : V →ₗ[ℝ] V) (Submodule.subset_span M.property))
  choose ψ hψ using hscalar
  refine ⟨ψ, ?_⟩
  intro x hx M
  have h := congrArg (fun y : V => U y) (hψ M x hx)
  change U (U.symm ((M : V →ₗ[ℝ] V) (U x))) = U (ψ M • x) at h
  simpa using h

/-- Two-sided transport of homogeneous subspaces intertwines the corresponding component
projections whenever the source subspace contains a nonzero vector. -/
private theorem component_image_of_two_sided_transport
    {ι : Type*} [DecidableEq ι]
    (E : ι → Submodule ℝ V) [DirectSum.Decomposition E]
    (U : V ≃ₗ[ℝ] V)
    (f g : ι → ι)
    (hf : ∀ i (x : V), x ∈ E i → U x ∈ E (f i))
    (hg : ∀ i (x : V), x ∈ E i → U.symm x ∈ E (g i))
    {i : ι} {v x : V}
    (hv : v ∈ E i) (hv0 : v ≠ 0)
    (hfix : U x = x) :
    U (DirectSum.decompose E x i : V) =
      (DirectSum.decompose E x (f i) : V) := by
  let P : ι → V →ₗ[ℝ] V := fun j =>
    { toFun := fun y => (DirectSum.decomposeLinearEquiv E y j : V)
      map_add' := by
        intro y z
        change (DirectSum.decomposeLinearEquiv E (y + z) j : V) =
          (DirectSum.decomposeLinearEquiv E y j : V) +
            (DirectSum.decomposeLinearEquiv E z j : V)
        rw [map_add]
        rfl
      map_smul' := by
        intro a y
        change (DirectSum.decomposeLinearEquiv E (a • y) j : V) =
          a • (DirectSum.decomposeLinearEquiv E y j : V)
        rw [map_smul]
        rfl }
  have hPsame : ∀ j (y : V), y ∈ E j → P j y = y := by
    intro j y hy
    change (DirectSum.decompose E y j : V) = y
    exact DirectSum.decompose_of_mem_same E hy
  have hPne : ∀ j k (y : V), y ∈ E j → j ≠ k → P k y = 0 := by
    intro j k y hy hjk
    change (DirectSum.decompose E y k : V) = 0
    exact DirectSum.decompose_of_mem_ne E hy hjk
  have hgi : g (f i) = i := by
    apply DirectSum.degree_eq_of_mem_mem E ?_ hv hv0
    simpa using hg (f i) (U v) (hf i v hv)
  have hmap :
      (P (f i)).comp U.toLinearMap = U.toLinearMap.comp (P i) := by
    apply DirectSum.decompose_lhom_ext E
    intro j
    apply LinearMap.ext
    intro y
    change P (f i) (U (y : V)) = U (P i (y : V))
    by_cases hji : j = i
    · subst j
      rw [hPsame i (y : V) y.property,
        hPsame (f i) (U (y : V)) (hf i y y.property)]
    · rw [hPne j i (y : V) y.property hji, map_zero]
      by_cases hy0 : (y : V) = 0
      · simp [hy0]
      · have hgj : g (f j) = j := by
          apply DirectSum.degree_eq_of_mem_mem E ?_ y.property hy0
          simpa using hg (f j) (U (y : V)) (hf j y y.property)
        apply hPne (f j) (f i) (U (y : V)) (hf j y y.property)
        intro h
        apply hji
        calc
          j = g (f j) := hgj.symm
          _ = g (f i) := congrArg g h
          _ = i := hgi
  have h := congrArg (fun L : V →ₗ[ℝ] V => L x) hmap
  change P (f i) (U x) = U (P i x) at h
  rw [hfix] at h
  exact h.symm

/-- The direct-sum uniqueness step, with all conjugation algebra removed:
two-sided transport of whole joint eigenspaces permutes the nonzero components of a fixed vector. -/
private theorem exists_finite_invariant_eigenvector_decomposition_of_transport
    (𝓜 : Set (V →ₗ[ℝ] V)) [DecidableEq (𝓜 → ℝ)]
    (hdecomp : DirectSum.IsInternal
      (fun χ : 𝓜 → ℝ =>
        ⨅ M : 𝓜, Module.End.eigenspace (M : V →ₗ[ℝ] V) (χ M)))
    (𝓤 : Set (V ≃ₗᵢ[ℝ] V))
    (htransport : ∀ U ∈ 𝓤, ∀ χ : 𝓜 → ℝ,
      ∃ ψ : 𝓜 → ℝ, ∀ x : V,
        (∀ M : 𝓜, (M : V →ₗ[ℝ] V) x = χ M • x) →
          ∀ M : 𝓜, (M : V →ₗ[ℝ] V) (U x) = ψ M • U x)
    (htransport_inv : ∀ U ∈ 𝓤, ∀ χ : 𝓜 → ℝ,
      ∃ ψ : 𝓜 → ℝ, ∀ x : V,
        (∀ M : 𝓜, (M : V →ₗ[ℝ] V) x = χ M • x) →
          ∀ M : 𝓜, (M : V →ₗ[ℝ] V) (U.symm x) = ψ M • U.symm x)
    (v₀ : V) (hfix : ∀ U ∈ 𝓤, U v₀ = v₀) :
    ∃ s : Finset V, v₀ = (∑ v ∈ s, v) ∧
      (∀ v ∈ s, ∀ M ∈ 𝓜, ∃ m : ℝ, M v = m • v) ∧
      (∀ U ∈ 𝓤, ∀ v ∈ s, U v ∈ s) := by
  classical
  let E : (𝓜 → ℝ) → Submodule ℝ V := fun χ =>
    ⨅ M : 𝓜, Module.End.eigenspace (M : V →ₗ[ℝ] V) (χ M)
  letI : DirectSum.Decomposition E := hdecomp.chooseDecomposition
  let d : DirectSum (𝓜 → ℝ) (fun χ => E χ) := DirectSum.decompose E v₀
  let c : (𝓜 → ℝ) → V := fun χ => (d χ : V)
  let t : Finset (𝓜 → ℝ) := d.support
  let s : Finset V := t.image c
  have hmem : ∀ χ (x : V), x ∈ E χ ↔
      ∀ M : 𝓜, (M : V →ₗ[ℝ] V) x = χ M • x := by
    intro χ x
    simp only [E, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  have hc_mem : ∀ χ, c χ ∈ E χ := by
    intro χ
    exact (d χ).property
  have hc_ne : ∀ χ ∈ t, c χ ≠ 0 := by
    intro χ hχ hzero
    have hdne : d χ ≠ 0 :=
      (DFinsupp.mem_support_toFun d χ).mp hχ
    apply hdne
    apply Subtype.ext
    exact hzero
  have hcinj : ∀ χ ∈ t, ∀ ψ ∈ t, c χ = c ψ → χ = ψ := by
    intro χ hχ ψ hψ heq
    apply DirectSum.degree_eq_of_mem_mem E (hc_mem χ) ?_ (hc_ne χ hχ)
    rw [heq]
    exact hc_mem ψ
  have hsumt : (∑ χ ∈ t, c χ) = v₀ := by
    have h := (DirectSum.decomposeLinearEquiv E).symm_apply_apply v₀
    change DirectSum.coeLinearMap E d = v₀ at h
    rw [DirectSum.coeLinearMap_eq_dfinsuppSum] at h
    exact h
  refine ⟨s, ?_, ?_, ?_⟩
  · change v₀ = ∑ v ∈ t.image c, v
    rw [Finset.sum_image]
    · exact hsumt.symm
    · exact hcinj
  · intro v hv M hM
    rcases Finset.mem_image.mp hv with ⟨χ, hχ, rfl⟩
    exact ⟨χ ⟨M, hM⟩, ((hmem χ (c χ)).mp (hc_mem χ)) ⟨M, hM⟩⟩
  · intro U hU v hv
    rcases Finset.mem_image.mp hv with ⟨χ, hχ, rfl⟩
    choose f hf using htransport U hU
    choose g hg using htransport_inv U hU
    have hfE : ∀ ξ (x : V), x ∈ E ξ → U x ∈ E (f ξ) := by
      intro ξ x hx
      exact (hmem (f ξ) (U x)).mpr (hf ξ x ((hmem ξ x).mp hx))
    have hgE : ∀ ξ (x : V), x ∈ E ξ → U.symm x ∈ E (g ξ) := by
      intro ξ x hx
      exact (hmem (g ξ) (U.symm x)).mpr (hg ξ x ((hmem ξ x).mp hx))
    have himage : U (c χ) = c (f χ) := by
      exact component_image_of_two_sided_transport E U.toLinearEquiv f g
        hfE hgE (i := χ) (v := c χ) (x := v₀)
        (hc_mem χ) (hc_ne χ hχ) (hfix U hU)
    have hne : c (f χ) ≠ 0 := by
      intro hz
      have hUz : U (c χ) = 0 := himage.trans hz
      have hcz : c χ = 0 := U.injective (by simpa using hUz)
      exact hc_ne χ hχ hcz
    have hft : f χ ∈ t := by
      have hdne : d (f χ) ≠ 0 := by
        intro hz
        apply hne
        exact congrArg Subtype.val hz
      exact (DFinsupp.mem_support_toFun d (f χ)).mpr hdne
    change U (c χ) ∈ t.image c
    rw [himage]
    exact Finset.mem_image.mpr ⟨f χ, hft, rfl⟩

/-- The remaining algebraic decomposition step: an internal joint-eigenspace decomposition and
two-sided normalization of the operator span give a finite invariant set of spectral components. -/
private theorem exists_finite_invariant_eigenvector_decomposition_of_internal
    (𝓜 : Set (V →ₗ[ℝ] V)) [DecidableEq (𝓜 → ℝ)]
    (hdecomp : DirectSum.IsInternal
      (fun χ : 𝓜 → ℝ =>
        ⨅ M : 𝓜, Module.End.eigenspace (M : V →ₗ[ℝ] V) (χ M)))
    (𝓤 : Set (V ≃ₗᵢ[ℝ] V))
    (hconj : ∀ U ∈ 𝓤, ∀ M ∈ Submodule.span ℝ 𝓜,
      (U.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ M ∘ₗ
        (U.symm.toLinearEquiv : V →ₗ[ℝ] V) ∈ Submodule.span ℝ 𝓜)
    (hconj_inv : ∀ U ∈ 𝓤, ∀ M ∈ Submodule.span ℝ 𝓜,
      (U.symm.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ M ∘ₗ
        (U.toLinearEquiv : V →ₗ[ℝ] V) ∈ Submodule.span ℝ 𝓜)
    (v₀ : V) (hfix : ∀ U ∈ 𝓤, U v₀ = v₀) :
    ∃ s : Finset V, v₀ = (∑ v ∈ s, v) ∧
      (∀ v ∈ s, ∀ M ∈ 𝓜, ∃ m : ℝ, M v = m • v) ∧
      (∀ U ∈ 𝓤, ∀ v ∈ s, U v ∈ s) := by
  refine exists_finite_invariant_eigenvector_decomposition_of_transport
    𝓜 hdecomp 𝓤 ?_ ?_ v₀ hfix
  · intro U hU χ
    exact exists_joint_character_image_of_conjugation 𝓜 U (hconj_inv U hU) χ
  · intro U hU χ
    exact exists_joint_character_image_of_conjugation 𝓜 U.symm
      (by simpa using hconj U hU) χ

/-- The joint spectral components of a fixed vector form a finite invariant set.
This step does not require the root hypothesis. -/
private theorem exists_finite_invariant_eigenvector_decomposition
    (𝓜 : Set (V →ₗ[ℝ] V)) (hsymm : ∀ M ∈ 𝓜, M.IsSymmetric)
    (hcomm : ∀ M ∈ 𝓜, ∀ N ∈ 𝓜, Commute M N)
    (𝓤 : Set (V ≃ₗᵢ[ℝ] V))
    (hperm : ∀ U ∈ 𝓤, ∀ M ∈ 𝓜,
      (U.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ M ∘ₗ
        (U.symm.toLinearEquiv : V →ₗ[ℝ] V) ∈ 𝓜)
    (v₀ : V) (hfix : ∀ U ∈ 𝓤, U v₀ = v₀) :
    ∃ s : Finset V, v₀ = (∑ v ∈ s, v) ∧
      (∀ v ∈ s, ∀ M ∈ 𝓜, ∃ m : ℝ, M v = m • v) ∧
      (∀ U ∈ 𝓤, ∀ v ∈ s, U v ∈ s) := by
  classical
  have hdecomp : DirectSum.IsInternal
      (fun χ : 𝓜 → ℝ =>
        ⨅ M : 𝓜, Module.End.eigenspace (M : V →ₗ[ℝ] V) (χ M)) := by
    exact LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute
      (T := fun M : 𝓜 => (M : V →ₗ[ℝ] V))
      (fun M => hsymm M M.property)
      (fun M N _ => hcomm M M.property N N.property)
  have hconj : ∀ U ∈ 𝓤, ∀ M ∈ Submodule.span ℝ 𝓜,
      (U.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ M ∘ₗ
        (U.symm.toLinearEquiv : V →ₗ[ℝ] V) ∈ Submodule.span ℝ 𝓜 := by
    intro U hU
    exact (conjugation_preserves_operator_span 𝓜 U (hperm U hU)).1
  have hconj_inv : ∀ U ∈ 𝓤, ∀ M ∈ Submodule.span ℝ 𝓜,
      (U.symm.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ M ∘ₗ
        (U.toLinearEquiv : V →ₗ[ℝ] V) ∈ Submodule.span ℝ 𝓜 := by
    intro U hU
    exact (conjugation_preserves_operator_span 𝓜 U (hperm U hU)).2
  exact exists_finite_invariant_eigenvector_decomposition_of_internal
    𝓜 hdecomp 𝓤 hconj hconj_inv v₀ hfix

/-- The remaining decomposition step, independent of the separating functional: a fixed vector
lies in the span of fixed simultaneous eigenvectors. -/
private theorem fixed_mem_span_common_eigenvectors
    (𝓜 : Set (V →ₗ[ℝ] V)) (hsymm : ∀ M ∈ 𝓜, M.IsSymmetric)
    (hcomm : ∀ M ∈ 𝓜, ∀ N ∈ 𝓜, Commute M N) (𝓤 : Set (V ≃ₗᵢ[ℝ] V))
    (hroot : ∀ U ∈ 𝓤, ∀ n : ℕ, 1 ≤ n → ∃ W ∈ 𝓤, W ^ n = U)
    (hperm : ∀ U ∈ 𝓤, ∀ M ∈ 𝓜,
      (U.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ M ∘ₗ
        (U.symm.toLinearEquiv : V →ₗ[ℝ] V) ∈ 𝓜)
    (v₀ : V) (hfix : ∀ U ∈ 𝓤, U v₀ = v₀) :
    v₀ ∈ Submodule.span ℝ
      {v : V | (∀ U ∈ 𝓤, U v = v) ∧
        ∀ M ∈ 𝓜, ∃ m : ℝ, M v = m • v} := by
  classical
  obtain ⟨s, hsum, heig, hinv⟩ :=
    exists_finite_invariant_eigenvector_decomposition
      𝓜 hsymm hcomm 𝓤 hperm v₀ hfix
  rw [hsum]
  refine Submodule.sum_mem _ fun v hv => ?_
  apply Submodule.subset_span
  constructor
  · exact fixes_of_preserves_finset_with_roots 𝓤 hroot s hinv hv
  · exact heig v hv

/-- A family of commuting symmetric operators that is permuted by a set of isometries with roots of
every order: a vector `v₀` fixed by the isometries with `c v₀ ≠ 0` has a component `v` with `c v ≠ 0`
that is a common eigenvector and is fixed by the isometries, too. -/
theorem exists_common_eigenvector (𝓜 : Set (V →ₗ[ℝ] V)) (hsymm : ∀ M ∈ 𝓜, M.IsSymmetric)
    (hcomm : ∀ M ∈ 𝓜, ∀ N ∈ 𝓜, Commute M N) (𝓤 : Set (V ≃ₗᵢ[ℝ] V))
    (hroot : ∀ U ∈ 𝓤, ∀ n : ℕ, 1 ≤ n → ∃ W ∈ 𝓤, W ^ n = U)
    (hperm : ∀ U ∈ 𝓤, ∀ M ∈ 𝓜,
      (U.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ M ∘ₗ (U.symm.toLinearEquiv : V →ₗ[ℝ] V) ∈ 𝓜)
    (v₀ : V) (hfix : ∀ U ∈ 𝓤, U v₀ = v₀) (c : V →ₗ[ℝ] ℝ) (hc : c v₀ ≠ 0) :
    ∃ v : V, c v ≠ 0 ∧ (∀ U ∈ 𝓤, U v = v) ∧ ∀ M ∈ 𝓜, ∃ m : ℝ, M v = m • v := by
  classical
  let S : Set V :=
    {v : V | (∀ U ∈ 𝓤, U v = v) ∧
      ∀ M ∈ 𝓜, ∃ m : ℝ, M v = m • v}
  have hv₀ : v₀ ∈ Submodule.span ℝ S :=
    fixed_mem_span_common_eigenvectors 𝓜 hsymm hcomm 𝓤 hroot hperm v₀ hfix
  by_contra hnone
  have hSker : S ⊆ LinearMap.ker c := by
    intro v hv
    change c v = 0
    by_contra hcv
    exact hnone ⟨v, hcv, hv.1, hv.2⟩
  have hle : Submodule.span ℝ S ≤ LinearMap.ker c :=
    Submodule.span_le.mpr hSker
  have hc0 : c v₀ = 0 := hle hv₀
  exact hc hc0

end IsingMag
