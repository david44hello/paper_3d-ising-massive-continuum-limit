-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.FilterMaps

/-!
# Cutting tests

Smooth cutoff functions, products of a test with a smooth function, differences of nonnegative tests,
and partitions of a test along a finite open cover of its support.
-/

@[expose] public section

open Filter Topology Set
open scoped SchwartzMap ContDiff Manifold

namespace IsingMag

namespace OverlapFilter

/-- A nonnegative smooth function with compact support in an open set that is one on a compact subset. -/
theorem exists_cutoff {K U : Set Space} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : 𝓢(Space, ℝ), HasCompactSupport χ ∧ tsupport (χ : Space → ℝ) ⊆ U ∧ (∀ x ∈ K, χ x = 1) ∧
      ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨f, hf, hr, hs, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (isOpen_interior (s := L)) hK.isClosed hKL
  have hts : tsupport f ⊆ L := by
    refine closure_minimal ?_ hL.isClosed
    rw [hs]
    exact interior_subset
  have hc : HasCompactSupport f := hL.of_isClosed_subset isClosed_closure hts
  refine ⟨hc.toSchwartzMap hf, hc, hts.trans hLU, fun x hx => (h1 x).mp hx, fun x => ?_⟩
  exact hr ⟨x, rfl⟩

/-- The product of a test with a smooth function. -/
theorem exists_mul_test (f : 𝓢(Space, ℝ)) (hf : HasCompactSupport f) {ψ : Space → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) : ∃ g : 𝓢(Space, ℝ), (∀ x, g x = f x * ψ x) ∧ HasCompactSupport g ∧
      tsupport (g : Space → ℝ) ⊆ tsupport (f : Space → ℝ) ∧
        tsupport (g : Space → ℝ) ⊆ tsupport ψ := by
  have hc : HasCompactSupport fun x => f x * ψ x := hf.mul_right
  have hs : ContDiff ℝ ∞ fun x => f x * ψ x := (f.smooth (⊤ : ℕ∞)).mul hψ
  refine ⟨hc.toSchwartzMap hs, fun x => rfl, hc, ?_, ?_⟩
  · exact tsupport_mul_subset_left
  · exact tsupport_mul_subset_right

/-- A test in the unit ball is the difference of two nonnegative ones. -/
theorem nonneg_split (f : OffTest) (hf : tsupport (f.1 : Space → ℝ) ⊆ unitBall) :
    ∃ g h : OffTest, (tsupport (g.1 : Space → ℝ) ⊆ unitBall ∧
      tsupport (h.1 : Space → ℝ) ⊆ unitBall) ∧ (∀ x, 0 ≤ g.1 x) ∧ (∀ x, 0 ≤ h.1 x) ∧
        ∀ x, f.1 x = g.1 x - h.1 x := by
  have hK : IsCompact (tsupport (f.1 : Space → ℝ)) := f.2.1
  have hU : IsOpen {x : Space | x ≠ 0 ∧ ‖x‖ < 1} :=
    isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
  obtain ⟨χ, hχc, hχU, hχ1, hχ0⟩ := exists_cutoff hK hU
    fun x hx => ⟨fun h => f.2.2 (h ▸ hx), hf hx⟩
  obtain ⟨M, hM⟩ := (f.1.continuous.norm).bounded_above_of_compact_support f.2.1.norm
  have hM' (x : Space) : |f.1 x| ≤ M := by simpa using hM x
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0)
  have hf0 (x : Space) (hx : x ∉ tsupport (f.1 : Space → ℝ)) : f.1 x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  have hhs : tsupport ((M • χ : 𝓢(Space, ℝ)) : Space → ℝ) ⊆ tsupport (χ : Space → ℝ) :=
    closure_mono fun x hx => by
      rw [Function.mem_support, SchwartzMap.smul_apply] at hx
      exact fun h => hx (by rw [h, smul_zero])
  have hhc : HasCompactSupport ((M • χ : 𝓢(Space, ℝ)) : Space → ℝ) :=
    hχc.of_isClosed_subset isClosed_closure hhs
  have hgs : tsupport ((f.1 + M • χ : 𝓢(Space, ℝ)) : Space → ℝ)
      ⊆ tsupport (f.1 : Space → ℝ) ∪ tsupport (χ : Space → ℝ) := by
    refine closure_minimal (fun x hx => ?_) (isClosed_closure.union isClosed_closure)
    by_contra h
    rw [mem_union, not_or] at h
    refine hx ?_
    rw [SchwartzMap.add_apply, SchwartzMap.smul_apply, hf0 x h.1,
      image_eq_zero_of_notMem_tsupport h.2, smul_zero, add_zero]
  have hgc : HasCompactSupport ((f.1 + M • χ : 𝓢(Space, ℝ)) : Space → ℝ) :=
    (hK.union hχc).of_isClosed_subset isClosed_closure hgs
  refine ⟨⟨f.1 + M • χ, hgc, fun h => ?_⟩, ⟨M • χ, hhc, fun h => (hχU (hhs h)).1 rfl⟩,
    ⟨fun x hx => ?_, fun x hx => (hχU (hhs hx)).2⟩, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rcases hgs h with h | h
    · exact f.2.2 h
    · exact (hχU h).1 rfl
  · rcases hgs hx with h | h
    · exact hf h
    · exact (hχU h).2
  · change 0 ≤ f.1 x + M * χ x
    by_cases hx : x ∈ tsupport (f.1 : Space → ℝ)
    · rw [hχ1 x hx]
      linarith [neg_abs_le (f.1 x), hM' x]
    · rw [hf0 x hx, zero_add]
      exact mul_nonneg hM0 (hχ0 x).1
  · exact mul_nonneg hM0 (hχ0 x).1
  · change f.1 x = f.1 x + M * χ x - M * χ x
    ring

/-- A test is a sum of tests along a finite open cover of its support. -/
theorem exists_partition (f : 𝓢(Space, ℝ)) (hf : HasCompactSupport f) {N : ℕ}
    {U : Fin N → Set Space} (hU : ∀ j, IsOpen (U j)) (hcover : tsupport (f : Space → ℝ) ⊆ ⋃ j, U j) :
    ∃ g : Fin N → 𝓢(Space, ℝ), (∀ x, f x = ∑ j, g j x) ∧
      ∀ j, HasCompactSupport (g j) ∧ tsupport (g j : Space → ℝ) ⊆ tsupport (f : Space → ℝ) ∧
        tsupport (g j : Space → ℝ) ⊆ U j := by
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Space)
    (isClosed_tsupport (f : Space → ℝ)) U hU hcover
  choose g hg hgc hgf hgψ using fun j => exists_mul_test f hf (ψ := ψ j)
    (contMDiff_iff_contDiff.mp (ψ j).contMDiff)
  refine ⟨g, fun x => ?_, fun j => ⟨hgc j, hgf j, (hgψ j).trans (hψ j)⟩⟩
  simp only [hg, ← Finset.mul_sum]
  by_cases hx : x ∈ tsupport (f : Space → ℝ)
  · have h1 := ψ.sum_eq_one hx
    rw [finsum_eq_sum_of_fintype] at h1
    rw [h1, mul_one]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

end OverlapFilter

end IsingMag
