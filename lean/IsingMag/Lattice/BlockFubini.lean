-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Products of moments of integrals

Let `Z_i = ∫ g_i(x) Y(x, ω) dx` with `|Y| ≤ 1`.  A product over blocks of the means of products of the
`Z_i` is the integral over all variables `x_i` of `∏ g_i(x_i)` times the product over the blocks of the
means of the products of the `Y(x_i, ω)`.  The proof takes one independent copy of `ω` for every block.
-/

@[expose] public section

open MeasureTheory Function

namespace IsingMag

section Blocks

variable {Ω X κ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Fintype κ] [DecidableEq κ]
  [Fintype ι] (ν : Measure X) [SigmaFinite ν] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem integrable_and_prod_integral_blocks (c : ι → κ) {g : ι → X → ℝ}
    (hg : ∀ i, Integrable (g i) ν) {Y : X → Ω → ℝ} (hY : Measurable (uncurry Y))
    (hY1 : ∀ x ω, |Y x ω| ≤ 1) :
    Integrable (fun x : ι → X => (∏ i, g i (x i)) *
        ∏ k, ∫ ω, ∏ i with c i = k, Y (x i) ω ∂μ) (Measure.pi fun _ => ν) ∧
      ∏ k, ∫ ω, ∏ i with c i = k, (∫ x, g i x * Y x ω ∂ν) ∂μ
        = ∫ x : ι → X, (∏ i, g i (x i)) * ∏ k, ∫ ω, ∏ i with c i = k, Y (x i) ω ∂μ
            ∂Measure.pi fun _ => ν := by
  -- the integrand with one copy of `ω` for every block
  let H : (κ → Ω) → (ι → X) → ℝ := fun w x => ∏ i, (g i (x i) * Y (x i) (w (c i)))
  have hHmeas : Measurable fun p : (κ → Ω) × (ι → X) => ∏ i, Y (p.2 i) (p.1 (c i)) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    have h : Measurable fun p : (κ → Ω) × (ι → X) => uncurry Y (p.2 i, p.1 (c i)) :=
      hY.comp (((measurable_pi_apply i).comp measurable_snd).prodMk
        ((measurable_pi_apply (c i)).comp measurable_fst))
    exact h
  have hG : Integrable (fun p : (κ → Ω) × (ι → X) => ∏ i, g i (p.2 i))
      ((Measure.pi fun _ : κ => μ).prod (Measure.pi fun _ : ι => ν)) :=
    (Integrable.fintype_prod (μ := fun _ : ι => ν) hg).comp_snd _
  have hH : Integrable (uncurry H)
      ((Measure.pi fun _ : κ => μ).prod (Measure.pi fun _ : ι => ν)) := by
    have hsplit : uncurry H = fun p : (κ → Ω) × (ι → X) =>
        (∏ i, g i (p.2 i)) * ∏ i, Y (p.2 i) (p.1 (c i)) := by
      funext p
      exact Finset.prod_mul_distrib
    rw [hsplit]
    refine hG.mono (hG.aestronglyMeasurable.mul hHmeas.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => hY1 _ _).trans
      (le_of_eq Finset.prod_const_one)
  -- the integral over the copies
  have hinner : ∀ x : ι → X, ∫ w, H w x ∂(Measure.pi fun _ : κ => μ)
      = (∏ i, g i (x i)) * ∏ k, ∫ ω, ∏ i with c i = k, Y (x i) ω ∂μ := by
    intro x
    have h1 : ∀ w, H w x = (∏ i, g i (x i)) * ∏ k, ∏ i with c i = k, Y (x i) (w k) := by
      intro w
      change ∏ i, (g i (x i) * Y (x i) (w (c i))) = _
      rw [Finset.prod_mul_distrib, ← Finset.prod_fiberwise Finset.univ c
        fun i => Y (x i) (w (c i))]
      congr 1
      refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    simp only [h1]
    rw [integral_const_mul]
    congr 1
    exact integral_fintype_prod_eq_prod (μ := fun _ : κ => μ)
      fun k ω => ∏ i with c i = k, Y (x i) ω
  have houter : ∀ w : κ → Ω, ∫ x, H w x ∂(Measure.pi fun _ : ι => ν)
      = ∏ k, ∏ i with c i = k, ∫ x, g i x * Y x (w k) ∂ν := by
    intro w
    have h1 := integral_fintype_prod_eq_prod (μ := fun _ : ι => ν)
      fun i x => g i x * Y x (w (c i))
    refine h1.trans ?_
    rw [← Finset.prod_fiberwise Finset.univ c]
    refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  constructor
  · have h1 := hH.integral_prod_right
    exact h1.congr (Filter.Eventually.of_forall hinner)
  · have h1 := integral_integral_swap (f := H) hH
    simp only [hinner, houter] at h1
    rw [← h1]
    exact (integral_fintype_prod_eq_prod (μ := fun _ : κ => μ)
      fun k ω => ∏ i with c i = k, ∫ x, g i x * Y x ω ∂ν).symm

end Blocks

/-! ### Blocks of a partition -/

section Partition

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (π : Finpartition (Finset.univ : Finset ι))

/-- The block of an index. -/
def blockIndex (i : ι) : π.parts := ⟨π.part i, π.part_mem.mpr (Finset.mem_univ i)⟩

theorem filter_blockIndex (B : π.parts) : ({i | blockIndex π i = B} : Finset ι) = B := by
  ext i
  rw [Finset.mem_filter, blockIndex, Subtype.ext_iff]
  constructor
  · rintro ⟨-, h⟩
    have h1 := π.mem_part (Finset.mem_univ i)
    exact h ▸ h1
  · intro h
    exact ⟨Finset.mem_univ i, π.part_eq_of_mem B.2 h⟩

/-- A product over the blocks as a product over the values of `blockIndex`. -/
theorem prod_parts_eq {M : Type*} [CommMonoid M] (F : Finset ι → M) :
    ∏ B ∈ π.parts, F B = ∏ B : π.parts, F ({i | blockIndex π i = B} : Finset ι) := by
  simp only [filter_blockIndex]
  exact (Finset.prod_coe_sort π.parts F).symm

/-- `integrable_and_prod_integral_blocks` for the blocks of a partition. -/
theorem integrable_and_prod_integral_parts {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (ν : Measure X) [SigmaFinite ν] (μ : Measure Ω) [IsProbabilityMeasure μ] {g : ι → X → ℝ}
    (hg : ∀ i, Integrable (g i) ν) {Y : X → Ω → ℝ} (hY : Measurable (uncurry Y))
    (hY1 : ∀ x ω, |Y x ω| ≤ 1) :
    Integrable (fun x : ι → X => (∏ i, g i (x i)) *
        ∏ B ∈ π.parts, ∫ ω, ∏ i ∈ B, Y (x i) ω ∂μ) (Measure.pi fun _ => ν) ∧
      ∏ B ∈ π.parts, ∫ ω, ∏ i ∈ B, (∫ x, g i x * Y x ω ∂ν) ∂μ
        = ∫ x : ι → X, (∏ i, g i (x i)) * ∏ B ∈ π.parts, ∫ ω, ∏ i ∈ B, Y (x i) ω ∂μ
            ∂Measure.pi fun _ => ν := by
  have h := integrable_and_prod_integral_blocks ν μ (blockIndex π) hg hY hY1
  have h1 : ∀ x : ι → X, ∏ B ∈ π.parts, ∫ ω, ∏ i ∈ B, Y (x i) ω ∂μ
      = ∏ B : π.parts, ∫ ω, ∏ i with blockIndex π i = B, Y (x i) ω ∂μ := fun x =>
    prod_parts_eq π fun B => ∫ ω, ∏ i ∈ B, Y (x i) ω ∂μ
  have h2 := prod_parts_eq π fun B => ∫ ω, ∏ i ∈ B, (∫ x, g i x * Y x ω ∂ν) ∂μ
  simp only [h1]
  exact ⟨h.1, h2.trans h.2⟩

end Partition

end IsingMag
