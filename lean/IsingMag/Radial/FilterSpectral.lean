-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Long scalings of a vector without small energies

A family of operators that is diagonal in an orthonormal basis with factors `s ^ μ i`: a vector whose
components have exponents at least `E` is shortened by `s ^ E`, and if all exponents are larger than
`E`, the vector divided by `s ^ E` tends to zero for `s → 0`.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace IsingMag

namespace OverlapFilter

variable {I 𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {μ : I → ℝ}

theorem hasSum_sq (b : HilbertBasis I ℝ 𝓗) (x : 𝓗) :
    HasSum (fun i => ⟪b i, x⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner x x
  rw [real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun i => ?_
  rw [real_inner_comm x (b i), sq]

theorem norm_scaled_le (b : HilbertBasis I ℝ 𝓗) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    {S : 𝓗 →L[ℝ] 𝓗} (hb : ∀ i, S (b i) = s ^ μ i • b i)
    (hsymm : ∀ x y, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ) {E : ℝ} {u : 𝓗}
    (hu : ∀ i, μ i < E → ⟪b i, u⟫_ℝ = 0) : ‖S u‖ ≤ s ^ E * ‖u‖ := by
  have hsE : 0 < s ^ E := Real.rpow_pos_of_pos hs E
  have h1 (i : I) : ⟪b i, S u⟫_ℝ = s ^ μ i * ⟪b i, u⟫_ℝ := by
    rw [← hsymm, hb, real_inner_smul_left]
  have h2 : ‖S u‖ ^ 2 ≤ (s ^ E) ^ 2 * ‖u‖ ^ 2 := by
    refine hasSum_le (fun i => ?_) (hasSum_sq b (S u)) ((hasSum_sq b u).mul_left ((s ^ E) ^ 2))
    rw [h1, mul_pow]
    by_cases h : μ i < E
    · rw [hu i h]; simp
    · have h3 : s ^ μ i ≤ s ^ E := Real.rpow_le_rpow_of_exponent_ge hs hs1 (not_lt.mp h)
      gcongr
  rw [← mul_pow] at h2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h2

theorem tendsto_scaled_zero (b : HilbertBasis I ℝ 𝓗) {S : ℝ → 𝓗 →L[ℝ] 𝓗}
    (hb : ∀ s, 0 < s → s ≤ 1 → ∀ i, S s (b i) = s ^ μ i • b i)
    (hsymm : ∀ s, 0 < s → s ≤ 1 → ∀ x y, ⟪S s x, y⟫_ℝ = ⟪x, S s y⟫_ℝ) {E : ℝ} {u : 𝓗}
    (hu : ∀ i, μ i ≤ E → ⟪b i, u⟫_ℝ = 0) :
    Tendsto (fun s : ℝ => (s ^ E)⁻¹ • S s u) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs using ⟨hs.1, hs.2.le⟩
  have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, ‖(s ^ E)⁻¹ • S s u‖ ^ 2
      = ∑' i, (s ^ (μ i - E) * ⟪b i, u⟫_ℝ) ^ 2 := by
    filter_upwards [hev] with s hs
    rw [← (hasSum_sq b ((s ^ E)⁻¹ • S s u)).tsum_eq]
    refine tsum_congr fun i => ?_
    rw [real_inner_smul_right, ← hsymm s hs.1 hs.2, hb s hs.1 hs.2, real_inner_smul_left,
      Real.rpow_sub hs.1]
    congr 1
    ring
  have h2 : Tendsto (fun s : ℝ => ∑' i, (s ^ (μ i - E) * ⟪b i, u⟫_ℝ) ^ 2) (𝓝[>] 0)
      (𝓝 (∑' _ : I, 0)) := by
    refine tendsto_tsum_of_dominated_convergence (hasSum_sq b u).summable (fun i => ?_) ?_
    · by_cases h : μ i ≤ E
      · simp [hu i h]
      · have h3 : 0 < μ i - E := by linarith [not_le.mp h]
        have h4 : Tendsto (fun s : ℝ => s ^ (μ i - E)) (𝓝[>] 0) (𝓝 0) := by
          have h5 := (Real.continuousAt_rpow_const (0 : ℝ) (μ i - E) (Or.inr h3.le)).tendsto
          rw [Real.zero_rpow h3.ne'] at h5
          exact h5.mono_left nhdsWithin_le_nhds
        simpa using (h4.mul_const ⟪b i, u⟫_ℝ).pow 2
    · filter_upwards [hev] with s hs i
      by_cases h : μ i ≤ E
      · simp [hu i h]
      · rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
        have h3 : s ^ (μ i - E) ≤ 1 :=
          Real.rpow_le_one hs.1.le hs.2 (by linarith [not_le.mp h])
        have h4 : 0 ≤ s ^ (μ i - E) := Real.rpow_nonneg hs.1.le _
        have h5 : (s ^ (μ i - E)) ^ 2 ≤ 1 := pow_le_one₀ h4 h3
        nlinarith [sq_nonneg ⟪b i, u⟫_ℝ]
  rw [tsum_zero] at h2
  have h3 : Tendsto (fun s : ℝ => ‖(s ^ E)⁻¹ • S s u‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
    h2.congr' (h1.mono fun s hs => hs.symm)
  have h4 := h3.sqrt
  simpa using h4

end OverlapFilter

end IsingMag
