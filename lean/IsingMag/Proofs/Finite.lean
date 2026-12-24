-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Objects
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Finite algebra and elementary analysis

Cross ratios of positive tables (Section 3.3), contractivity from reflection positivity (Section 5.4),
the scaling of the gap, and the edge factor and the Asano contraction for the zeros (Section 7.2).
-/

@[expose] public section

namespace IsingMag

/-! ## Section 3.3: the cross ratios -/

/-! ## Section 5.4: covariance domination and contractivity -/

/-! ## Theorem 1.1: the gap law -/

/-! ## Section 7.2: the Lee–Yang edge factor and the Asano contraction -/

theorem sec7_2_edge_factor_proof (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    (∀ u : ℂ, ‖1 + lam * u‖ ^ 2 - ‖lam + u‖ ^ 2 = (1 - lam ^ 2) * (1 - ‖u‖ ^ 2)) ∧
      ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → 1 + lam * (u + v) + u * v ≠ 0 := by
  have hid : ∀ u : ℂ, ‖1 + lam * u‖ ^ 2 - ‖lam + u‖ ^ 2 = (1 - lam ^ 2) * (1 - ‖u‖ ^ 2) := by
    intro u
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im]
    ring
  refine ⟨hid, ?_⟩
  intro u v hu hv hzero
  have hsplit : 1 + (lam : ℂ) * u = -(v * ((lam : ℂ) + u)) := by linear_combination hzero
  have hnorm : ‖1 + (lam : ℂ) * u‖ = ‖v‖ * ‖(lam : ℂ) + u‖ := by
    rw [hsplit, norm_neg, norm_mul]
  have hident := hid u
  rw [hnorm, mul_pow] at hident
  have hlam : 0 < 1 - lam ^ 2 := by nlinarith
  have hu2 : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have hv2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  have hRHS : 0 < (1 - lam ^ 2) * (1 - ‖u‖ ^ 2) := mul_pos hlam hu2
  have hLHS : ‖v‖ ^ 2 * ‖(lam : ℂ) + u‖ ^ 2 - ‖(lam : ℂ) + u‖ ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg ‖(lam : ℂ) + u‖]
  linarith

/-- A root of `D r² + b r + A` built from a square root `s` of the discriminant. -/
lemma finite_asano_root (A b D s r : ℂ) (hs : b ^ 2 - 4 * D * A = s * s)
    (hr : 2 * D * r = -b + s) : 4 * D * (A + b * r + D * r * r) = 0 := by
  linear_combination (2 * b + 2 * D * r + (-b + s)) * hr - hs

/-- On the diagonal `u = v` the quadratic `A + (B + C) u + D u²` has no root in the open disk;
its two roots have product `A / D`, so `‖D‖ ≤ ‖A‖`. -/
lemma finite_asano_norm_le (A B C D : ℂ)
    (h : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → A + B * u + C * v + D * u * v ≠ 0) (hD : D ≠ 0) :
    ‖D‖ ≤ ‖A‖ := by
  have h2D : (2 : ℂ) * D ≠ 0 := mul_ne_zero two_ne_zero hD
  have h4D : (4 : ℂ) * D ≠ 0 := mul_ne_zero (by norm_num) hD
  obtain ⟨s, hs⟩ : ∃ s : ℂ, (B + C) ^ 2 - 4 * D * A = s * s :=
    ⟨((B + C) ^ 2 - 4 * D * A) ^ (((2 : ℕ) : ℂ)⁻¹), by
      rw [← sq, Complex.cpow_nat_inv_pow _ two_ne_zero]⟩
  have hs' : (B + C) ^ 2 - 4 * D * A = (-s) * (-s) := by rw [hs]; ring
  obtain ⟨r₁, e₁⟩ : ∃ r : ℂ, 2 * D * r = -(B + C) + s :=
    ⟨(-(B + C) + s) / (2 * D), mul_div_cancel₀ _ h2D⟩
  obtain ⟨r₂, e₂⟩ : ∃ r : ℂ, 2 * D * r = -(B + C) + -s :=
    ⟨(-(B + C) + -s) / (2 * D), mul_div_cancel₀ _ h2D⟩
  have hroot : ∀ r : ℂ, 4 * D * (A + (B + C) * r + D * r * r) = 0 → 1 ≤ ‖r‖ := by
    intro r hq
    by_contra hlt
    rw [not_le] at hlt
    have hq' : A + (B + C) * r + D * r * r = 0 := (mul_eq_zero.mp hq).resolve_left h4D
    apply h r r hlt hlt
    linear_combination hq'
  have n₁ := hroot r₁ (finite_asano_root A (B + C) D s r₁ hs e₁)
  have n₂ := hroot r₂ (finite_asano_root A (B + C) D (-s) r₂ hs' e₂)
  have hprod : D * (r₁ * r₂) = A := by
    have hm : (2 * D * r₁) * (2 * D * r₂) = 4 * D * A := by
      rw [e₁, e₂]
      linear_combination hs
    apply mul_left_cancel₀ h4D
    linear_combination hm
  have hnorm := congrArg norm hprod
  rw [norm_mul, norm_mul] at hnorm
  have h12 : 1 ≤ ‖r₁‖ * ‖r₂‖ := one_le_mul_of_one_le_of_one_le n₁ n₂
  calc ‖D‖ = ‖D‖ * 1 := (mul_one _).symm
    _ ≤ ‖D‖ * (‖r₁‖ * ‖r₂‖) := mul_le_mul_of_nonneg_left h12 (norm_nonneg D)
    _ = ‖A‖ := hnorm

theorem sec7_2_asano_contraction_proof (A B C D : ℂ)
    (h : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → A + B * u + C * v + D * u * v ≠ 0) :
    A ≠ 0 ∧ ‖D‖ ≤ ‖A‖ ∧ ∀ w : ℂ, ‖w‖ < 1 → A + D * w ≠ 0 := by
  have hA : A ≠ 0 := by
    have := h 0 0 (by simp) (by simp)
    simpa using this
  have hDA : ‖D‖ ≤ ‖A‖ := by
    by_cases hD : D = 0
    · rw [hD, norm_zero]
      exact norm_nonneg A
    · exact finite_asano_norm_le A B C D h hD
  refine ⟨hA, hDA, ?_⟩
  intro w hw hzero
  have hAw : A = -(D * w) := by linear_combination hzero
  have hnorm : ‖A‖ = ‖D‖ * ‖w‖ := by rw [hAw, norm_neg, norm_mul]
  have hApos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have k1 : ‖D‖ * ‖w‖ ≤ ‖A‖ * ‖w‖ := mul_le_mul_of_nonneg_right hDA (norm_nonneg w)
  have k2 : ‖A‖ * ‖w‖ < ‖A‖ * 1 := mul_lt_mul_of_pos_left hw hApos
  linarith

end IsingMag
