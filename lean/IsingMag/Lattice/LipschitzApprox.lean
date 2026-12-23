-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Lipschitz approximation of a bounded continuous function

The lower envelopes `y ↦ inf_z (φ z + k |y - z|)` of a bounded function are Lipschitz, have the same
bound, and converge to `φ` at every point of continuity.
-/

@[expose] public section

open Filter Topology Set
open scoped NNReal

namespace IsingMag

variable {α : Type*} [PseudoMetricSpace α]

/-- The largest function below `φ` that is Lipschitz with constant `k`. -/
noncomputable def lowerEnvelope (φ : α → ℝ) (k : ℕ) (y : α) : ℝ := ⨅ z, (φ z + k * dist y z)

variable {φ : α → ℝ} {C : ℝ}

theorem lowerEnvelope_bddBelow (hC : ∀ z, |φ z| ≤ C) (k : ℕ) (y : α) :
    BddBelow (range fun z => φ z + k * dist y z) := by
  refine ⟨-C, ?_⟩
  rintro _ ⟨z, rfl⟩
  have h1 := (abs_le.mp (hC z)).1
  have h2 : 0 ≤ (k : ℝ) * dist y z := by positivity
  simp only
  linarith

theorem lowerEnvelope_le (hC : ∀ z, |φ z| ≤ C) (k : ℕ) (y : α) : lowerEnvelope φ k y ≤ φ y := by
  have h : lowerEnvelope φ k y ≤ φ y + k * dist y y :=
    ciInf_le (lowerEnvelope_bddBelow hC k y) y
  rwa [dist_self, mul_zero, add_zero] at h

theorem abs_lowerEnvelope_le (hC : ∀ z, |φ z| ≤ C) (k : ℕ) (y : α) :
    |lowerEnvelope φ k y| ≤ C := by
  have : Nonempty α := ⟨y⟩
  refine abs_le.mpr ⟨le_ciInf fun z => ?_, (lowerEnvelope_le hC k y).trans (abs_le.mp (hC y)).2⟩
  have h1 := (abs_le.mp (hC z)).1
  have h2 : 0 ≤ (k : ℝ) * dist y z := by positivity
  linarith

theorem lipschitz_lowerEnvelope (hC : ∀ z, |φ z| ≤ C) (k : ℕ) :
    LipschitzWith k (lowerEnvelope φ k) := by
  refine LipschitzWith.of_le_add_mul _ fun x y => ?_
  have : Nonempty α := ⟨x⟩
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun z => ?_
  have h1 := ciInf_le (lowerEnvelope_bddBelow hC k x) z
  have h2 : (k : ℝ) * dist x z ≤ k * (dist x y + dist y z) :=
    mul_le_mul_of_nonneg_left (dist_triangle x y z) (Nat.cast_nonneg k)
  have h3 : lowerEnvelope φ k x ≤ φ z + k * dist x z := h1
  rw [sub_le_iff_le_add]
  push_cast
  linarith

theorem tendsto_lowerEnvelope (hC : ∀ z, |φ z| ≤ C) {y : α} (hφ : ContinuousAt φ y) :
    Tendsto (fun k => lowerEnvelope φ k y) atTop (𝓝 (φ y)) := by
  have : Nonempty α := ⟨y⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hφ (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * C / δ)
  refine ⟨N, fun k hk => ?_⟩
  have hkδ : 2 * C ≤ k * δ := by
    rw [div_le_iff₀ hδ] at hN
    exact hN.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hδ.le)
  have hlow : φ y - ε / 2 ≤ lowerEnvelope φ k y := le_ciInf fun z => by
    by_cases hz : dist z y < δ
    · have h1 := (abs_lt.mp (Real.dist_eq _ _ ▸ hclose hz)).1
      have h2 : 0 ≤ (k : ℝ) * dist y z := by positivity
      linarith
    · rw [not_lt, dist_comm] at hz
      have h1 := (abs_le.mp (hC z)).1
      have h2 := (abs_le.mp (hC y)).2
      have h3 : (k : ℝ) * δ ≤ k * dist y z := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg k)
      linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [lowerEnvelope_le hC k y]

end IsingMag
