-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.MassGap
public import IsingMag.Lattice.RadialTest

/-!
# Bounds in a Hilbert space with a semigroup, and clamped fields

The norm of an operator that is given by a least upper bound, and the approximation of the value of a field at a test
by bounded functions.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate InnerProductSpace

namespace IsingMag

/-! ### Moments -/

/-! ### Invariance -/

/-! ### The gap -/

/-- The bound for unit vectors gives the bound for all vectors. -/
theorem norm_apply_le_of_isLUB {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : H →L[ℂ] H} {Ω : H} {a : ℝ}
    (h : IsLUB {r : ℝ | ∃ v, ⟪Ω, v⟫_ℂ = 0 ∧ ‖v‖ ≤ 1 ∧ r = ‖S v‖} a) {v : H}
    (hv : ⟪Ω, v⟫_ℂ = 0) : ‖S v‖ ≤ a * ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hne
  · simp
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hne
  have hscale : ‖((‖v‖⁻¹ : ℝ) : ℂ)‖ = ‖v‖⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  have h1 : ‖S (((‖v‖⁻¹ : ℝ) : ℂ) • v)‖ ≤ a := by
    refine h.1 ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, ?_, rfl⟩
    · rw [inner_smul_right, hv, mul_zero]
    · rw [norm_smul, hscale, inv_mul_cancel₀ hpos.ne']
  rw [map_smul, norm_smul, hscale, inv_mul_le_iff₀ hpos] at h1
  linarith

/-- The truncation of a smear in the half space, as a cylinder. -/
noncomputable def clampCylinder (n : ℕ) {f : 𝓢(Space, ℝ)} (hf : HasCompactSupport f)
    (hf' : tsupport f ⊆ {x | 0 < x 0}) : halfSpaceCylinders :=
  ⟨fun T => ((clamp n (T f) : ℝ) : ℂ), 1, fun _ => f, fun y => ((clamp n (y 0) : ℝ) : ℂ),
    fun _ => hf, fun _ => hf',
    Complex.continuous_ofReal.comp ((continuous_clamp n).comp (continuous_apply 0)),
    ⟨n, fun y => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_clamp_le (Nat.cast_nonneg n) _⟩, rfl⟩

theorem continuous_clamp_eval (n : ℕ) (k : 𝓢(Space, ℝ)) :
    Continuous fun T : TemperedField => clamp n (T k) :=
  (continuous_clamp n).comp (continuous_eval k)

theorem memLp_clamp (n : ℕ) (k : 𝓢(Space, ℝ)) (μ : Measure TemperedField) [IsFiniteMeasure μ] :
    MemLp (fun T : TemperedField => clamp n (T k)) 2 μ :=
  MemLp.of_bound (continuous_clamp_eval n k).aestronglyMeasurable (n : ℝ)
    (Eventually.of_forall fun _ => abs_clamp_le (Nat.cast_nonneg n) _)

section Truncation

variable {t m : ℝ}

end Truncation

end IsingMag
