-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Objects

/-!
# The Gaussian profile is a Schwartz function

The profile `g(x) = exp (-|x|²)` that fixes the scale `s_R` is an admissible test function, and so
are its dilations.
-/

@[expose] public section

open scoped SchwartzMap ContDiff Nat

namespace IsingMag

/-- A polynomial times a Gaussian is bounded. -/
theorem pow_mul_exp_neg_sq_le (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ m * Real.exp (-r ^ 2) ≤ m ! * Real.exp 2 := by
  have h1 : (1 + r) ^ m ≤ m ! * Real.exp (1 + r) := by
    have := Real.pow_div_factorial_le_exp (x := 1 + r) (by linarith) m
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  calc (1 + r) ^ m * Real.exp (-r ^ 2)
      ≤ m ! * Real.exp (1 + r) * Real.exp (-r ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = m ! * Real.exp (1 + r - r ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ m ! * Real.exp 2 := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith [sq_nonneg (r - 1 / 2)]

theorem contDiff_neg_norm_sq : ContDiff ℝ ∞ (fun x : Space => -‖x‖ ^ 2) :=
  (contDiff_norm_sq ℝ).neg

/-- The derivatives of `-|x|²` grow at most polynomially. -/
theorem neg_norm_sq_temperate : Function.HasTemperateGrowth (fun x : Space => -‖x‖ ^ 2) := by
  have h : (fun x : Space => -‖x‖ ^ 2) = fun x : Space => -∑ i, x i * x i := by
    funext x
    rw [EuclideanSpace.norm_sq_eq]
    simp [pow_two]
  rw [h]
  have hcoord : ∀ i : Fin 3, Function.HasTemperateGrowth (fun x : Space => x i) := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasTemperateGrowth
  exact (Function.HasTemperateGrowth.sum fun i _ => (hcoord i).mul (hcoord i)).neg

/-- The Gaussian profile as a Schwartz function. -/
noncomputable def gaussSchwartz : 𝓢(Space, ℝ) where
  toFun := gauss
  smooth' := Real.contDiff_exp.comp contDiff_neg_norm_sq
  decay' := by
    intro j n
    obtain ⟨k, C, hC, hbound⟩ := neg_norm_sq_temperate.norm_iteratedFDeriv_le_uniform n
    refine ⟨n ! * (C + 1) ^ n * ((j + k * n) ! * Real.exp 2), fun x => ?_⟩
    have hbase : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hD : 1 ≤ (C + 1) * (1 + ‖x‖) ^ k :=
      one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hbase)
    have hderiv : ‖iteratedFDeriv ℝ n gauss x‖
        ≤ n ! * Real.exp (-‖x‖ ^ 2) * ((C + 1) * (1 + ‖x‖) ^ k) ^ n := by
      refine norm_iteratedFDeriv_comp_le (N := ∞) Real.contDiff_exp contDiff_neg_norm_sq
        (by exact_mod_cast le_top) x (fun i _ => ?_) (fun i hi hin => ?_)
      · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
          Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
      · calc ‖iteratedFDeriv ℝ i (fun x : Space => -‖x‖ ^ 2) x‖
            ≤ C * (1 + ‖x‖) ^ k := hbound i hin x
          _ ≤ (C + 1) * (1 + ‖x‖) ^ k :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ ((C + 1) * (1 + ‖x‖) ^ k) ^ i := le_self_pow₀ hD (by omega)
    calc ‖x‖ ^ j * ‖iteratedFDeriv ℝ n gauss x‖
        ≤ (1 + ‖x‖) ^ j * (n ! * Real.exp (-‖x‖ ^ 2) * ((C + 1) * (1 + ‖x‖) ^ k) ^ n) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) (by linarith) j) hderiv
            (norm_nonneg _) (by positivity)
      _ = n ! * (C + 1) ^ n * ((1 + ‖x‖) ^ (j + k * n) * Real.exp (-‖x‖ ^ 2)) := by
          rw [mul_pow, ← pow_mul, pow_add]; ring
      _ ≤ n ! * (C + 1) ^ n * ((j + k * n) ! * Real.exp 2) :=
          mul_le_mul_of_nonneg_left (pow_mul_exp_neg_sq_le _ (norm_nonneg x)) (by positivity)

@[simp] theorem coe_gaussSchwartz : ⇑gaussSchwartz = gauss := rfl

theorem gauss_pos (x : Space) : 0 < gauss x := Real.exp_pos _

theorem gauss_le_one (x : Space) : gauss x ≤ 1 := by
  rw [gauss, Real.exp_le_one_iff]
  nlinarith [sq_nonneg ‖x‖]

/-- The profile dilated by `a`, as a Schwartz function. -/
noncomputable def gaussDilate (a : ℝ) (ha : a ≠ 0) : 𝓢(Space, ℝ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 a⁻¹ (inv_ne_zero ha)) : Space ≃L[ℝ] Space)
    gaussSchwartz

theorem gaussDilate_apply (a : ℝ) (ha : a ≠ 0) (x : Space) :
    gaussDilate a ha x = gauss (a⁻¹ • x) := rfl

end IsingMag
