-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.OverlapL2

/-!
# Bounded continuous functions of square integrable variables

A bounded function `Θ` on `ℝᵐ` is called tame if `|Θ y - Θ y'| ≤ η + D ∑ (y_j - y'_j)²` for every `η > 0`
with some `D`.  Every bounded continuous function is a pointwise limit of tame functions with the same
bound, and for tame functions the mean of `W Θ(Q)` changes little if `Q` changes little in mean
square.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {m : ℕ}

/-- Continuous functions with bound `C` and the modulus of continuity that is used here. -/
structure IsTame (C : ℝ) (Θ : (Fin m → ℝ) → ℝ) : Prop where
  cont : Continuous Θ
  bound : ∀ y, |Θ y| ≤ C
  modulus : ∀ η : ℝ, 0 < η → ∃ D : ℝ, 0 ≤ D ∧ ∀ y y', |Θ y - Θ y'| ≤ η + D * ∑ j, (y j - y' j) ^ 2

theorem isTame_of_hasCompactSupport {C : ℝ} {Θ : (Fin m → ℝ) → ℝ} (hΘ : Continuous Θ)
    (hs : HasCompactSupport Θ) (hC : ∀ y, |Θ y| ≤ C) : IsTame C Θ := by
  refine ⟨hΘ, hC, fun η hη => ?_⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp (hs.uniformContinuous_of_continuous hΘ) η hη
  refine ⟨2 * C / δ ^ 2, by positivity, fun y y' => ?_⟩
  have hsum : 0 ≤ ∑ j, (y j - y' j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  rcases lt_or_ge (dist y y') δ with h1 | h1
  · have h2 := (h h1).le
    rw [Real.dist_eq] at h2
    exact h2.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hsum))
  · have h2 : |Θ y - Θ y'| ≤ 2 * C := by
      have := abs_sub (Θ y) (Θ y')
      linarith [hC y, hC y']
    have h3 : dist y y' ^ 2 ≤ ∑ j, (y j - y' j) ^ 2 := by
      have h4 : dist y y' ≤ √(∑ j, (y j - y' j) ^ 2) := by
        refine (dist_pi_le_iff (Real.sqrt_nonneg _)).mpr fun j => ?_
        rw [Real.dist_eq, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => (y j - y' j) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ j))
      calc dist y y' ^ 2 ≤ √(∑ j, (y j - y' j) ^ 2) ^ 2 := pow_le_pow_left₀ dist_nonneg h4 2
        _ = _ := Real.sq_sqrt hsum
    have h5 : 1 ≤ (∑ j, (y j - y' j) ^ 2) / δ ^ 2 := by
      rw [one_le_div (by positivity)]
      exact (pow_le_pow_left₀ hδ.le h1 2).trans h3
    calc |Θ y - Θ y'| ≤ 2 * C := h2
      _ ≤ 2 * C * ((∑ j, (y j - y' j) ^ 2) / δ ^ 2) := le_mul_of_one_le_right (by positivity) h5
      _ = 2 * C / δ ^ 2 * ∑ j, (y j - y' j) ^ 2 := by ring
      _ ≤ _ := le_add_of_nonneg_left hη.le

/-- A bounded continuous function is a pointwise limit of tame functions with the same bound. -/
theorem exists_tame_seq {C : ℝ} {Θ : (Fin m → ℝ) → ℝ} (hΘ : Continuous Θ) (hC : ∀ y, |Θ y| ≤ C) :
    ∃ Ψ : ℕ → (Fin m → ℝ) → ℝ, (∀ n, IsTame C (Ψ n)) ∧ (∀ y, Tendsto (fun n => Ψ n y) atTop (𝓝 (Θ y))) ∧
      ((∀ y, 0 ≤ Θ y) → ∀ n y, 0 ≤ Ψ n y) := by
  let χ : ℕ → (Fin m → ℝ) → ℝ := fun n y => max 0 (min 1 ((n : ℝ) + 1 - ‖y‖))
  have hχ : ∀ n, Continuous (χ n) := fun n => by fun_prop
  have hχ0 : ∀ n y, 0 ≤ χ n y := fun n y => le_max_left _ _
  have hχ1 : ∀ n y, χ n y ≤ 1 := fun n y => max_le zero_le_one (min_le_left _ _)
  have hχs : ∀ n, HasCompactSupport (χ n) := fun n => by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin m → ℝ) ((n : ℝ) + 1)) fun y hy => ?_
    rw [mem_closedBall_zero_iff, not_le] at hy
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  refine ⟨fun n y => χ n y * Θ y, fun n => isTame_of_hasCompactSupport ((hχ n).mul hΘ)
    (hχs n).mul_right fun y => ?_, fun y => ?_, fun h n y => mul_nonneg (hχ0 n y) (h y)⟩
  · rw [abs_mul, abs_of_nonneg (hχ0 n y)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ1 n y)).trans (hC y)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖y‖⌉₊] with n hn
    have h1 : ‖y‖ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have h2 : χ n y = 1 := by
      simp only [χ]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    rw [h2, one_mul]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The mean of `|Θ(Q) - Θ(P)|` for a tame function. -/
theorem integral_tame_sub_le {C η D : ℝ} {Θ : (Fin m → ℝ) → ℝ} (hΘ : IsTame C Θ)
    (hD : ∀ y y', |Θ y - Θ y'| ≤ η + D * ∑ j, (y j - y' j) ^ 2) {Q P : Fin m → Ω → ℝ}
    (hQ : ∀ j, MemLp (Q j) 2 μ) (hP : ∀ j, MemLp (P j) 2 μ) :
    Integrable (fun ω => |Θ (fun j => Q j ω) - Θ fun j => P j ω|) μ ∧
    ∫ ω, |Θ (fun j => Q j ω) - Θ fun j => P j ω| ∂μ
      ≤ η + D * ∑ j, ∫ ω, (Q j ω - P j ω) ^ 2 ∂μ := by
  have hm : ∀ {F : Fin m → Ω → ℝ}, (∀ j, MemLp (F j) 2 μ) →
      AEStronglyMeasurable (fun ω => Θ fun j => F j ω) μ := fun hF =>
    hΘ.cont.comp_aestronglyMeasurable
      (aemeasurable_pi_iff.mpr fun j => (hF j).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hsq : ∀ j, Integrable (fun ω => (Q j ω - P j ω) ^ 2) μ := fun j =>
    ((hQ j).sub (hP j)).integrable_sq
  have hsum : Integrable (fun ω => ∑ j, (Q j ω - P j ω) ^ 2) μ := integrable_finsetSum _ fun j _ => hsq j
  have hdom : Integrable (fun ω => η + D * ∑ j, (Q j ω - P j ω) ^ 2) μ :=
    (integrable_const η).add (hsum.const_mul D)
  have hint : Integrable (fun ω => |Θ (fun j => Q j ω) - Θ fun j => P j ω|) μ :=
    hdom.mono' ((hm hQ).sub (hm hP)).norm (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_abs]
      exact hD _ _)
  refine ⟨hint, (integral_mono hint hdom fun ω => hD _ _).trans (le_of_eq ?_)⟩
  rw [integral_add (integrable_const η) (hsum.const_mul D), integral_const_mul,
    integral_finsetSum _ fun j _ => hsq j, integral_const, probReal_univ, one_smul]

/-- The mean of `W Θ(Q)` for a tame function and a square integrable `W`. -/
theorem abs_integral_mul_tame_sub_le {C η D κ : ℝ} (hκ : 0 < κ) {Θ : (Fin m → ℝ) → ℝ}
    (hΘ : IsTame C Θ) (hD : ∀ y y', |Θ y - Θ y'| ≤ η + D * ∑ j, (y j - y' j) ^ 2) {W : Ω → ℝ}
    (hW : MemLp W 2 μ) {Q P : Fin m → Ω → ℝ} (hQ : ∀ j, MemLp (Q j) 2 μ) (hP : ∀ j, MemLp (P j) 2 μ) :
    |∫ ω, W ω * Θ (fun j => Q j ω) ∂μ - ∫ ω, W ω * Θ (fun j => P j ω) ∂μ|
      ≤ κ * ∫ ω, W ω * W ω ∂μ + 2 * C / κ * (η + D * ∑ j, ∫ ω, (Q j ω - P j ω) ^ 2 ∂μ) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hΘ.bound 0)
  have hm : ∀ {F : Fin m → Ω → ℝ}, (∀ j, MemLp (F j) 2 μ) →
      Integrable (fun ω => W ω * Θ fun j => F j ω) μ := fun hF =>
    (hW.integrable one_le_two).mul_bdd (c := C) (hΘ.cont.comp_aestronglyMeasurable
      (aemeasurable_pi_iff.mpr fun j => (hF j).aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
      (Eventually.of_forall fun ω => hΘ.bound _)
  obtain ⟨hint, hle⟩ := integral_tame_sub_le hΘ hD hQ hP
  have hWW : Integrable (fun ω => W ω * W ω) μ := hW.integrable_mul hW
  rw [← integral_sub (hm hQ) (hm hP), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hWW.const_mul κ).add (hint.const_mul (2 * C / κ)))
    (Eventually.of_forall fun ω => ?_)).trans ?_
  · set t := Θ (fun j => Q j ω) - Θ fun j => P j ω with ht
    have h1 : |t| ≤ 2 * C := by
      have := abs_sub (Θ fun j => Q j ω) (Θ fun j => P j ω)
      linarith [hΘ.bound fun j => Q j ω, hΘ.bound fun j => P j ω]
    have h2 : W ω * Θ (fun j => Q j ω) - W ω * Θ (fun j => P j ω) = W ω * t := by rw [ht]; ring
    rw [h2, Real.norm_eq_abs, abs_mul]
    change |W ω| * |t| ≤ κ * (W ω * W ω) + 2 * C / κ * |t|
    have h3 : |W ω| * |t| ≤ κ * |W ω| ^ 2 + |t| ^ 2 / κ := by
      have h4 : 0 ≤ (κ * |W ω| - |t|) ^ 2 / κ := by positivity
      have h5 : (κ * |W ω| - |t|) ^ 2 / κ = κ * |W ω| ^ 2 - 2 * (|W ω| * |t|) + |t| ^ 2 / κ := by
        field_simp
        ring
      have h6 : 0 ≤ |W ω| * |t| := by positivity
      linarith
    have h7 : |t| ^ 2 / κ ≤ 2 * C / κ * |t| := by
      rw [div_mul_eq_mul_div, sq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) hκ.le
    rw [sq_abs, sq] at h3
    linarith
  · change ∫ ω, (κ * (W ω * W ω) + 2 * C / κ * |Θ (fun j => Q j ω) - Θ fun j => P j ω|) ∂μ ≤ _
    rw [integral_add (hWW.const_mul κ) (hint.const_mul (2 * C / κ)), integral_const_mul,
      integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (by positivity))

end IsingMag
