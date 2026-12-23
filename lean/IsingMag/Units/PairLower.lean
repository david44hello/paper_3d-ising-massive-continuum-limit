-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.PairLowerBound

/-!
# A lower bound for the response of a pair of spins

Let `χ = h⁹ U_r` with `h ≥ 1`.  The response of a pair at distance `r'` along an axis, `r / 2 ≤ r' ≤ r`, is at
least a multiple of `χ² / h⁸`.  Either the sum of the pair function over the slab of width `r'` is at least
`h U_r`, and the four-point inequality is enough.  Or the pair function decays at least like
`h A_r (r / |x|)²`, and the tree bound with blocks shows that a pair at distance `C h⁴ r` has at least half of
the largest possible response.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {β : ℝ}

theorem unit71_axisPoint_nsmul (l m : ℕ) : l • axisPoint m = axisPoint (l * m) := by
  funext i
  simp only [axisPoint, Pi.smul_apply, Pi.single_apply]
  split_ifs <;> simp

/-- The constant in the choice of the multiple. -/
noncomputable def multipleConst (C : ℝ) : ℝ := (16 * rowConst C ^ 2 * gridTotal) ^ 2

theorem unit71_one_le_multipleConst (C : ℝ) : 1 ≤ multipleConst C := by
  have h1 := unit71_one_le_rowConst C
  have h2 := unit71_one_le_gridTotal
  have h3 : 1 ≤ rowConst C ^ 2 := one_le_pow₀ h1
  have h4 : 1 ≤ 16 * rowConst C ^ 2 * gridTotal := by nlinarith
  exact one_le_pow₀ h4

/-- At a large multiple of `r` a pair has a response of at least `χ²`. -/
theorem unit71_response_multiple {C : ℝ} (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling)
    (hs : Summable (thermalPair β)) {r r' : ℕ} (hr : 64 ≤ r) (hr' : r ≤ 2 * r') (hpin : PinnedAt β C r)
    {h : ℝ} (hh : 1 ≤ h) (hU : cubeSum r ≤ thermalChi β)
    (hdec : ∀ x : Site, (r : ℝ) ≤ ‖x‖ → thermalPair β x * (r * ‖x‖ ^ 2) ≤ 4096 * (h * cubeSum r))
    {l : ℕ} (hl : multipleConst C * h ^ 4 ≤ l) :
    thermalChi β ^ 2 ≤ pairResponse β (axisPoint (l * r')) := by
  have hr1 : 1 ≤ r := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  set χ := thermalChi β with hχ
  set R := rowConst C with hR
  have hR1 : 1 ≤ R := unit71_one_le_rowConst C
  have hT1 := unit71_one_le_gridTotal
  have hχ0 : 0 ≤ χ := unit71_chi_nonneg hβ hs
  have hl1 : (1 : ℝ) ≤ l := by
    have h1 := unit71_one_le_multipleConst C
    have h2 : 1 ≤ h ^ 4 := one_le_pow₀ hh
    nlinarith
  set v := axisPoint (l * r') with hv
  have hvn : ‖v‖ = l * r' := by rw [hv, norm_axisPoint]; push_cast; ring
  have hrr : (r : ℝ) ≤ 2 * r' := by exact_mod_cast hr'
  have hv0 : v ≠ 0 := by
    rw [← norm_pos_iff, hvn]
    have : (0 : ℝ) < r' := by linarith
    positivity
  obtain ⟨hsum, hle⟩ := unit71_grid_sum hr1 (x := 0) (y := v) hv0.symm
  let P : Site → Site → ℝ := fun x k => R * h * χ * (blockDist r x k ^ 2)⁻¹
  have hprod : ∀ k, P 0 k * P v k
      = (R * h * χ) ^ 2 * ((blockDist r 0 k ^ 2)⁻¹ * (blockDist r v k ^ 2)⁻¹) := fun k => by
    simp only [P]; ring
  have hsum' : Summable fun k => P 0 k * P v k := by
    simp only [hprod]
    exact hsum.mul_left _
  have h1 := unit71_tree_response hβ hβc hs (κ := gridKey r) (Q := fun k => closedCube (gridSite r k) r)
    (fun x k => unit71_gridKey_eq r x k) v (P₀ := P 0) (Pv := P v)
    (fun k B => unit71_row_le hβ hβc hs hr hpin hh hU hdec 0 k B)
    (fun k B => unit71_row_le hβ hβc hs hr hpin hh hU hdec v k B) hsum'
  have h2 : ∑' k, P 0 k * P v k ≤ (R * h * χ) ^ 2 * (4 * gridTotal * (√(‖(0 : Site) - v‖ / r))⁻¹) := by
    simp only [hprod]
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  -- the distance in units of `r`
  have h3 : 8 * R ^ 2 * gridTotal * h ^ 2 ≤ √(‖(0 : Site) - v‖ / r) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [zero_sub, norm_neg, hvn, le_div_iff₀ hr0]
    have h4 : multipleConst C * h ^ 4 = 4 * (8 * R ^ 2 * gridTotal * h ^ 2) ^ 2 := by
      rw [multipleConst]; ring
    rw [h4] at hl
    have h5 : 0 ≤ (8 * R ^ 2 * gridTotal * h ^ 2) ^ 2 := sq_nonneg _
    have h6 : (0 : ℝ) ≤ l := by linarith
    calc (8 * R ^ 2 * gridTotal * h ^ 2) ^ 2 * r ≤ (l / 4) * (2 * r') := by
          gcongr
          linarith
      _ ≤ l * r' := by nlinarith [mul_nonneg h6 (show (0 : ℝ) ≤ r' by linarith)]
  have hpos : 0 < 8 * R ^ 2 * gridTotal * h ^ 2 := by positivity
  have h7 : (√(‖(0 : Site) - v‖ / r))⁻¹ ≤ (8 * R ^ 2 * gridTotal * h ^ 2)⁻¹ := inv_anti₀ hpos h3
  have h8 : ∑' k, P 0 k * P v k ≤ χ ^ 2 / 2 := by
    refine h2.trans ?_
    calc (R * h * χ) ^ 2 * (4 * gridTotal * (√(‖(0 : Site) - v‖ / r))⁻¹)
        ≤ (R * h * χ) ^ 2 * (4 * gridTotal * (8 * R ^ 2 * gridTotal * h ^ 2)⁻¹) := by gcongr
      _ = χ ^ 2 / 2 := by field_simp; ring
  linarith

/-- **The response of a pair from below.** -/
theorem unit71_pair_lower {Δ : ℝ} (hin : CriticalInputs Δ) {C : ℝ} (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling)
    (hs : Summable (thermalPair β)) {r r' : ℕ} (hr : 64 ≤ r) (hr' : r ≤ 2 * r') (hpin : PinnedAt β C r)
    {h : ℝ} (hh : 1 ≤ h) (hU : h ^ 9 * cubeSum r = thermalChi β) :
    thermalChi β ^ 2 ≤ 4 * multipleConst C ^ 2 * (h ^ 8 * pairResponse β (axisPoint r')) := by
  set χ := thermalChi β with hχ
  set Λ := multipleConst C with hΛ
  have hΛ1 : 1 ≤ Λ := unit71_one_le_multipleConst C
  have hχ1 : 1 ≤ χ := unit71_one_le_chi hβ hs
  have hU0 := unit71_cubeSum_nonneg r
  have hh0 : 0 < h := by linarith
  have hk0 := unit71_response_nonneg hβ (axisPoint r')
  by_cases hcase : 2 * χ * (h * cubeSum r) ≤ pairResponse β (axisPoint r')
  · -- the slab sum is large
    have h1 : 2 * χ ^ 2 = h ^ 8 * (2 * χ * (h * cubeSum r)) := by
      rw [← hU]; ring
    have h2 : h ^ 8 * (2 * χ * (h * cubeSum r)) ≤ h ^ 8 * pairResponse β (axisPoint r') := by gcongr
    have h3 : 0 ≤ h ^ 8 * pairResponse β (axisPoint r') := by positivity
    have h4 : 1 ≤ 4 * Λ ^ 2 := by nlinarith
    nlinarith [sq_nonneg χ]
  · push Not at hcase
    have hslab : ∀ T : Finset Site, (∀ a ∈ T, 0 ≤ a 0 ∧ a 0 < r') →
        ∑ a ∈ T, thermalPair β a ≤ h * cubeSum r := fun T hT => by
      have h1 := (unit71_slab_le hβ hs hT).trans hcase.le
      have h2 : 0 < 2 * χ := by linarith
      exact le_of_mul_le_mul_left h1 h2
    have hUχ : cubeSum r ≤ χ := by
      rw [← hU]
      exact le_mul_of_one_le_left hU0 (one_le_pow₀ hh)
    set l := ⌈Λ * h ^ 4⌉₊ with hl
    have hl1 : Λ * h ^ 4 ≤ l := Nat.le_ceil _
    have hge : 1 ≤ Λ * h ^ 4 := by
      have : 1 ≤ h ^ 4 := one_le_pow₀ hh
      nlinarith
    have hl2 : (l : ℝ) ≤ 2 * (Λ * h ^ 4) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ Λ * h ^ 4 by linarith)).le
      linarith
    have h1 := unit71_response_multiple hβ hβc hs hr hr' hpin hh hUχ
      (fun x hx => unit71_pair_le_of_slab hin hβ hβc hr hr' hslab hx) hl1
    rw [← unit71_axisPoint_nsmul] at h1
    refine h1.trans ((unit71_response_nsmul hβ hs l _).trans ?_)
    calc (l : ℝ) ^ 2 * pairResponse β (axisPoint r')
        ≤ (2 * (Λ * h ^ 4)) ^ 2 * pairResponse β (axisPoint r') := by gcongr
      _ = _ := by ring

end IsingMag
