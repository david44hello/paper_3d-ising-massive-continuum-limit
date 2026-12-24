-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Neighbour

/-!
# The pair covariance at short distances

* The averages `A_r` for real `r`: comparison with natural `r`, decay and growth.
* `siteLength x = max 1 ‖x‖`, and the comparison of the zero-field pair function `G(x)` with
  `A_r` at this distance.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β ε K Δ : ℝ}

/-- The average `A_r` for real `r` at the coupling `β`. -/
noncomputable abbrev ravg (β r : ℝ) : ℝ := realAverage (stateCorr β) r

theorem ravg_natCast (β : ℝ) (n : ℕ) : ravg β n = avg β n := by
  simp only [ravg, realAverage, Nat.floor_natCast, avg, cubeAverage]

theorem ravg_le_avg (hβ : 0 ≤ β) {r : ℝ} (hr : 1 ≤ r) : ravg β r ≤ avg β ⌊r⌋₊ := by
  have h1 : (1 : ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff r).mpr hr
  have h2 : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le (by linarith)
  exact div_le_div_of_nonneg_left (zero_le_one.trans (one_le_chi hβ _)) (by positivity)
    (pow_le_pow_left₀ (by linarith) h2 3)

theorem floor_ge_half {r : ℝ} (hr : 1 ≤ r) : r ≤ 2 * ⌊r⌋₊ := by
  have h1 : (1 : ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff r).mpr hr
  linarith [Nat.lt_floor_add_one r]

theorem avg_le_ravg (hβ : 0 ≤ β) {r : ℝ} (hr : 1 ≤ r) : avg β ⌊r⌋₊ ≤ 8 * ravg β r := by
  have h1 : (1 : ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff r).mpr hr
  have h2 := floor_ge_half hr
  have hr0 : 0 < r := by linarith
  have hchi : 0 ≤ chi β ⌊r⌋₊ := zero_le_one.trans (one_le_chi hβ _)
  have h3 : r ^ 3 ≤ (2 * (⌊r⌋₊ : ℝ)) ^ 3 := pow_le_pow_left₀ hr0.le h2 3
  change chi β ⌊r⌋₊ / (⌊r⌋₊ : ℝ) ^ 3 ≤ 8 * (chi β ⌊r⌋₊ / r ^ 3)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc chi β ⌊r⌋₊ * r ^ 3 ≤ chi β ⌊r⌋₊ * (2 * (⌊r⌋₊ : ℝ)) ^ 3 := mul_le_mul_of_nonneg_left h3 hchi
    _ = 8 * chi β ⌊r⌋₊ * (⌊r⌋₊ : ℝ) ^ 3 := by ring

namespace AvgBounds

variable (hA : AvgBounds β ε K) (hβ : 0 ≤ β)

include hA hβ

end AvgBounds

/-! ### The pair function -/

/-- The length `max 1 ‖x‖` of a site. -/
noncomputable def siteLength (x : Site) : ℝ := max 1 ‖x‖

/-- The norm of a site is a natural number. -/
theorem exists_norm_eq (x : Site) : ∃ n : ℕ, ‖x‖ = n := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun i => ‖x i‖) univ_nonempty
  refine ⟨(x i).natAbs, ?_⟩
  have h1 : ‖x‖ = ‖x i‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hi j (mem_univ j)) (norm_le_pi_norm x i)
  rw [h1, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]

theorem siteLength_zero : siteLength 0 = 1 := by simp [siteLength]

/-- A site different from the origin has a positive integer norm, which is its length. -/
theorem exists_siteLength_eq {x : Site} (hx : x ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ ‖x‖ = n ∧ siteLength x = n := by
  obtain ⟨n, hn⟩ := exists_norm_eq x
  have h0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [hn] at h0
  have h1 : 1 ≤ n := by exact_mod_cast h0
  exact ⟨n, h1, hn, by rw [siteLength, hn]; exact max_eq_right (by exact_mod_cast h1)⟩

namespace AvgBounds

variable (hA : AvgBounds β ε K) (hβ : 0 ≤ β)

include hA hβ

/-- The pair function is at most a constant times the average at the distance `min n R`. -/
theorem pair_le_ravg {R : ℝ} (hR : 1 ≤ R) (x : Site) :
    stateCorr β 2 ![0, x] ≤ 8 * K ^ 2 * ravg β (min (siteLength x) R) := by
  have hK := hA.one_le
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  by_cases hx : x = 0
  · subst hx
    rw [siteLength_zero, min_eq_left hR, pair_self hβ]
    have h1 : (1 : ℝ) ≤ ravg β 1 := by
      have h := one_le_chi hβ 1
      have h2 : ravg β 1 = chi β 1 := by
        have h3 := ravg_natCast β 1
        rw [Nat.cast_one] at h3
        rw [h3, chi_eq β le_rfl]
        norm_num
      rw [h2]
      exact h
    nlinarith
  · obtain ⟨n, hn1, hn, hs⟩ := exists_siteLength_eq hx
    rw [hs]
    rcases le_total (n : ℝ) R with hnR | hnR
    · rw [min_eq_left hnR, ravg_natCast]
      have hp := avg_pos hβ hn1
      refine (hA.pair_le x n hn1 hn).trans (mul_le_mul_of_nonneg_right ?_ hp.le)
      nlinarith
    · rw [min_eq_right hnR]
      have hf : 1 ≤ ⌊R⌋₊ := (Nat.one_le_floor_iff R).mpr hR
      have h1 := hA.pair_far_le hβ hf (x := x)
        (by rw [hn]; exact (Nat.floor_le (by linarith)).trans hnR)
      refine h1.trans ?_
      calc K ^ 2 * avg β ⌊R⌋₊ ≤ K ^ 2 * (8 * ravg β R) :=
            mul_le_mul_of_nonneg_left (avg_le_ravg hβ hR) (by positivity)
        _ = 8 * K ^ 2 * ravg β R := by ring

end AvgBounds

/-! ### Correlation inequalities in infinite volume -/

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

end State

end IsingMag
