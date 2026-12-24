-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Flip
public import IsingMag.Lattice.PairLower
public import IsingMag.Lattice.Steps
import IsingMag.Proofs.Magnetic
import IsingMag.Proofs.Sequences

/-!
# The two-sided bounds (1.3), the lattice mass and its exponent

* `pair_bounds`: (1.3), from the decay of the pair covariance beyond the magnetic scale.
* `axis_mass`: the inverse correlation length along an axis exists and has order `1 / R` at the field
  `t / s_R` (4.1).
* `mass_exponent`: the correlation length diverges like `|h|^(-1 / y_h)`, on the logarithmic scale.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingMag

variable {Δ : ℝ}

/-- The rate of decay of a positive sequence follows from its even terms if each term is at least a
constant times the term before. -/
theorem tendsto_neg_log_div_of_even {k : ℕ → ℝ} (hk : ∀ j, 0 < k j) {c ν : ℝ} (hc : 0 < c)
    (hstep : ∀ j, c * k j ≤ k (j + 1))
    (h : Tendsto (fun i : ℕ => -Real.log (k (2 * i)) / i) atTop (𝓝 ν)) :
    Tendsto (fun j : ℕ => -Real.log (k j) / j) atTop (𝓝 (ν / 2)) := by
  set d := min c 1 with hd
  have hd0 : 0 < d := lt_min hc one_pos
  have hlogd : Real.log d ≤ 0 := Real.log_nonpos hd0.le (min_le_right _ _)
  have hlog : ∀ j, Real.log d + Real.log (k j) ≤ Real.log (k (j + 1)) := fun j => by
    rw [← Real.log_mul hd0.ne' (hk j).ne']
    refine Real.log_le_log (mul_pos hd0 (hk j)) (le_trans ?_ (hstep j))
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hk j).le
  have hhalf : Tendsto (fun j : ℕ => j / 2) atTop atTop :=
    Nat.tendsto_div_const_atTop two_ne_zero
  have hinv : Tendsto (fun j : ℕ => (1 : ℝ) / j) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hq : Tendsto (fun j : ℕ => ((j / 2 : ℕ) : ℝ) / j) atTop (𝓝 (1 / 2)) := by
    have h1 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / 2) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h1.congr fun j => ?_
    have h2 : ⌊(1 / 2 : ℝ) * j⌋₊ = j / 2 := by
      rw [show (1 / 2 : ℝ) * j = (j : ℝ) / (2 : ℕ) by push_cast; ring, Nat.floor_div_eq_div]
    simp only [Function.comp_apply, h2]
  have hq' : Tendsto (fun j : ℕ => ((j / 2 + 1 : ℕ) : ℝ) / j) atTop (𝓝 (1 / 2)) := by
    have h1 := hq.add hinv
    rw [add_zero] at h1
    refine h1.congr fun j => ?_
    push_cast
    ring
  -- the two enclosing sequences
  have hupper : Tendsto (fun j : ℕ => -Real.log (k (2 * (j / 2))) / (j / 2 : ℕ)
      * (((j / 2 : ℕ) : ℝ) / j) + -Real.log d * (1 / j)) atTop (𝓝 (ν / 2)) := by
    have h1 := ((h.comp hhalf).mul hq).add (hinv.const_mul (-Real.log d))
    rw [mul_zero, add_zero, mul_one_div] at h1
    exact h1
  have hlower : Tendsto (fun j : ℕ => -Real.log (k (2 * (j / 2 + 1))) / (j / 2 + 1 : ℕ)
      * (((j / 2 + 1 : ℕ) : ℝ) / j) + 2 * Real.log d * (1 / j)) atTop (𝓝 (ν / 2)) := by
    have h1 := ((h.comp ((tendsto_add_atTop_nat 1).comp hhalf)).mul hq').add
      (hinv.const_mul (2 * Real.log d))
    rw [mul_zero, add_zero, mul_one_div] at h1
    exact h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with j hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hi0 : (0 : ℝ) < (j / 2 + 1 : ℕ) := by positivity
    have hle : 2 * Real.log d + Real.log (k j) ≤ Real.log (k (2 * (j / 2 + 1))) := by
      rcases Nat.even_or_odd' j with ⟨i, hi | hi⟩
      · have h1 := hlog j
        have h2 := hlog (j + 1)
        rw [show 2 * (j / 2 + 1) = j + 1 + 1 by omega]
        linarith
      · have h1 := hlog j
        rw [show 2 * (j / 2 + 1) = j + 1 by omega]
        linarith
    rw [div_mul_div_cancel₀ hi0.ne', mul_one_div, ← add_div, div_le_div_iff_of_pos_right hj0]
    linarith
  · filter_upwards [eventually_ge_atTop 2] with j hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hi0 : (0 : ℝ) < (j / 2 : ℕ) := by exact_mod_cast (by omega : 0 < j / 2)
    have hle : Real.log d + Real.log (k (2 * (j / 2))) ≤ Real.log (k j) := by
      rcases Nat.even_or_odd' j with ⟨i, hi | hi⟩
      · rw [show 2 * (j / 2) = j by omega]
        linarith
      · have h1 := hlog (2 * (j / 2))
        rwa [show 2 * (j / 2) + 1 = j by omega] at h1
    rw [div_mul_div_cancel₀ hi0.ne', mul_one_div, ← add_div, div_le_div_iff_of_pos_right hj0]
    linarith

end IsingMag
