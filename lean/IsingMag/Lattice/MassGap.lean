-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.CylinderDecay
public import IsingMag.Lattice.GapTransport

/-!
# The mass gap of the magnetic field

* `exists_correlated_cylinder`: some cylinder is correlated with its reflection, so the orthogonal
  complement of the vacuum is not zero.
* `exists_mass_gap`: simple vacuum and gap `|t| ^ (1 / y_h) m₁` for every `t ≠ 0`.

Reflection positivity itself is `reflection_positivity`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate InnerProductSpace ContDiff

namespace IsingMag

/-- The truncation of a real number to `[-M, M]`. -/
def clamp (M y : ℝ) : ℝ := max (-M) (min y M)

theorem continuous_clamp (M : ℝ) : Continuous (clamp M) := by
  unfold clamp
  fun_prop

theorem abs_clamp_le {M : ℝ} (hM : 0 ≤ M) (y : ℝ) : |clamp M y| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem abs_clamp_le_abs {M : ℝ} (hM : 0 ≤ M) (y : ℝ) : |clamp M y| ≤ |y| := by
  refine abs_le.mpr ⟨?_, max_le (by linarith [abs_nonneg y])
    ((min_le_left _ _).trans (le_abs_self y))⟩
  rcases le_total y M with h | h
  · exact (neg_abs_le y).trans ((min_eq_left h).symm.le.trans (le_max_right _ _))
  · exact (by linarith [abs_nonneg y] : -|y| ≤ M).trans
      ((min_eq_right h).symm.le.trans (le_max_right _ _))

theorem tendsto_clamp (y : ℝ) : Tendsto (fun n : ℕ => clamp n y) atTop (𝓝 y) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |y|
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => ?_)
  have h1 : |y| ≤ n := hN.trans (by exact_mod_cast hn)
  rw [abs_le] at h1
  change y = max (-(n : ℝ)) (min y n)
  rw [min_eq_left h1.2, max_eq_right h1.1]

end IsingMag
