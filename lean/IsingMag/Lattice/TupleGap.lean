-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Objects

/-!
# A gap in a finite set of sites

`exists_gap`: if two of `n` sites have the distance `M`, then there are a coordinate and a gap of
length `D` in the values of this coordinate, with `M ≤ n (D + 1)`, and there are sites on both sides.
-/

@[expose] public section

open Finset

namespace IsingMag

/-- The maximum norm of a site is attained in a coordinate. -/
theorem exists_coord_norm (x : Site) : ∃ k : Fin 3, ‖x‖ = |(x k : ℝ)| := by
  by_contra hne
  push Not at hne
  have hlt : ∀ k, ‖x k‖ < ‖x‖ := fun k =>
    lt_of_le_of_ne (norm_le_pi_norm x k) fun h => hne k (by rw [← h, Int.norm_eq_abs])
  have h0 : 0 < ‖x‖ := (norm_nonneg _).trans_lt (hlt 0)
  exact lt_irrefl _ ((pi_norm_lt_iff h0).mpr hlt)

/-- `n` integers, among them `v i ≤ v j`, leave a gap of a length `D` with `v j - v i ≤ n (D + 1)`
between `v i` and `v j`. -/
theorem exists_gap_int {n : ℕ} (v : Fin n → ℤ) (i j : Fin n) (hij : v i ≤ v j) :
    ∃ (s : ℤ) (D : ℕ), v j - v i ≤ n * (D + 1) ∧ (∀ l, v l ≤ s ∨ s + D ≤ v l) ∧ v i ≤ s ∧
      s + D ≤ v j := by
  have hn : 0 < n := Fin.pos i
  set M := (v j - v i).toNat with hM
  have hMv : (M : ℤ) = v j - v i := Int.toNat_of_nonneg (by omega)
  set D := M / n with hD
  have h1 : n * D ≤ M := Nat.mul_div_le M n
  have h2 : M < n * (D + 1) := Nat.lt_mul_div_succ M hn
  have h1' : (n : ℤ) * D ≤ M := by exact_mod_cast h1
  have h2' : (M : ℤ) < n * (D + 1) := by exact_mod_cast h2
  -- one of the `n` intervals between `v i` and `v j` contains none of the integers
  obtain ⟨q, hq⟩ : ∃ q : Fin n, ∀ l, ¬ (v i + q * D < v l ∧ v l < v i + q * D + D) := by
    by_contra hall
    push Not at hall
    choose f hf1 hf2 using hall
    have hD0 : (0 : ℤ) ≤ D := Int.natCast_nonneg D
    have hinj : Function.Injective f := by
      have hlt : ∀ q r : Fin n, q < r → f q ≠ f r := fun q r hqr h => by
        have h3 := hf2 q
        have h4 := hf1 r
        rw [h] at h3
        have h5 : ((q : ℕ) : ℤ) + 1 ≤ (r : ℕ) := by exact_mod_cast hqr
        have h6 : (((q : ℕ) : ℤ) + 1) * D ≤ (r : ℕ) * D := mul_le_mul_of_nonneg_right h5 hD0
        linarith
      intro q r h
      rcases lt_trichotomy q r with h' | h' | h'
      · exact absurd h (hlt q r h')
      · exact h'
      · exact absurd h.symm (hlt r q h')
    obtain ⟨q, hq⟩ := Finite.injective_iff_surjective.mp hinj i
    have h3 := hf1 q
    rw [hq] at h3
    have h4 : (0 : ℤ) ≤ (q : ℕ) * D := mul_nonneg (Int.natCast_nonneg _) hD0
    linarith
  have hD0 : (0 : ℤ) ≤ D := Int.natCast_nonneg D
  have h3 : (((q : ℕ) : ℤ) + 1) * D ≤ n * D :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast q.2) hD0
  have h4 : (0 : ℤ) ≤ (q : ℕ) * D := mul_nonneg (Int.natCast_nonneg _) hD0
  refine ⟨v i + (q : ℕ) * D, D, by linarith, fun l => ?_, by linarith, by linarith⟩
  have h5 := hq l
  rw [not_and, not_lt] at h5
  rcases le_or_gt (v l) (v i + (q : ℕ) * D) with h6 | h6
  · exact Or.inl h6
  · exact Or.inr (h5 h6)

/-- Among `n` sites, two of which have the distance `‖z i - z j‖`, there is a gap of length `D` in one
coordinate, with `‖z i - z j‖ ≤ n (D + 1)`. -/
theorem exists_gap {n : ℕ} (z : Fin n → Site) (i j : Fin n) :
    ∃ (k : Fin 3) (s : ℤ) (D : ℕ) (a b : Fin n), ‖z i - z j‖ ≤ n * ((D : ℝ) + 1) ∧
      (∀ l, z l k ≤ s ∨ s + D ≤ z l k) ∧ z a k ≤ s ∧ s + D ≤ z b k := by
  obtain ⟨k, hk⟩ := exists_coord_norm (z i - z j)
  rcases le_total (z i k) (z j k) with h | h
  · obtain ⟨s, D, h1, h2, h3, h4⟩ := exists_gap_int (fun l => z l k) i j h
    refine ⟨k, s, D, i, j, ?_, h2, h3, h4⟩
    have h5 : ((z j k : ℝ) - z i k) ≤ n * ((D : ℝ) + 1) := by exact_mod_cast h1
    have h6 : (z i k : ℝ) ≤ z j k := by exact_mod_cast h
    rw [hk, Pi.sub_apply, Int.cast_sub, abs_sub_comm, abs_of_nonneg (by linarith)]
    exact h5
  · obtain ⟨s, D, h1, h2, h3, h4⟩ := exists_gap_int (fun l => z l k) j i h
    refine ⟨k, s, D, j, i, ?_, h2, h3, h4⟩
    have h5 : ((z i k : ℝ) - z j k) ≤ n * ((D : ℝ) + 1) := by exact_mod_cast h1
    have h6 : (z j k : ℝ) ≤ z i k := by exact_mod_cast h
    rw [hk, Pi.sub_apply, Int.cast_sub, abs_of_nonneg (by linarith)]
    exact h5

end IsingMag
