-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Powers of a positive shift

A symmetric bilinear form `B` on a real vector space and a linear map `T` with
`B (T x) y = B x (T y)`, `0 ≤ B x x`, `0 ≤ B x (T x)`, such that every sequence `n ↦ B x (T ^ n x)` is
bounded above.  Then this sequence is nonnegative, log convex, convex and nonincreasing, so
`(n + 1) (B x (T ^ n x) - B x (T ^ (n + 1) x)) ≤ B x x`.  The differences are again nonnegative
symmetric forms, and the inequality of Cauchy and Schwarz gives

`|B x (T ^ n y) - B x (T ^ (n + m) y)| ≤ m / (n + 1) * √(B x x) * √(B y y)`.

No completion and no spectral theorem is needed.
-/

@[expose] public section

namespace IsingMag

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A linear map `T` that is symmetric, positive and power bounded for the nonnegative symmetric
form `B`. -/
structure IsPositiveShift (B : LinearMap.BilinForm ℝ E) (T : E →ₗ[ℝ] E) : Prop where
  symm : ∀ x y, B x y = B y x
  nonneg : ∀ x, 0 ≤ B x x
  shift : ∀ x y, B (T x) y = B x (T y)
  nonneg_shift : ∀ x, 0 ≤ B x (T x)
  bounded : ∀ x, ∃ C, ∀ n : ℕ, B x ((T ^ n) x) ≤ C

/-- The inequality of Cauchy and Schwarz for a symmetric form that is not negative. -/
theorem bilin_sq_le {B : LinearMap.BilinForm ℝ E} (hs : ∀ x y, B x y = B y x)
    (hp : ∀ x, 0 ≤ B x x) (x y : E) : B x y ^ 2 ≤ B x x * B y y :=
  LinearMap.BilinForm.apply_sq_le_of_symm B hp ⟨fun x y => hs x y⟩ x y

namespace IsPositiveShift

variable {B : LinearMap.BilinForm ℝ E} {T : E →ₗ[ℝ] E} (hT : IsPositiveShift B T)

include hT

theorem pow_left (a : ℕ) (x y : E) : B ((T ^ a) x) y = B x ((T ^ a) y) := by
  induction a generalizing x y with
  | zero => simp
  | succ a ih => rw [pow_succ, Module.End.mul_apply, ih, hT.shift, ← Module.End.mul_apply,
      ← pow_succ', pow_succ]

theorem pow_pow (a b : ℕ) (x y : E) : B ((T ^ a) x) ((T ^ b) y) = B x ((T ^ (a + b)) y) := by
  rw [hT.pow_left, ← Module.End.mul_apply, ← pow_add]

theorem symm_pow (n : ℕ) (x y : E) : B x ((T ^ n) y) = B y ((T ^ n) x) := by
  rw [← hT.pow_left, hT.symm]

/-- All terms of the sequence are nonnegative. -/
theorem nonneg_pow (n : ℕ) (x : E) : 0 ≤ B x ((T ^ n) x) := by
  rcases Nat.even_or_odd' n with ⟨i, rfl | rfl⟩
  · rw [two_mul, ← hT.pow_pow]
    exact hT.nonneg _
  · have h := hT.nonneg_shift ((T ^ i) x)
    rwa [← Module.End.mul_apply, ← pow_succ', hT.pow_pow, show i + (i + 1) = 2 * i + 1 by ring] at h

/-- The sequence is convex. -/
theorem convex (n : ℕ) (x : E) :
    2 * B x ((T ^ (n + 1)) x) ≤ B x ((T ^ n) x) + B x ((T ^ (n + 2)) x) := by
  have h := hT.nonneg_pow n (x - T x)
  have h1 : (T ^ n) (T x) = (T ^ (n + 1)) x := by rw [pow_succ, Module.End.mul_apply]
  have h2 : ∀ k, B (T x) ((T ^ k) x) = B x ((T ^ (k + 1)) x) := fun k => by
    rw [hT.shift, ← Module.End.mul_apply, ← pow_succ']
  simp only [map_sub, LinearMap.sub_apply, h1, h2] at h
  linarith

/-- The sequence does not increase. -/
theorem succ_le (n : ℕ) (x : E) : B x ((T ^ (n + 1)) x) ≤ B x ((T ^ n) x) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨C, hC⟩ := hT.bounded x
  set q : ℕ → ℝ := fun n => B x ((T ^ n) x)
  have hstep : ∀ k, q (n + 1) - q n ≤ q (n + k + 1) - q (n + k) := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have h : 2 * q (n + k + 1) ≤ q (n + k) + q (n + k + 2) := hT.convex (n + k) x
      change _ ≤ q (n + k + 2) - q (n + k + 1)
      linarith
  have hgrow : ∀ k : ℕ, q n + k * (q (n + 1) - q n) ≤ q (n + k) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hstep k
      change _ ≤ q (n + k + 1)
      push_cast
      linarith
  have hpos : 0 < q (n + 1) - q n := sub_pos.mpr hlt
  obtain ⟨k, hk⟩ := exists_nat_gt ((C - q n) / (q (n + 1) - q n))
  rw [div_lt_iff₀ hpos] at hk
  have h1 := hgrow k
  have h2 : q (n + k) ≤ C := hC (n + k)
  linarith

theorem antitone (x : E) : Antitone fun n : ℕ => B x ((T ^ n) x) :=
  antitone_nat_of_succ_le fun n => hT.succ_le n x

/-- One step changes the sequence by at most `B x x / (n + 1)`. -/
theorem mul_sub_le (n : ℕ) (x : E) :
    (n + 1) * (B x ((T ^ n) x) - B x ((T ^ (n + 1)) x)) ≤ B x x := by
  have key : ∀ n : ℕ, (n + 1) * (B x ((T ^ n) x) - B x ((T ^ (n + 1)) x))
      ≤ B x x - B x ((T ^ (n + 1)) x) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hT.convex n x
      have hn : (0 : ℝ) ≤ n + 1 := by positivity
      have h1 := mul_le_mul_of_nonneg_left h hn
      rw [show n + 1 + 1 = n + 2 from rfl]
      push_cast
      linarith
  exact (key n).trans (sub_le_self _ (hT.nonneg_pow _ x))

/-- One step of the shift, for two vectors. -/
theorem abs_sub_succ_le (n : ℕ) (x y : E) :
    |B x ((T ^ n) y) - B x ((T ^ (n + 1)) y)| ≤ 1 / (n + 1) * √(B x x) * √(B y y) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hdiag : ∀ z, 0 ≤ B z ((T ^ n) z) - B z ((T ^ (n + 1)) z) := fun z =>
    sub_nonneg.mpr (hT.succ_le n z)
  have hle : ∀ z, B z ((T ^ n) z) - B z ((T ^ (n + 1)) z) ≤ B z z / (n + 1) := fun z => by
    rw [le_div_iff₀ hn, mul_comm]
    exact hT.mul_sub_le n z
  have hcs : (B x ((T ^ n) y) - B x ((T ^ (n + 1)) y)) ^ 2
      ≤ (B x ((T ^ n) x) - B x ((T ^ (n + 1)) x)) * (B y ((T ^ n) y) - B y ((T ^ (n + 1)) y)) :=
    bilin_sq_le (B := B.compl₂ (T ^ n) - B.compl₂ (T ^ (n + 1)))
      (fun u w => by
        change B u ((T ^ n) w) - B u ((T ^ (n + 1)) w) = B w ((T ^ n) u) - B w ((T ^ (n + 1)) u)
        rw [hT.symm_pow n u w, hT.symm_pow (n + 1) u w])
      hdiag x y
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  refine hcs.trans ((mul_le_mul (hle x) (hle y) (hdiag y)
    (div_nonneg (hT.nonneg x) hn.le)).trans (le_of_eq ?_))
  rw [mul_pow, mul_pow, Real.sq_sqrt (hT.nonneg x), Real.sq_sqrt (hT.nonneg y)]
  field_simp

/-- **The shift bound.**  A shift by `m` steps at the distance `n` costs at most `m / (n + 1)`. -/
theorem abs_sub_le (n m : ℕ) (x y : E) :
    |B x ((T ^ n) y) - B x ((T ^ (n + m)) y)| ≤ m / (n + 1) * √(B x x) * √(B y y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := hT.abs_sub_succ_le (n + m) x y
    have h2 : 1 / (((n + m : ℕ) : ℝ) + 1) * √(B x x) * √(B y y)
        ≤ 1 / ((n : ℝ) + 1) * √(B x x) * √(B y y) := by
      have h3 : 1 / (((n + m : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by push_cast; linarith [m.cast_nonneg (α := ℝ)])
      gcongr
    have h4 := _root_.abs_sub_le (B x ((T ^ n) y)) (B x ((T ^ (n + m)) y)) (B x ((T ^ (n + m + 1)) y))
    refine h4.trans ((add_le_add ih (h1.trans h2)).trans (le_of_eq ?_))
    push_cast
    ring

end IsPositiveShift

end IsingMag
