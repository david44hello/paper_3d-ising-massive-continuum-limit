-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Star.SetSeries

/-!
# The weights of the induction over the scales

The base `fineBase = 2 ^ (1 / 100)` turns all growth exponents into integers.  `alpha n` and
`gamma n` are the growth functions of a bond and of a spin at the scale `2 ^ n`, divided by their
values at the top scale `2 ^ N`.  A set `S` of atoms has the weight

  (factor of the number of spin atoms) * (factor of the number of marked atoms) * ∏ a ∈ S, R n a.

* `twoWeight_scaleWeight`: the two weights of one scale satisfy `TwoWeight`.
* `scaleWeight_succ_le`: one scale up.
* `contraction_weight`: the contraction of the conditional means beats the change of the weights.
-/

@[expose] public section

open Finset

namespace IsingMag

/-- The base `2 ^ (1 / 100)`. -/
noncomputable def fineBase : ℝ := (2 : ℝ) ^ (1 / 100 : ℝ)

theorem fineBase_pow_hundred : fineBase ^ 100 = 2 := by
  unfold fineBase
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem one_lt_fineBase : 1 < fineBase := by
  change 1 < (2 : ℝ) ^ (1 / 100 : ℝ)
  apply Real.one_lt_rpow <;> norm_num

private theorem fineBase_pos : 0 < fineBase :=
  lt_trans zero_lt_one one_lt_fineBase

private theorem fineBase_pow_mono {j k : ℕ} (h : j ≤ k) :
    fineBase ^ j ≤ fineBase ^ k :=
  pow_le_pow_right₀ one_lt_fineBase.le h

private theorem fineBase_pow_six_le : fineBase ^ 6 ≤ 2 := by
  calc
    fineBase ^ 6 ≤ fineBase ^ 100 := fineBase_pow_mono (by norm_num)
    _ = 2 := fineBase_pow_hundred

private theorem fineBase_pow_mul_inv_le {a b c : ℕ} (h : a + c ≤ b) :
    fineBase ^ a * (fineBase ^ b)⁻¹ ≤ (fineBase ^ c)⁻¹ := by
  have hab : fineBase ^ a * fineBase ^ c ≤ (1 : ℝ) * fineBase ^ b := by
    rw [← pow_add, one_mul]
    exact fineBase_pow_mono h
  simpa only [div_eq_mul_inv, one_mul] using
    (div_le_div_iff₀ (pow_pos fineBase_pos b) (pow_pos fineBase_pos c)).2 hab

private theorem fineBase_pow_mul_le_of_decay {j k : ℕ} {u v C : ℝ}
    (hjk : j ≤ k) (hC : 0 ≤ C) (hv : 0 ≤ v)
    (huv : u ≤ C * (fineBase ^ k)⁻¹ * v) :
    fineBase ^ j * u ≤ C * v := by
  have hdecay : fineBase ^ j * (fineBase ^ k)⁻¹ ≤ 1 := by
    simpa only [pow_zero, inv_one] using
      (fineBase_pow_mul_inv_le (a := j) (b := k) (c := 0) (by omega))
  calc
    fineBase ^ j * u ≤ fineBase ^ j * (C * (fineBase ^ k)⁻¹ * v) :=
      mul_le_mul_of_nonneg_left huv (pow_nonneg fineBase_pos.le _)
    _ = (fineBase ^ j * (fineBase ^ k)⁻¹) * (C * v) := by ring
    _ ≤ 1 * (C * v) :=
      mul_le_mul_of_nonneg_right hdecay (mul_nonneg hC hv)
    _ = C * v := one_mul _

/-- The growth of the two normalized scale functions. -/
structure ScaleRatios (N : ℕ) (Cg : ℝ) (alpha gamma : ℕ → ℝ) : Prop where
  one_le : 1 ≤ Cg
  alpha_pos : ∀ n ≤ N, 0 < alpha n
  gamma_pos : ∀ n ≤ N, 0 < gamma n
  alpha_top : alpha N = 1
  gamma_top : gamma N = 1
  alpha_lower : ∀ i n, i ≤ n → n ≤ N → alpha i ≤ Cg * (fineBase ^ (28 * (n - i)))⁻¹ * alpha n
  alpha_upper : ∀ i n, i ≤ n → n ≤ N → alpha n ≤ Cg * fineBase ^ (201 * (n - i)) * alpha i
  gamma_lower : ∀ i n, i ≤ n → n ≤ N → gamma i ≤ Cg * (fineBase ^ (225 * (n - i)))⁻¹ * gamma n
  gamma_upper : ∀ i n, i ≤ n → n ≤ N → gamma n ≤ Cg * fineBase ^ (300 * (n - i)) * gamma i

/-- The slowly varying factor `q ^ (3 (N - n + 1))`. -/
noncomputable def scaleLoss (N n : ℕ) : ℝ := fineBase ^ (3 * (N - n + 1))

private theorem one_le_scaleLoss (N n : ℕ) : 1 ≤ scaleLoss N n := by
  simpa only [scaleLoss, pow_zero] using
    (fineBase_pow_mono (j := 0) (k := 3 * (N - n + 1)) (Nat.zero_le _))

private theorem scaleLoss_pos (N n : ℕ) : 0 < scaleLoss N n :=
  lt_of_lt_of_le zero_lt_one (one_le_scaleLoss N n)

private theorem scaleLoss_sq_eq (N n : ℕ) :
    scaleLoss N n ^ 2 = fineBase ^ 6 * fineBase ^ (6 * (N - n)) := by
  unfold scaleLoss
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

/-- The factor of `s` spin atoms in the first weight. -/
noncomputable def spinFactor (N : ℕ) (alpha gamma : ℕ → ℝ) (n s : ℕ) : ℝ :=
  if s = 0 then (scaleLoss N n * alpha n)⁻¹
  else if Odd s then (scaleLoss N n * gamma n)⁻¹
  else (scaleLoss N n ^ 3 * gamma n ^ 2)⁻¹

/-- The factor of `s` spin atoms in the second weight. -/
noncomputable def spinFactor' (N : ℕ) (alpha gamma : ℕ → ℝ) (n s : ℕ) : ℝ :=
  if s = 0 then (scaleLoss N n ^ 2 * alpha n ^ 2)⁻¹
  else if Odd s then (scaleLoss N n ^ 2 * (alpha n * gamma n))⁻¹
  else (scaleLoss N n ^ 2 * gamma n ^ 2)⁻¹

/-- The factor of `p` marked atoms at `e` scales above the marked cell. -/
noncomputable def markFactor (e p : ℕ) : ℝ :=
  if p = 0 then 1 else if p = 1 then fineBase ^ (300 * e) else fineBase ^ (310 * e)

theorem markFactor_pos (e p : ℕ) : 0 < markFactor e p := by
  have hq : 0 < fineBase := fineBase_pos
  unfold markFactor
  split_ifs <;> positivity

theorem markFactor_add_le (e p p' : ℕ) :
    markFactor e (p + p') ≤ markFactor e p * markFactor e p' := by
  by_cases hp : p = 0
  · simp [markFactor, hp]
  by_cases hp' : p' = 0
  · simp [markFactor, hp']
  have hsum0 : p + p' ≠ 0 := by omega
  have hsum1 : p + p' ≠ 1 := by omega
  rw [markFactor, if_neg hsum0, if_neg hsum1]
  unfold markFactor
  rw [if_neg hp, if_neg hp']
  split_ifs <;> rw [← pow_add] <;> exact fineBase_pow_mono (by omega)

/-- The number of marked atoms counts at most with the factor of two marked atoms. -/
theorem markFactor_le_mul {e e' : ℕ} (h : e' ≤ e) (p : ℕ) :
    markFactor e p ≤ fineBase ^ (310 * (e - e')) * markFactor e' p := by
  by_cases hp : p = 0
  · simpa [markFactor, hp] using
      (fineBase_pow_mono (j := 0) (k := 310 * (e - e')) (Nat.zero_le _))
  by_cases hp1 : p = 1
  · simp only [markFactor, if_neg hp, if_pos hp1]
    rw [← pow_add]
    exact fineBase_pow_mono (by omega)
  · simp only [markFactor, if_neg hp, if_neg hp1]
    rw [← pow_add]
    exact fineBase_pow_mono (by omega)

variable {A : Type*} [DecidableEq A]

/-- The first weight of the scale `n`: `D` are the spin atoms, `P` the atoms of the marked cell of
the scale `ν`, and `R n a` the radius of the atom `a`. -/
noncomputable def scaleWeight (N : ℕ) (alpha gamma : ℕ → ℝ) (D P : Finset A) (ν : ℕ)
    (R : ℕ → A → ℝ) (n : ℕ) (S : Finset A) : ℝ :=
  spinFactor N alpha gamma n (S ∩ D).card * markFactor (n - ν) (S ∩ P).card * ∏ a ∈ S, R n a

/-- The second weight of the scale `n`. -/
noncomputable def scaleWeight' (N : ℕ) (alpha gamma : ℕ → ℝ) (D P : Finset A) (ν : ℕ)
    (R : ℕ → A → ℝ) (n : ℕ) (S : Finset A) : ℝ :=
  spinFactor' N alpha gamma n (S ∩ D).card * markFactor (n - ν) (S ∩ P).card * ∏ a ∈ S, R n a

section Bounds

variable {N : ℕ} {Cg : ℝ} {alpha gamma : ℕ → ℝ}

theorem scaleLoss_sq_mul_alpha_le (h : ScaleRatios N Cg alpha gamma) {n : ℕ} (hn : n ≤ N) :
    scaleLoss N n ^ 2 * alpha n ≤ 2 * Cg * (fineBase ^ (22 * (N - n)))⁻¹ := by
  have hq : 0 < fineBase := fineBase_pos
  have hCg : 0 ≤ Cg := le_trans zero_le_one h.one_le
  have ha : alpha n ≤ Cg * (fineBase ^ (28 * (N - n)))⁻¹ := by
    simpa only [h.alpha_top, mul_one] using h.alpha_lower n N hn (le_refl N)
  calc
    scaleLoss N n ^ 2 * alpha n
        ≤ scaleLoss N n ^ 2 * (Cg * (fineBase ^ (28 * (N - n)))⁻¹) :=
      mul_le_mul_of_nonneg_left ha (sq_nonneg _)
    _ = Cg * fineBase ^ 6 *
        (fineBase ^ (6 * (N - n)) * (fineBase ^ (28 * (N - n)))⁻¹) := by
      rw [scaleLoss_sq_eq]
      ring
    _ ≤ Cg * 2 * (fineBase ^ (22 * (N - n)))⁻¹ := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left fineBase_pow_six_le hCg)
        (fineBase_pow_mul_inv_le (by omega))
        (by positivity) (by positivity)
    _ = 2 * Cg * (fineBase ^ (22 * (N - n)))⁻¹ := by ring

theorem gamma_le_alpha (h : ScaleRatios N Cg alpha gamma) {n : ℕ} (hn : n ≤ N) :
    gamma n ≤ Cg ^ 2 * alpha n := by
  have hq : 0 < fineBase := fineBase_pos
  have hCg : 0 ≤ Cg := le_trans zero_le_one h.one_le
  have ha : 0 < alpha n := h.alpha_pos n hn
  have hg : gamma n ≤ Cg * (fineBase ^ (225 * (N - n)))⁻¹ := by
    simpa only [h.gamma_top, mul_one] using h.gamma_lower n N hn (le_refl N)
  have hu : 1 ≤ Cg * fineBase ^ (201 * (N - n)) * alpha n := by
    simpa only [h.alpha_top] using h.alpha_upper n N hn (le_refl N)
  have hp : fineBase ^ (201 * (N - n)) ≤ fineBase ^ (225 * (N - n)) :=
    fineBase_pow_mono (by omega)
  have hi : (fineBase ^ (225 * (N - n)))⁻¹ ≤ Cg * alpha n := by
    rw [inv_eq_one_div, div_le_iff₀ (pow_pos hq _)]
    calc
      (1 : ℝ) ≤ Cg * fineBase ^ (201 * (N - n)) * alpha n := hu
      _ = (Cg * alpha n) * fineBase ^ (201 * (N - n)) := by ring
      _ ≤ (Cg * alpha n) * fineBase ^ (225 * (N - n)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
  calc
    gamma n ≤ Cg * (fineBase ^ (225 * (N - n)))⁻¹ := hg
    _ ≤ Cg * (Cg * alpha n) := mul_le_mul_of_nonneg_left hi hCg
    _ = Cg ^ 2 * alpha n := by ring

theorem scaleLoss_sq_mul_gamma_sq_le (h : ScaleRatios N Cg alpha gamma) {n : ℕ} (hn : n ≤ N) :
    scaleLoss N n ^ 2 * gamma n ^ 2 ≤ 2 * Cg ^ 2 * (fineBase ^ (444 * (N - n)))⁻¹ := by
  have hq : 0 < fineBase := fineBase_pos
  have hCg : 0 ≤ Cg := le_trans zero_le_one h.one_le
  have hg : gamma n ≤ Cg * (fineBase ^ (225 * (N - n)))⁻¹ := by
    simpa only [h.gamma_top, mul_one] using h.gamma_lower n N hn (le_refl N)
  have hg2 : gamma n ^ 2 ≤ Cg ^ 2 * (fineBase ^ (450 * (N - n)))⁻¹ := by
    calc
      gamma n ^ 2 ≤ (Cg * (fineBase ^ (225 * (N - n)))⁻¹) ^ 2 := by
        simpa only [pow_two] using
          (mul_le_mul hg hg (h.gamma_pos n hn).le (by positivity))
      _ = Cg ^ 2 * (fineBase ^ (450 * (N - n)))⁻¹ := by
        have hp : fineBase ^ (450 * (N - n)) =
            (fineBase ^ (225 * (N - n))) ^ 2 := by
          rw [← pow_mul]
          congr 1
          omega
        rw [hp]
        simp only [mul_pow, inv_pow]
  calc
    scaleLoss N n ^ 2 * gamma n ^ 2
        ≤ scaleLoss N n ^ 2 * (Cg ^ 2 * (fineBase ^ (450 * (N - n)))⁻¹) :=
      mul_le_mul_of_nonneg_left hg2 (sq_nonneg _)
    _ = Cg ^ 2 * fineBase ^ 6 *
        (fineBase ^ (6 * (N - n)) * (fineBase ^ (450 * (N - n)))⁻¹) := by
      rw [scaleLoss_sq_eq]
      ring
    _ ≤ Cg ^ 2 * 2 * (fineBase ^ (444 * (N - n)))⁻¹ := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left fineBase_pow_six_le (sq_nonneg Cg))
        (fineBase_pow_mul_inv_le (by omega))
        (by positivity) (by positivity)
    _ = 2 * Cg ^ 2 * (fineBase ^ (444 * (N - n)))⁻¹ := by ring

private theorem inv_le_mul_inv_of_le {u v B : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hh : v ≤ B * u) :
    u⁻¹ ≤ B * v⁻¹ := by
  have hh' : (1 : ℝ) / u ≤ B / v :=
    (div_le_div_iff₀ hu hv).2 (by simpa only [one_mul] using hh)
  simpa only [div_eq_mul_inv, one_mul] using hh'

private theorem inv_le_mul_inv_mul_inv {u v w B : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hh : v * w ≤ B * u) :
    u⁻¹ ≤ B * (v⁻¹ * w⁻¹) := by
  calc
    u⁻¹ ≤ B * (v * w)⁻¹ :=
      inv_le_mul_inv_of_le hu (mul_pos hv hw) hh
    _ = B * (v⁻¹ * w⁻¹) := by
      field_simp [ne_of_gt hv, ne_of_gt hw] <;> ring

private theorem spin_denominator_bounds {L x g C : ℝ}
    (hL : 1 ≤ L) (hx : 0 < x) (hg : 0 < g) (hC : 1 ≤ C)
    (hax : L ^ 2 * x ≤ 2 * C) (hga : g ≤ C ^ 2 * x) :
    1 ≤ 4 * C ^ 6 ∧
      L * x ≤ 4 * C ^ 6 ∧
      L ^ 2 * x ≤ 4 * C ^ 6 ∧
      L ^ 2 * g ^ 2 ≤ (4 * C ^ 6) * x ∧
      L ^ 4 * g ^ 2 ≤ 4 * C ^ 6 := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  have hC6 : 1 ≤ C ^ 6 := by
    simpa only [pow_zero] using
      (pow_le_pow_right₀ hC (by norm_num : (0 : ℕ) ≤ 6))
  have hC16 : C ≤ C ^ 6 := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ hC (by norm_num : (1 : ℕ) ≤ 6))
  have hC56 : C ^ 5 ≤ C ^ 6 :=
    pow_le_pow_right₀ hC (by norm_num)
  have hB : 1 ≤ 4 * C ^ 6 := by linarith
  have hC2B : 2 * C ≤ 4 * C ^ 6 := by linarith
  have hC5B : 2 * C ^ 5 ≤ 4 * C ^ 6 := by linarith
  have hLsq : L ≤ L ^ 2 := by
    simpa only [pow_two, mul_one] using
      (mul_le_mul_of_nonneg_left hL hL0)
  have hLx : L * x ≤ 4 * C ^ 6 := by
    calc
      L * x ≤ L ^ 2 * x := mul_le_mul_of_nonneg_right hLsq hx.le
      _ ≤ 2 * C := hax
      _ ≤ 4 * C ^ 6 := hC2B
  have hL2x : L ^ 2 * x ≤ 4 * C ^ 6 :=
    le_trans hax hC2B
  have hg2 : g ^ 2 ≤ C ^ 4 * x ^ 2 := by
    calc
      g ^ 2 ≤ (C ^ 2 * x) ^ 2 := by
        simpa only [pow_two] using
          (mul_le_mul hga hga hg.le (by positivity))
      _ = C ^ 4 * x ^ 2 := by ring
  have hL2g2 : L ^ 2 * g ^ 2 ≤ (4 * C ^ 6) * x := by
    calc
      L ^ 2 * g ^ 2 ≤ L ^ 2 * (C ^ 4 * x ^ 2) :=
        mul_le_mul_of_nonneg_left hg2 (sq_nonneg _)
      _ = (C ^ 4 * x) * (L ^ 2 * x) := by ring
      _ ≤ (C ^ 4 * x) * (2 * C) :=
        mul_le_mul_of_nonneg_left hax (by positivity)
      _ = (2 * C ^ 5) * x := by ring
      _ ≤ (4 * C ^ 6) * x :=
        mul_le_mul_of_nonneg_right hC5B hx.le
  have hax2 : (L ^ 2 * x) ^ 2 ≤ (2 * C) ^ 2 := by
    simpa only [pow_two] using
      (mul_le_mul hax hax (by positivity) (by positivity))
  have hL4g2 : L ^ 4 * g ^ 2 ≤ 4 * C ^ 6 := by
    calc
      L ^ 4 * g ^ 2 ≤ L ^ 4 * (C ^ 4 * x ^ 2) :=
        mul_le_mul_of_nonneg_left hg2 (by positivity)
      _ = C ^ 4 * (L ^ 2 * x) ^ 2 := by ring
      _ ≤ C ^ 4 * (2 * C) ^ 2 :=
        mul_le_mul_of_nonneg_left hax2 (by positivity)
      _ = 4 * C ^ 6 := by ring
  exact ⟨hB, hLx, hL2x, hL2g2, hL4g2⟩

private theorem spinFactor_weight_bounds (h : ScaleRatios N Cg alpha gamma)
    {n : ℕ} (hn : n ≤ N) :
    1 ≤ 4 * Cg ^ 6 ∧
      (∀ s t, spinFactor' N alpha gamma n (s + t) ≤
        (4 * Cg ^ 6) * (spinFactor N alpha gamma n s * spinFactor N alpha gamma n t)) ∧
      ∀ s, spinFactor N alpha gamma n s ≤
        (4 * Cg ^ 6) * spinFactor' N alpha gamma n s := by
  let L : ℝ := scaleLoss N n
  let x : ℝ := alpha n
  let g : ℝ := gamma n
  let B : ℝ := 4 * Cg ^ 6
  have hL : 1 ≤ L := one_le_scaleLoss N n
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hx : 0 < x := h.alpha_pos n hn
  have hg : 0 < g := h.gamma_pos n hn
  have hCg0 : 0 ≤ Cg := le_trans zero_le_one h.one_le
  have hinv : (fineBase ^ (22 * (N - n)))⁻¹ ≤ 1 := by
    simpa only [pow_zero, one_mul, inv_one] using
      (fineBase_pow_mul_inv_le
        (a := 0) (b := 22 * (N - n)) (c := 0) (by omega))
  have hax : L ^ 2 * x ≤ 2 * Cg := by
    calc
      L ^ 2 * x ≤ 2 * Cg * (fineBase ^ (22 * (N - n)))⁻¹ :=
        scaleLoss_sq_mul_alpha_le h hn
      _ ≤ 2 * Cg * 1 :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 2 * Cg := mul_one _
  have hga : g ≤ Cg ^ 2 * x := gamma_le_alpha h hn
  obtain ⟨hB, hLx, hL2x, hL2g2, hL4g2⟩ :=
    spin_denominator_bounds hL hx hg h.one_le hax hga
  change 1 ≤ B at hB
  change L * x ≤ B at hLx
  change L ^ 2 * x ≤ B at hL2x
  change L ^ 2 * g ^ 2 ≤ B * x at hL2g2
  change L ^ 4 * g ^ 2 ≤ B at hL4g2
  have hscale (u : ℝ) (hu : 0 ≤ u) : u ≤ B * u := by
    calc
      u = 1 * u := (one_mul u).symm
      _ ≤ B * u := mul_le_mul_of_nonneg_right hB hu
  have hsf (s : ℕ) :
      spinFactor N alpha gamma n s =
        if s = 0 then (L * x)⁻¹
        else if Odd s then (L * g)⁻¹
        else (L ^ 3 * g ^ 2)⁻¹ := rfl
  have hsf' (s : ℕ) :
      spinFactor' N alpha gamma n s =
        if s = 0 then (L ^ 2 * x ^ 2)⁻¹
        else if Odd s then (L ^ 2 * (x * g))⁻¹
        else (L ^ 2 * g ^ 2)⁻¹ := rfl
  refine ⟨hB, ?_, ?_⟩
  · intro s t
    change spinFactor' N alpha gamma n (s + t) ≤
      B * (spinFactor N alpha gamma n s * spinFactor N alpha gamma n t)
    have hzero (t : ℕ) :
        spinFactor' N alpha gamma n (0 + t) ≤
          B * (spinFactor N alpha gamma n 0 * spinFactor N alpha gamma n t) := by
      by_cases ht0 : t = 0
      · subst t
        simp only [hsf, hsf', Nat.zero_add, if_pos rfl]
        apply inv_le_mul_inv_mul_inv (by positivity) (by positivity) (by positivity)
        nlinarith only [hscale (L ^ 2 * x ^ 2) (by positivity)]
      · by_cases hto : Odd t
        · simp only [hsf, hsf', Nat.zero_add, if_neg ht0, if_pos rfl, if_pos hto]
          apply inv_le_mul_inv_mul_inv (by positivity) (by positivity) (by positivity)
          nlinarith only [hscale (L ^ 2 * (x * g)) (by positivity)]
        · simp only [hsf, hsf', Nat.zero_add, if_neg ht0, if_pos rfl, if_neg hto]
          apply inv_le_mul_inv_mul_inv (by positivity) (by positivity) (by positivity)
          have hh := mul_le_mul_of_nonneg_right hL2x
            (show 0 ≤ L ^ 2 * g ^ 2 by positivity)
          nlinarith only [hh]
    by_cases hs0 : s = 0
    · subst s
      exact hzero t
    by_cases ht0 : t = 0
    · subst t
      simpa only [Nat.add_zero, Nat.zero_add, mul_comm] using hzero s
    have hsum0 : s + t ≠ 0 := by omega
    by_cases hso : Odd s
    · by_cases hto : Odd t
      · have hadd : ¬ Odd (s + t) := by
          rintro ⟨c, hc⟩
          rcases hso with ⟨a, ha⟩
          rcases hto with ⟨b, hb⟩
          omega
        simp only [hsf, hsf', if_neg hsum0, if_neg hs0, if_neg ht0,
          if_pos hso, if_pos hto, if_neg hadd]
        apply inv_le_mul_inv_mul_inv (by positivity) (by positivity) (by positivity)
        nlinarith only [hscale (L ^ 2 * g ^ 2) (by positivity)]
      · have hadd : Odd (s + t) := by
          rcases hso with ⟨a, ha⟩
          rcases Nat.not_odd_iff_even.mp hto with ⟨b, hb⟩
          refine ⟨a + b, ?_⟩
          omega
        simp only [hsf, hsf', if_neg hsum0, if_neg hs0, if_neg ht0,
          if_pos hso, if_neg hto, if_pos hadd]
        apply inv_le_mul_inv_mul_inv (by positivity) (by positivity) (by positivity)
        have hh := mul_le_mul_of_nonneg_right hL2g2
          (show 0 ≤ L ^ 2 * g by positivity)
        nlinarith only [hh]
    · by_cases hto : Odd t
      · have hadd : Odd (s + t) := by
          rcases Nat.not_odd_iff_even.mp hso with ⟨a, ha⟩
          rcases hto with ⟨b, hb⟩
          refine ⟨a + b, ?_⟩
          omega
        simp only [hsf, hsf', if_neg hsum0, if_neg hs0, if_neg ht0,
          if_neg hso, if_pos hto, if_pos hadd]
        apply inv_le_mul_inv_mul_inv (by positivity) (by positivity) (by positivity)
        have hh := mul_le_mul_of_nonneg_right hL2g2
          (show 0 ≤ L ^ 2 * g by positivity)
        nlinarith only [hh]
      · have hadd : ¬ Odd (s + t) := by
          rintro ⟨c, hc⟩
          rcases Nat.not_odd_iff_even.mp hso with ⟨a, ha⟩
          rcases Nat.not_odd_iff_even.mp hto with ⟨b, hb⟩
          omega
        simp only [hsf, hsf', if_neg hsum0, if_neg hs0, if_neg ht0,
          if_neg hso, if_neg hto, if_neg hadd]
        apply inv_le_mul_inv_mul_inv (by positivity) (by positivity) (by positivity)
        have hh := mul_le_mul_of_nonneg_right hL4g2
          (show 0 ≤ L ^ 2 * g ^ 2 by positivity)
        nlinarith only [hh]
  · intro s
    change spinFactor N alpha gamma n s ≤ B * spinFactor' N alpha gamma n s
    by_cases hs0 : s = 0
    · subst s
      simp only [hsf, hsf', if_pos rfl]
      apply inv_le_mul_inv_of_le (by positivity) (by positivity)
      have hh := mul_le_mul_of_nonneg_right hLx
        (show 0 ≤ L * x by positivity)
      nlinarith only [hh]
    · by_cases hso : Odd s
      · simp only [hsf, hsf', if_neg hs0, if_pos hso]
        apply inv_le_mul_inv_of_le (by positivity) (by positivity)
        have hh := mul_le_mul_of_nonneg_right hLx
          (show 0 ≤ L * g by positivity)
        nlinarith only [hh]
      · simp only [hsf, hsf', if_neg hs0, if_neg hso]
        apply inv_le_mul_inv_of_le (by positivity) (by positivity)
        have hBL : 1 ≤ B * L := by
          calc
            1 = 1 * 1 := by norm_num
            _ ≤ B * L :=
              mul_le_mul hB hL zero_le_one (le_trans zero_le_one hB)
        have hh := mul_le_mul_of_nonneg_right hBL
          (show 0 ≤ L ^ 2 * g ^ 2 by positivity)
        nlinarith only [hh]

theorem twoWeight_scaleWeight (h : ScaleRatios N Cg alpha gamma) (D P : Finset A) (ν : ℕ)
    (R : ℕ → A → ℝ) {n : ℕ} (hn : n ≤ N) (hR : ∀ a, 0 ≤ R n a) :
    SetSeries.TwoWeight (scaleWeight N alpha gamma D P ν R n) (scaleWeight' N alpha gamma D P ν R n)
      (4 * Cg ^ 6) := by
  obtain ⟨hB, hspinmul, hspinle⟩ := spinFactor_weight_bounds h hn
  have hL : 0 < scaleLoss N n := scaleLoss_pos N n
  have hx : 0 < alpha n := h.alpha_pos n hn
  have hg : 0 < gamma n := h.gamma_pos n hn
  have hsf : ∀ s, 0 ≤ spinFactor N alpha gamma n s := by
    intro s
    unfold spinFactor
    split_ifs <;> positivity
  have hsf' : ∀ s, 0 ≤ spinFactor' N alpha gamma n s := by
    intro s
    unfold spinFactor'
    split_ifs <;> positivity
  have hprod : ∀ S : Finset A, 0 ≤ ∏ a ∈ S, R n a := by
    intro S
    exact Finset.prod_nonneg (fun a _ => hR a)
  refine ⟨hB, ?_, ?_, ?_, ?_⟩
  · intro S
    unfold scaleWeight
    exact mul_nonneg
      (mul_nonneg (hsf _) (markFactor_pos _ _).le) (hprod S)
  · intro S
    unfold scaleWeight'
    exact mul_nonneg
      (mul_nonneg (hsf' _) (markFactor_pos _ _).le) (hprod S)
  · intro S T _hS _hT hST
    have hcard (Q : Finset A) :
        ((S ∪ T) ∩ Q).card = (S ∩ Q).card + (T ∩ Q).card := by
      have heq : (S ∪ T) ∩ Q = (S ∩ Q) ∪ (T ∩ Q) := by
        ext a
        simp only [Finset.mem_inter, Finset.mem_union]
        tauto
      have hdisj : Disjoint (S ∩ Q) (T ∩ Q) :=
        hST.mono Finset.inter_subset_left Finset.inter_subset_left
      rw [heq, Finset.card_union_of_disjoint hdisj]
    unfold scaleWeight scaleWeight'
    rw [hcard D, hcard P, Finset.prod_union hST]
    calc
      _ ≤
          ((4 * Cg ^ 6) *
            (spinFactor N alpha gamma n (S ∩ D).card *
              spinFactor N alpha gamma n (T ∩ D).card)) *
          (markFactor (n - ν) (S ∩ P).card *
            markFactor (n - ν) (T ∩ P).card) *
          ((∏ a ∈ S, R n a) * (∏ a ∈ T, R n a)) := by
        apply mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hprod S) (hprod T))
        exact mul_le_mul
          (hspinmul _ _)
          (markFactor_add_le _ _ _)
          (markFactor_pos _ _).le
          (mul_nonneg (le_trans zero_le_one hB) (mul_nonneg (hsf _) (hsf _)))
      _ = _ := by ring
  · intro S _hS
    unfold scaleWeight scaleWeight'
    calc
      _ ≤
          ((4 * Cg ^ 6) * spinFactor' N alpha gamma n (S ∩ D).card) *
          markFactor (n - ν) (S ∩ P).card * (∏ a ∈ S, R n a) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hspinle _) (markFactor_pos _ _).le)
          (hprod S)
      _ = _ := by ring

theorem scaleWeight_succ_le (h : ScaleRatios N Cg alpha gamma) (D P : Finset A) (ν : ℕ)
    (R : ℕ → A → ℝ) {n : ℕ} (hn : n + 1 ≤ N) (hR : ∀ a, 0 ≤ R (n + 1) a)
    (hmono : ∀ a, R (n + 1) a ≤ R n a) (S : Finset A) :
    scaleWeight N alpha gamma D P ν R (n + 1) S
      ≤ 32 * Cg ^ 2 * scaleWeight N alpha gamma D P ν R n S := by
  have hn0 : n ≤ N := by omega
  have hq : 0 < fineBase := fineBase_pos
  have hCg0 : 0 ≤ Cg := le_trans zero_le_one h.one_le
  have hCg2 : Cg ≤ Cg ^ 2 := by
    simpa only [pow_two, mul_one] using
      (mul_le_mul_of_nonneg_left h.one_le hCg0)
  have ha0 : 0 < alpha n := h.alpha_pos n hn0
  have ha1 : 0 < alpha (n + 1) := h.alpha_pos (n + 1) hn
  have hg0 : 0 < gamma n := h.gamma_pos n hn0
  have hg1 : 0 < gamma (n + 1) := h.gamma_pos (n + 1) hn
  have hL0 : 0 < scaleLoss N n := scaleLoss_pos N n
  have hL1 : 0 < scaleLoss N (n + 1) := scaleLoss_pos N (n + 1)
  have hL : scaleLoss N n = fineBase ^ 3 * scaleLoss N (n + 1) := by
    unfold scaleLoss
    rw [← pow_add]
    congr 1
    omega
  have hdiff : n + 1 - n = 1 := by omega
  have halower : alpha n ≤ Cg * (fineBase ^ 28)⁻¹ * alpha (n + 1) := by
    simpa only [hdiff, Nat.mul_one] using
      h.alpha_lower n (n + 1) (by omega) hn
  have hglower : gamma n ≤ Cg * (fineBase ^ 225)⁻¹ * gamma (n + 1) := by
    simpa only [hdiff, Nat.mul_one] using
      h.gamma_lower n (n + 1) (by omega) hn
  have hascaled : fineBase ^ 3 * alpha n ≤ Cg * alpha (n + 1) :=
    fineBase_pow_mul_le_of_decay (by norm_num : (3 : ℕ) ≤ 28)
      hCg0 ha1.le halower
  have hgscaled6 : fineBase ^ 6 * gamma n ≤ Cg * gamma (n + 1) :=
    fineBase_pow_mul_le_of_decay (by norm_num : (6 : ℕ) ≤ 225)
      hCg0 hg1.le hglower
  have hgscaled3 : fineBase ^ 3 * gamma n ≤ Cg * gamma (n + 1) := by
    calc
      fineBase ^ 3 * gamma n ≤ fineBase ^ 6 * gamma n :=
        mul_le_mul_of_nonneg_right (fineBase_pow_mono (by norm_num)) hg0.le
      _ ≤ Cg * gamma (n + 1) := hgscaled6
  have hgscaled_sq :
      fineBase ^ 9 * gamma n ^ 2 ≤ Cg ^ 2 * gamma (n + 1) ^ 2 := by
    calc
      fineBase ^ 9 * gamma n ^ 2 ≤ fineBase ^ 12 * gamma n ^ 2 :=
        mul_le_mul_of_nonneg_right (fineBase_pow_mono (by norm_num)) (sq_nonneg _)
      _ = (fineBase ^ 6 * gamma n) ^ 2 := by ring
      _ ≤ (Cg * gamma (n + 1)) ^ 2 := by
        simpa only [pow_two] using
          (mul_le_mul hgscaled6 hgscaled6 (by positivity) (by positivity))
      _ = Cg ^ 2 * gamma (n + 1) ^ 2 := by ring
  have hden (u v : ℝ) (hv : 0 ≤ v)
      (huv : fineBase ^ 3 * u ≤ Cg * v) :
      scaleLoss N n * u ≤ Cg ^ 2 * (scaleLoss N (n + 1) * v) := by
    calc
      scaleLoss N n * u = scaleLoss N (n + 1) * (fineBase ^ 3 * u) := by
        rw [hL]
        ring
      _ ≤ scaleLoss N (n + 1) * (Cg * v) :=
        mul_le_mul_of_nonneg_left huv hL1.le
      _ = Cg * (scaleLoss N (n + 1) * v) := by ring
      _ ≤ Cg ^ 2 * (scaleLoss N (n + 1) * v) :=
        mul_le_mul_of_nonneg_right hCg2 (mul_nonneg hL1.le hv)
  have hdena := hden (alpha n) (alpha (n + 1)) ha1.le hascaled
  have hdeng := hden (gamma n) (gamma (n + 1)) hg1.le hgscaled3
  have hdene :
      scaleLoss N n ^ 3 * gamma n ^ 2 ≤
        Cg ^ 2 * (scaleLoss N (n + 1) ^ 3 * gamma (n + 1) ^ 2) := by
    calc
      scaleLoss N n ^ 3 * gamma n ^ 2 =
          scaleLoss N (n + 1) ^ 3 * (fineBase ^ 9 * gamma n ^ 2) := by
        rw [hL]
        ring
      _ ≤ scaleLoss N (n + 1) ^ 3 * (Cg ^ 2 * gamma (n + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hgscaled_sq (by positivity)
      _ = Cg ^ 2 * (scaleLoss N (n + 1) ^ 3 * gamma (n + 1) ^ 2) := by ring
  have hspin (s : ℕ) :
      spinFactor N alpha gamma (n + 1) s ≤ Cg ^ 2 * spinFactor N alpha gamma n s := by
    by_cases hs : s = 0
    · simp only [spinFactor, if_pos hs]
      exact inv_le_mul_inv_of_le (by positivity) (by positivity) hdena
    · by_cases ho : Odd s
      · simp only [spinFactor, if_neg hs, if_pos ho]
        exact inv_le_mul_inv_of_le (by positivity) (by positivity) hdeng
      · simp only [spinFactor, if_neg hs, if_neg ho]
        exact inv_le_mul_inv_of_le (by positivity) (by positivity) hdene
  have hmark (p : ℕ) :
      markFactor (n + 1 - ν) p ≤ 32 * markFactor (n - ν) p := by
    have hpow : fineBase ^ (310 * ((n + 1 - ν) - (n - ν))) ≤ (32 : ℝ) := by
      calc
        fineBase ^ (310 * ((n + 1 - ν) - (n - ν))) ≤ fineBase ^ 400 :=
          fineBase_pow_mono (by omega)
        _ = 16 := by
          rw [show (400 : ℕ) = 100 * 4 by norm_num, pow_mul, fineBase_pow_hundred]
          norm_num
        _ ≤ 32 := by norm_num
    calc
      markFactor (n + 1 - ν) p ≤
          fineBase ^ (310 * ((n + 1 - ν) - (n - ν))) * markFactor (n - ν) p :=
        markFactor_le_mul (by omega) p
      _ ≤ 32 * markFactor (n - ν) p :=
        mul_le_mul_of_nonneg_right hpow (markFactor_pos _ _).le
  have hprod (T : Finset A) :
      (∏ a ∈ T, R (n + 1) a) ≤ ∏ a ∈ T, R n a := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      simp only [Finset.prod_insert ha]
      exact mul_le_mul (hmono a) ih
        (Finset.prod_nonneg (fun b _ => hR b))
        (le_trans (hR a) (hmono a))
  have hsf0 (s : ℕ) : 0 ≤ spinFactor N alpha gamma n s := by
    unfold spinFactor
    split_ifs <;> positivity
  unfold scaleWeight
  calc
    _ ≤
        (Cg ^ 2 * spinFactor N alpha gamma n (S ∩ D).card) *
        (32 * markFactor (n - ν) (S ∩ P).card) * (∏ a ∈ S, R n a) := by
      have hcoeff :
          spinFactor N alpha gamma (n + 1) (S ∩ D).card *
              markFactor (n + 1 - ν) (S ∩ P).card ≤
            (Cg ^ 2 * spinFactor N alpha gamma n (S ∩ D).card) *
              (32 * markFactor (n - ν) (S ∩ P).card) :=
        mul_le_mul (hspin _) (hmark _) (markFactor_pos _ _).le
          (mul_nonneg (sq_nonneg Cg) (hsf0 _))
      exact mul_le_mul hcoeff (hprod S)
        (Finset.prod_nonneg (fun a _ => hR a))
        (mul_nonneg
          (mul_nonneg (sq_nonneg Cg) (hsf0 _))
          (mul_nonneg (by norm_num) (markFactor_pos _ _).le))
    _ = _ := by ring

/-- The contraction factor `κ` of a conditional mean, together with the gain `θ` of the radius of one
atom, beats the change of the weights from the scale `i` to the scale `n`. -/
theorem contraction_weight (h : ScaleRatios N Cg alpha gamma) (D P : Finset A) (ν : ℕ)
    (R : ℕ → A → ℝ) {i n : ℕ} (hin : i < n) (hn : n ≤ N) {C₅ κ θ ζ : ℝ} (hC : 0 ≤ C₅)
    (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hR : ∀ a, 0 ≤ R n a) (hmono : ∀ a, R n a ≤ R i a)
    {S : Finset A} {a : A} (ha : a ∈ S) (hgain : R n a ≤ θ * R i a)
    (heven : Even (S ∩ D).card →
      θ * κ * alpha i ≤ C₅ * scaleLoss N n * ((8 : ℝ) ^ (n - i))⁻¹ * alpha n)
    (hodd : Odd (S ∩ D).card →
      θ * κ * gamma i ≤ C₅ * scaleLoss N n * ((8 : ℝ) ^ (n - i))⁻¹ * gamma n)
    (hmark : markFactor (n - ν) (S ∩ P).card ≤ ζ * markFactor (i - ν) (S ∩ P).card) :
    κ * scaleWeight N alpha gamma D P ν R n S
      ≤ 2 * Cg ^ 3 * C₅ * ((8 : ℝ) ^ (n - i))⁻¹ * (fineBase ^ (22 * (n - i)))⁻¹ * ζ
        * scaleWeight' N alpha gamma D P ν R i S := by
  have hi : i ≤ N := by omega
  have hq : 0 < fineBase := fineBase_pos
  have hCg0 : 0 ≤ Cg := le_trans zero_le_one h.one_le
  have hCg3 : Cg ≤ Cg ^ 3 := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ h.one_le (by norm_num : (1 : ℕ) ≤ 3))
  have hai : 0 < alpha i := h.alpha_pos i hi
  have han : 0 < alpha n := h.alpha_pos n hn
  have hgi : 0 < gamma i := h.gamma_pos i hi
  have hgn : 0 < gamma n := h.gamma_pos n hn
  have hLi0 : 0 < scaleLoss N i := scaleLoss_pos N i
  have hLn0 : 0 < scaleLoss N n := scaleLoss_pos N n
  let l : ℕ := n - i
  let Li : ℝ := scaleLoss N i
  let Ln : ℝ := scaleLoss N n
  let d : ℝ := (fineBase ^ (22 * l))⁻¹
  let K : ℝ := C₅ * ((8 : ℝ) ^ l)⁻¹
  let B : ℝ := 2 * Cg ^ 3 * C₅ * ((8 : ℝ) ^ l)⁻¹ * d
  let s : ℕ := (S ∩ D).card
  have hLi : 0 < Li := hLi0
  have hLn : 0 < Ln := hLn0
  have hd : 0 ≤ d := by
    dsimp only [d]
    positivity
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  have hB : 0 ≤ B := by
    dsimp only [B]
    positivity
  have hLoss : Li = fineBase ^ (3 * l) * Ln := by
    dsimp only [Li, Ln, scaleLoss, l]
    rw [← pow_add]
    congr 1
    omega
  have hinv : (fineBase ^ (22 * (N - i)))⁻¹ ≤ d := by
    simpa only [pow_zero, one_mul] using
      (fineBase_pow_mul_inv_le
        (a := 0) (b := 22 * (N - i)) (c := 22 * l)
        (by dsimp only [l]; omega))
  have hax : Li ^ 2 * alpha i ≤ 2 * Cg ^ 3 * d := by
    calc
      Li ^ 2 * alpha i ≤
          2 * Cg * (fineBase ^ (22 * (N - i)))⁻¹ :=
        scaleLoss_sq_mul_alpha_le h hi
      _ ≤ 2 * Cg * d :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ 2 * Cg ^ 3 * d :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hCg3 (by norm_num : (0 : ℝ) ≤ 2)) hd
  have hau : alpha n ≤ Cg * fineBase ^ (201 * l) * alpha i :=
    h.alpha_upper i n hin.le hn
  have hgl : gamma i ≤ Cg * (fineBase ^ (225 * l))⁻¹ * gamma n :=
    h.gamma_lower i n hin.le hn
  have hgi2 :
      gamma i ^ 2 ≤ Cg ^ 2 * (fineBase ^ (450 * l))⁻¹ * gamma n ^ 2 := by
    calc
      gamma i ^ 2 ≤
          (Cg * (fineBase ^ (225 * l))⁻¹ * gamma n) ^ 2 := by
        simpa only [pow_two] using
          (mul_le_mul hgl hgl hgi.le (by positivity))
      _ = Cg ^ 2 * (fineBase ^ (450 * l))⁻¹ * gamma n ^ 2 := by
        have hp : fineBase ^ (450 * l) = (fineBase ^ (225 * l)) ^ 2 := by
          rw [← pow_mul]
          congr 1
          omega
        rw [hp]
        simp only [mul_pow, inv_pow]
  have hexp :
      (fineBase ^ (3 * l)) ^ 2 * fineBase ^ (201 * l) =
        fineBase ^ (207 * l) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hdecay :
      fineBase ^ (207 * l) * (fineBase ^ (450 * l))⁻¹ ≤ d :=
    fineBase_pow_mul_inv_le (by omega)
  have hratio :
      Li ^ 2 * gamma i ^ 2 * alpha n ≤
        (2 * Cg ^ 3 * d) * (alpha i * Ln ^ 2 * gamma n ^ 2) := by
    calc
      Li ^ 2 * gamma i ^ 2 * alpha n ≤
          (Li ^ 2 * (Cg ^ 2 * (fineBase ^ (450 * l))⁻¹ * gamma n ^ 2)) *
            (Cg * fineBase ^ (201 * l) * alpha i) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hgi2 (sq_nonneg Li))
          hau han.le (by positivity)
      _ = (Cg ^ 3 * alpha i * Ln ^ 2 * gamma n ^ 2) *
          (fineBase ^ (207 * l) * (fineBase ^ (450 * l))⁻¹) := by
        rw [hLoss, mul_pow, ← hexp]
        ring
      _ ≤ (Cg ^ 3 * alpha i * Ln ^ 2 * gamma n ^ 2) * d :=
        mul_le_mul_of_nonneg_left hdecay (by positivity)
      _ ≤ (Cg ^ 3 * alpha i * Ln ^ 2 * gamma n ^ 2) * (2 * d) :=
        mul_le_mul_of_nonneg_left (by linarith only [hd]) (by positivity)
      _ = (2 * Cg ^ 3 * d) * (alpha i * Ln ^ 2 * gamma n ^ 2) := by ring
  have he (hs : Even s) :
      θ * κ * alpha i ≤ K * Ln * alpha n := by
    calc
      θ * κ * alpha i ≤ C₅ * Ln * ((8 : ℝ) ^ l)⁻¹ * alpha n :=
        heven hs
      _ = K * Ln * alpha n := by
        dsimp only [K]
        ring
  have ho (hs : Odd s) :
      θ * κ * gamma i ≤ K * Ln * gamma n := by
    calc
      θ * κ * gamma i ≤ C₅ * Ln * ((8 : ℝ) ^ l)⁻¹ * gamma n :=
        hodd hs
      _ = K * Ln * gamma n := by
        dsimp only [K]
        ring
  have hfinish {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
      (hh : (θ * κ) * v ≤ B * u) :
      (θ * κ) * u⁻¹ ≤ B * v⁻¹ := by
    simpa only [div_eq_mul_inv] using
      (div_le_div_iff₀ hu hv).2 hh
  have hspin :
      θ * κ * spinFactor N alpha gamma n s ≤
        B * spinFactor' N alpha gamma i s := by
    by_cases hs0 : s = 0
    · have hse : Even s := by
        rw [hs0]
        exact ⟨0, by norm_num⟩
      simp only [spinFactor, spinFactor', if_pos hs0]
      change (θ * κ) * (Ln * alpha n)⁻¹ ≤ B * (Li ^ 2 * alpha i ^ 2)⁻¹
      apply hfinish (by positivity) (by positivity)
      calc
        (θ * κ) * (Li ^ 2 * alpha i ^ 2) =
            (θ * κ * alpha i) * (Li ^ 2 * alpha i) := by ring
        _ ≤ (K * Ln * alpha n) * (2 * Cg ^ 3 * d) :=
          mul_le_mul (he hse) hax (by positivity) (by positivity)
        _ = B * (Ln * alpha n) := by
          dsimp only [B, K]
          ring
    · by_cases hso : Odd s
      · simp only [spinFactor, spinFactor', if_neg hs0, if_pos hso]
        change (θ * κ) * (Ln * gamma n)⁻¹ ≤
          B * (Li ^ 2 * (alpha i * gamma i))⁻¹
        apply hfinish (by positivity) (by positivity)
        calc
          (θ * κ) * (Li ^ 2 * (alpha i * gamma i)) =
              (θ * κ * gamma i) * (Li ^ 2 * alpha i) := by ring
          _ ≤ (K * Ln * gamma n) * (2 * Cg ^ 3 * d) :=
            mul_le_mul (ho hso) hax (by positivity) (by positivity)
          _ = B * (Ln * gamma n) := by
            dsimp only [B, K]
            ring
      · have hse : Even s := Nat.not_odd_iff_even.mp hso
        simp only [spinFactor, spinFactor', if_neg hs0, if_neg hso]
        change (θ * κ) * (Ln ^ 3 * gamma n ^ 2)⁻¹ ≤
          B * (Li ^ 2 * gamma i ^ 2)⁻¹
        apply hfinish (by positivity) (by positivity)
        have hh :
            alpha i * ((θ * κ) * (Li ^ 2 * gamma i ^ 2)) ≤
              alpha i * (B * (Ln ^ 3 * gamma n ^ 2)) := by
          calc
            alpha i * ((θ * κ) * (Li ^ 2 * gamma i ^ 2)) =
                (θ * κ * alpha i) * (Li ^ 2 * gamma i ^ 2) := by ring
            _ ≤ (K * Ln * alpha n) * (Li ^ 2 * gamma i ^ 2) :=
              mul_le_mul_of_nonneg_right (he hse) (by positivity)
            _ = (K * Ln) * (Li ^ 2 * gamma i ^ 2 * alpha n) := by ring
            _ ≤ (K * Ln) *
                ((2 * Cg ^ 3 * d) * (alpha i * Ln ^ 2 * gamma n ^ 2)) :=
              mul_le_mul_of_nonneg_left hratio (by positivity)
            _ = alpha i * (B * (Ln ^ 3 * gamma n ^ 2)) := by
              dsimp only [B, K]
              ring
        apply le_of_not_gt
        intro hbad
        exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_left hbad hai)
  have hRi : ∀ b, 0 ≤ R i b := fun b => le_trans (hR b) (hmono b)
  have hproderase :
      (∏ b ∈ S.erase a, R n b) ≤ ∏ b ∈ S.erase a, R i b :=
    Finset.prod_le_prod₀ (fun b _ => hR b) (fun b _ => hmono b)
  have hprodgain :
      (∏ b ∈ S, R n b) ≤ θ * ∏ b ∈ S, R i b := by
    calc
      (∏ b ∈ S, R n b) = R n a * ∏ b ∈ S.erase a, R n b :=
        (Finset.mul_prod_erase S (fun b => R n b) ha).symm
      _ ≤ (θ * R i a) * ∏ b ∈ S.erase a, R i b :=
        mul_le_mul hgain hproderase
          (Finset.prod_nonneg (fun b _ => hR b))
          (mul_nonneg hθ (hRi a))
      _ = θ * (R i a * ∏ b ∈ S.erase a, R i b) := by ring
      _ = θ * ∏ b ∈ S, R i b := by
        rw [Finset.mul_prod_erase S (fun b => R i b) ha]
  have hζ : 0 ≤ ζ := by
    by_contra hz
    have hneg : ζ * markFactor (i - ν) (S ∩ P).card < 0 :=
      mul_neg_of_neg_of_pos (lt_of_not_ge hz) (markFactor_pos _ _)
    have hpos : 0 < markFactor (n - ν) (S ∩ P).card := markFactor_pos _ _
    linarith
  have hsf : 0 ≤ spinFactor N alpha gamma n s := by
    unfold spinFactor
    split_ifs <;> positivity
  have hsf' : 0 ≤ spinFactor' N alpha gamma i s := by
    unfold spinFactor'
    split_ifs <;> positivity
  change κ * (spinFactor N alpha gamma n s *
      markFactor (n - ν) (S ∩ P).card * (∏ b ∈ S, R n b)) ≤
    B * ζ * (spinFactor' N alpha gamma i s *
      markFactor (i - ν) (S ∩ P).card * (∏ b ∈ S, R i b))
  calc
    κ * (spinFactor N alpha gamma n s *
        markFactor (n - ν) (S ∩ P).card * (∏ b ∈ S, R n b)) =
        (κ * spinFactor N alpha gamma n s * markFactor (n - ν) (S ∩ P).card) *
          (∏ b ∈ S, R n b) := by ring
    _ ≤ (κ * spinFactor N alpha gamma n s * markFactor (n - ν) (S ∩ P).card) *
        (θ * ∏ b ∈ S, R i b) :=
      mul_le_mul_of_nonneg_left hprodgain
        (mul_nonneg (mul_nonneg hκ hsf) (markFactor_pos _ _).le)
    _ = (θ * κ * spinFactor N alpha gamma n s) *
        markFactor (n - ν) (S ∩ P).card * (∏ b ∈ S, R i b) := by ring
    _ ≤ (B * spinFactor' N alpha gamma i s) *
        (ζ * markFactor (i - ν) (S ∩ P).card) * (∏ b ∈ S, R i b) := by
      apply mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg (fun b _ => hRi b))
      exact mul_le_mul hspin hmark (markFactor_pos _ _).le (mul_nonneg hB hsf')
    _ = B * ζ * (spinFactor' N alpha gamma i s *
        markFactor (i - ν) (S ∩ P).card * (∏ b ∈ S, R i b)) := by ring

end Bounds

/-- Finite sums of the geometric series over the scales. -/
theorem sum_fineBase_twelve_le (M : ℕ) :
    ∑ l ∈ Finset.Icc 1 M, (fineBase ^ (12 * l))⁻¹ ≤ (fineBase ^ 12 - 1)⁻¹ := by
  let x : ℝ := fineBase ^ 12
  have hx : 1 < x := by
    apply lt_of_lt_of_le one_lt_fineBase
    simpa only [pow_one] using
      (fineBase_pow_mono (j := 1) (k := 12) (by norm_num))
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  have hx0 : x ≠ 0 := ne_of_gt hxpos
  have hx1 : x - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hx)
  have hsum : ∀ m : ℕ,
      (∑ l ∈ Finset.Icc 1 m, (x ^ l)⁻¹) =
        (1 - (x ^ m)⁻¹) * (x - 1)⁻¹ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
      simp only [pow_succ]
      field_simp [hx0, hx1, pow_ne_zero m hx0] <;> ring
  calc
    (∑ l ∈ Finset.Icc 1 M, (fineBase ^ (12 * l))⁻¹) =
        ∑ l ∈ Finset.Icc 1 M, (x ^ l)⁻¹ := by
      simp only [x, pow_mul]
    _ = (1 - (x ^ M)⁻¹) * (x - 1)⁻¹ := hsum M
    _ ≤ (x - 1)⁻¹ := by
      have hp : 0 ≤ (x ^ M)⁻¹ := by positivity
      have hd : 0 ≤ (x - 1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hx.le)
      nlinarith [mul_nonneg hp hd]
    _ = (fineBase ^ 12 - 1)⁻¹ := rfl

theorem sum_fineBase_le (M : ℕ) :
    ∑ l ∈ Finset.Icc 1 M, (fineBase ^ (134 * l))⁻¹ ≤ (fineBase ^ 12 - 1)⁻¹ := by
  refine le_trans (Finset.sum_le_sum ?_) (sum_fineBase_twelve_le M)
  intro l _hl
  simpa only [pow_zero, one_mul] using
    (fineBase_pow_mul_inv_le (a := 0) (b := 134 * l) (c := 12 * l) (by omega))

end IsingMag
