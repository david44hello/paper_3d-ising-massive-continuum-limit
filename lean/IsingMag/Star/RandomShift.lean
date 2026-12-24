-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Star.Grid
public import IsingMag.Star.Weights

/-!
# The average over the shifts of the grid

The factor `shiftFactor ω N n x ≤ 1` is small if `x` is close to the walls of the scale `n`.  On
average over the shifts the logarithm of the product over all scales stays bounded, so by Jensen the
average of a product over `h` sites is at least `exp (-C h)`.
-/

@[expose] public section

open Finset

namespace IsingMag

/-- The shifts of the grids up to the scale `N`. -/
abbrev Shift (N : ℕ) := Fin 3 → Fin (2 ^ N)

/-- The shift as a site. -/
def Shift.site {N : ℕ} (ω : Shift N) : Site := fun j => (ω j : ℕ)

/-- The factor of a site at the scale `n`. -/
noncomputable def shiftFactor (ω : Site) (N n : ℕ) (x : Site) : ℝ :=
  min 1 (fineBase ^ (N - n + 1) * max 1 (wallDist ω n x : ℝ) / 2 ^ n) ^ 3

/-- The product of the factors of all scales. -/
noncomputable def shiftProduct (ω : Site) (N : ℕ) (x : Site) : ℝ :=
  ∏ n ∈ Finset.range (N + 1), shiftFactor ω N n x

/-- The constant of the logarithmic mean. -/
noncomputable def shiftConstant : ℝ := 90 / (fineBase - 1)

theorem shiftFactor_pos (ω : Site) (N n : ℕ) (x : Site) : 0 < shiftFactor ω N n x := by
  have hq : 0 < fineBase := lt_trans zero_lt_one one_lt_fineBase
  unfold shiftFactor
  apply pow_pos
  apply lt_min
  · norm_num
  · positivity

theorem shiftFactor_le_one (ω : Site) (N n : ℕ) (x : Site) : shiftFactor ω N n x ≤ 1 := by
  have hq : 0 < fineBase := lt_trans zero_lt_one one_lt_fineBase
  have hv :
      0 < fineBase ^ (N - n + 1) * max 1 (wallDist ω n x : ℝ) / (2 : ℝ) ^ n := by
    positivity
  unfold shiftFactor
  exact pow_le_one₀ (lt_min zero_lt_one hv).le (min_le_left _ _)

theorem shiftFactor_le (ω : Site) (N n : ℕ) (x : Site) :
    shiftFactor ω N n x ≤ scaleLoss N n * max 1 (wallDist ω n x : ℝ) ^ 3 / 8 ^ n := by
  have hq : 0 < fineBase := lt_trans zero_lt_one one_lt_fineBase
  let v : ℝ :=
    fineBase ^ (N - n + 1) * max 1 (wallDist ω n x : ℝ) / (2 : ℝ) ^ n
  have hv : 0 < v := by
    dsimp only [v]
    positivity
  have hden : ((2 : ℝ) ^ n) ^ 3 = (8 : ℝ) ^ n := by
    calc
      ((2 : ℝ) ^ n) ^ 3 = ((2 : ℝ) ^ 3) ^ n := by
        simp only [← pow_mul, Nat.mul_comm]
      _ = (8 : ℝ) ^ n := by norm_num
  calc
    shiftFactor ω N n x = min (1 : ℝ) v ^ 3 := rfl
    _ ≤ v ^ 3 :=
      pow_le_pow_left₀ (lt_min zero_lt_one hv).le (min_le_right _ _) 3
    _ = scaleLoss N n * max 1 (wallDist ω n x : ℝ) ^ 3 / 8 ^ n := by
      dsimp only [v, scaleLoss]
      rw [div_pow, mul_pow, hden]
      rw [← pow_mul, Nat.mul_comm (N - n + 1) 3]

theorem shiftProduct_pos (ω : Site) (N : ℕ) (x : Site) : 0 < shiftProduct ω N x := by
  unfold shiftProduct
  exact Finset.prod_pos fun n _ => shiftFactor_pos ω N n x

theorem shiftProduct_le_one (ω : Site) (N : ℕ) (x : Site) : shiftProduct ω N x ≤ 1 := by
  unfold shiftProduct
  have hbound : ∀ s : Finset ℕ, (∏ n ∈ s, shiftFactor ω N n x) ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
    | @insert n s hn ih =>
        rw [Finset.prod_insert hn]
        calc
          shiftFactor ω N n x * (∏ k ∈ s, shiftFactor ω N k x) ≤
              shiftFactor ω N n x * 1 :=
            mul_le_mul_of_nonneg_left ih (shiftFactor_pos ω N n x).le
          _ = shiftFactor ω N n x := mul_one _
          _ ≤ 1 := shiftFactor_le_one ω N n x
  exact hbound _

private theorem sum_shift_eval {A : Type*} [AddCommMonoid A]
    (N : ℕ) (j : Fin 3) (f : Fin (2 ^ N) → A) :
    (∑ ω : Shift N, f (ω j)) = (2 ^ N) ^ 2 • ∑ w : Fin (2 ^ N), f w := by
  classical
  have hpi :
      (Fintype.piFinset fun _ : Fin 3 =>
        (Finset.univ : Finset (Fin (2 ^ N)))) =
        (Finset.univ : Finset (Shift N)) := by
    ext ω
    simp
  have hs := Fintype.sum_piFinset_apply f
    (Finset.univ : Finset (Fin (2 ^ N))) j
  rw [hpi] at hs
  simpa using hs

private theorem card_fin_dvd_sub_le {M L K : ℕ}
    (hL : 0 < L) (hM : M = K * L) (t : ℤ) :
    (Finset.univ.filter fun w : Fin M => (L : ℤ) ∣ t - (w : ℕ)).card ≤ K := by
  classical
  let s : Finset (Fin M) :=
    Finset.univ.filter fun w => (L : ℤ) ∣ t - (w : ℕ)
  have hquot (w : Fin M) : w.val / L < K := by
    apply (Nat.div_lt_iff_lt_mul hL).2
    simpa only [← hM] using w.isLt
  let f : Fin M → Fin K := fun w => ⟨w.val / L, hquot w⟩
  have hinj : Set.InjOn f (s : Set (Fin M)) := by
    intro a ha b hb hab
    have ha' : (L : ℤ) ∣ t - (a : ℕ) := (Finset.mem_filter.mp ha).2
    have hb' : (L : ℤ) ∣ t - (b : ℕ) := (Finset.mem_filter.mp hb).2
    have hq : a.val / L = b.val / L := by
      exact congrArg Fin.val hab
    have hea :
        ((a.val % L : ℕ) : ℤ) + (L : ℤ) * ((a.val / L : ℕ) : ℤ) =
          (a.val : ℤ) := by
      exact_mod_cast (Nat.mod_add_div a.val L)
    have heb :
        ((b.val % L : ℕ) : ℤ) + (L : ℤ) * ((b.val / L : ℕ) : ℤ) =
          (b.val : ℤ) := by
      exact_mod_cast (Nat.mod_add_div b.val L)
    have hra : ((a.val % L : ℕ) : ℤ) < (L : ℤ) := by
      exact_mod_cast (Nat.mod_lt a.val hL)
    have hrb : ((b.val % L : ℕ) : ℤ) < (L : ℤ) := by
      exact_mod_cast (Nat.mod_lt b.val hL)
    have hra₀ : (0 : ℤ) ≤ ((a.val % L : ℕ) : ℤ) := Int.natCast_nonneg _
    have hrb₀ : (0 : ℤ) ≤ ((b.val % L : ℕ) : ℤ) := Int.natCast_nonneg _
    rw [hq] at hea
    have hlo : -(L : ℤ) < (b.val : ℤ) - (a.val : ℤ) := by
      omega
    have hhi : (b.val : ℤ) - (a.val : ℤ) < (L : ℤ) := by
      omega
    have hd : (L : ℤ) ∣ (b.val : ℤ) - (a.val : ℤ) := by
      convert dvd_sub ha' hb' using 1 <;> ring
    obtain ⟨r, hr⟩ := hd
    have hLz : (0 : ℤ) < (L : ℤ) := by
      exact_mod_cast hL
    have hr₀ : r = 0 := by
      by_contra hne
      by_cases hneg : r < 0
      · have hm := mul_le_mul_of_nonneg_left
          (show r ≤ (-1 : ℤ) by omega) hLz.le
        nlinarith
      · have hm := mul_le_mul_of_nonneg_left
          (show (1 : ℤ) ≤ r by omega) hLz.le
        nlinarith
    apply Fin.ext
    have heq : (a.val : ℤ) = (b.val : ℤ) := by
      rw [hr₀, mul_zero] at hr
      omega
    exact_mod_cast heq
  change s.card ≤ K
  calc
    s.card = (s.image f).card := (Finset.card_image_iff.mpr hinj).symm
    _ ≤ (Finset.univ : Finset (Fin K)).card :=
      Finset.card_mono (Finset.subset_univ _)
    _ = K := by simp

private noncomputable def distanceLogProfile (Y : ℝ) (d : ℕ) : ℝ :=
  max 0 (Real.log (Y / max 1 (d : ℝ)))

private theorem distanceLogProfile_nonneg (Y : ℝ) (d : ℕ) :
    0 ≤ distanceLogProfile Y d :=
  le_max_left _ _

private theorem distanceLogProfile_eq_zero {Y : ℝ} (hY : 0 < Y) (hY₁ : Y ≤ 1)
    (d : ℕ) : distanceLogProfile Y d = 0 := by
  have hd : 0 < max (1 : ℝ) (d : ℝ) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdiv : Y / max (1 : ℝ) (d : ℝ) ≤ 1 :=
    (div_le_one hd).2 (hY₁.trans (le_max_left _ _))
  have hlog := Real.log_le_sub_one_of_pos (div_pos hY hd)
  unfold distanceLogProfile
  exact max_eq_left (by linarith)

private theorem neg_log_min_eq_distanceLogProfile (Y : ℝ) (hY : 0 < Y) (d : ℕ) :
    -Real.log (min 1 (max 1 (d : ℝ) / Y)) = distanceLogProfile Y d := by
  let a : ℝ := max 1 (d : ℝ)
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  change -Real.log (min 1 (a / Y)) = max 0 (Real.log (Y / a))
  by_cases haY : a ≤ Y
  · have hlog : 0 ≤ Real.log (Y / a) :=
      Real.log_nonneg ((one_le_div ha).2 haY)
    rw [min_eq_right ((div_le_one hY).2 haY), max_eq_right hlog,
      Real.log_div ha.ne' hY.ne', Real.log_div hY.ne' ha.ne']
    ring
  · have hYa : Y ≤ a := (lt_of_not_ge haY).le
    have hdiv : Y / a ≤ 1 := (div_le_one ha).2 hYa
    have hlog : Real.log (Y / a) ≤ 0 := by
      have hl := Real.log_le_sub_one_of_pos (div_pos hY ha)
      linarith
    rw [min_eq_left ((one_le_div hY).2 hYa), Real.log_one, neg_zero,
      max_eq_left hlog]

private theorem sum_log_nat_lower (K : ℕ) :
    (K : ℝ) * Real.log (K : ℝ) - (K : ℝ) ≤
      ∑ k ∈ Finset.range K, Real.log ((k : ℝ) + 1) := by
  induction K with
  | zero =>
      simp
  | succ K ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.cast_succ]
      by_cases hK : K = 0
      · subst K
        norm_num
      · have hk : 0 < (K : ℝ) := by
          exact_mod_cast (Nat.pos_of_ne_zero hK)
        have hk₁ : 0 < (K : ℝ) + 1 := by positivity
        have hl := Real.log_le_sub_one_of_pos (div_pos hk₁ hk)
        rw [Real.log_div hk₁.ne' hk.ne'] at hl
        have hm := mul_le_mul_of_nonneg_left hl hk.le
        have heq : (K : ℝ) * (((K : ℝ) + 1) / (K : ℝ) - 1) = 1 := by
          field_simp [hk.ne'] <;> ring
        rw [heq] at hm
        nlinarith

private theorem sum_log_div_nat_le (Y : ℝ) (hY : 0 < Y) (K : ℕ) :
    (∑ k ∈ Finset.range K, Real.log (Y / ((k : ℝ) + 1))) ≤ Y := by
  by_cases hK : K = 0
  · subst K
    simpa using hY.le
  · have hk : 0 < (K : ℝ) := by
      exact_mod_cast (Nat.pos_of_ne_zero hK)
    have hid :
        (∑ k ∈ Finset.range K, Real.log (Y / ((k : ℝ) + 1))) =
          (K : ℝ) * Real.log Y -
            ∑ k ∈ Finset.range K, Real.log ((k : ℝ) + 1) := by
      calc
        (∑ k ∈ Finset.range K, Real.log (Y / ((k : ℝ) + 1))) =
            ∑ k ∈ Finset.range K,
              (Real.log Y - Real.log ((k : ℝ) + 1)) := by
          apply Finset.sum_congr rfl
          intro k hk'
          exact Real.log_div hY.ne' (by positivity)
        _ = (K : ℝ) * Real.log Y -
            ∑ k ∈ Finset.range K, Real.log ((k : ℝ) + 1) := by
          rw [Finset.sum_sub_distrib]
          simp [nsmul_eq_mul]
    have hl := Real.log_le_sub_one_of_pos (div_pos hY hk)
    rw [Real.log_div hY.ne' hk.ne'] at hl
    have hm :
        (K : ℝ) * (Real.log Y - Real.log (K : ℝ)) ≤ Y - (K : ℝ) := by
      calc
        (K : ℝ) * (Real.log Y - Real.log (K : ℝ)) ≤
            (K : ℝ) * (Y / (K : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hl hk.le
        _ = Y - (K : ℝ) := by
          field_simp [hk.ne'] <;> ring
    rw [hid]
    nlinarith [sum_log_nat_lower K]

/-- The remaining analytic estimate is independent of the grids and the shifts. -/
private theorem sum_distanceLogProfile_le_of_one_lt {Y : ℝ} (hY : 1 < Y) (L : ℕ) :
    (∑ d ∈ Finset.range (L + 1), distanceLogProfile Y d) ≤ 5 * Y := by
  have hY₀ : 0 < Y := zero_lt_one.trans hY
  have hden (k : ℕ) :
      max (1 : ℝ) ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
    have hk₀ : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [Nat.cast_add, Nat.cast_one, max_eq_right (by linarith)]
  have htail :
      ∀ K : ℕ, (∑ k ∈ Finset.range K, distanceLogProfile Y (k + 1)) ≤ Y := by
    intro K
    induction K with
    | zero =>
        simpa using hY₀.le
    | succ K ih =>
        by_cases hK : (K : ℝ) + 1 ≤ Y
        · calc
            (∑ k ∈ Finset.range (K + 1), distanceLogProfile Y (k + 1)) =
                ∑ k ∈ Finset.range (K + 1),
                  Real.log (Y / ((k : ℝ) + 1)) := by
              apply Finset.sum_congr rfl
              intro k hk
              have hkK : k ≤ K :=
                Nat.le_of_lt_succ (Finset.mem_range.mp hk)
              have hkK' : (k : ℝ) ≤ (K : ℝ) := by
                exact_mod_cast hkK
              unfold distanceLogProfile
              rw [hden k]
              apply max_eq_right
              exact Real.log_nonneg
                ((one_le_div (by positivity : 0 < (k : ℝ) + 1)).2 (by linarith))
            _ ≤ Y := sum_log_div_nat_le Y hY₀ (K + 1)
        · have hz : distanceLogProfile Y (K + 1) = 0 := by
            unfold distanceLogProfile
            rw [hden K]
            apply max_eq_left
            have hd : 0 < (K : ℝ) + 1 := by positivity
            have hdiv : Y / ((K : ℝ) + 1) ≤ 1 :=
              (div_le_one hd).2 (by linarith)
            have hl := Real.log_le_sub_one_of_pos (div_pos hY₀ hd)
            linarith
          rw [Finset.sum_range_succ, hz, add_zero]
          exact ih
  have hsplit :
      ∀ K : ℕ,
        (∑ d ∈ Finset.range (K + 1), distanceLogProfile Y d) =
          distanceLogProfile Y 0 +
            ∑ k ∈ Finset.range K, distanceLogProfile Y (k + 1) := by
    intro K
    induction K with
    | zero =>
        simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
        ring
  have hzero : distanceLogProfile Y 0 = Real.log Y := by
    simp only [distanceLogProfile, Nat.cast_zero, max_eq_left zero_le_one, div_one]
    exact max_eq_right (Real.log_nonneg hY.le)
  rw [hsplit L, hzero]
  have hl := Real.log_le_sub_one_of_pos hY₀
  linarith [htail L]

private theorem sum_distanceLogProfile_le (Y : ℝ) (hY : 0 < Y) (L : ℕ) :
    (∑ d ∈ Finset.range (L + 1), distanceLogProfile Y d) ≤ 5 * Y := by
  by_cases hY₁ : Y ≤ 1
  · have hz (d : ℕ) : distanceLogProfile Y d = 0 :=
      distanceLogProfile_eq_zero hY hY₁ d
    simp_rw [hz]
    simp only [Finset.sum_const_zero]
    positivity
  · exact sum_distanceLogProfile_le_of_one_lt (lt_of_not_ge hY₁) L

private theorem card_gridDist_fiber_le {N n : ℕ} (hn : n ≤ N) (t : ℤ) (d : ℕ) :
    (Finset.univ.filter fun w : Fin (2 ^ N) =>
      gridDist n (t - (w : ℕ)) = d).card ≤ 2 * 2 ^ (N - n) := by
  classical
  let s : Finset (Fin (2 ^ N)) :=
    Finset.univ.filter fun w => gridDist n (t - (w : ℕ)) = d
  let a : Finset (Fin (2 ^ N)) :=
    Finset.univ.filter fun w => (2 ^ n : ℤ) ∣ (t - (d : ℤ)) - (w : ℕ)
  let b : Finset (Fin (2 ^ N)) :=
    Finset.univ.filter fun w => (2 ^ n : ℤ) ∣ (t + (d : ℤ)) - (w : ℕ)
  have hpow : (2 : ℕ) ^ N = 2 ^ (N - n) * 2 ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  have ha : a.card ≤ 2 ^ (N - n) := by
    have hr := card_fin_dvd_sub_le
      (M := 2 ^ N) (L := 2 ^ n) (K := 2 ^ (N - n))
      (by positivity) hpow (t - (d : ℤ))
    simpa only [a, Nat.cast_pow, Nat.cast_ofNat] using hr
  have hb : b.card ≤ 2 ^ (N - n) := by
    have hr := card_fin_dvd_sub_le
      (M := 2 ^ N) (L := 2 ^ n) (K := 2 ^ (N - n))
      (by positivity) hpow (t + (d : ℤ))
    simpa only [b, Nat.cast_pow, Nat.cast_ofNat] using hr
  have hsub : s ⊆ a ∪ b := by
    intro w hw
    have hd : gridDist n (t - (w : ℕ)) = d := (Finset.mem_filter.mp hw).2
    obtain ⟨m, hm⟩ := exists_gridDist_eq n (t - (w : ℕ))
    rw [hd] at hm
    apply Finset.mem_union.mpr
    by_cases hs : 0 ≤ t - (w : ℕ) - (2 : ℤ) ^ n * m
    · left
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ⟨m, ?_⟩⟩
      rw [abs_of_nonneg hs] at hm
      linarith
    · right
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ⟨m, ?_⟩⟩
      rw [abs_of_neg (lt_of_not_ge hs)] at hm
      linarith
  change s.card ≤ 2 * 2 ^ (N - n)
  calc
    s.card ≤ (a ∪ b).card := Finset.card_mono hsub
    _ ≤ a.card + b.card := Finset.card_union_le _ _
    _ ≤ 2 * 2 ^ (N - n) := by omega

private theorem sum_log_gridDist_profile_le {N n : ℕ} (hn : n ≤ N) (t : ℤ)
    {Y : ℝ} (hY : 0 < Y) :
    (∑ w : Fin (2 ^ N), distanceLogProfile Y (gridDist n (t - (w : ℕ)))) ≤
      10 * (2 : ℝ) ^ (N - n) * Y := by
  classical
  let L : ℕ := 2 ^ n
  let s : Finset ℕ := Finset.range (L + 1)
  let D : Fin (2 ^ N) → ℕ := fun w => gridDist n (t - (w : ℕ))
  have hmem (w : Fin (2 ^ N)) : D w ∈ s := by
    apply Finset.mem_range.mpr
    change gridDist n (t - (w : ℕ)) < 2 ^ n + 1
    have hd := two_mul_gridDist_le n (t - (w : ℕ))
    omega
  have hsplit :
      (∑ w : Fin (2 ^ N), distanceLogProfile Y (D w)) =
        ∑ d ∈ s,
          ((Finset.univ.filter fun w : Fin (2 ^ N) => D w = d).card : ℝ) *
            distanceLogProfile Y d := by
    calc
      (∑ w : Fin (2 ^ N), distanceLogProfile Y (D w)) =
          ∑ w : Fin (2 ^ N), ∑ d ∈ s,
            if D w = d then distanceLogProfile Y d else 0 := by
        apply Finset.sum_congr rfl
        intro w hw
        have hs :
            (∑ d ∈ s, if D w = d then distanceLogProfile Y d else 0) =
              (if D w = D w then distanceLogProfile Y (D w) else 0) := by
          apply Finset.sum_eq_single (D w)
          · intro d hd hne
            simp [Ne.symm hne]
          · intro hnot
            exact False.elim (hnot (hmem w))
        simpa using hs.symm
      _ = ∑ d ∈ s, ∑ w : Fin (2 ^ N),
          if D w = d then distanceLogProfile Y d else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ d ∈ s,
          ((Finset.univ.filter fun w : Fin (2 ^ N) => D w = d).card : ℝ) *
            distanceLogProfile Y d := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul]
  have hcount (d : ℕ) :
      ((Finset.univ.filter fun w : Fin (2 ^ N) => D w = d).card : ℝ) ≤
        2 * (2 : ℝ) ^ (N - n) := by
    dsimp only [D]
    exact_mod_cast (card_gridDist_fiber_le hn t d)
  calc
    (∑ w : Fin (2 ^ N), distanceLogProfile Y (gridDist n (t - (w : ℕ)))) =
        ∑ d ∈ s,
          ((Finset.univ.filter fun w : Fin (2 ^ N) => D w = d).card : ℝ) *
            distanceLogProfile Y d := hsplit
    _ ≤ ∑ d ∈ s, (2 * (2 : ℝ) ^ (N - n)) * distanceLogProfile Y d := by
      apply Finset.sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_right (hcount d) (distanceLogProfile_nonneg Y d)
    _ = (2 * (2 : ℝ) ^ (N - n)) * ∑ d ∈ s, distanceLogProfile Y d := by
      rw [Finset.mul_sum]
    _ ≤ (2 * (2 : ℝ) ^ (N - n)) * (5 * Y) :=
      mul_le_mul_of_nonneg_left (sum_distanceLogProfile_le Y hY L) (by positivity)
    _ = 10 * (2 : ℝ) ^ (N - n) * Y := by ring

/-- The mean of the logarithm at one scale. -/
theorem sum_log_shiftFactor_le {N n : ℕ} (hn : n ≤ N) (x : Site) :
    ∑ ω : Shift N, -Real.log (shiftFactor ω.site N n x)
      ≤ 90 * (fineBase ^ (N - n + 1))⁻¹ * Fintype.card (Shift N) := by
  classical
  have hq : 0 < fineBase := lt_trans zero_lt_one one_lt_fineBase
  let Y : ℝ := (2 : ℝ) ^ n / fineBase ^ (N - n + 1)
  have hY : 0 < Y := by
    dsimp only [Y]
    positivity
  have hlog (ω : Shift N) :
      -Real.log (shiftFactor ω.site N n x) =
        3 * distanceLogProfile Y (wallDist ω.site n x) := by
    have hA : fineBase ^ (N - n + 1) ≠ 0 := (pow_pos hq _).ne'
    have hB : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hquot :
        fineBase ^ (N - n + 1) * max 1 (wallDist ω.site n x : ℝ) / (2 : ℝ) ^ n =
          max 1 (wallDist ω.site n x : ℝ) /
            ((2 : ℝ) ^ n / fineBase ^ (N - n + 1)) := by
      field_simp [hA, hB] <;> ring
    calc
      -Real.log (shiftFactor ω.site N n x) =
          3 * (-Real.log (min 1
            (fineBase ^ (N - n + 1) * max 1 (wallDist ω.site n x : ℝ) /
              (2 : ℝ) ^ n))) := by
        rw [shiftFactor, Real.log_pow]
        norm_num only [Nat.cast_ofNat]
        ring
      _ = 3 * distanceLogProfile Y (wallDist ω.site n x) := by
        rw [hquot]
        exact congrArg (fun r : ℝ => 3 * r)
          (neg_log_min_eq_distanceLogProfile Y hY _)
  have hwall (ω : Shift N) :
      distanceLogProfile Y (wallDist ω.site n x) ≤
        ∑ j : Fin 3, distanceLogProfile Y (gridDist n (x j - ω.site j)) := by
    obtain ⟨j, hj⟩ := exists_wallDist_eq ω.site n x
    rw [hj]
    exact Finset.single_le_sum
      (f := fun k : Fin 3 =>
        distanceLogProfile Y (gridDist n (x k - ω.site k)))
      (fun k _ =>
        distanceLogProfile_nonneg Y (gridDist n (x k - ω.site k)))
      (Finset.mem_univ j)
  have hcoord (j : Fin 3) :
      (∑ ω : Shift N, distanceLogProfile Y (gridDist n (x j - ω.site j))) ≤
        ((2 : ℝ) ^ N) ^ 2 * (10 * (2 : ℝ) ^ (N - n) * Y) := by
    have heval := sum_shift_eval N j
      (fun w : Fin (2 ^ N) =>
        distanceLogProfile Y (gridDist n (x j - (w : ℕ))))
    calc
      (∑ ω : Shift N, distanceLogProfile Y (gridDist n (x j - ω.site j))) =
          ((2 : ℝ) ^ N) ^ 2 *
            ∑ w : Fin (2 ^ N), distanceLogProfile Y (gridDist n (x j - (w : ℕ))) := by
        simpa only [Shift.site, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using heval
      _ ≤ ((2 : ℝ) ^ N) ^ 2 * (10 * (2 : ℝ) ^ (N - n) * Y) :=
        mul_le_mul_of_nonneg_left (sum_log_gridDist_profile_le hn (x j) hY)
          (by positivity)
  have hpow : (2 : ℝ) ^ (N - n) * (2 : ℝ) ^ n = (2 : ℝ) ^ N := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  have hcard : (Fintype.card (Shift N) : ℝ) = ((2 : ℝ) ^ N) ^ 3 := by
    have hc : Fintype.card (Shift N) = (2 ^ N) ^ 3 := by
      simp [Shift]
    exact_mod_cast hc
  calc
    (∑ ω : Shift N, -Real.log (shiftFactor ω.site N n x)) =
        ∑ ω : Shift N, 3 * distanceLogProfile Y (wallDist ω.site n x) := by
      exact Finset.sum_congr rfl fun ω _ => hlog ω
    _ ≤ ∑ ω : Shift N, 3 *
        ∑ j : Fin 3, distanceLogProfile Y (gridDist n (x j - ω.site j)) := by
      exact Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (hwall ω) (by norm_num)
    _ = 3 * ∑ j : Fin 3, ∑ ω : Shift N,
        distanceLogProfile Y (gridDist n (x j - ω.site j)) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 3 * ∑ _j : Fin 3,
        ((2 : ℝ) ^ N) ^ 2 * (10 * (2 : ℝ) ^ (N - n) * Y) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun j _ => hcoord j
    _ = 90 * (fineBase ^ (N - n + 1))⁻¹ * Fintype.card (Shift N) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat]
      rw [hcard]
      dsimp only [Y]
      rw [div_eq_mul_inv]
      calc
        _ = 90 * (fineBase ^ (N - n + 1))⁻¹ *
            (((2 : ℝ) ^ N) ^ 2 * ((2 : ℝ) ^ (N - n) * (2 : ℝ) ^ n)) := by
          ring
        _ = _ := by
          rw [hpow]
          ring

private theorem neg_log_prod_pos {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a, 0 < f a) :
    -Real.log (∏ a ∈ s, f a) = ∑ a ∈ s, -Real.log (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      have hs : 0 < ∏ b ∈ s, f b := Finset.prod_pos fun b _ => hf b
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        Real.log_mul (hf a).ne' hs.ne', neg_add, ih]

private theorem sum_inv_fineBase_range_le (M : ℕ) :
    (∑ k ∈ Finset.range M, (fineBase ^ (k + 1))⁻¹) ≤ (fineBase - 1)⁻¹ := by
  have hqpos : 0 < fineBase := lt_trans zero_lt_one one_lt_fineBase
  have hq : fineBase ≠ 0 := hqpos.ne'
  have hqm : 0 < fineBase - 1 := sub_pos.mpr one_lt_fineBase
  have hid : ∀ L : ℕ,
      (fineBase - 1) * (∑ k ∈ Finset.range L, (fineBase ^ (k + 1))⁻¹) =
        1 - (fineBase ^ L)⁻¹ := by
    intro L
    induction L with
    | zero =>
        simp
    | succ L ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have hp : fineBase ^ L ≠ 0 := pow_ne_zero _ hq
        simp only [pow_succ]
        field_simp [hq, hp] <;> ring
  calc
    (∑ k ∈ Finset.range M, (fineBase ^ (k + 1))⁻¹) ≤
        1 / (fineBase - 1) := by
      apply (le_div_iff₀ hqm).2
      rw [mul_comm, hid M]
      exact sub_le_self _ (inv_nonneg.mpr (pow_nonneg hqpos.le M))
    _ = (fineBase - 1)⁻¹ := one_div _

private theorem sum_inv_fineBase_scales_le (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), (fineBase ^ (N - n + 1))⁻¹) ≤
      (fineBase - 1)⁻¹ := by
  calc
    (∑ n ∈ Finset.range (N + 1), (fineBase ^ (N - n + 1))⁻¹) =
        ∑ k ∈ Finset.range (N + 1), (fineBase ^ (k + 1))⁻¹ := by
      refine Finset.sum_bij (fun n _ => N - n) ?_ ?_ ?_ ?_
      · intro n hn
        apply Finset.mem_range.mpr
        have hn' := Finset.mem_range.mp hn
        omega
      · intro n hn k hk hnk
        have hn' := Finset.mem_range.mp hn
        have hk' := Finset.mem_range.mp hk
        omega
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        refine ⟨N - k, Finset.mem_range.mpr (by omega), ?_⟩
        omega
      · intro n hn
        rfl
    _ ≤ (fineBase - 1)⁻¹ := sum_inv_fineBase_range_le (N + 1)

/-- The mean of the logarithm of the product. -/
theorem sum_log_shiftProduct_le (N : ℕ) (x : Site) :
    ∑ ω : Shift N, -Real.log (shiftProduct ω.site N x) ≤ shiftConstant * Fintype.card (Shift N) := by
  classical
  have hlog (ω : Shift N) :
      -Real.log (shiftProduct ω.site N x) =
        ∑ n ∈ Finset.range (N + 1), -Real.log (shiftFactor ω.site N n x) := by
    exact neg_log_prod_pos (Finset.range (N + 1))
      (fun n => shiftFactor ω.site N n x)
      (fun n => shiftFactor_pos ω.site N n x)
  calc
    (∑ ω : Shift N, -Real.log (shiftProduct ω.site N x)) =
        ∑ n ∈ Finset.range (N + 1),
          ∑ ω : Shift N, -Real.log (shiftFactor ω.site N n x) := by
      simp_rw [hlog]
      rw [Finset.sum_comm]
    _ ≤ ∑ n ∈ Finset.range (N + 1),
        90 * (fineBase ^ (N - n + 1))⁻¹ * Fintype.card (Shift N) := by
      apply Finset.sum_le_sum
      intro n hn
      exact sum_log_shiftFactor_le
        (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) x
    _ = 90 * (∑ n ∈ Finset.range (N + 1), (fineBase ^ (N - n + 1))⁻¹) *
        Fintype.card (Shift N) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
    _ ≤ 90 * (fineBase - 1)⁻¹ * Fintype.card (Shift N) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sum_inv_fineBase_scales_le N) (by norm_num))
        (Nat.cast_nonneg _)
    _ = shiftConstant * Fintype.card (Shift N) := by
      unfold shiftConstant
      rw [div_eq_mul_inv]

private theorem exp_mul_card_le_sum_of_log_sum_le {α : Type*}
    (s : Finset α) (f : α → ℝ) (hf : ∀ i, 0 < f i) (a : ℝ)
    (hlog : (∑ i ∈ s, -Real.log (f i)) ≤ a * (s.card : ℝ)) :
    Real.exp (-a) * (s.card : ℝ) ≤ ∑ i ∈ s, f i := by
  classical
  have hsum : 0 ≤ ∑ i ∈ s, (a - (-Real.log (f i))) := by
    rw [Finset.sum_sub_distrib]
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using
      sub_nonneg.mpr hlog
  calc
    Real.exp (-a) * (s.card : ℝ) ≤
        Real.exp (-a) * ((s.card : ℝ) +
          ∑ i ∈ s, (a - (-Real.log (f i)))) := by
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = ∑ i ∈ s, Real.exp (-a) * (1 + (a - (-Real.log (f i)))) := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, Finset.mul_sum]
      ring
    _ ≤ ∑ i ∈ s, f i := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        Real.exp (-a) * (1 + (a - (-Real.log (f i)))) ≤
            Real.exp (-a) * Real.exp (a - (-Real.log (f i))) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          linarith [Real.add_one_le_exp (a - (-Real.log (f i)))]
        _ = Real.exp (Real.log (f i)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        _ = f i := Real.exp_log (hf i)

private theorem sum_site_logs_le (N : ℕ) {ι : Type*} [Fintype ι] (x : ι → Site) :
    (∑ ω : Shift N, ∑ i, -Real.log (shiftProduct ω.site N (x i))) ≤
      (shiftConstant * (Fintype.card ι : ℝ)) * Fintype.card (Shift N) := by
  classical
  rw [Finset.sum_comm]
  calc
    (∑ i, ∑ ω : Shift N, -Real.log (shiftProduct ω.site N (x i))) ≤
        ∑ _i : ι, shiftConstant * (Fintype.card (Shift N) : ℝ) := by
      exact Finset.sum_le_sum fun i _ => sum_log_shiftProduct_le N (x i)
    _ = (shiftConstant * (Fintype.card ι : ℝ)) * Fintype.card (Shift N) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- The mean of a product over `h` sites, for all shifts. -/
theorem exp_le_sum_prod_shiftProduct (N : ℕ) {ι : Type*} [Fintype ι] (x : ι → Site) :
    Real.exp (-(shiftConstant * Fintype.card ι)) * Fintype.card (Shift N)
      ≤ ∑ ω : Shift N, ∏ i, shiftProduct ω.site N (x i) := by
  classical
  let f : Shift N → ℝ := fun ω => ∏ i, shiftProduct ω.site N (x i)
  have hf (ω : Shift N) : 0 < f ω := by
    exact Finset.prod_pos fun i _ => shiftProduct_pos ω.site N (x i)
  have hlog (ω : Shift N) :
      -Real.log (f ω) = ∑ i, -Real.log (shiftProduct ω.site N (x i)) := by
    dsimp only [f]
    exact neg_log_prod_pos Finset.univ
      (fun i => shiftProduct ω.site N (x i))
      (fun i => shiftProduct_pos ω.site N (x i))
  have hsum :
      (∑ ω : Shift N, -Real.log (f ω)) ≤
        (shiftConstant * (Fintype.card ι : ℝ)) * Fintype.card (Shift N) := by
    simp_rw [hlog]
    exact sum_site_logs_le N x
  have hj := exp_mul_card_le_sum_of_log_sum_le
    (Finset.univ : Finset (Shift N)) f hf
    (shiftConstant * (Fintype.card ι : ℝ))
    (by simpa only [Finset.card_univ] using hsum)
  simpa only [Finset.card_univ, f] using hj

/-- The mean of a product over `h` sites, for at least half of the shifts. -/
theorem exp_le_sum_prod_shiftProduct_of_half (N : ℕ) {ι : Type*} [Fintype ι] (x : ι → Site)
    (good : Finset (Shift N)) (hgood : Fintype.card (Shift N) ≤ 2 * good.card) :
    Real.exp (-(2 * shiftConstant * Fintype.card ι)) / 2 * Fintype.card (Shift N)
      ≤ ∑ ω ∈ good, ∏ i, shiftProduct ω.site N (x i) := by
  classical
  let f : Shift N → ℝ := fun ω => ∏ i, shiftProduct ω.site N (x i)
  have hf (ω : Shift N) : 0 < f ω := by
    exact Finset.prod_pos fun i _ => shiftProduct_pos ω.site N (x i)
  have hlog (ω : Shift N) :
      -Real.log (f ω) = ∑ i, -Real.log (shiftProduct ω.site N (x i)) := by
    dsimp only [f]
    exact neg_log_prod_pos Finset.univ
      (fun i => shiftProduct ω.site N (x i))
      (fun i => shiftProduct_pos ω.site N (x i))
  have hnonneg (ω : Shift N) : 0 ≤ -Real.log (f ω) := by
    rw [hlog]
    apply Finset.sum_nonneg
    intro i hi
    have hle := shiftProduct_le_one ω.site N (x i)
    have hl := Real.log_le_sub_one_of_pos (shiftProduct_pos ω.site N (x i))
    linarith
  have hsum_all :
      (∑ ω : Shift N, -Real.log (f ω)) ≤
        (shiftConstant * (Fintype.card ι : ℝ)) * Fintype.card (Shift N) := by
    simp_rw [hlog]
    exact sum_site_logs_le N x
  have hcard : (Fintype.card (Shift N) : ℝ) ≤ 2 * (good.card : ℝ) := by
    exact_mod_cast hgood
  have hC₀ : 0 ≤ shiftConstant := by
    unfold shiftConstant
    exact div_nonneg (by norm_num) (sub_nonneg.mpr one_lt_fineBase.le)
  have hC : 0 ≤ shiftConstant * (Fintype.card ι : ℝ) :=
    mul_nonneg hC₀ (Nat.cast_nonneg _)
  have hsum_good :
      (∑ ω ∈ good, -Real.log (f ω)) ≤
        (2 * shiftConstant * (Fintype.card ι : ℝ)) * (good.card : ℝ) := by
    calc
      (∑ ω ∈ good, -Real.log (f ω)) ≤
          ∑ ω : Shift N, -Real.log (f ω) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good)
          (fun ω _ _ => hnonneg ω)
      _ ≤ (shiftConstant * (Fintype.card ι : ℝ)) *
          Fintype.card (Shift N) := hsum_all
      _ ≤ (shiftConstant * (Fintype.card ι : ℝ)) * (2 * (good.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hcard hC
      _ = (2 * shiftConstant * (Fintype.card ι : ℝ)) * (good.card : ℝ) := by
        ring
  have hj := exp_mul_card_le_sum_of_log_sum_le good f hf
    (2 * shiftConstant * (Fintype.card ι : ℝ)) hsum_good
  calc
    Real.exp (-(2 * shiftConstant * Fintype.card ι)) / 2 *
        Fintype.card (Shift N) ≤
        Real.exp (-(2 * shiftConstant * Fintype.card ι)) / 2 *
          (2 * (good.card : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = Real.exp (-(2 * shiftConstant * Fintype.card ι)) *
        (good.card : ℝ) := by
      ring
    _ ≤ ∑ ω ∈ good, ∏ i, shiftProduct ω.site N (x i) := hj

private theorem same_cell_of_no_wall_between (ω : Site) (n : ℕ) (y z : Site)
    (hwall : ∀ (j : Fin 3) (t : ℤ),
      min (y j) (z j) ≤ t → t ≤ max (y j) (z j) →
        ¬ (2 ^ n : ℤ) ∣ t - ω j) :
    ∃ k, y ∈ gridCell ω n k ∧ z ∈ gridCell ω n k := by
  let k : Site := cellIndex ω n y
  have hb (j : Fin 3) :
      ω j + 2 ^ n * k j < min (y j) (z j) ∧
        max (y j) (z j) < ω j + 2 ^ n * (k j + 1) := by
    have hc := (mem_gridClosure.mp (mem_gridClosure_cellIndex ω n y)) j
    change ω j + 2 ^ n * k j ≤ y j ∧
      y j ≤ ω j + 2 ^ n * (k j + 1) at hc
    constructor
    · by_contra hn
      exact hwall j (ω j + 2 ^ n * k j)
        (le_of_not_gt hn) (hc.1.trans (le_max_left _ _))
        ⟨k j, by ring⟩
    · by_contra hn
      exact hwall j (ω j + 2 ^ n * (k j + 1))
        ((min_le_left _ _).trans hc.2) (le_of_not_gt hn)
        ⟨k j + 1, by ring⟩
  refine ⟨k, mem_gridCell.mpr ?_, mem_gridCell.mpr ?_⟩
  · intro j
    exact ⟨lt_of_lt_of_le (hb j).1 (min_le_left _ _),
      lt_of_le_of_lt (le_max_left _ _) (hb j).2⟩
  · intro j
    exact ⟨lt_of_lt_of_le (hb j).1 (min_le_right _ _),
      lt_of_le_of_lt (le_max_right _ _) (hb j).2⟩

private theorem card_filter_shift_coord (N : ℕ) (j : Fin 3)
    (p : Fin (2 ^ N) → Prop) [DecidablePred p] :
    (Finset.univ.filter fun ω : Shift N => p (ω j)).card =
      (2 ^ N) ^ 2 * (Finset.univ.filter p).card := by
  classical
  have hs := sum_shift_eval N j
    (fun w : Fin (2 ^ N) => if p w then (1 : ℕ) else 0)
  simpa [Finset.sum_ite, nsmul_eq_mul] using hs

open scoped Classical in
/-- For at least half of the shifts two close sites lie in one cell. -/
theorem half_shifts_same_cell {N ν h : ℕ} (hν : 1 ≤ ν) (hνN : ν ≤ N) (hh : 1 ≤ h)
    (hsize : 12 * h ≤ 2 ^ ν) {y z : Site} (hyz : ∀ j, |y j - z j| ≤ h) :
    Fintype.card (Shift N) ≤ 2 * (Finset.univ.filter fun ω : Shift N =>
      ∃ k, y ∈ gridCell ω.site ν k ∧ z ∈ gridCell ω.site ν k).card := by
  classical
  let interval (j : Fin 3) : Finset ℤ :=
    Finset.Icc (min (y j) (z j)) (max (y j) (z j))
  let badAt (j : Fin 3) (t : ℤ) : Finset (Shift N) :=
    Finset.univ.filter fun ω => (2 ^ ν : ℤ) ∣ t - ((ω j : ℕ) : ℤ)
  let bad : Finset (Shift N) :=
    Finset.univ.biUnion fun j : Fin 3 => (interval j).biUnion (badAt j)
  have hpow : (2 : ℕ) ^ N = 2 ^ (N - ν) * 2 ^ ν := by
    rw [← pow_add]
    congr 1
    omega
  have hres (t : ℤ) :
      (Finset.univ.filter fun w : Fin (2 ^ N) =>
        (2 ^ ν : ℤ) ∣ t - (w : ℕ)).card ≤ 2 ^ (N - ν) := by
    have hr := card_fin_dvd_sub_le
      (M := 2 ^ N) (L := 2 ^ ν) (K := 2 ^ (N - ν))
      (by positivity) hpow t
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hr
  have hsingle (j : Fin 3) (t : ℤ) :
      (badAt j t).card ≤ (2 ^ N) ^ 2 * 2 ^ (N - ν) := by
    dsimp only [badAt]
    rw [card_filter_shift_coord N j
      (fun w : Fin (2 ^ N) => (2 ^ ν : ℤ) ∣ t - (w : ℕ))]
    exact Nat.mul_le_mul_left _ (hres t)
  have hlen (j : Fin 3) : (interval j).card ≤ h + 1 := by
    have hj := abs_le.mp (hyz j)
    dsimp only [interval]
    rw [Int.card_Icc]
    rcases le_total (y j) (z j) with hjle | hjle
    · rw [min_eq_left hjle, max_eq_right hjle]
      omega
    · rw [min_eq_right hjle, max_eq_left hjle]
      omega
  have hbad :
      bad.card ≤ 3 * ((h + 1) * ((2 ^ N) ^ 2 * 2 ^ (N - ν))) := by
    calc
      bad.card ≤ ∑ j : Fin 3, ((interval j).biUnion (badAt j)).card := by
        exact Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin 3, (h + 1) * ((2 ^ N) ^ 2 * 2 ^ (N - ν)) := by
        apply Finset.sum_le_sum
        intro j hj
        calc
          ((interval j).biUnion (badAt j)).card ≤
              ∑ t ∈ interval j, (badAt j t).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _t ∈ interval j, (2 ^ N) ^ 2 * 2 ^ (N - ν) := by
            exact Finset.sum_le_sum fun t _ => hsingle j t
          _ = (interval j).card * ((2 ^ N) ^ 2 * 2 ^ (N - ν)) := by
            simp [nsmul_eq_mul]
          _ ≤ (h + 1) * ((2 ^ N) ^ 2 * 2 ^ (N - ν)) :=
            Nat.mul_le_mul_right _ (hlen j)
      _ = 3 * ((h + 1) * ((2 ^ N) ^ 2 * 2 ^ (N - ν))) := by
        simp [nsmul_eq_mul]
  have hcard : Fintype.card (Shift N) = (2 ^ N) ^ 3 := by
    simp [Shift]
  have hsmall : 6 * (h + 1) ≤ 2 ^ ν := by
    omega
  have hbound :
      2 * (3 * ((h + 1) * ((2 ^ N) ^ 2 * 2 ^ (N - ν)))) ≤
        Fintype.card (Shift N) := by
    rw [hcard]
    calc
      2 * (3 * ((h + 1) * ((2 ^ N) ^ 2 * 2 ^ (N - ν)))) =
          (6 * (h + 1)) * (2 ^ (N - ν) * (2 ^ N) ^ 2) := by
        ring
      _ ≤ 2 ^ ν * (2 ^ (N - ν) * (2 ^ N) ^ 2) :=
        Nat.mul_le_mul_right _ hsmall
      _ = (2 ^ N) ^ 3 := by
        have hp : (2 : ℕ) ^ ν * 2 ^ (N - ν) = 2 ^ N := by
          rw [← pow_add]
          congr 1
          omega
        rw [← mul_assoc, hp]
        ring
  have hbad_twice : 2 * bad.card ≤ Fintype.card (Shift N) :=
    (Nat.mul_le_mul_left 2 hbad).trans hbound
  have hsub :
      (Finset.univ \ bad) ⊆
        (Finset.univ.filter fun ω : Shift N =>
          ∃ k, y ∈ gridCell ω.site ν k ∧ z ∈ gridCell ω.site ν k) := by
    intro ω hω
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    apply same_cell_of_no_wall_between ω.site ν y z
    intro j t ht₁ ht₂ ht
    have hmem : ω ∈ bad := by
      dsimp only [bad]
      apply Finset.mem_biUnion.mpr
      refine ⟨j, Finset.mem_univ _, ?_⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨t, ?_, ?_⟩
      · exact Finset.mem_Icc.mpr ⟨ht₁, ht₂⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    exact (Finset.mem_sdiff.mp hω).2 hmem
  have hcomp := Finset.card_mono hsub
  have hcomp_card :
      (Finset.univ \ bad).card = Fintype.card (Shift N) - bad.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ bad), Finset.card_univ]
  have hbad_univ : bad.card ≤ Fintype.card (Shift N) :=
    Finset.card_le_univ bad
  omega

end IsingMag
