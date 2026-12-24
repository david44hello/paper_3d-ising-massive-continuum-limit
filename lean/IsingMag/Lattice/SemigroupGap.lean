-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The gap of a semigroup of symmetric contractions

A semigroup of symmetric contractions on a Hilbert space with an invariant unit vector.  If the
matrix elements of a dense set of vectors orthogonal to the invariant vector decay exponentially,
then the invariant vector is unique up to multiples, and on its orthogonal complement the norm of
the semigroup is exactly an exponential.
-/

@[expose] public section

open Filter Topology Set
open scoped InnerProductSpace

namespace IsingMag.Semigroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The semigroup and its invariant vector. -/
structure IsSymmetricSemigroup (T : ℝ → H →L[ℂ] H) (Ω : H) : Prop where
  semigroup : ∀ u v, 0 ≤ u → 0 ≤ v → T (u + v) = T u ∘L T v
  symmetric : ∀ u, 0 ≤ u → ∀ v w, ⟪T u v, w⟫_ℂ = ⟪v, T u w⟫_ℂ
  contraction : ∀ u, 0 ≤ u → ‖T u‖ ≤ 1
  norm_vacuum : ‖Ω‖ = 1
  invariant : ∀ u, 0 ≤ u → T u Ω = Ω

/-- The norm of `T u` on the orthogonal complement of the vacuum. -/
noncomputable def complementNorm (T : ℝ → H →L[ℂ] H) (Ω : H) (u : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ v, ⟪Ω, v⟫_ℂ = 0 ∧ ‖v‖ ≤ 1 ∧ r = ‖T u v‖}

variable {T : ℝ → H →L[ℂ] H} {Ω : H}

theorem isLUB_complementNorm (h : IsSymmetricSemigroup T Ω) {u : ℝ} (hu : 0 ≤ u) :
    IsLUB {r : ℝ | ∃ v, ⟪Ω, v⟫_ℂ = 0 ∧ ‖v‖ ≤ 1 ∧ r = ‖T u v‖} (complementNorm T Ω u) := by
  change IsLUB _ (sSup _)
  refine isLUB_csSup ?_ ?_
  · exact ⟨0, (0 : H), by simp⟩
  · refine ⟨1, ?_⟩
    rintro r ⟨v, hv, hv1, rfl⟩
    calc
      ‖T u v‖ ≤ ‖T u‖ * ‖v‖ := (T u).le_opNorm v
      _ ≤ 1 * 1 :=
        mul_le_mul (h.contraction u hu) hv1 (norm_nonneg v) (by norm_num)
      _ = 1 := one_mul _

private lemma complementNorm_nonneg (h : IsSymmetricSemigroup T Ω)
    {u : ℝ} (hu : 0 ≤ u) : 0 ≤ complementNorm T Ω u := by
  exact (isLUB_complementNorm h hu).1 ⟨(0 : H), by simp⟩

private lemma complementNorm_le_one (h : IsSymmetricSemigroup T Ω)
    {u : ℝ} (hu : 0 ≤ u) : complementNorm T Ω u ≤ 1 := by
  apply (isLUB_complementNorm h hu).2
  rintro r ⟨v, hv, hv1, rfl⟩
  calc
    ‖T u v‖ ≤ ‖T u‖ * ‖v‖ := (T u).le_opNorm v
    _ ≤ 1 * 1 :=
      mul_le_mul (h.contraction u hu) hv1 (norm_nonneg v) (by norm_num)
    _ = 1 := one_mul _

theorem norm_le_complementNorm (h : IsSymmetricSemigroup T Ω) {u : ℝ} (hu : 0 ≤ u) {v : H}
    (hv : ⟪Ω, v⟫_ℂ = 0) : ‖T u v‖ ≤ complementNorm T Ω u * ‖v‖ := by
  classical
  by_cases hv0 : v = 0
  · simp [hv0]
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have ha : ‖((‖v‖⁻¹ : ℝ) : ℂ)‖ = ‖v‖⁻¹ := by
    simp only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm)]
  have hunit :
      ‖T u (((‖v‖⁻¹ : ℝ) : ℂ) • v)‖ ≤ complementNorm T Ω u := by
    apply (isLUB_complementNorm h hu).1
    refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, ?_, rfl⟩
    · simp only [inner_smul_right, hv, mul_zero]
    · simp only [norm_smul, ha, inv_mul_cancel₀ (ne_of_gt hnorm), le_refl]
  have hbound : ‖v‖⁻¹ * ‖T u v‖ ≤ complementNorm T Ω u := by
    simpa only [map_smul, norm_smul, ha] using hunit
  calc
    ‖T u v‖ = ‖v‖ * (‖v‖⁻¹ * ‖T u v‖) := by
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hnorm), one_mul]
    _ ≤ ‖v‖ * complementNorm T Ω u :=
      mul_le_mul_of_nonneg_left hbound (le_of_lt hnorm)
    _ = complementNorm T Ω u * ‖v‖ := mul_comm _ _

theorem inner_vacuum_apply (h : IsSymmetricSemigroup T Ω) {u : ℝ} (hu : 0 ≤ u) {v : H}
    (hv : ⟪Ω, v⟫_ℂ = 0) : ⟪Ω, T u v⟫_ℂ = 0 := by
  calc
    ⟪Ω, T u v⟫_ℂ = ⟪T u Ω, v⟫_ℂ := (h.symmetric u hu Ω v).symm
    _ = 0 := by rw [h.invariant u hu, hv]

theorem complementNorm_add_le (h : IsSymmetricSemigroup T Ω) {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) :
    complementNorm T Ω (u + w) ≤ complementNorm T Ω u * complementNorm T Ω w := by
  apply (isLUB_complementNorm h (add_nonneg hu hw)).2
  rintro r ⟨v, hv, hv1, rfl⟩
  have hwbound : ‖T w v‖ ≤ complementNorm T Ω w :=
    (isLUB_complementNorm h hw).1 ⟨v, hv, hv1, rfl⟩
  calc
    ‖T (u + w) v‖ = ‖T u (T w v)‖ := by
      rw [h.semigroup u w hu hw]
      rfl
    _ ≤ complementNorm T Ω u * ‖T w v‖ :=
      norm_le_complementNorm h hu (inner_vacuum_apply h hw hv)
    _ ≤ complementNorm T Ω u * complementNorm T Ω w :=
      mul_le_mul_of_nonneg_left hwbound (complementNorm_nonneg h hu)

private lemma norm_apply_sq_eq_matrix (h : IsSymmetricSemigroup T Ω)
    {u : ℝ} (hu : 0 ≤ u) (v : H) :
    ‖T u v‖ ^ 2 = ‖⟪v, T (2 * u) v⟫_ℂ‖ := by
  have hsem : T (2 * u) = T u ∘L T u := by
    simpa only [two_mul] using h.semigroup u u hu hu
  calc
    ‖T u v‖ ^ 2 = ‖⟪T u v, T u v⟫_ℂ‖ := by
      simp [inner_self_eq_norm_sq_to_K]
    _ = ‖⟪v, T (2 * u) v⟫_ℂ‖ := by
      rw [h.symmetric u hu, hsem, ContinuousLinearMap.comp_apply]

private lemma norm_apply_sq_le (h : IsSymmetricSemigroup T Ω)
    {u : ℝ} (hu : 0 ≤ u) (v : H) :
    ‖T u v‖ ^ 2 ≤ ‖v‖ * ‖T (2 * u) v‖ := by
  rw [norm_apply_sq_eq_matrix h hu v]
  exact norm_inner_le_norm _ _

theorem complementNorm_two_mul (h : IsSymmetricSemigroup T Ω) {u : ℝ} (hu : 0 ≤ u) :
    complementNorm T Ω (2 * u) = complementNorm T Ω u ^ 2 := by
  have hu2 : 0 ≤ 2 * u := mul_nonneg (by norm_num) hu
  apply le_antisymm
  · calc
      complementNorm T Ω (2 * u) = complementNorm T Ω (u + u) := by
        rw [two_mul]
      _ ≤ complementNorm T Ω u * complementNorm T Ω u :=
        complementNorm_add_le h hu hu
      _ = complementNorm T Ω u ^ 2 := (pow_two _).symm
  · have h2 : 0 ≤ complementNorm T Ω (2 * u) :=
      complementNorm_nonneg h hu2
    have hbound :
        complementNorm T Ω u ≤ Real.sqrt (complementNorm T Ω (2 * u)) := by
      apply (isLUB_complementNorm h hu).2
      rintro r ⟨v, hv, hv1, rfl⟩
      have hvT : ‖T (2 * u) v‖ ≤ complementNorm T Ω (2 * u) :=
        (isLUB_complementNorm h hu2).1 ⟨v, hv, hv1, rfl⟩
      have hsq : ‖T u v‖ ^ 2 ≤ complementNorm T Ω (2 * u) := by
        calc
          ‖T u v‖ ^ 2 ≤ ‖v‖ * ‖T (2 * u) v‖ := norm_apply_sq_le h hu v
          _ ≤ 1 * complementNorm T Ω (2 * u) :=
            mul_le_mul hv1 hvT (norm_nonneg _) zero_le_one
          _ = complementNorm T Ω (2 * u) := one_mul _
      exact (Real.le_sqrt (norm_nonneg _) h2).2 hsq
    calc
      complementNorm T Ω u ^ 2 =
          complementNorm T Ω u * complementNorm T Ω u := pow_two _
      _ ≤ Real.sqrt (complementNorm T Ω (2 * u)) *
          Real.sqrt (complementNorm T Ω (2 * u)) :=
        mul_le_mul hbound hbound (complementNorm_nonneg h hu)
          (Real.sqrt_nonneg _)
      _ = complementNorm T Ω (2 * u) := by
        simpa only [pow_two] using Real.sq_sqrt h2

private lemma nat_succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      omega

theorem complementNorm_pos (h : IsSymmetricSemigroup T Ω)
    (hlow : ∃ v, ⟪Ω, v⟫_ℂ = 0 ∧ T 1 v ≠ 0) {u : ℝ} (hu : 0 ≤ u) : 0 < complementNorm T Ω u := by
  classical
  obtain ⟨v, hv, hvT⟩ := hlow
  have hpow : ∀ n : ℕ, T ((2 : ℝ) ^ n) v ≠ 0 := by
    intro n
    induction n with
    | zero =>
        simpa only [pow_zero] using hvT
    | succ n ih =>
        intro hz
        have hsq :=
          norm_apply_sq_le h (show 0 ≤ (2 : ℝ) ^ n by positivity) v
        have htime : 2 * (2 : ℝ) ^ n = (2 : ℝ) ^ (n + 1) := by
          rw [pow_succ]
          ring
        rw [htime, hz, norm_zero, mul_zero] at hsq
        have hnzero : ‖T ((2 : ℝ) ^ n) v‖ = 0 := by
          nlinarith [norm_nonneg (T ((2 : ℝ) ^ n) v)]
        exact ih (norm_eq_zero.mp hnzero)
  obtain ⟨n, hn⟩ := exists_nat_gt u
  have hnpow : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    exact_mod_cast nat_succ_le_two_pow n
  have hun : u ≤ (2 : ℝ) ^ n := by
    linarith
  have hvu : T u v ≠ 0 := by
    intro hz
    apply hpow n
    have hsem :
        T ((2 : ℝ) ^ n) = T ((2 : ℝ) ^ n - u) ∘L T u := by
      simpa only [sub_add_cancel] using
        h.semigroup ((2 : ℝ) ^ n - u) u (sub_nonneg.mpr hun) hu
    rw [hsem]
    simp only [ContinuousLinearMap.comp_apply, hz, map_zero]
  have hbound := norm_le_complementNorm h hu hv
  by_contra hnot
  have hnonpos : complementNorm T Ω u * ‖v‖ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hnot) (norm_nonneg v)
  exact (not_le_of_gt (norm_pos_iff.mpr hvu)) (hbound.trans hnonpos)

theorem complementNorm_nat_mul (h : IsSymmetricSemigroup T Ω)
    (hlow : ∃ v, ⟪Ω, v⟫_ℂ = 0 ∧ T 1 v ≠ 0) {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    complementNorm T Ω (n * u) = complementNorm T Ω u ^ n := by
  let N : ℝ → ℝ := complementNorm T Ω
  change N ((n : ℝ) * u) = N u ^ n
  have hzero : N 0 = 1 := by
    have hz : N 0 = N 0 ^ 2 := by
      simpa only [mul_zero] using
        (complementNorm_two_mul h (u := 0) (by norm_num))
    have hp : 0 < N 0 :=
      complementNorm_pos h hlow (u := 0) (by norm_num)
    have hz' : N 0 * 1 = N 0 * N 0 := by
      simpa only [mul_one, pow_two] using hz
    exact (mul_left_cancel₀ (ne_of_gt hp) hz').symm
  have hupper : ∀ j : ℕ, N ((j : ℝ) * u) ≤ N u ^ j := by
    intro j
    induction j with
    | zero =>
        simp only [Nat.cast_zero, zero_mul, hzero, pow_zero, le_refl]
    | succ j ih =>
        have hj : 0 ≤ (j : ℝ) * u :=
          mul_nonneg (Nat.cast_nonneg j) hu
        calc
          N (((j + 1 : ℕ) : ℝ) * u) = N ((j : ℝ) * u + u) := by
            congr 1
            push_cast
            ring
          _ ≤ N ((j : ℝ) * u) * N u :=
            complementNorm_add_le h hj hu
          _ ≤ N u ^ j * N u :=
            mul_le_mul_of_nonneg_right ih (complementNorm_nonneg h hu)
          _ = N u ^ (j + 1) := (pow_succ _ _).symm
  have hdyadic :
      ∀ k : ℕ, N ((2 : ℝ) ^ k * u) = N u ^ ((2 : ℕ) ^ k) := by
    intro k
    induction k with
    | zero =>
        simp
    | succ k ih =>
        calc
          N ((2 : ℝ) ^ (k + 1) * u) =
              N (2 * ((2 : ℝ) ^ k * u)) := by
            congr 1
            rw [pow_succ]
            ring
          _ = N ((2 : ℝ) ^ k * u) ^ 2 :=
            complementNorm_two_mul h (mul_nonneg (by positivity) hu)
          _ = (N u ^ ((2 : ℕ) ^ k)) ^ 2 := by rw [ih]
          _ = N u ^ ((2 : ℕ) ^ (k + 1)) := by
            rw [← pow_mul, pow_succ]
  have hn : n ≤ (2 : ℕ) ^ n :=
    (Nat.le_succ n).trans (nat_succ_le_two_pow n)
  have hexp : n + ((2 : ℕ) ^ n - n) = (2 : ℕ) ^ n := by
    omega
  have hcast :
      (((2 ^ n - n : ℕ) : ℝ)) = (2 : ℝ) ^ n - (n : ℝ) := by
    simp only [Nat.cast_sub hn, Nat.cast_pow, Nat.cast_ofNat]
  have hsplit :
      N u ^ n * N u ^ ((2 : ℕ) ^ n - n) ≤
        N ((n : ℝ) * u) * N u ^ ((2 : ℕ) ^ n - n) := by
    calc
      N u ^ n * N u ^ ((2 : ℕ) ^ n - n) =
          N u ^ ((2 : ℕ) ^ n) := by
        rw [← pow_add, hexp]
      _ = N ((2 : ℝ) ^ n * u) := (hdyadic n).symm
      _ = N ((n : ℝ) * u + ((2 ^ n - n : ℕ) : ℝ) * u) := by
        congr 1
        rw [hcast]
        ring
      _ ≤ N ((n : ℝ) * u) * N (((2 ^ n - n : ℕ) : ℝ) * u) :=
        complementNorm_add_le h
          (mul_nonneg (Nat.cast_nonneg n) hu)
          (mul_nonneg (Nat.cast_nonneg _) hu)
      _ ≤ N ((n : ℝ) * u) * N u ^ ((2 : ℕ) ^ n - n) :=
        mul_le_mul_of_nonneg_left (hupper ((2 : ℕ) ^ n - n))
          (complementNorm_nonneg h (mul_nonneg (Nat.cast_nonneg n) hu))
  apply le_antisymm (hupper n)
  have hp : 0 < N u ^ ((2 : ℕ) ^ n - n) :=
    pow_pos (complementNorm_pos h hlow hu) _
  have hcancel :=
    mul_le_mul_of_nonneg_right hsplit (inv_nonneg.mpr (le_of_lt hp))
  simpa only [mul_assoc, mul_inv_cancel₀ (ne_of_gt hp), mul_one] using hcancel

theorem complementNorm_antitone (h : IsSymmetricSemigroup T Ω) :
    AntitoneOn (complementNorm T Ω) (Ici 0) := by
  intro u hu w hw huw
  have hsub : 0 ≤ w - u := sub_nonneg.mpr huw
  calc
    complementNorm T Ω w = complementNorm T Ω (u + (w - u)) := by
      congr 1
      ring
    _ ≤ complementNorm T Ω u * complementNorm T Ω (w - u) :=
      complementNorm_add_le h hu hsub
    _ ≤ complementNorm T Ω u * 1 :=
      mul_le_mul_of_nonneg_left (complementNorm_le_one h hsub)
        (complementNorm_nonneg h hu)
    _ = complementNorm T Ω u := mul_one _

private lemma eq_zero_of_nat_mul_abs_bounded {a C : ℝ}
    (hbound : ∀ n : ℕ, |(n : ℝ) * a| ≤ C) : a = 0 := by
  by_contra ha
  have hapos : 0 < |a| := abs_pos.mpr ha
  obtain ⟨n, hn⟩ := exists_nat_gt (C / |a|)
  have hlt : C < (n : ℝ) * |a| := (div_lt_iff₀ hapos).mp hn
  have hle := hbound n
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [abs_mul, abs_of_nonneg hn0] at hle
  exact (not_le_of_gt hlt) hle

theorem complementNorm_eq_exp (h : IsSymmetricSemigroup T Ω)
    (hlow : ∃ v, ⟪Ω, v⟫_ℂ = 0 ∧ T 1 v ≠ 0) {u : ℝ} (hu : 0 ≤ u) :
    complementNorm T Ω u = Real.exp (-(-Real.log (complementNorm T Ω 1) * u)) := by
  let l : ℝ := Real.log (complementNorm T Ω 1)
  let a : ℝ := Real.log (complementNorm T Ω u)
  have hl : l ≤ 0 := by
    have hlog :=
      Real.log_le_log
        (complementNorm_pos h hlow (u := 1) (by norm_num))
        (complementNorm_le_one h (u := 1) (by norm_num))
    simpa only [Real.log_one] using hlog
  have hlog_nat (j : ℕ) :
      Real.log (complementNorm T Ω (j : ℝ)) = (j : ℝ) * l := by
    have hj := complementNorm_nat_mul h hlow (u := 1) (by norm_num) j
    simp only [mul_one] at hj
    rw [hj, Real.log_pow]
  have hbound : ∀ n : ℕ, |(n : ℝ) * (a - u * l)| ≤ -l := by
    intro n
    let k : ℕ := ⌊(n : ℝ) * u⌋₊
    have hnu : 0 ≤ (n : ℝ) * u :=
      mul_nonneg (Nat.cast_nonneg n) hu
    have hklo : (k : ℝ) ≤ (n : ℝ) * u := Nat.floor_le hnu
    have hkhi : (n : ℝ) * u < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hkhi' : (n : ℝ) * u ≤ ((k + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using le_of_lt hkhi
    have hlog_nu :
        Real.log (complementNorm T Ω ((n : ℝ) * u)) = (n : ℝ) * a := by
      rw [complementNorm_nat_mul h hlow hu n, Real.log_pow]
    have hupper : (n : ℝ) * a ≤ (k : ℝ) * l := by
      have hN :=
        complementNorm_antitone h (Nat.cast_nonneg k) hnu hklo
      have hlogs :=
        Real.log_le_log (complementNorm_pos h hlow hnu) hN
      rw [hlog_nu, hlog_nat] at hlogs
      exact hlogs
    have hlower : ((k : ℝ) + 1) * l ≤ (n : ℝ) * a := by
      have hN :=
        complementNorm_antitone h hnu (Nat.cast_nonneg (k + 1)) hkhi'
      have hlogs :=
        Real.log_le_log
          (complementNorm_pos h hlow (u := ((k + 1 : ℕ) : ℝ))
            (Nat.cast_nonneg (k + 1))) hN
      rw [hlog_nat, hlog_nu] at hlogs
      simpa only [Nat.cast_add, Nat.cast_one] using hlogs
    apply abs_le.mpr
    constructor
    · have hmul :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hklo) hl
      nlinarith [hlower]
    · have hmul :=
        mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (le_of_lt hkhi)) hl
      nlinarith [hupper]
  have heq : a = u * l :=
    sub_eq_zero.mp (eq_zero_of_nat_mul_abs_bounded hbound)
  calc
    complementNorm T Ω u = Real.exp a :=
      (Real.exp_log (complementNorm_pos h hlow hu)).symm
    _ = Real.exp (-(-Real.log (complementNorm T Ω 1) * u)) := by
      congr 1
      rw [heq]
      dsimp only [l]
      ring

/-- A vector whose matrix elements decay with rate `c` is contracted with the rate `c`. -/
theorem norm_apply_le_of_decay (h : IsSymmetricSemigroup T Ω) {v : H} {c C : ℝ}
    (hdecay : ∀ u, 1 ≤ u → ‖⟪v, T u v⟫_ℂ‖ ≤ C * Real.exp (-(c * u))) {u : ℝ} (hu : 0 < u) :
    ‖T u v‖ ≤ Real.exp (-(c * u)) * ‖v‖ := by
  classical
  by_cases hv0 : v = 0
  · simp [hv0]
  have hb : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let q : ℝ → ℝ := fun s => Real.exp (c * s) * ‖T s v‖ / ‖v‖
  have hq_nonneg (s : ℝ) : 0 ≤ q s := by
    dsimp only [q]
    positivity
  have hexp (s : ℝ) :
      Real.exp (c * (2 * s)) = Real.exp (c * s) ^ 2 := by
    rw [show c * (2 * s) = c * s + c * s by ring, Real.exp_add, pow_two]
  have hq_sq (s : ℝ) (hs : 0 ≤ s) : q s ^ 2 ≤ q (2 * s) := by
    dsimp only [q]
    rw [div_pow, mul_pow, hexp s]
    apply (div_le_div_iff₀ (pow_pos hb 2) hb).2
    calc
      (Real.exp (c * s) ^ 2 * ‖T s v‖ ^ 2) * ‖v‖ ≤
          (Real.exp (c * s) ^ 2 * (‖v‖ * ‖T (2 * s) v‖)) * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_apply_sq_le h hs v)
            (sq_nonneg (Real.exp (c * s))))
          (le_of_lt hb)
      _ = (Real.exp (c * s) ^ 2 * ‖T (2 * s) v‖) * ‖v‖ ^ 2 := by
        ring
  have hq_decay (s : ℝ) (hs : 0 ≤ s) (hs2 : 1 ≤ 2 * s) :
      q s ^ 2 ≤ C / ‖v‖ ^ 2 := by
    have hmat : ‖T s v‖ ^ 2 ≤ C * Real.exp (-(c * (2 * s))) := by
      rw [norm_apply_sq_eq_matrix h hs v]
      exact hdecay (2 * s) hs2
    have hnum : Real.exp (c * s) ^ 2 * ‖T s v‖ ^ 2 ≤ C := by
      calc
        Real.exp (c * s) ^ 2 * ‖T s v‖ ^ 2 ≤
            Real.exp (c * s) ^ 2 * (C * Real.exp (-(c * (2 * s)))) :=
          mul_le_mul_of_nonneg_left hmat (sq_nonneg _)
        _ = C := by
          rw [← hexp s]
          calc
            Real.exp (c * (2 * s)) * (C * Real.exp (-(c * (2 * s)))) =
                C * (Real.exp (c * (2 * s)) * Real.exp (-(c * (2 * s)))) := by
              ring
            _ = C := by
              rw [← Real.exp_add]
              simp
    dsimp only [q]
    rw [div_pow, mul_pow]
    exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
  have hqpow :
      ∀ k : ℕ, q u ^ ((2 : ℕ) ^ k) ≤ q ((2 : ℝ) ^ k * u) := by
    intro k
    induction k with
    | zero =>
        simp only [pow_zero, pow_one, one_mul, le_refl]
    | succ k ih =>
        calc
          q u ^ ((2 : ℕ) ^ (k + 1)) = (q u ^ ((2 : ℕ) ^ k)) ^ 2 := by
            rw [pow_succ (2 : ℕ) k, pow_mul]
          _ ≤ q ((2 : ℝ) ^ k * u) ^ 2 := by
            simpa only [pow_two] using
              mul_le_mul ih ih (pow_nonneg (hq_nonneg u) _)
                (hq_nonneg ((2 : ℝ) ^ k * u))
          _ ≤ q (2 * ((2 : ℝ) ^ k * u)) :=
            hq_sq _ (by positivity)
          _ = q ((2 : ℝ) ^ (k + 1) * u) := by
            congr 1
            rw [pow_succ]
            ring
  obtain ⟨k0, hk0⟩ := exists_nat_gt (1 / u)
  have hlarge (k : ℕ) (hk : k0 ≤ k) :
      1 ≤ 2 * ((2 : ℝ) ^ k * u) := by
    have hnat : k0 ≤ (2 : ℕ) ^ k :=
      hk.trans ((Nat.le_succ k).trans (nat_succ_le_two_pow k))
    have hcast : (k0 : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast hnat
    have ht : 1 < (k0 : ℝ) * u := (div_lt_iff₀ hu).mp hk0
    have hmul := mul_le_mul_of_nonneg_right hcast (le_of_lt hu)
    linarith
  have hbounded (k : ℕ) (hk : k0 ≤ k) :
      q u ^ ((2 : ℕ) ^ (k + 1)) ≤ C / ‖v‖ ^ 2 := by
    calc
      q u ^ ((2 : ℕ) ^ (k + 1)) = (q u ^ ((2 : ℕ) ^ k)) ^ 2 := by
        rw [pow_succ (2 : ℕ) k, pow_mul]
      _ ≤ q ((2 : ℝ) ^ k * u) ^ 2 := by
        simpa only [pow_two] using
          mul_le_mul (hqpow k) (hqpow k) (pow_nonneg (hq_nonneg u) _)
            (hq_nonneg ((2 : ℝ) ^ k * u))
      _ ≤ C / ‖v‖ ^ 2 :=
        hq_decay _ (by positivity) (hlarge k hk)
  have hqu : q u ≤ 1 := by
    by_contra hnot
    have ha : 1 < q u := lt_of_not_ge hnot
    have hdelta : 0 < q u - 1 := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((C / ‖v‖ ^ 2) / (q u - 1))
    let k : ℕ := n + k0
    have hnk : n ≤ k + 1 := by
      dsimp only [k]
      omega
    have hnexp : n ≤ (2 : ℕ) ^ (k + 1) :=
      hnk.trans ((Nat.le_succ (k + 1)).trans (nat_succ_le_two_pow (k + 1)))
    have hcast : (n : ℝ) ≤ (((2 : ℕ) ^ (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnexp
    have hstrict : C / ‖v‖ ^ 2 < (n : ℝ) * (q u - 1) :=
      (div_lt_iff₀ hdelta).mp hn
    have hmul :=
      mul_le_mul_of_nonneg_right hcast (le_of_lt hdelta)
    have hBernoulli :=
      one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ q u by linarith)
        ((2 : ℕ) ^ (k + 1))
    have hbound := hbounded k (by dsimp only [k]; omega)
    linarith
  have hweighted : Real.exp (c * u) * ‖T u v‖ ≤ ‖v‖ := by
    have hh : Real.exp (c * u) * ‖T u v‖ ≤ (1 : ℝ) * ‖v‖ :=
      (div_le_iff₀ hb).mp hqu
    simpa only [one_mul] using hh
  calc
    ‖T u v‖ = Real.exp (-(c * u)) * (Real.exp (c * u) * ‖T u v‖) := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    _ ≤ Real.exp (-(c * u)) * ‖v‖ :=
      mul_le_mul_of_nonneg_left hweighted (le_of_lt (Real.exp_pos _))

/-- **The gap.**  The matrix elements of a dense set of vectors orthogonal to the vacuum decay with
rate `c`.  Then the vacuum is simple and the semigroup has a gap `m ≥ c`. -/
theorem exists_gap (h : IsSymmetricSemigroup T Ω)
    (hlow : ∃ v, ⟪Ω, v⟫_ℂ = 0 ∧ T 1 v ≠ 0) (D : Set H) (hD : ∀ v ∈ D, ⟪Ω, v⟫_ℂ = 0)
    (hdense : ∀ v, ⟪Ω, v⟫_ℂ = 0 → v ∈ closure D) {c : ℝ} (hc : 0 < c)
    (hdecay : ∀ v ∈ D, ∃ C : ℝ, ∀ u, 1 ≤ u → ‖⟪v, T u v⟫_ℂ‖ ≤ C * Real.exp (-(c * u))) :
    ∃ m, c ≤ m ∧ (∀ v, (∀ u, 0 ≤ u → T u v = v) → ∃ a : ℂ, v = a • Ω) ∧
      ∀ u, 0 ≤ u → IsLUB {r : ℝ | ∃ v, ⟪Ω, v⟫_ℂ = 0 ∧ ‖v‖ ≤ 1 ∧ r = ‖T u v‖}
        (Real.exp (-(m * u))) := by
  classical
  have hclosed :
      IsClosed {v : H | ‖T 1 v‖ ≤ Real.exp (-c) * ‖v‖} :=
    isClosed_le (T 1).continuous.norm (continuous_const.mul continuous_norm)
  have hDsub :
      D ⊆ {v : H | ‖T 1 v‖ ≤ Real.exp (-c) * ‖v‖} := by
    intro v hv
    change ‖T 1 v‖ ≤ Real.exp (-c) * ‖v‖
    obtain ⟨C, hCv⟩ := hdecay v hv
    simpa only [mul_one] using
      (norm_apply_le_of_decay h (v := v) (c := c) (C := C) hCv
        (u := 1) (by norm_num))
  have hbound :
      ∀ v, ⟪Ω, v⟫_ℂ = 0 → ‖T 1 v‖ ≤ Real.exp (-c) * ‖v‖ := by
    intro v hv
    exact (closure_minimal hDsub hclosed) (hdense v hv)
  have hN : complementNorm T Ω 1 ≤ Real.exp (-c) := by
    apply (isLUB_complementNorm h (u := 1) (by norm_num)).2
    rintro r ⟨v, hv, hv1, rfl⟩
    calc
      ‖T 1 v‖ ≤ Real.exp (-c) * ‖v‖ := hbound v hv
      _ ≤ Real.exp (-c) * 1 :=
        mul_le_mul_of_nonneg_left hv1 (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-c) := mul_one _
  have hcm : c ≤ -Real.log (complementNorm T Ω 1) := by
    have hlog :=
      Real.log_le_log
        (complementNorm_pos h hlow (u := 1) (by norm_num)) hN
    rw [Real.log_exp] at hlog
    linarith
  have hNlt : complementNorm T Ω 1 < 1 := by
    have hexp : Real.exp (-c) < Real.exp 0 :=
      Real.exp_lt_exp.mpr (by linarith)
    exact hN.trans_lt (by simpa only [Real.exp_zero] using hexp)
  refine ⟨-Real.log (complementNorm T Ω 1), hcm, ?_, ?_⟩
  · intro v hfixed
    let a : ℂ := ⟪Ω, v⟫_ℂ
    let w : H := v - a • Ω
    have hw : ⟪Ω, w⟫_ℂ = 0 := by
      dsimp only [w]
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
        h.norm_vacuum]
      simp [a]
    have hfixedw : T 1 w = w := by
      dsimp only [w]
      rw [map_sub, map_smul, hfixed 1 (by norm_num),
        h.invariant 1 (by norm_num)]
    have hwbound :=
      norm_le_complementNorm h (u := 1) (by norm_num) hw
    rw [hfixedw] at hwbound
    have hwzero : w = 0 := by
      by_contra hwne
      have hstrict :=
        mul_lt_mul_of_pos_right hNlt (norm_pos_iff.mpr hwne)
      have hstrict' :
          complementNorm T Ω 1 * ‖w‖ < ‖w‖ := by
        simpa only [one_mul] using hstrict
      exact (not_lt_of_ge hwbound) hstrict'
    have hsub : v - a • Ω = 0 := hwzero
    exact ⟨a, sub_eq_zero.mp hsub⟩
  · intro u hu
    rw [← complementNorm_eq_exp h hlow hu]
    exact isLUB_complementNorm h hu

end IsingMag.Semigroup
