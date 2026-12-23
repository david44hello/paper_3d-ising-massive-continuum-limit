-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PairBounds
public import IsingMag.Lattice.RadialTest

/-!
# Covariances of block spins against covariances of smears

Covariances of spins are nonnegative, so a covariance of two linear combinations of spins with
nonnegative coefficients increases with the coefficients.

* `exists_block_far`: this covariance is at most a constant times `exp (-c |z| / R)` when
  `|z| ≥ 2 R`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {β : ℝ}

/-- The block spin of the cube of radius `a` about `z`. -/
noncomputable abbrev cubeSpin (β : ℝ) (z : Site) (a : ℕ) : (Site → Bool) → ℝ :=
  blockSpin (closedCube z a) (avg β a)

/-- The coefficient of the block spins of radius `a`. -/
noncomputable def blockCoef (β : ℝ) (a : ℕ) : ℝ := (((2 * a + 1) ^ 3 : ℕ) * √(avg β a))⁻¹

theorem cubeSpin_eq (β : ℝ) (z : Site) (a : ℕ) :
    cubeSpin β z a = linearSum (closedCube z a) fun _ => blockCoef β a := by
  funext σ
  change (∑ x ∈ closedCube z a, spin (σ x)) / ((closedCube z a).card * √(avg β a)) = _
  rw [linearSum, div_eq_inv_mul, Finset.mul_sum, card_closedCube]
  rfl

theorem blockCoef_nonneg (β : ℝ) (a : ℕ) : 0 ≤ blockCoef β a := by
  unfold blockCoef
  positivity

section Monotone

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- The covariance of linear combinations of spins increases with nonnegative coefficients. -/
theorem covar_linearSum_mono (h : ℝ) {A A' B B' : Finset Site} {d d' e e' : Site → ℝ}
    (hA : A ⊆ A') (hB : B ⊆ B') (he : ∀ x, 0 ≤ e x) (hd' : ∀ x, 0 ≤ d' x)
    (he' : ∀ x, 0 ≤ e' x) (hdd : ∀ x ∈ A, d x ≤ d' x) (hee : ∀ x ∈ B, e x ≤ e' x) :
    covar β (constField h) (linearSum A d) (linearSum B e)
      ≤ covar β (constField h) (linearSum A' d') (linearSum B' e') := by
  have hK : ∀ y : Site, 0 ≤ covar β (constField h) (fun σ => spin (σ 0)) fun σ => spin (σ y) :=
    fun y => covar_nonneg hβ hplus _ (continuous_spin_apply 0) (continuous_spin_apply y)
      (spin_monotone 0) (spin_monotone y)
  rw [covar_linearSum_linearSum hβ hplus, covar_linearSum_linearSum hβ hplus]
  refine (Finset.sum_le_sum fun x hx => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hA fun x _ _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (hd' x) (he' y)) (hK _))
  refine (Finset.sum_le_sum fun y hy => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hB fun y _ _ =>
      mul_nonneg (mul_nonneg (hd' x) (he' y)) (hK _))
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hdd x hx) (hee y hy) (he y) (hd' x)) (hK _)

end Monotone

/-! ### Norms of scaled sites -/

theorem scaled_eq_smul (R : ℝ) (z : Site) : scaled R z = R⁻¹ • scaled 1 z := by
  ext i
  simp only [scaled, PiLp.smul_apply, smul_eq_mul]
  rw [div_one, div_eq_inv_mul]

theorem norm_scaled {R : ℝ} (hR : 0 < R) (z : Site) : ‖scaled R z‖ = ‖scaled 1 z‖ / R := by
  rw [scaled_eq_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div]

theorem scaled_sub (R : ℝ) (x y : Site) : scaled R (x - y) = scaled R x - scaled R y := by
  ext i
  simp only [scaled, Pi.sub_apply, PiLp.sub_apply]
  push_cast
  ring

theorem norm_scaled_le {R : ℝ} (hR : 0 < R) (z : Site) : ‖scaled R z‖ ≤ 2 * (‖z‖ / R) := by
  refine norm_le_two_mul (div_nonneg (norm_nonneg _) hR.le) fun i => ?_
  have h1 : |(z i : ℝ)| ≤ ‖z‖ := by
    have h := norm_le_pi_norm z i
    rwa [Int.norm_eq_abs] at h
  change |(z i : ℝ) / R| ≤ _
  rw [abs_div, abs_of_pos hR]
  exact div_le_div_of_nonneg_right h1 hR.le

/-! ### Blocks and smears -/

/-- A smear of a compactly supported test as a linear combination of spins. -/
theorem smear_eq_linearSum (s : ℝ) {R : ℝ} (hR : 1 ≤ R) {f : 𝓢(Space, ℝ)}
    (hf : HasCompactSupport f) : (fun σ => blockField s R σ f)
      = linearSum (testSites f R) fun z => s⁻¹ * f (scaled R z) :=
  funext fun σ => blockField_eq_sum s hR σ hf subset_rfl

/-- On the block about `z` the translate by `v` of the test is one. -/
theorem translate_eq_one {lam R : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 4) (hR : 0 < R)
    {z x : Site} {v : Space} (hv : ‖scaled R z - v‖ ≤ 1 / 2) (hx : x ∈ closedCube z ⌊lam * R⌋₊) :
    pullTest (translation v) radialTest (scaled R x) = 1 := by
  rw [pullTest_apply, translation_apply]
  refine radialTest_eq_one ?_
  have h1 : ‖x - z‖ ≤ lam * R := by
    rw [← dist_eq_norm]
    exact (mem_closedCube.mp hx).trans (Nat.floor_le (by positivity))
  have h2 : ‖scaled R x - scaled R z‖ ≤ 1 / 2 := by
    rw [← scaled_sub]
    refine (norm_scaled_le hR _).trans ?_
    have h3 : ‖x - z‖ / R ≤ lam := by rwa [div_le_iff₀ hR]
    linarith
  calc ‖scaled R x - v‖ = ‖(scaled R x - scaled R z) + (scaled R z - v)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖scaled R x - scaled R z‖ + ‖scaled R z - v‖ := norm_add_le _ _
    _ ≤ 1 := by linarith

theorem translation_zero_test : pullTest (translation 0) radialTest = radialTest := by
  ext x
  rw [pullTest_apply, translation_apply, sub_zero]

section Critical

variable {Δ : ℝ} (hin : CriticalInputs Δ)

include hin

/-- The coefficient of the block spins is at most a constant divided by `s_R`. -/
theorem exists_blockCoef_le {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 4) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ R : ℝ, lam⁻¹ ≤ R →
      blockCoef criticalCoupling ⌊lam * R⌋₊ ≤ κ * (criticalScale R)⁻¹ := by
  have hβ := criticalCoupling_nonneg
  obtain ⟨ε, K, hA⟩ := exists_avgBounds hβ hin.pair hin.ratio
  obtain ⟨C, hC, hscale⟩ := hA.exists_blockScale_sq_le hβ
  have hK := hA.K_pos hβ
  refine ⟨√(C * K) / lam ^ 3, by positivity, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := by
    refine le_trans ?_ hR
    rw [one_le_inv₀ hlam]
    linarith
  have hR0 : 0 < R := by linarith
  have hlR : 1 ≤ lam * R := by
    rw [inv_le_iff_one_le_mul₀ hlam] at hR
    linarith
  set a := ⌊lam * R⌋₊ with ha
  have ha1 : 1 ≤ a := Nat.le_floor (by simpa using hlR)
  have haR : a ≤ ⌊R⌋₊ := Nat.floor_mono (by nlinarith)
  have hAa := avg_pos hβ ha1
  have hs : 0 < criticalScale R := blockScale_pos hβ hR1
  have hsq : criticalScale R ^ 2 ≤ C * (R ^ 6 * avg criticalCoupling ⌊R⌋₊) := hscale R hR1
  have hN : (lam * R) ^ 3 ≤ (((2 * a + 1) ^ 3 : ℕ) : ℝ) := by
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    have h1 := Nat.lt_floor_add_one (lam * R)
    rw [← ha] at h1
    have h2 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    linarith
  have hroot : criticalScale R ≤ √(C * K) * R ^ 3 * √(avg criticalCoupling a) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hAa.le]
    refine hsq.trans ?_
    calc C * (R ^ 6 * avg criticalCoupling ⌊R⌋₊)
        ≤ C * (R ^ 6 * (K * avg criticalCoupling a)) := by
          have := hA.avg_le hβ ha1 haR
          gcongr
      _ = C * K * (R ^ 3) ^ 2 * avg criticalCoupling a := by ring
  have hS : 0 < √(avg criticalCoupling a) := Real.sqrt_pos.mpr hAa
  rw [blockCoef, ← div_eq_mul_inv, le_div_iff₀ hs, inv_mul_le_iff₀ (by positivity)]
  calc criticalScale R ≤ √(C * K) * R ^ 3 * √(avg criticalCoupling a) := hroot
    _ = (lam * R) ^ 3 * √(avg criticalCoupling a) * (√(C * K) / lam ^ 3) := by field_simp
    _ ≤ _ := by gcongr

end Critical

end IsingMag
