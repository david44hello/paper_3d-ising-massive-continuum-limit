-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.GapAxis
public import IsingMag.Limit.GapSteps
public import IsingMag.Lattice.TwoShells

/-!
# Propagation over two shells for a scaling family

`ScalingFamily.rate_below`: the decay of the ranges of the normalized indicators of one block at the
rate `m` gives exponential decay of the pair covariance at every rate below `m`.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {ι : Type*} {l : Filter ι} {β R : ι → ℝ} {Q : ProbabilityMeasure TemperedField} {Δ : ℝ}

/-- **Propagation over two shells.**  The decay (6.3) of the normalized indicators of one block at the
rate `m` gives exponential decay of the pair covariance at every rate below `m`. -/
theorem ScalingFamily.rate_below (hF : ScalingFamily l β R Q) (hin : CriticalInputs Δ)
    (hodds' : WeakOdds) {m lam : ℝ} (hlam : 0 < lam) (hpinned : FamilyPinnedDecay l β R m lam) {ν : ℝ}
    (hν0 : 0 < ν) (hν : ν < m) : FamilyRateBelow l β R ν := by
  obtain ⟨C, hC, hdecay⟩ := hpinned
  -- the width of the gap between the shells
  obtain ⟨ρ, hρ, hρ8, hρν⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ ν * (1 + 2 * ρ) < m := by
    have h1 : 0 < (m - ν) / (4 * ν) := div_pos (by linarith) (by positivity)
    refine ⟨min (1 / 8) ((m - ν) / (4 * ν)), lt_min (by norm_num) h1, min_le_left _ _, ?_⟩
    have h2 : ν * min (1 / 8) ((m - ν) / (4 * ν)) ≤ (m - ν) / 4 := by
      calc ν * min (1 / 8) ((m - ν) / (4 * ν)) ≤ ν * ((m - ν) / (4 * ν)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hν0.le
        _ = (m - ν) / 4 := by field_simp
    nlinarith
  obtain ⟨c, hc, hodds⟩ := gap_exists_shellOdds hodds' hρ
  -- the radius `r`
  set G : ℝ := 2 * (Real.exp c * (Real.exp c - 1)) with hG
  have hG0 : 0 ≤ G := by
    have : 0 ≤ Real.exp c - 1 := by linarith [Real.add_one_le_exp c]
    positivity
  obtain ⟨r, hr, hrA⟩ := exists_large_radius (A := (40 / lam) ^ 6 * (2 * C) * G)
    (κ := m - ν * (1 + 2 * ρ)) (by linarith) (max 1 (2 * lam))
  have hr1 : 1 < r := (le_max_left _ _).trans_lt hr
  have hrlam : 2 * lam < r := (le_max_right _ _).trans_lt hr
  have hr0 : 0 < r := by linarith
  set N : ℝ := (40 * r / lam) ^ 3 with hN
  have hN0 : 0 ≤ N := by positivity
  set q : ℝ := Real.exp (-(ν * (1 + 2 * ρ) * r)) with hq
  have hcontr : N * (2 * (C * Real.exp (-(m * r)))) * (N * G) ≤ q := by
    have h1 : Real.exp (-(m * r)) = Real.exp (-((m - ν * (1 + 2 * ρ)) * r)) * q := by
      rw [hq, ← Real.exp_add]; congr 1; ring
    calc N * (2 * (C * Real.exp (-(m * r)))) * (N * G)
        = (40 / lam) ^ 6 * (2 * C) * G * r ^ 6 * Real.exp (-((m - ν * (1 + 2 * ρ)) * r)) * q := by
          rw [h1, hN]; ring
      _ ≤ 1 * q := mul_le_mul_of_nonneg_right hrA (Real.exp_pos _).le
      _ = q := one_mul q
  filter_upwards [hdecay r hr1.le, hF.eventually_state hin,
    hF.scale.eventually_ge_atTop (2 / (ρ * r)), hF.scale.eventually_ge_atTop (1 / lam)]
    with i hRdecay hstate hRρ hRlam
  obtain ⟨hβ0, hβi, hplus, hR1⟩ := hstate
  have hβ := hβ0.le
  set R := R i with hRdef
  set β := β i with hβdef
  have hR0 : 0 < R := by linarith
  set T : ℝ := r * R with hT
  have hT1 : 1 ≤ T := by nlinarith
  have hρT : 2 ≤ ρ * T := by
    rw [div_le_iff₀ (by positivity)] at hRρ
    calc 2 ≤ R * (ρ * r) := hRρ
      _ = ρ * T := by rw [hT]; ring
  -- the radius of the blocks
  set a : ℕ := blockRadius lam R with ha
  have hlamR : 1 ≤ lam * R := by
    rw [div_le_iff₀ hlam] at hRlam; linarith
  have ha1 : 1 ≤ a := Nat.le_floor (by exact_mod_cast hlamR)
  have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have haR : (a : ℝ) ≤ lam * R := Nat.floor_le (by linarith)
  have haR' : lam * R / 2 ≤ a := by
    have : lam * R < a + 1 := Nat.lt_floor_add_one _
    linarith
  have haT : 2 * (a : ℝ) < T := by
    calc 2 * (a : ℝ) ≤ 2 * lam * R := by linarith
      _ < r * R := mul_lt_mul_of_pos_right hrlam hR0
  have hT2 : (1 + ρ) * T = T + ρ * T := by ring
  have hρT8 : ρ * T ≤ T / 8 := by nlinarith
  -- one step of the contraction
  have hstep : ∀ (F : (Site → Bool) → ℝ), Continuous F → Monotone F → ∀ w : Site,
      DependsOn F {x : Site | 2 * T ≤ siteNorm (x - w)} → ∀ Y, 0 ≤ Y →
      (∀ z, siteNorm (z - w) ≤ (1 + 2 * ρ) * T →
        stateRange β (constField 0) (closedCube z a) F ≤ Y) →
      stateRange β (constField 0) (closedCube w a) F ≤ q * Y := by
    intro F hF hmono w hdep Y hY0 hY
    have h1 := stateRange_le_inner hβ hplus 0 (w := w) (N := N)
      (δ := C * Real.exp (-(m * r))) ha1 haT (by positivity) hRdecay
      (card_shellPatches_le hlam hr0 ha1 haR' (by linarith) (by linarith)) hF hmono
      (dependsOn_mono_set (fun y hy => by
        have h2 : 2 * T ≤ siteNorm (y - w) := hy
        show T ≤ siteNorm (y - w)
        linarith) hdep)
    have h2 := stateRange_le_outer hβ hplus (constField 0) (w := w) (s := T + 1)
      (s' := (1 + ρ) * T) (N := N) (Y := Y) ha1 (by linarith) hc (hodds β hβ hβi w T hT1 hρT)
      (card_shellPatches_le hlam hr0 ha1 haR' (by linarith) (by linarith)) hF hmono
      (dependsOn_mono_set (fun y hy => by
        have h2 : 2 * T ≤ siteNorm (y - w) := hy
        show (1 + ρ) * T ≤ siteNorm (y - w)
        linarith) hdep) hY0 fun z hz => hY z (by
          have h3 := (mem_euclidShell.mp hz).2
          have h4 : (1 + 2 * ρ) * T = T + ρ * T + ρ * T := by ring
          linarith)
    calc _ ≤ _ := h1
      _ ≤ N * (2 * (C * Real.exp (-(m * r)))) * (N * G * Y) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = N * (2 * (C * Real.exp (-(m * r)))) * (N * G) * Y := by ring
      _ ≤ q * Y := mul_le_mul_of_nonneg_right hcontr hY0
  refine ⟨2 * Real.exp (ν * (3 + 2 * ρ) * r), fun x => ?_⟩
  set f : Site → ℝ := fun w =>
    stateRange β (constField 0) (closedCube w a) fun σ => spin (σ x) with hf
  have hf2 : ∀ w, f w ≤ 2 := fun w => stateRange_le_two hβ hplus _ _ (continuous_spin_apply x)
    fun σ => by cases σ x <;> norm_num [spin]
  set D : ℝ := (1 + 2 * ρ) * T with hD
  have hD0 : 0 < D := by positivity
  have hiter := iterate_contraction (f := f) (x := x) (q := q) (ℓ := 2 * T) (D := D)
    (Real.exp_pos _).le hD0.le hf2 fun w hw Y hY0 hY =>
      hstep _ (continuous_spin_apply x) (spin_monotone x) w
        (dependsOn_mono_set (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hw)
          (dependsOn_spin x)) Y hY0 hY
  -- the number of steps
  set k : ℕ := ⌊(siteNorm x - 2 * T) / D⌋₊ with hk
  have hk1 : siteNorm x - 2 * T < (k + 1) * D := by
    rw [← div_lt_iff₀ hD0]; exact Nat.lt_floor_add_one _
  have hfk : f 0 ≤ q ^ k * 2 := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, pow_zero, one_mul]; exact hf2 0
    · refine hiter k 0 ?_
      have h1 : 0 ≤ (siteNorm x - 2 * T) / D := by
        by_contra hneg
        rw [hk, Nat.floor_of_nonpos (not_le.mp hneg).le] at h0
        exact lt_irrefl _ h0
      have h2 := Nat.floor_le h1
      rw [← hk, le_div_iff₀ hD0] at h2
      rw [sub_zero]
      linarith
  have hqk : q ^ k ≤ Real.exp (ν * (3 + 2 * ρ) * r) * Real.exp (-(ν * siteNorm x / R)) := by
    rw [hq, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : siteNorm x / R ≤ 2 * r + (k + 1) * ((1 + 2 * ρ) * r) := by
      rw [div_le_iff₀ hR0]
      calc siteNorm x ≤ 2 * T + (k + 1) * D := by linarith
        _ = (2 * r + (k + 1) * ((1 + 2 * ρ) * r)) * R := by rw [hD, hT]; ring
    have h2 := mul_le_mul_of_nonneg_left h1 hν0.le
    rw [mul_div_assoc]
    linarith
  calc pairCov β 0 x ≤ |pairCov β 0 x| := le_abs_self _
    _ ≤ f 0 := abs_pairCov_le_range hβ hplus 0 x a
    _ ≤ q ^ k * 2 := hfk
    _ ≤ Real.exp (ν * (3 + 2 * ρ) * r) * Real.exp (-(ν * siteNorm x / R)) * 2 :=
        mul_le_mul_of_nonneg_right hqk two_pos.le
    _ = 2 * Real.exp (ν * (3 + 2 * ρ) * r) * Real.exp (-(ν * siteNorm x / R)) := by ring

end IsingMag
