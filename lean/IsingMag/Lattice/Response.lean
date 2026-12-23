-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Averages
public import IsingMag.Lattice.GHS
public import IsingMag.Lattice.EquationOfState

/-!
# The response to a constant field, and Lemma 3.1

* `exists_magnetization_le`: the magnetization at the field `t / s_R` is at most a constant times
  `s_R / R³`, uniformly for `t` in a compact interval and `R ≥ 1` (2.3).
* `exists_oscillation`: Lemma 3.1, the oscillation bound in a constant field.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β Δ : ℝ}

/-- The constant field. -/
abbrev constField (h : ℝ) : Site → ℝ := fun _ => h

/-- The magnetization at the magnetic scale, uniformly on compact intervals and for all `R ≥ 1`. -/
theorem exists_magnetization_le (hβ : 0 ≤ β) (hmom : ZeroFieldMoments (stateCorr β) Δ)
    (hplusb : PlusBoundaryBound (stateCorr β) (plusMean β)) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ R t : ℝ, 1 ≤ R → 0 ≤ t → t ≤ t₁ →
      magnetization β (t / blockScale (stateCorr β) R)
        ≤ C * (blockScale (stateCorr β) R / R ^ 3) := by
  have hplus := tendsto_plusMean hβ hmom hplusb
  have hmono := magnetization_mono dingSongSunComparison hβ hplus
  obtain ⟨P, m, μ, M, hM, -, hm, -, hall, -⟩ := equation_of_state_at hβ Δ hmom hplusb
  -- the function of the equation of state is the magnetization
  have hmag : ∀ h, m h = magnetization β h := fun h =>
    tendsto_nhds_unique (hm h (fun _ _ => 0) fun _ _ => by simp)
      (tendsto_magnetization dingSongSunComparison hβ hplus h fun _ _ => 0)
  have hlim : Tendsto (fun R => bScale (blockScale (stateCorr β)) R
      * m (t₁ / blockScale (stateCorr β) R)) atTop (𝓝 (M * t₁ ^ pExp Δ)) := by
    have h := (hall 0).1
    simp only [iteratedDeriv_zero] at h
    exact h.tendsto_at (Set.mem_Ioi.mpr ht₁)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hlim.eventually_lt_const (lt_add_one _))
  have hM0 : 0 ≤ M * t₁ ^ pExp Δ := mul_nonneg hM.le (Real.rpow_nonneg ht₁.le _)
  refine ⟨M * t₁ ^ pExp Δ + 1 + max R₁ 1 ^ 3, by positivity, fun R t hR ht0 ht => ?_⟩
  have hs := blockScale_pos hβ hR
  have hR0 : (0 : ℝ) < R := by linarith
  have h1 : magnetization β (t / blockScale (stateCorr β) R)
      ≤ magnetization β (t₁ / blockScale (stateCorr β) R) :=
    hmono (div_le_div_of_nonneg_right ht hs.le)
  refine h1.trans ?_
  rcases le_or_gt R₁ R with hRR | hRR
  · have h2 := (hR₁ R hRR).le
    rw [hmag, bScale, div_mul_eq_mul_div, div_le_iff₀ hs] at h2
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ hs.le)
    have : 0 ≤ max R₁ 1 ^ 3 := by positivity
    linarith
  · have h3 : magnetization β (t₁ / blockScale (stateCorr β) R) ≤ 1 :=
      le_of_tendsto' (tendsto_free_magnetization dingSongSunComparison hβ hplus _) fun n =>
        (abs_le.mp (abs_boxMean_le_one β _ _ _)).2
    have h4 : 1 ≤ blockScale (stateCorr β) R := by
      have h5 := one_le_pairSum hβ hR
      rw [← blockScale_sq hβ hR] at h5
      nlinarith
    have h6 : R ^ 3 ≤ max R₁ 1 ^ 3 := by
      gcongr
      exact hRR.le.trans (le_max_left _ _)
    refine h3.trans ?_
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    nlinarith [mul_nonneg (add_nonneg hM0 zero_le_one) hs.le,
      mul_le_mul h6 h4 zero_le_one (by positivity : (0 : ℝ) ≤ max R₁ 1 ^ 3)]

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

theorem stateExpect_spin (h : ℝ) (x : Site) :
    stateExpect β (constField h) (fun σ => spin (σ x)) = magnetization β h :=
  tendsto_nhds_unique (tendsto_boxExpect_cube hβ hplus (constField h) (continuous_spin_apply x))
    (tendsto_boxMean_const hβ hplus h x)

theorem covar_linearSum_right (g : Site → ℝ) {F : (Site → Bool) → ℝ} (hF : Continuous F)
    (Q : Finset Site) (d : Site → ℝ) :
    covar β g F (linearSum Q d) = ∑ y ∈ Q, d y * covar β g F fun σ => spin (σ y) := by
  have hint : ∀ {G : (Site → Bool) → ℝ}, Continuous G →
      Integrable G (fieldState β g : Measure (Site → Bool)) := fun hG =>
    integrable_of_continuous hG _
  have hlin : Continuous (linearSum Q d) :=
    (isLocal_of_dependsOn (dependsOn_linearSum Q d)).continuous
  rw [covar_eq β g hF hlin]
  have h1 : (fun σ => F σ * linearSum Q d σ) = fun σ => ∑ y ∈ Q, d y * (F σ * spin (σ y)) := by
    funext σ
    rw [linearSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : stateExpect β g (fun σ => F σ * linearSum Q d σ)
      = ∑ y ∈ Q, d y * stateExpect β g fun σ => F σ * spin (σ y) := by
    rw [h1, stateExpect, integral_finset_sum]
    · exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _
    · exact fun y _ => (hint (hF.mul (continuous_spin_apply y))).const_mul _
  have h3 : stateExpect β g (linearSum Q d) = ∑ y ∈ Q, d y * stateExpect β g fun σ => spin (σ y) := by
    unfold linearSum
    rw [stateExpect, integral_finset_sum _ fun y _ => (hint (continuous_spin_apply y)).const_mul _]
    exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _
  rw [h2, h3, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [covar_eq β g hF (continuous_spin_apply y)]
  ring

end State

end IsingMag
