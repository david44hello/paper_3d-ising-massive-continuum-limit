-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.GapUpper
public import IsingMag.Limit.GapCovariance
public import IsingMag.Limit.GapRecursion
public import IsingMag.Limit.GapShells

/-!
# The gap of the limit law is the limit of the lattice masses in units of the scale

`ScalingFamily.exists_gap`: for a scaling family the limit law has a simple vacuum and a positive gap
`m`, and `R i` times the inverse correlation length along an axis converges to `m`.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingMag

variable {ι : Type*} {l : Filter ι} {β R : ι → ℝ} {Q : ProbabilityMeasure TemperedField} {Δ : ℝ}

/-- A rate of exponential decay in the Euclidean norm is at most the rate along the axis. -/
theorem gap_rate_le_mass {K : Site → ℝ} {M ν C : ℝ} (hpos : ∀ j : ℕ, 0 < K (axisPoint j))
    (hlim : Tendsto (fun j : ℕ => -Real.log (K (axisPoint j)) / j) atTop (𝓝 M))
    (hC : ∀ x : Site, K x ≤ C * Real.exp (-(ν * siteNorm x))) : ν ≤ M := by
  have hC0 : 0 < C := pos_of_mul_pos_left ((hpos 0).trans_le (hC _)) (Real.exp_pos _).le
  have hlog : Tendsto (fun j : ℕ => ν - Real.log C / j) atTop (𝓝 (ν - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [sub_zero] at hlog
  refine le_of_tendsto_of_tendsto hlog hlim ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have h1 := hC (axisPoint j)
  have h2 : siteNorm (axisPoint j) = j := siteNorm_axisPoint_nat j
  rw [h2] at h1
  have h3 := Real.log_le_log (hpos _) h1
  rw [Real.log_mul hC0.ne' (Real.exp_pos _).ne', Real.log_exp] at h3
  rw [le_div_iff₀ hj0, sub_mul, div_mul_cancel₀ _ hj0.ne']
  linarith

/-- **The lattice masses converge to the gap**, for a given gap of the limit law. -/
theorem ScalingFamily.tendsto_mass [l.NeBot] (hF : ScalingFamily l β R Q) (hin : CriticalInputs Δ)
    (hodds : WeakOdds) {m : ℝ} (hm : 0 < m) (hgap : HasMassGap (Q : Measure TemperedField) m) :
    Tendsto (fun i => R i * thermalMass (β i)) l (𝓝 m) := by
  obtain ⟨lam, hlam, hpinned⟩ := hF.exists_pinned_decay hin hodds hm fun lam h0 h1 =>
    hF.block_decay hin hm hgap h0 h1
  obtain ⟨c, -, hmass⟩ := hF.axis_mass hin
  refine tendsto_order.mpr ⟨fun ν hν => ?_, fun ν hν => ?_⟩
  · obtain ⟨ν', h1, h2⟩ := exists_between (max_lt hν hm)
    have h0 : 0 < ν' := (le_max_right _ _).trans_lt h1
    filter_upwards [hF.rate_below hin hodds hlam hpinned h0 h2, hmass, hF.eventually_state hin]
      with i hrate hi hstate
    obtain ⟨hβ, hβi, hplus, hR⟩ := hstate
    have hR0 : 0 < R i := by linarith
    obtain ⟨C, hC⟩ := hrate
    have h3 : ν' / R i ≤ thermalMass (β i) :=
      gap_rate_le_mass (K := pairCov (β i) 0) (C := C)
        (pairCov_axis_pos hβ hplus (by
          rw [gap_pairCov_eq hβ.le hβi, gap_thermalPair_zero hβ.le]; exact one_pos)) hi.1
        fun x => (hC x).trans (le_of_eq (by congr 2; ring))
    rw [div_le_iff₀ hR0, mul_comm] at h3
    exact ((le_max_left _ _).trans_lt h1).trans_le h3
  · obtain ⟨ν', h1, h2⟩ := exists_between hν
    exact (hF.mass_le_gap hin hgap h1).mono fun i hi => hi.trans_lt h2

/-- **The gap of the limit law of a scaling family.**  The limit law has a simple vacuum and a gap
`m > 0`, and `R i` times the inverse correlation length along an axis converges to `m`. -/
theorem ScalingFamily.exists_gap [l.NeBot] (hF : ScalingFamily l β R Q) (hin : CriticalInputs Δ)
    (hodds : WeakOdds) :
    ∃ m : ℝ, 0 < m ∧ HasMassGap (Q : Measure TemperedField) m ∧
      Tendsto (fun i => R i * thermalMass (β i)) l (𝓝 m) := by
  obtain ⟨m, hm, hgap⟩ := hF.exists_mass_gap hin
  exact ⟨m, hm, hgap, hF.tendsto_mass hin hodds hm hgap⟩

/-- A nonzero multiple of a random distribution has the same gap. -/
theorem gap_hasMassGap_smul {μ : Measure TemperedField} {m a : ℝ} (ha : a ≠ 0) (h : HasMassGap μ m) :
    HasMassGap (μ.map fun T => a • T) m := by
  have h1 : (fun T : TemperedField => a • dilateField 1 T) = fun T => a • T := funext fun T =>
    field_ext fun f => by
      change a * T (dilateTest 1 f) = a * T f
      congr 2
      ext x
      rw [dilateTest_apply one_pos, inv_one, one_smul]
  have h2 := HasMassGap.dilate ha one_pos rfl h
  rwa [one_mul, h1] at h2

end IsingMag
