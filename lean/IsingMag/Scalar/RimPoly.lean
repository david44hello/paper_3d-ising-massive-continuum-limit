-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Scalar.RingPoly

/-!
# The prediction of a critical bond from the rim

* `BondRule.exists_norm_limit`: the norm of the prediction at the distance `r`, in units of `D(r)`, converges, to the
  same positive number for the three directions of the bond.
* `BondRule.exists_rim_poly`: the prediction from the rim of radius `r` is, in square mean and in units of `D(r)`,
  close to one polynomial in smears with tests outside the unit ball.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace

namespace IsingMag

variable {Δ E b c C : ℝ} {φ : CTest} {Dn : ℝ → ℝ}

/-- The norm of the prediction of the bond at the origin in the direction `i`. -/
noncomputable abbrev dirNorm (i : Fin 3) (r : ℝ) : ℝ := predNorm (coupling criticalCoupling) 0 (bondEnd (0, i)) r

theorem dirNorm_eq {r : ℝ} (hr : 4 ≤ r) (i : Fin 3) : dirNorm i r = cNorm (rimBond r (0, i)) := by
  rw [dirNorm, predNorm, max_eq_left hr]
  rfl

theorem abs_cNorm_sub_le {F G : (Site → Bool) → ℝ} (hF : IsLocal F) (hG : IsLocal G) :
    |cNorm F - cNorm G| ≤ cNorm fun σ => F σ - G σ := by
  have h1 := cNorm_add_le (isLocal_minus hF hG) hG
  have h2 := cNorm_add_le (isLocal_minus hG hF) hF
  simp only [sub_add_cancel] at h1 h2
  have h3 : cNorm (fun σ => G σ - F σ) = cNorm fun σ => F σ - G σ := by
    have h4 := cNorm_const_mul (fun σ => F σ - G σ) (-1)
    rw [abs_neg, abs_one, one_mul] at h4
    rw [← h4]
    congr 1
    funext σ
    ring
  rw [h3] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- The ring outside the ball of radius `r` predicts at most as well as the rim, and at least as well as the rim of
radius `r + 1`. -/
theorem ring_norm_between {a r : ℝ} (ha : 0 < a) (har : 1 ≤ a * r) (hr : 4 ≤ r) (i : Fin 3) :
    dirNorm i (r + 1) ≤ cNorm (predict (coupling criticalCoupling) (ringSites a (Real.exp a * r) 0) (labelBond (0, i))) ∧
      cNorm (predict (coupling criticalCoupling) (ringSites a (Real.exp a * r) 0) (labelBond (0, i))) ≤ dirNorm i r := by
  have hJ : IsCoupling 0 criticalCoupling (coupling criticalCoupling) := isCoupling_critical'
  have hadj : Adjacent (0 : Site) (bondEnd (0, i)) := adjacent_bondEnd (0, i)
  have hs : Real.exp a * r * Real.exp (-a) = r := by
    rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have h1a : (1 : ℝ) ≤ Real.exp a := Real.one_le_exp ha.le
  have hbase : 1 ≤ a * (Real.exp a * r) := by nlinarith
  refine ⟨?_, couplingNorm_predict_bond_le hJ hadj hr fun y hy => ?_⟩
  · rw [dirNorm, predNorm, max_eq_left (by linarith)]
    refine couplingNorm_predict_le_predict hJ (encloses_ringSites ha hbase) ?_ ?_
    · refine dependsOn_weaken (dependsOn_centred_bondSpin _ _ _) fun y hy => ?_
      refine Finset.mem_coe.mpr (Finset.mem_union_left _ (mem_coreSites.mpr ?_))
      rw [hs]
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | h2
      · rw [sub_self, scaled_zero, norm_zero]
        linarith
      · rw [Finset.mem_singleton.mp h2, norm_scaled_sub_of_adjacent hadj]
        linarith
    · refine Finset.disjoint_left.mpr fun y h1 h2 => ?_
      have h3 := (mem_eRim.mp h1).1
      have h4 := mem_coreSites.mp h2
      rw [hs] at h4
      linarith
  · have h1 := (mem_ringSites.mp hy).1
    rw [hs] at h1
    exact h1.le

/-- Neighbouring radii have the same unit in the limit. -/
theorem tendsto_unit_shift {θ : ℝ} (hθ : ∀ a, 0 < a → Tendsto (fun p : ℝ × ℝ => Dn (p.1 * p.2) / Dn p.2)
    (ratioFilter a) (𝓝 (a ^ θ))) (u : ℝ) : Tendsto (fun r => Dn (r + u) / Dn r) atTop (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ => ((r + u) / r, r)) atTop (ratioFilter 1) := by
    refine Tendsto.prodMk ?_ tendsto_id
    have h2 : Tendsto (fun r : ℝ => 1 + u / r) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    field_simp
  have h3 := (hθ 1 one_pos).comp h1
  rw [Real.one_rpow] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  simp only [Function.comp_apply]
  rw [div_mul_cancel₀ _ hr.ne']

/-- **The norm of the prediction converges in units of `D(r)`.** -/
theorem BondRule.exists_norm_limit (h : BondRule b φ Dn c C) (hin : ThermalInputs Δ E) :
    ∃ N : ℝ, 0 < N ∧ ∀ i : Fin 3, Tendsto (fun r => dirNorm i r / Dn r) atTop (𝓝 N) := by
  obtain ⟨θ, -, -, hθ⟩ := h.exists_power hin
  obtain ⟨N, hN⟩ := exists_common_limit (Z := Fin 3) (l := (atTop : Filter ℝ)) (a := fun i r => dirNorm i r / Dn r)
    fun ε hε => by
      obtain ⟨a, W, ha, -, -, hW⟩ := h.exists_ring_poly hin (show 0 < ε / 4 by positivity)
      set ω := √(limitMean (W * W)) with hω
      have hcrit := criticalLimit_critical hin.critical (tendsto_id (α := ℝ) (x := atTop))
      have hWl := hcrit.toScaledFamily.isLocal_polyAt W
      have hWn : Tendsto (fun r => cNorm (polyAt r 0 W)) atTop (𝓝 ω) := by
        refine ((hcrit.tendsto_polyAt hin.critical (W * W)).sqrt).congr fun r => ?_
        simp only [polyAt_mul, id_eq, cNorm, couplingNorm, stateNorm, sq]
        rfl
      refine ⟨ω, fun i => ?_⟩
      have hback : Tendsto (fun r => Dn (r + -1) / Dn r) atTop (𝓝 1) := tendsto_unit_shift hθ (-1)
      have hω0 : 0 ≤ ω := Real.sqrt_nonneg _
      have hup : Tendsto (fun r => (ω + ε / 2) * (Dn (r + -1) / Dn r)) atTop (𝓝 (ω + ε / 2)) := by
        simpa using hback.const_mul (ω + ε / 2)
      have hmain : ∀ᶠ r in atTop, 0 < Dn r ∧ (ω - ε / 2) * Dn r ≤ dirNorm i r ∧
          dirNorm i (r + 1) ≤ (ω + ε / 2) * Dn r := by
        filter_upwards [hW, h.pos, hWl, Metric.tendsto_nhds.mp hWn (ε / 4) (by positivity), eventually_ge_atTop 4,
          eventually_ge_atTop a⁻¹] with r h1 h2 h3 h4 h5 h6
        have h7 := ring_norm_between ha (by rwa [← inv_le_iff_one_le_mul₀' ha]) h5 i
        have h8 := (abs_cNorm_sub_le (isLocal_predict _ _ _) (h3.const_mul' _)).trans (h1 i)
        rw [cNorm_const_mul, abs_of_pos h2] at h8
        simp only [id_eq] at h8
        rw [Real.dist_eq] at h4
        have h9 := abs_le.mp h8
        have h10 := abs_lt.mp h4
        have h11 : Dn r * (ω - ε / 4) ≤ Dn r * cNorm (polyAt r 0 W) := mul_le_mul_of_nonneg_left (by linarith) h2.le
        have h12 : Dn r * cNorm (polyAt r 0 W) ≤ Dn r * (ω + ε / 4) := mul_le_mul_of_nonneg_left (by linarith) h2.le
        refine ⟨h2, ?_, ?_⟩
        · linarith [h7.2]
        · linarith [h7.1]
      have hprev := (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).eventually hmain
      filter_upwards [hmain, hprev, hup.eventually (ge_mem_nhds (show ω + ε / 2 < ω + ε by linarith))] with r h1 h2 h3
      simp only [id_eq] at h2
      have h4 := h2.2.2
      rw [neg_add_cancel_right] at h4
      rw [abs_le]
      constructor
      · have h5 : ω - ε / 2 ≤ dirNorm i r / Dn r := (le_div_iff₀ h1.1).mpr h1.2.1
        linarith
      · have h5 : dirNorm i r / Dn r ≤ (ω + ε / 2) * (Dn (r + -1) / Dn r) := by
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right h4 h1.1.le
        linarith
  refine ⟨N, ?_, hN⟩
  have h1 : 1 / C ≤ N := by
    refine ge_of_tendsto (hN 0) ?_
    filter_upwards [h.compare, h.pos] with r h2 h3
    have h4 : dirNorm 0 r = critNorm r := by
      rw [dirNorm, critNorm]
      congr 1
      funext j
      fin_cases j <;> simp [bondEnd, axisPoint]
    rw [h4, div_le_div_iff₀ h.high h3, one_mul, mul_comm]
    exact h2.2
  exact (one_div_pos.mpr h.high).trans_le h1

/-- **The prediction from the rim is close to one polynomial in smears outside the unit ball.** -/
theorem BondRule.exists_rim_poly (h : BondRule b φ Dn c C) (hin : ThermalInputs Δ E) {κ : ℝ} (hκ : 0 < κ) :
    ∃ W : TestPoly, W ∈ MvPolynomial.supported ℝ outTests ∧ ∀ᶠ r in atTop, ∀ i : Fin 3,
      cNorm (fun σ => rimBond r (0, i) σ - Dn r * polyAt r 0 W σ) ≤ κ * Dn r := by
  obtain ⟨θ, -, -, hθ⟩ := h.exists_power hin
  obtain ⟨N, -, hN⟩ := h.exists_norm_limit hin
  obtain ⟨a, W, ha, -, hWs, hW⟩ := h.exists_ring_poly hin (show 0 < κ / 2 by positivity)
  refine ⟨W, hWs, ?_⟩
  have hJ : IsCoupling 0 criticalCoupling (coupling criticalCoupling) := isCoupling_critical'
  have hWl := (criticalLimit_critical hin.critical (tendsto_id (α := ℝ) (x := atTop))).toScaledFamily.isLocal_polyAt W
  have hdrop : ∀ i : Fin 3, ∀ᶠ r in atTop,
      (dirNorm i r / Dn r) ^ 2 - (dirNorm i (r + 1) / Dn (r + 1) * (Dn (r + 1) / Dn r)) ^ 2 ≤ (κ / 2) ^ 2 := by
    intro i
    have h1 := ((hN i).comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)).mul (tendsto_unit_shift hθ 1)
    have h2 := ((hN i).pow 2).sub (h1.pow 2)
    rw [mul_one, sub_self] at h2
    exact h2.eventually (ge_mem_nhds (by positivity))
  have hpos1 := (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually h.pos
  filter_upwards [hW, eventually_all.mpr hdrop, h.pos, hpos1, hWl, eventually_ge_atTop 4,
    eventually_ge_atTop a⁻¹] with r h1 h2 h3 h4 h5 h6 h7 i
  simp only [id_eq] at h4 h5
  set S := ringSites a (Real.exp a * r) 0 with hS
  have hadj : Adjacent (0 : Site) (bondEnd (0, i)) := adjacent_bondEnd (0, i)
  have hu : IsLocal (rimBond r (0, i)) := isLocal_rimBond _ _
  have hb := ring_norm_between ha (by rwa [← inv_le_iff_one_le_mul₀' ha]) h6 i
  have htower : predict (coupling criticalCoupling) S (labelBond (0, i))
      = predict (coupling criticalCoupling) S (rimBond r (0, i)) := by
    refine predict_eq_predict_predict hJ (encloses_eRim 0 (by linarith)) (dependsOn_bond_ball hadj (by linarith) _) ?_
    refine Finset.disjoint_left.mpr fun y h8 h9 => ?_
    have h10 := (mem_ringSites.mp h8).1
    rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h10
    exact absurd (mem_eBall.mp h9) (not_lt.mpr h10.le)
  have hsq : cNorm (fun σ => rimBond r (0, i) σ - predict (coupling criticalCoupling) S (labelBond (0, i)) σ) ^ 2
      = dirNorm i r ^ 2 - cNorm (predict (coupling criticalCoupling) S (labelBond (0, i))) ^ 2 := by
    rw [htower, dirNorm_eq h6]
    have h8 := couplingNorm_predict_sq hJ S hu
    have hp : IsLocal (predict (coupling criticalCoupling) S (rimBond r (0, i))) := isLocal_predict _ _ _
    set P := predict (coupling criticalCoupling) S (rimBond r (0, i)) with hP
    rw [couplingNorm_sq, couplingNorm_sq]
    have h9 : (fun σ => (rimBond r (0, i) σ - P σ) ^ 2)
        = fun σ => rimBond r (0, i) σ ^ 2 + (-2 * (rimBond r (0, i) σ * P σ) + P σ ^ 2) := by
      funext σ
      ring
    rw [h9, couplingMean_add _ (isLocal_sq hu) (((hu.mul' hp).const_mul' _).add' (isLocal_sq hp)),
      couplingMean_add _ ((hu.mul' hp).const_mul' _) (isLocal_sq hp), couplingMean_const_mul, ← h8, couplingNorm_sq]
    ring
  have hfirst : cNorm (fun σ => rimBond r (0, i) σ - predict (coupling criticalCoupling) S (labelBond (0, i)) σ)
      ≤ κ / 2 * Dn r := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hsq]
    have h8 : dirNorm i (r + 1) ^ 2 ≤ cNorm (predict (coupling criticalCoupling) S (labelBond (0, i))) ^ 2 :=
      pow_le_pow_left₀ (predNorm_nonneg _ _ _ _) hb.1 2
    have h9 := h2 i
    rw [div_mul_div_cancel₀ h4.ne', div_pow, div_pow, ← sub_div, div_le_iff₀ (by positivity)] at h9
    calc _ ≤ dirNorm i r ^ 2 - dirNorm i (r + 1) ^ 2 := by linarith
      _ ≤ (κ / 2) ^ 2 * Dn r ^ 2 := h9
      _ = _ := by ring
  refine (cNorm_minus_le hu (isLocal_predict (coupling criticalCoupling) S (labelBond (0, i)))
    (h5.const_mul' _)).trans ?_
  calc _ ≤ κ / 2 * Dn r + κ / 2 * Dn r := add_le_add hfirst (h1 i)
    _ = κ * Dn r := by ring

end IsingMag
