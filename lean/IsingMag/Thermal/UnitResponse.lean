-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.UnitCovariance
public import IsingMag.Thermal.BondPair
public import IsingMag.Thermal.RingSetup

/-!
# The covariance of a bond with the square of a block spin

* `unit_block_sq_le`: the second moment of the sum of the spins in a cube, for couplings at most `β_c`.
* `exists_unit_response`: for every bond `{z, z'}` near the cube of radius `2 n` the covariance with the square
  of the sum of the spins in this cube is at least a constant times `n⁶ A_n` times the prediction norm of the
  bond at the radius `n`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E : ℝ}

theorem unit_couplingMean_sq_eq (J : Site → Site → ℝ) (T : Finset Site) :
    (couplingMean J fun σ => spinSumOver T σ ^ 2)
      = ∑ y ∈ T, ∑ y' ∈ T, couplingMean J (bondSpin y y') := by
  have h := unit_couplingMean_mul_sq J (g := fun _ => 1) (isLocal_const 1) T
  simpa only [one_mul] using h

theorem unit_critical_pair_eq (y y' : Site) :
    couplingMean (coupling criticalCoupling) (bondSpin y y') = criticalCorr 2 ![y, y'] := by
  rw [criticalCorr, ← couplingMean_coupling_prod criticalCoupling_nonneg]
  congr 1
  funext σ
  simp [bondSpin, Fin.prod_univ_two]

/-- The second moment of the sum of the spins in a cube is at most the critical one. -/
theorem unit_block_sq_le {ε K : ℝ} (hA : AvgBounds criticalCoupling ε K) {J : Site → Site → ℝ}
    (hJ : IsCoupling 0 criticalCoupling J) {r : ℕ} (hr : 1 ≤ r) :
    (couplingMean J fun σ => spinSumOver (closedCube 0 r) σ ^ 2)
      ≤ 216 * K * ((r : ℝ) ^ 6 * cubeAverage criticalCorr r) := by
  refine le_trans ?_ (hA.quadForm_le criticalCoupling_nonneg 0 hr)
  rw [unit_couplingMean_sq_eq, quadForm]
  refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ => ?_
  rw [one_mul, one_mul]
  change _ ≤ criticalCorr 2 ![y, y']
  rw [← unit_critical_pair_eq]
  have h1 : ∀ u v, J u v ≤ coupling criticalCoupling u v := fun u v => by
    by_cases huv : Adjacent u v
    · rw [coupling, if_pos huv]; exact (hJ.mem u v huv).2
    · rw [coupling, if_neg huv, hJ.zero u v huv]
  have h := couplingMean_prod_mono hJ isCoupling_critical' h1 ![y, y']
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact h

theorem unit_exists_test_bound {n : ℕ} (f : Fin n → 𝓢(Space, ℝ)) :
    ∃ M : ℝ, 0 < M ∧ ∀ i x, |f i x| ≤ M := by
  refine ⟨1 + ∑ i, SchwartzMap.seminorm ℝ 0 0 (f i), ?_, fun i x => ?_⟩
  · have : 0 ≤ ∑ i, SchwartzMap.seminorm ℝ 0 0 (f i) := Finset.sum_nonneg fun i _ => apply_nonneg _ _
    linarith
  · have h1 := (f i).norm_le_seminorm ℝ x
    have h2 := Finset.single_le_sum (f := fun i => SchwartzMap.seminorm ℝ 0 0 (f i))
      (fun i _ => apply_nonneg _ _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs] at h1
    linarith

namespace RingData

variable {D : RingData} {t₁ c : ℝ} {R₁ m₁ : ℕ}

/-- The part of a bond on the line, as a covariance with the polynomial in the smeared spins. -/
theorem unit_part_le (h : D.Shape) {J : Site → Site → ℝ} (hJ : IsCoupling 0 criticalCoupling J)
    (z z' : Site) (k : ℕ)
    (hvar : 1 / 2 ≤ ProbabilityTheory.variance (smearPoly D.poly D.test (D.scale k) z)
      (couplingState J : Measure (Site → Bool))) :
    |D.part J z k (centred J (bondSpin z z'))|
      ≤ 2 * |couplingMean J fun σ => centred J (bondSpin z z') σ
        * smearPoly D.poly D.test (D.scale k) z σ| := by
  set p := smearPoly D.poly D.test (D.scale k) z with hp
  set μ : Measure (Site → Bool) := (couplingState J : Measure (Site → Bool)) with hμ
  have hB := isLocal_centred_bondSpin J z z'
  have hU := h.isCentredEven_unit J z k
  have h1 : D.part J z k (centred J (bondSpin z z'))
      = couplingMean J fun σ => centred J (bondSpin z z') σ * D.unit J z k σ :=
    couplingMean_predict_mul hJ hB hU.dep
  have hdep : DependsOn p (D.ring k z : Set Site) := by
    have h2 := dependsOn_smearPoly (P := D.poly) (h.scale_pos k) h.supp z
    rwa [← coe_ringSites] at h2
  have hpl : IsLocal p := isLocal_of_dependsOn hdep
  set s := √(ProbabilityTheory.variance p μ) with hs
  have hs1 : 1 / 2 ≤ s := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have h2 : (fun σ => centred J (bondSpin z z') σ * D.unit J z k σ)
      = fun σ => s⁻¹ * (centred J (bondSpin z z') σ * p σ - (∫ τ, p τ ∂μ) * centred J (bondSpin z z') σ) := by
    funext σ
    rw [RingData.unit, unitFunction, div_eq_inv_mul]
    ring
  rw [h1, h2, couplingMean_const_mul, couplingMean_sub J (hB.mul' hpl) (hB.const_mul' _),
    couplingMean_const_mul, couplingMean_centred J (isLocal_bondSpin z z'), mul_zero, sub_zero, abs_mul,
    abs_of_pos (inv_pos.mpr (by linarith))]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

theorem unit_lt_level (h : D.Shape) {r : ℝ} {j : ℕ} (hr : 2 * D.scale j ≤ r) : j ≤ D.level r := by
  by_contra hlt
  have h1 := h.lt_scale (r := r) (by linarith [h.scale_pos j])
  have h2 := h.scale_mono (show D.level r + 1 ≤ j by omega)
  linarith

/-- The covariance of a bond with the square of the sum of the spins in a cube that contains it. -/
theorem Setup.exists_unit_response (h : D.Setup E t₁ R₁ m₁ c) (hin : CriticalInputs Δ) :
    ∃ (c₇ K₇ : ℝ) (n₀ : ℕ), 0 < c₇ ∧ 1 ≤ K₇ ∧ 4 ≤ n₀ ∧ ∀ t R, Admissible D.delta t₁ R₁ t R →
      D.beta ≤ criticalCoupling - t → ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J →
        ∀ n : ℕ, n₀ ≤ n → K₇ * n ≤ R → ∀ z z' : Site, Adjacent z z' → ‖scaled 1 z‖ ≤ n →
          c₇ * ((n : ℝ) ^ 6 * cubeAverage criticalCorr n) * predNorm J z z' n
            ≤ couplingMean J fun σ => centred J (bondSpin z z') σ
              * spinSumOver (closedCube 0 (2 * n)) σ ^ 2 := by
  obtain ⟨ε, K, hA⟩ := exists_avgBounds criticalCoupling_nonneg hin.pair hin.ratio
  have hK := hA.one_le
  have hs := h.valid.toShape
  have hq8 := hs.ratio_ge'
  have hbase := hs.base_ge
  obtain ⟨c₀, hc₀, hscale⟩ := hA.exists_le_blockScale_sq criticalCoupling_nonneg
  obtain ⟨M, hM0, hM⟩ := unit_exists_test_bound D.test
  obtain ⟨C, d, hC, hpoly⟩ := exists_bond_smearPoly_le D.poly D.test hs.supp hs.even hM hM0.le
  set q : ℝ := (2 * D.ratio) ^ 6 with hq
  have hq0 : 0 < q := by positivity
  set Q : ℝ := M ^ 2 / c₀ * (216 * 64 * K ^ 2 * q) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set G : ℝ := C * (1 + Q) ^ d * (M ^ 2 / c₀) with hG
  have hG0 : 0 < G := by positivity
  have hc := h.const_pos
  set n₀ : ℕ := max 4 ⌈2 * D.scale (m₁ + 1)⌉₊ with hn₀
  refine ⟨c / 16 / (G * (q * K)), max 1 D.reachConst, n₀, by positivity, le_max_left _ _,
    le_max_left _ _, ?_⟩
  intro t R ht hβ J hJ n hn hnR z z' hzz hz
  have hJ0 := h.coupling ht hJ
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hRn : D.reachConst * n ≤ R :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hnR
  have hreach := h.reaches t R ht J hJ z n (by linarith) hRn
  set k := D.level n with hk
  have hlev : m₁ + 1 ≤ k := by
    refine unit_lt_level hs ((Nat.le_ceil _).trans ?_)
    exact_mod_cast (le_max_right _ _).trans hn
  set s := D.scale k with hsdef
  have hs0 : 0 < s := hs.scale_pos k
  have hs1 : 1 ≤ s := by linarith [hs.base_le_scale k]
  have hsn : 2 * s ≤ n := hs.two_mul_scale_le (by linarith) (by omega)
  have hns : (n : ℝ) < 2 * D.ratio * s := by
    have h1 := hs.lt_scale (r := (n : ℝ)) (by linarith)
    rw [D.scale_succ] at h1
    calc (n : ℝ) < 2 * (D.ratio * s) := h1
      _ = _ := by ring
  -- the variance of the polynomial
  have hvar : 1 / 2 ≤ ProbabilityTheory.variance (smearPoly D.poly D.test s z)
      (couplingState J : Measure (Site → Bool)) := by
    have hg := h.valid.good (criticalCoupling - t) (by linarith [ht.le, h.time_le]) hβ
      (by linarith [ht.nonneg]) J hJ R ht.stable
    refine (hg.step z s (hs.base_le_scale k) (le_trans ?_ hRn)).2
    have h1 : (1 : ℝ) ≤ D.base * (D.ratio : ℝ) ^ 2 := by nlinarith
    have h2 : 100 * (D.ratio : ℝ) * 1 ≤ D.reachConst := by
      rw [reachConst]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : s ≤ n := by linarith
    calc 100 * (D.ratio : ℝ) * s ≤ 100 * (D.ratio : ℝ) * n := by gcongr
      _ ≤ D.reachConst * n := by gcongr; linarith
  -- the lower bound by the line
  have hlow : c / 16 * predNorm J z z' n
      ≤ |couplingMean J fun σ => centred J (bondSpin z z') σ * smearPoly D.poly D.test s z σ| := by
    have h1 := hreach.predNorm_le hs hJ0 hn4' hzz
    have h2 := unit_part_le hs hJ0 z z' k hvar
    obtain ⟨m, hm, -, -, hb⟩ := hreach
    have h3 := hb.part_lower k (by omega) (by omega) z' hzz
    have h4 : c * predNorm J z z' n ≤ c * (8 * D.line J z k) := mul_le_mul_of_nonneg_left h1 hc.le
    linarith
  -- the scale
  set S : ℝ := couplingMean J fun σ => centred J (bondSpin z z') σ
    * spinSumOver (closedCube 0 (2 * n)) σ ^ 2 with hS
  have hS0 : 0 ≤ S := unit_bond_sq_nonneg hJ0 z z' _
  set l := ⌊s⌋₊ with hl
  have hl1 : 1 ≤ l := Nat.le_floor (by exact_mod_cast hs1)
  have hls : (l : ℝ) ≤ s := Nat.floor_le hs0.le
  have hln : l ≤ n := by
    have : (l : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hAl : 0 < cubeAverage criticalCorr l := avg_pos criticalCoupling_nonneg hl1
  have hAn : cubeAverage criticalCorr n ≤ K * cubeAverage criticalCorr l :=
    hA.avg_le criticalCoupling_nonneg hl1 hln
  have hA2n : cubeAverage criticalCorr (2 * n) ≤ K * cubeAverage criticalCorr l :=
    hA.avg_le criticalCoupling_nonneg hl1 (by omega)
  set u : ℝ := s ^ 6 * cubeAverage criticalCorr l with hu
  have hu0 : 0 < u := by positivity
  have hscale1 : c₀ * u ≤ criticalScale s ^ 2 := hscale s hs1
  have hscale0 : 0 < criticalScale s := blockScale_pos criticalCoupling_nonneg hs1
  have hκ : (M / criticalScale s) ^ 2 ≤ M ^ 2 / c₀ / u := by
    rw [div_pow, div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hscale1
  have hn6 : (n : ℝ) ^ 6 ≤ q * s ^ 6 := by
    calc (n : ℝ) ^ 6 ≤ (2 * D.ratio * s) ^ 6 := by gcongr
      _ = q * s ^ 6 := by rw [hq, mul_pow]
  have hv : (couplingMean J fun σ => spinSumOver (closedCube 0 (2 * n)) σ ^ 2)
      ≤ 216 * 64 * K ^ 2 * q * u := by
    refine (unit_block_sq_le hA hJ0 (show 1 ≤ 2 * n by omega)).trans ?_
    calc 216 * K * (((2 * n : ℕ) : ℝ) ^ 6 * cubeAverage criticalCorr (2 * n))
        = 216 * 64 * K * ((n : ℝ) ^ 6 * cubeAverage criticalCorr (2 * n)) := by push_cast; ring
      _ ≤ 216 * 64 * K * (q * s ^ 6 * (K * cubeAverage criticalCorr l)) := by
          have h2 : 0 ≤ cubeAverage criticalCorr (2 * n) :=
            (avg_pos criticalCoupling_nonneg (show 1 ≤ 2 * n by omega)).le
          gcongr
      _ = _ := by rw [hu]; ring
  have hv0 := unit_couplingMean_pow_nonneg hJ0 (closedCube 0 (2 * n)) 2
  have hκv : (M / criticalScale s) ^ 2
      * (couplingMean J fun σ => spinSumOver (closedCube 0 (2 * n)) σ ^ 2) ≤ Q := by
    calc _ ≤ M ^ 2 / c₀ / u * (216 * 64 * K ^ 2 * q * u) := by gcongr
      _ = Q := by rw [hQ]; field_simp
  -- the ring lies in the cube
  have hT : ringSet D.width s z ⊆ ((closedCube 0 (2 * n) : Finset Site) : Set Site) := by
    intro y hy
    have h1 := hy.2
    have h2 : s * Real.exp D.width ≤ s * 2 := by
      have := exp_le_two hs.width_le
      gcongr
    have h3 := norm_scaled_sub_le 0 y z
    rw [sub_zero, sub_zero] at h3
    refine Finset.mem_coe.mpr (mem_closedCube.mpr ((dist_le_norm_scaled 0 y).trans ?_))
    rw [sub_zero]
    push_cast
    linarith
  have hup := hpoly criticalCoupling J hJ0 z z' z s hs0 hscale0 _ hT
  have hfin : c / 16 * predNorm J z z' n ≤ G / u * S := by
    refine hlow.trans (hup.trans ?_)
    calc C * (1 + (M / criticalScale s) ^ 2
            * couplingMean J fun σ => spinSumOver (closedCube 0 (2 * n)) σ ^ 2) ^ d
          * ((M / criticalScale s) ^ 2 * S)
        ≤ C * (1 + Q) ^ d * (M ^ 2 / c₀ / u * S) := by
          gcongr
      _ = _ := by rw [hG]; ring
  have hpn := predNorm_nonneg J z z' n
  have hnA : (n : ℝ) ^ 6 * cubeAverage criticalCorr n ≤ q * K * u := by
    have h2 : 0 ≤ cubeAverage criticalCorr n :=
      (avg_pos criticalCoupling_nonneg (show 1 ≤ n by omega)).le
    calc (n : ℝ) ^ 6 * cubeAverage criticalCorr n ≤ q * s ^ 6 * (K * cubeAverage criticalCorr l) := by
          gcongr
      _ = _ := by rw [hu]; ring
  calc c / 16 / (G * (q * K)) * ((n : ℝ) ^ 6 * cubeAverage criticalCorr n) * predNorm J z z' n
      ≤ c / 16 / (G * (q * K)) * (q * K * u) * predNorm J z z' n := by gcongr
    _ = u / G * (c / 16 * predNorm J z z' n) := by field_simp
    _ ≤ u / G * (G / u * S) := by gcongr
    _ = S := by field_simp

end RingData

end IsingMag
