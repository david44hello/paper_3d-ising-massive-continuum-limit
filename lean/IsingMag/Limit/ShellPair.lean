-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.TestPoly
public import IsingMag.Thermal.UnitUpper
public import IsingMag.Lattice.RadialTest

/-!
# The covariance of a bond with the square of a radial smear in a shell

`φ` is a radial test that is zero in the unit ball and one in a large shell.  The covariance of the bond at
the origin with the square of the smear of `φ` at the scale `r` is at least a constant times the prediction
norm of the bond at the radius `r`.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped SchwartzMap

namespace IsingMag

/-- A radial nonnegative test that vanishes in the unit ball and is one for `2 ≤ |x| ≤ b`. -/
structure IsShellTest (b : ℝ) (φ : CTest) : Prop where
  radial : ∀ x y : Space, ‖x‖ = ‖y‖ → φ.1 x = φ.1 y
  nonneg : ∀ x, 0 ≤ φ.1 x
  zero : ∀ x, ‖x‖ ≤ 1 → φ.1 x = 0
  one : ∀ x, 2 ≤ ‖x‖ → ‖x‖ ≤ b → φ.1 x = 1

theorem exists_bondShellTest {b : ℝ} (hb : 2 ≤ b) : ∃ φ, IsShellTest b φ := by
  have hb0 : 0 < b := by linarith
  obtain ⟨g, hg⟩ := exists_moveTest 3 hb0 0 ⟨radialTest, hasCompactSupport_radialTest⟩
  have hg' : ∀ x, g.1 x = radialTest (b⁻¹ • x) := fun x => by
    rw [hg, yh, sub_self, neg_zero, Real.rpow_zero, one_mul, sub_zero]
  have hn : ∀ x : Space, ‖b⁻¹ • x‖ = ‖x‖ / b := fun x => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  have hle : ∀ x, radialTest x ≤ 1 := fun x => Real.smoothTransition.le_one _
  have hval : ∀ x, (g.1 - radialTest) x = radialTest (b⁻¹ • x) - radialTest x := fun x => by
    rw [SchwartzMap.sub_apply, hg']
  refine ⟨⟨g.1 - radialTest, g.2.sub hasCompactSupport_radialTest⟩, fun x y hxy => ?_, fun x => ?_, fun x hx => ?_,
    fun x hx hx' => ?_⟩
  · rw [hval, hval, radialTest_congr hxy, radialTest_congr (show ‖b⁻¹ • x‖ = ‖b⁻¹ • y‖ by rw [hn, hn, hxy])]
  · rw [hval, sub_nonneg]
    rcases le_or_gt ‖x‖ b with h | h
    · rw [radialTest_eq_one (show ‖b⁻¹ • x‖ ≤ 1 by rw [hn, div_le_one hb0]; exact h)]
      exact hle x
    · rw [show radialTest x = 0 from radialProfile_eq_zero (hb.trans h.le)]
      exact radialTest_nonneg _
  · rw [hval, radialTest_eq_one hx, radialTest_eq_one, sub_self]
    rw [hn, div_le_one hb0]
    linarith
  · rw [hval, show radialTest x = 0 from radialProfile_eq_zero hx, sub_zero]
    exact radialTest_eq_one (by rw [hn, div_le_one hb0]; exact hx')

/-- The covariance with a bond grows with the coefficients of a square. -/
theorem bond_sq_mono {b : ℝ} {J : Site → Site → ℝ} (hJ : IsCoupling 0 b J) (x x' : Site) {T A : Finset Site}
    (hTA : T ⊆ A) {a : Site → ℝ} (ha : ∀ y, 0 ≤ a y) (haT : ∀ y ∈ T, 1 ≤ a y) :
    (couplingMean J fun σ => centred J (bondSpin x x') σ * spinSumOver T σ ^ 2)
      ≤ couplingMean J fun σ => centred J (bondSpin x x') σ * (∑ y ∈ A, a y * spin (σ y)) ^ 2 := by
  have hB := isLocal_centred_bondSpin J x x'
  have hG : ∀ y y', 0 ≤ couplingMean J fun σ => centred J (bondSpin x x') σ * bondSpin y y' σ := fun y y' => by
    rw [unit_couplingMean_centred_mul J (isLocal_bondSpin x x') (isLocal_bondSpin y y'), sub_nonneg]
    exact unit_couplingMean_pair_mul hJ x x' y y'
  have hexp : (couplingMean J fun σ => centred J (bondSpin x x') σ * (∑ y ∈ A, a y * spin (σ y)) ^ 2)
      = ∑ y ∈ A, ∑ y' ∈ A, a y * a y' * couplingMean J fun σ => centred J (bondSpin x x') σ * bondSpin y y' σ := by
    have h1 : (fun σ => centred J (bondSpin x x') σ * (∑ y ∈ A, a y * spin (σ y)) ^ 2)
        = fun σ => ∑ y ∈ A, ∑ y' ∈ A, a y * a y' * (centred J (bondSpin x x') σ * bondSpin y y' σ) := funext fun σ => by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [bondSpin]; ring
    rw [h1, couplingMean_sum J A _ fun y _ => unit_isLocal_finsetSum A fun y' =>
      (hB.mul' (isLocal_bondSpin y y')).const_mul' _]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [couplingMean_sum J A _ fun y' _ => (hB.mul' (isLocal_bondSpin y y')).const_mul' _]
    exact Finset.sum_congr rfl fun y' _ => couplingMean_const_mul J _ _
  rw [hexp, unit_couplingMean_mul_sq J hB]
  calc _ ≤ ∑ y ∈ T, ∑ y' ∈ T, a y * a y' * couplingMean J fun σ => centred J (bondSpin x x') σ * bondSpin y y' σ := by
        refine Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun y' hy' => ?_
        exact le_mul_of_one_le_left (hG y y') (one_le_mul_of_one_le_of_one_le (haT y hy) (haT y' hy'))
    _ ≤ ∑ y ∈ T, ∑ y' ∈ A, a y * a y' * couplingMean J fun σ => centred J (bondSpin x x') σ * bondSpin y y' σ :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum_of_subset_of_nonneg hTA fun y' _ _ =>
          mul_nonneg (mul_nonneg (ha y) (ha y')) (hG y y')
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hTA fun y _ _ => Finset.sum_nonneg fun y' _ =>
          mul_nonneg (mul_nonneg (ha y) (ha y')) (hG y y')

namespace RingData

variable {Δ E t₁ c : ℝ} {R₁ m₁ : ℕ} {D : RingData}

/-- The outer radius of the shell. -/
noncomputable def shellRadius (D : RingData) : ℝ := 2 * D.base * (D.ratio : ℝ) ^ 2

theorem Setup.exists_pair_lower (h : D.Setup E t₁ R₁ m₁ c) (hin : CriticalInputs Δ) {φ : CTest}
    (hφ : IsShellTest D.shellRadius φ) : ∃ c₁ r₀ K₁ : ℝ, 0 < c₁ ∧ 4 ≤ r₀ ∧ 1 ≤ K₁ ∧
      ∀ t N, Admissible D.delta t₁ R₁ t N → D.beta ≤ criticalCoupling - t →
        ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J → ∀ r : ℝ, r₀ ≤ r → K₁ * r ≤ N →
          ∀ x', Adjacent 0 x' → c₁ * predNorm J 0 x' r
            ≤ couplingMean J fun σ => centred J (bondSpin 0 x') σ * smearAt r 0 φ.1 σ ^ 2 := by
  have hs := h.valid.toShape
  have hbase := hs.base_ge
  have hq8 := hs.ratio_ge'
  have hc := h.const_pos
  obtain ⟨M, hM0, hM⟩ := unit_exists_test_bound D.test
  obtain ⟨C, d, hC, hpoly⟩ := exists_bond_smearPoly_le D.poly D.test hs.supp hs.even hM hM0.le
  obtain ⟨C₂, hC₂, hmom⟩ := exists_smear_moment_le hin 2 2
  set G : ℝ := C * (1 + M ^ 2 * C₂) ^ d * M ^ 2 with hG
  have hG0 : 0 < G := by positivity
  have hρ : 0 < D.rho E := hs.rho_pos
  refine ⟨c * D.rho E ^ 2 / 16 / G, max 4 (2 * D.scale (m₁ + 1)), max 1 (100 * D.ratio * D.shellRadius + D.reachConst),
    by positivity, le_max_left _ _, le_max_left _ _, ?_⟩
  intro t N ht hβ J hJ r hr hrN x' hx
  have hJ0 := h.coupling ht hJ
  have hr4 : 4 ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 < r := by linarith
  have hsh0 : 0 < D.shellRadius := by unfold shellRadius; positivity
  have hrc := hs.reachConst_nonneg
  have hN1 : D.reachConst * r ≤ N := by
    refine (mul_le_mul_of_nonneg_right ?_ hr0.le).trans hrN
    exact (le_add_of_nonneg_left (by positivity)).trans (le_max_right _ _)
  have hreach := h.reaches t N ht J hJ 0 r (by linarith) hN1
  have hpred := hreach.predNorm_le hs hJ0 hr4 hx
  set k := D.level r + 2 with hk
  have hlev : m₁ ≤ k := by
    have := unit_lt_level hs ((le_max_right _ _).trans hr)
    omega
  set s := D.scale k with hsdef
  have hs4 : 4 * r ≤ s := hs.level_add_two hr0.le
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hsr : 2 * s ≤ D.shellRadius * r := by
    have h1 := hs.scale_level_le (r := r) (by linarith)
    have h2 : s = D.scale (D.level r) * (D.ratio : ℝ) ^ 2 := hs.scale_add _ _
    calc 2 * s = 2 * (D.scale (D.level r) * (D.ratio : ℝ) ^ 2) := by rw [h2]
      _ ≤ 2 * (D.base * r * (D.ratio : ℝ) ^ 2) := by gcongr
      _ = _ := by unfold shellRadius; ring
  -- the variance of the polynomial
  have hvar : 1 / 2 ≤ ProbabilityTheory.variance (smearPoly D.poly D.test s 0) (couplingState J : Measure (Site → Bool)) := by
    have hg := h.valid.good (criticalCoupling - t) (by linarith [ht.le, h.time_le]) hβ (by linarith [ht.nonneg]) J hJ N
      ht.stable
    refine (hg.step 0 s (hs.base_le_scale k) (le_trans ?_ hrN)).2
    calc 100 * (D.ratio : ℝ) * s ≤ 100 * D.ratio * (D.shellRadius * r) := by gcongr; linarith
      _ = 100 * D.ratio * D.shellRadius * r := by ring
      _ ≤ _ := by
        gcongr
        exact (le_add_of_nonneg_right hrc).trans (le_max_right _ _)
  -- the part of the bond along the line
  obtain ⟨m, hm1, hm2, hnum, hbond⟩ := hreach
  have hline : D.rho E ^ 2 * D.line J 0 (D.level r) ≤ D.line J 0 k := hnum.pow_le_line hs 2 hm1
  have hlow := hbond.part_lower k hlev hm1 x' hx
  have hup := unit_part_le hs hJ0 0 x' k hvar
  -- the polynomial and the sum over the ring
  set T := D.ring k 0 with hT
  have hTset : ringSet D.width s 0 ⊆ (T : Set Site) := by
    rw [hT, RingData.ring, coe_ringSites]
  have hsc := criticalScale_pos hs1
  have hp := hpoly criticalCoupling J hJ0 0 x' 0 s hs0 hsc T hTset
  have hTn : ∀ y ∈ T, s / 2 < ‖scaled 1 y‖ ∧ ‖scaled 1 y‖ < 2 * s := fun y hy => by
    have h1 := hs.lt_of_mem_ring hy
    have h2 := hs.lt_of_mem (Finset.mem_union_right (D.core k 0) hy)
    rw [sub_zero] at h1 h2
    exact ⟨h1, h2⟩
  have hsq : (M / criticalScale s) ^ 2 * (couplingMean J fun σ => spinSumOver T σ ^ 2) ≤ M ^ 2 * C₂ := by
    have hd : SmearBound s 2 1 fun y => if y ∈ T then (criticalScale s)⁻¹ else 0 := by
      refine ⟨fun y hy => if_neg fun hyT => ?_, fun y => ?_⟩
      · rw [norm_scaled hs0, lt_div_iff₀ hs0] at hy
        linarith [(hTn y hyT).2]
      · split_ifs
        · rw [abs_of_pos (inv_pos.mpr hsc), one_div]
        · rw [abs_zero]; positivity
    have h1 := hmom J hJ0 s 1 _ hs1 one_pos hd
    rw [one_pow, mul_one] at h1
    have h2 : (fun σ => |spinSum (fun y => if y ∈ T then (criticalScale s)⁻¹ else 0) σ| ^ 2)
        = fun σ => ((criticalScale s)⁻¹) ^ 2 * spinSumOver T σ ^ 2 := funext fun σ => by
      rw [sq_abs, ← mul_pow, spinSum, tsum_eq_sum (s := T) fun y hy => by rw [if_neg hy, zero_mul], spinSumOver,
        Finset.mul_sum]
      exact congrArg (· ^ 2) (Finset.sum_congr rfl fun y hy => by rw [if_pos hy])
    rw [h2, couplingMean_const_mul] at h1
    calc _ = M ^ 2 * (((criticalScale s)⁻¹) ^ 2 * couplingMean J fun σ => spinSumOver T σ ^ 2) := by
          rw [div_pow, inv_pow]; ring
      _ ≤ _ := by gcongr
  -- the comparison with the smear
  obtain ⟨L, Nφ, hL, hNφ, hφ0, hφN⟩ := φ.exists_bound
  set A := smearBox L r ∪ T with hA
  have hsum : ∀ σ : Site → Bool, smearAt r 0 φ.1 σ = (criticalScale r)⁻¹ * ∑ y ∈ A, φ.1 (scaled r y) * spin (σ y) :=
    fun σ => by
      rw [smearAt, tsum_eq_sum (s := A) fun y hy => ?_]
      · simp only [sub_zero]
      · rw [sub_zero, hφ0, zero_mul]
        by_contra hh
        exact hy (Finset.mem_union_left _ (mem_smearBox hr0 (not_lt.mp hh)))
  have hcomp := bond_sq_mono hJ0 0 x' (Finset.subset_union_right : T ⊆ A) (a := fun y => φ.1 (scaled r y))
    (fun y => hφ.nonneg _) fun y hy => by
      refine (hφ.one _ ?_ ?_).ge
      · rw [norm_scaled hr0, le_div_iff₀ hr0]
        linarith [(hTn y hy).1]
      · rw [norm_scaled hr0, div_le_iff₀ hr0]
        linarith [(hTn y hy).2]
  have hrs := criticalScale_pos (show 1 ≤ r by linarith)
  have hmono : criticalScale r ≤ criticalScale s :=
    (blockScale_strictMono criticalCoupling_nonneg).monotoneOn (show (1 : ℝ) ≤ r by linarith) hs1 (by linarith)
  have hX0 := unit_bond_sq_nonneg hJ0 0 x' T
  have hfinal : (criticalScale s)⁻¹ ^ 2 * (couplingMean J fun σ => centred J (bondSpin 0 x') σ * spinSumOver T σ ^ 2)
      ≤ couplingMean J fun σ => centred J (bondSpin 0 x') σ * smearAt r 0 φ.1 σ ^ 2 := by
    have h1 : (fun σ => centred J (bondSpin 0 x') σ * smearAt r 0 φ.1 σ ^ 2) = fun σ => (criticalScale r)⁻¹ ^ 2
        * (centred J (bondSpin 0 x') σ * (∑ y ∈ A, φ.1 (scaled r y) * spin (σ y)) ^ 2) := funext fun σ => by
      rw [hsum]; ring
    rw [h1, couplingMean_const_mul]
    exact mul_le_mul (pow_le_pow_left₀ (inv_pos.mpr hsc).le (inv_anti₀ hrs hmono) 2) hcomp hX0 (by positivity)
  -- together
  set X := couplingMean J fun σ => centred J (bondSpin 0 x') σ * spinSumOver T σ ^ 2 with hX
  have h1 : |couplingMean J fun σ => centred J (bondSpin 0 x') σ * smearPoly D.poly D.test s 0 σ|
      ≤ G * ((criticalScale s)⁻¹ ^ 2 * X) := by
    refine hp.trans ?_
    have h2 : 0 ≤ (M / criticalScale s) ^ 2 * couplingMean J fun σ => spinSumOver T σ ^ 2 :=
      mul_nonneg (by positivity) (couplingMean_nonneg J fun σ => sq_nonneg _)
    calc _ ≤ C * (1 + M ^ 2 * C₂) ^ d * ((M / criticalScale s) ^ 2 * X) := by gcongr
      _ = _ := by rw [hG, div_pow, inv_pow]; ring
  have h3 : c * D.rho E ^ 2 / 16 * predNorm J 0 x' r
      ≤ |couplingMean J fun σ => centred J (bondSpin 0 x') σ * smearPoly D.poly D.test s 0 σ| := by
    have h4 : c * (D.rho E ^ 2 * D.line J 0 (D.level r)) ≤ c * D.line J 0 k := by gcongr
    have h5 : c * D.rho E ^ 2 * predNorm J 0 x' r ≤ c * D.rho E ^ 2 * (8 * D.line J 0 (D.level r)) := by gcongr
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hG0]
  calc _ ≤ _ := h3
    _ ≤ G * ((criticalScale s)⁻¹ ^ 2 * X) := h1
    _ ≤ G * _ := by gcongr
    _ = _ := mul_comm _ _

end RingData

end IsingMag
