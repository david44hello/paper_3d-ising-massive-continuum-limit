-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Scalar.RingLine

/-!
# The prediction of a critical bond on a ring as one polynomial

`BondRule.exists_ring_poly`: the prediction of a bond from the ring outside the ball of radius `r` is, in square mean
and in units of `D(r)`, close to one polynomial in smears with tests outside the unit ball, the same for the three
directions of the bond.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace

namespace IsingMag

variable {Δ E : ℝ}

/-- The tests with support outside the closed unit ball. -/
def outTests : Set CTest := {f | tsupport (f.1 : Space → ℝ) ⊆ {x | 1 < ‖x‖}}

theorem outTests_zero {f : CTest} (hf : f ∈ outTests) {x : Space} (hx : ‖x‖ ≤ 1) : f.1 x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => not_lt.mpr hx (hf h)

theorem isLocal_minus {F G : (Site → Bool) → ℝ} (hF : IsLocal F) (hG : IsLocal G) : IsLocal fun σ => F σ - G σ := by
  have h1 := hF.add' (hG.const_mul' (-1))
  refine (congrArg IsLocal (funext fun σ => ?_)).mp h1
  ring

/-- The critical norm. -/
noncomputable abbrev cNorm (F : (Site → Bool) → ℝ) : ℝ := couplingNorm (coupling criticalCoupling) F

theorem cNorm_add_le {F G : (Site → Bool) → ℝ} (hF : IsLocal F) (hG : IsLocal G) :
    cNorm (fun σ => F σ + G σ) ≤ cNorm F + cNorm G := stateNorm_add_le hF hG

theorem cNorm_const_mul (F : (Site → Bool) → ℝ) (a : ℝ) : cNorm (fun σ => a * F σ) = |a| * cNorm F :=
  stateNorm_const_mul _ F a

theorem cNorm_const (a : ℝ) : cNorm (fun _ => a) = |a| := stateNorm_const a

theorem cNorm_tendsto_of_vanishing {G : ℝ → (Site → Bool) → ℝ}
    (hG : Vanishing atTop (fun _ : ℝ => coupling criticalCoupling) G) : Tendsto (fun r => cNorm (G r)) atTop (𝓝 0) := by
  have h1 := (hG.lim 2 (by norm_num)).sqrt
  rw [Real.sqrt_zero] at h1
  refine h1.congr fun r => ?_
  simp only [sq_abs]
  rfl

theorem moveTest_out {w : ℝ} (hw : 0 < w) {f : CTest}
    (hf : tsupport (f.1 : Space → ℝ) ⊆ {x | Real.exp (-w) < ‖x‖}) : moveTest Δ (Real.exp w) 0 f ∈ outTests := by
  have he := Real.exp_pos w
  intro x hx
  have h1 : tsupport ((moveTest Δ (Real.exp w) 0 f).1 : Space → ℝ) ⊆ {x | (Real.exp w)⁻¹ • x ∈ tsupport (f.1 : Space → ℝ)} := by
    refine closure_minimal (fun y hy => ?_) ((isClosed_tsupport _).preimage (continuous_const_smul _))
    rw [Function.mem_support, moveTest_apply Δ he, sub_zero] at hy
    exact subset_tsupport _ (right_ne_zero_of_mul hy)
  have h2 := hf (h1 hx)
  rw [mem_setOf_eq, norm_smul, norm_inv, Real.norm_of_nonneg he.le, Real.exp_neg,
    lt_inv_mul_iff₀ he, mul_inv_cancel₀ he.ne'] at h2
  exact h2

/-- The basic data of a ring at the inner radius `r`: the polynomial `p_r` on the ring, the fixed polynomial `Q` near
to it, and the limits of mean and variance. -/
theorem RingData.Valid.exists_limits (hin : CriticalInputs Δ) {D : RingData} (hD : D.Valid E) :
    ∃ (Q : TestPoly) (m v : ℝ), Q ∈ MvPolynomial.supported ℝ outTests ∧ 0 < v ∧
      Vanishing atTop (fun _ : ℝ => coupling criticalCoupling)
        (fun r σ => smearPoly D.poly D.test (Real.exp D.width * r) 0 σ - polyAt r 0 Q σ) ∧
      Tendsto (fun r => critMean (smearPoly D.poly D.test (Real.exp D.width * r) 0)) atTop (𝓝 m) ∧
      Tendsto (fun r => ProbabilityTheory.variance (smearPoly D.poly D.test (Real.exp D.width * r) 0)
        (couplingState (coupling criticalCoupling) : Measure (Site → Bool))) atTop (𝓝 v) := by
  have hs := hD.toShape
  have he := Real.exp_pos D.width
  set B := D.basePoly hs with hB
  set Q := MvPolynomial.rename (moveTest Δ (Real.exp D.width) 0) B with hQ
  have hR : Tendsto (fun r : ℝ => r) atTop atTop := tendsto_id
  have hR' : Tendsto (fun r : ℝ => Real.exp D.width * r) atTop atTop := hR.const_mul_atTop he
  have hcrit := criticalLimit_critical hin hR
  have hcrit' := criticalLimit_critical hin hR'
  have hp : ∀ r : ℝ, smearPoly D.poly D.test (Real.exp D.width * r) 0 = polyAt (Real.exp D.width * r) 0 B := fun r => by
    rw [hB, RingData.basePoly, polyAt_rename]
  have hnear : IsNear atTop (fun _ : ℝ => coupling criticalCoupling) (fun r => polyAt (Real.exp D.width * r) 0 B)
      fun r => polyAt r 0 Q := by
    refine hcrit.toScaledFamily.near_polyAt_move hin he (ρ := fun r => Real.exp D.width * r) (x := fun _ => 0) ?_ (y := 0) ?_ _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with r hr
      field_simp
    · simp only [scaled_zero]
      exact tendsto_const_nhds
  have hmean := hcrit'.tendsto_polyAt hin B
  have hsq := hcrit'.tendsto_polyAt hin (B * B)
  have hvar : Tendsto (fun r => ProbabilityTheory.variance (smearPoly D.poly D.test (Real.exp D.width * r) 0)
      (couplingState (coupling criticalCoupling) : Measure (Site → Bool))) atTop
      (𝓝 (limitMean (B * B) - limitMean B ^ 2)) := by
    refine (hsq.sub (hmean.pow 2)).congr' ?_
    filter_upwards [hcrit'.toScaledFamily.isLocal_polyAt B] with r hr
    have h1 : polyAt (Real.exp D.width * r) 0 (B * B) = polyAt (Real.exp D.width * r) 0 B ^ 2 := by
      funext σ
      rw [polyAt_mul, Pi.pow_apply, sq]
    rw [hp r, ProbabilityTheory.variance_eq_sub hr.memLp, h1]
    rfl
  refine ⟨Q, limitMean B, limitMean (B * B) - limitMean B ^ 2, ?_, ?_, ?_, ?_, hvar⟩
  · rw [hQ, hB, RingData.basePoly, MvPolynomial.rename_rename]
    classical
    refine MvPolynomial.mem_supported.mpr fun f hf => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ (Finset.mem_coe.mp hf))
    exact moveTest_out hs.width_pos fun x hx => (hs.supp i hx).1
  · have h1 : (1 / 2 : ℝ) ≤ limitMean (B * B) - limitMean B ^ 2 := by
      refine ge_of_tendsto hvar ?_
      filter_upwards [hR'.eventually_ge_atTop D.base] with r hr
      obtain ⟨R, hR⟩ := exists_nat_ge (100 * D.ratio * (Real.exp D.width * r))
      exact ((hD.good_critical R).step 0 _ hr hR).2
    linarith
  · simp only [hp]
    exact hnear
  · simpa only [hp] using hmean

/-- The covariance of a bond at the origin with the polynomial of the ring, in units of `D(r)`, has a limit that does
not depend on the direction. -/
theorem BondRule.exists_pairing_limit {b c C : ℝ} {φ : CTest} {Dn : ℝ → ℝ} (h : BondRule b φ Dn c C)
    (hin : ThermalInputs Δ E) {Q : TestPoly} (hQ : Q ∈ MvPolynomial.supported ℝ outTests) {p : ℝ → (Site → Bool) → ℝ}
    (hp : Vanishing atTop (fun _ : ℝ => coupling criticalCoupling) fun r σ => p r σ - polyAt r 0 Q σ)
    (hloc : ∀ᶠ r in atTop, IsLocal (p r)) (hdep : ∀ᶠ r in atTop, DependsOn (p r) {y | r ≤ ‖scaled 1 y‖}) :
    ∃ T : ℝ, ∀ i : Fin 3, Tendsto (fun r => critMean (fun σ => labelBond (0, i) σ * p r σ) / Dn r) atTop (𝓝 T) := by
  have hsub : outTests ⊆ awayTests (fun _ : Unit => (0 : Space)) Finset.univ 1 := fun f hf j _ x hx =>
    outTests_zero hf (by simpa using hx)
  have hQa : Q ∈ MvPolynomial.supported ℝ (awayTests (fun _ : Unit => (0 : Space)) Finset.univ 1) :=
    MvPolynomial.supported_mono hsub hQ
  obtain ⟨T, hT⟩ := h.exists_separated_limit hin (fun _ : Unit => (0 : Space)) Finset.univ 1 one_pos
    (fun i _ j _ hij => absurd (Subsingleton.elim i j) hij) Q hQa
  refine ⟨T, fun i => ?_⟩
  have h1 := hT (LinearIsometryEquiv.refl ℝ Space) (fun _ _ => (0, i)) fun j _ => by
    simp only [scaled_zero, map_zero]
    exact tendsto_const_nhds
  have hrefl : turnPoly (LinearIsometryEquiv.refl ℝ Space) Q = Q := rename_pull_refl Q
  rw [hrefl] at h1
  obtain ⟨M, hM, hb⟩ := h.exists_rim_bound hin one_pos
  have hoff : ∀ r : ℝ, offBalls (1 * r) (Finset.univ : Finset Unit) (fun _ => ((0 : Site), i)) = {y | r ≤ ‖scaled 1 y‖} := by
    intro r
    ext y
    simp [offBalls]
  have hQd : ∀ᶠ r : ℝ in atTop, DependsOn (polyAt r 0 Q) {y | r ≤ ‖scaled 1 y‖} := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hsub' : outTests ⊆ {f : CTest | ∀ x, x ∉ {x : Space | 1 < ‖x‖} → f.1 x = 0} := fun f hf x hx =>
      outTests_zero hf (not_lt.mp hx)
    refine dependsOn_weaken (dependsOn_polyAt_region (U := {x | 1 < ‖x‖}) (MvPolynomial.supported_mono hsub' hQ))
      fun y hy => ?_
    have h2 := norm_scaled_one_sub hr y 0
    rw [sub_zero, scaled_zero, sub_zero] at h2
    rw [mem_setOf_eq, h2]
    exact le_mul_of_one_le_right hr.le (le_of_lt hy)
  have hcrit := criticalLimit_critical hin.critical (tendsto_id (α := ℝ) (x := atTop))
  have hQl := hcrit.toScaledFamily.isLocal_polyAt Q
  have h2 := tendsto_bonds_of_vanishing (D := Dn) (a := 1) (s := (Finset.univ : Finset Unit))
    (e := fun _ _ => ((0 : Site), i)) hM.le hb (by simpa using eventually_ge_atTop (4 : ℝ))
    (Eventually.of_forall fun r j _ j' _ hj => absurd (Subsingleton.elim j j') hj) hp (by
      filter_upwards [hdep, hQd] with r h3 h4
      rw [hoff]
      exact fun σ τ hs => by simp only [h3 hs, h4 hs])
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [hloc, hQl] with r h4 h5
  have hB := isLocal_labelBond ((0 : Site), i)
  simp only [bondMean, Finset.univ_unique, Finset.prod_singleton, Finset.card_singleton, pow_one, id_eq] at h5 ⊢
  rw [← add_div]
  congr 1
  rw [critMean, critMean, critMean, ← couplingMean_add _ (h5.mul' hB) ((isLocal_minus h4 h5).mul' hB)]
  congr 1
  funext σ
  ring

theorem cNorm_minus_le {F G H : (Site → Bool) → ℝ} (hF : IsLocal F) (hG : IsLocal G) (hH : IsLocal H) :
    cNorm (fun σ => F σ - H σ) ≤ cNorm (fun σ => F σ - G σ) + cNorm fun σ => G σ - H σ := by
  have h1 := cNorm_add_le (isLocal_minus hF hG) (isLocal_minus hG hH)
  simpa only [sub_add_sub_cancel] using h1

/-- The multiple of the unit polynomial, in units of `D(r)`, converges to one polynomial in square mean. -/
theorem tendsto_multiple (hin : CriticalInputs Δ) {p : ℝ → (Site → Bool) → ℝ} {Q : TestPoly} {m v T : ℝ} {M V S : ℝ → ℝ}
    (hv : 0 < v) (hp : Vanishing atTop (fun _ : ℝ => coupling criticalCoupling) fun r σ => p r σ - polyAt r 0 Q σ)
    (hloc : ∀ᶠ r in atTop, IsLocal (p r)) (hM : Tendsto M atTop (𝓝 m)) (hV : Tendsto V atTop (𝓝 v))
    (hS : Tendsto S atTop (𝓝 T)) :
    Tendsto (fun r => cNorm fun σ => S r / V r * (p r σ - M r)
      - polyAt r 0 (MvPolynomial.C (T / v) * (Q - MvPolynomial.C m)) σ) atTop (𝓝 0) := by
  have hcrit := criticalLimit_critical hin (tendsto_id (α := ℝ) (x := atTop))
  have hQl := hcrit.toScaledFamily.isLocal_polyAt Q
  have hq := hS.div hV hv.ne'
  have h1 : Tendsto (fun r => |S r / V r| * (cNorm (fun σ => p r σ - polyAt r 0 Q σ) + |M r - m|)
      + |S r / V r - T / v| * (|limitMean (Q * Q)| + 2 + |m|)) atTop (𝓝 0) := by
    have h2 := (hq.abs.mul ((cNorm_tendsto_of_vanishing hp).add (hM.sub_const m).abs)).add
      ((hq.sub_const (T / v)).abs.mul_const (|limitMean (Q * Q)| + 2 + |m|))
    simpa using h2
  refine squeeze_zero' (Eventually.of_forall fun r => couplingNorm_nonneg _ _) ?_ h1
  filter_upwards [hloc, hQl, hcrit.eventually_norm_le hin Q] with r h2 h3 h4
  simp only [id_eq] at h3 h4
  have h5 := isLocal_minus h2 h3
  have h6 : (fun σ => S r / V r * (p r σ - M r) - polyAt r 0 (MvPolynomial.C (T / v) * (Q - MvPolynomial.C m)) σ)
      = fun σ => S r / V r * ((p r σ - polyAt r 0 Q σ) + (m - M r))
        + (S r / V r - T / v) * (polyAt r 0 Q σ + -m) := by
    funext σ
    simp only [polyAt_mul, polyAt_sub, polyAt_C]
    ring
  rw [h6]
  refine (cNorm_add_le ((h5.add' (isLocal_const _)).const_mul' _) ((h3.add' (isLocal_const _)).const_mul' _)).trans ?_
  rw [cNorm_const_mul, cNorm_const_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  · refine (cNorm_add_le h5 (isLocal_const _)).trans ?_
    rw [cNorm_const, abs_sub_comm]
  · refine (cNorm_add_le h3 (isLocal_const _)).trans ?_
    rw [cNorm_const, abs_neg]
    linarith

/-- **The prediction of a bond from the ring outside the ball of radius `r` is close to one polynomial.** -/
theorem BondRule.exists_ring_poly {b c C : ℝ} {φ : CTest} {Dn : ℝ → ℝ} (h : BondRule b φ Dn c C)
    (hin : ThermalInputs Δ E) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (a : ℝ) (W : TestPoly), 0 < a ∧ a ≤ 1 / 2 ∧ W ∈ MvPolynomial.supported ℝ outTests ∧
      ∀ᶠ r in atTop, ∀ i : Fin 3, cNorm (fun σ => predict (coupling criticalCoupling)
        (ringSites a (Real.exp a * r) 0) (labelBond (0, i)) σ - Dn r * polyAt r 0 W σ) ≤ κ * Dn r := by
  obtain ⟨θ, -, hθ2, hθ⟩ := h.exists_power hin
  have hθE := h.power_ge hin hθ
  have hE : 0 < E := one_pos.trans hin.bond.one_lt
  obtain ⟨δ₀, t₁, R₁, C₁, hrb⟩ := exists_responseBounds hin
  obtain ⟨K, hK, hcomp⟩ := exists_critical_comparable hrb
  have hc := h.low
  have hK0 : 0 < K := by linarith
  obtain ⟨D, hD, hDε⟩ := exists_ringData_small hin.transport (show 0 < κ * c / (56 * K) by positivity)
  have hs := hD.toShape
  set w := D.width with hw
  have hw0 : 0 < w := hs.width_pos
  have hw1 : w ≤ 1 / 2 := hs.width_le
  have he := Real.exp_pos w
  have he2 : Real.exp w ≤ 2 := RingData.exp_width_le hs
  have hL : (8 : ℝ) ≤ D.ratio := hs.ratio_ge'
  -- the number of steps
  obtain ⟨n, hn1, hn⟩ : ∃ n : ℕ, 1 ≤ n ∧ 4 * K * 2 ^ E / c * (3 / 4 : ℝ) ^ n ≤ κ / 4 := by
    have h1 : Tendsto (fun n : ℕ => 4 * K * 2 ^ E / c * (3 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
      have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).const_mul
        (4 * K * 2 ^ E / c)
      rwa [mul_zero] at h2
    have h5 : 0 < κ / 4 := by positivity
    obtain ⟨n, h3, h4⟩ := ((eventually_ge_atTop 1).and (h1.eventually (ge_mem_nhds h5))).exists
    exact ⟨n, h3, h4⟩
  have hLn : (8 : ℝ) ≤ (D.ratio : ℝ) ^ n := by
    calc (8 : ℝ) ≤ (D.ratio : ℝ) ^ 1 := by rw [pow_one]; exact hL
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hn1
  have hLn0 : (0 : ℝ) < (D.ratio : ℝ) ^ n := by linarith
  -- the limits of the polynomial of the ring
  obtain ⟨Q, m, v, hQ, hv, hnear, hM, hV⟩ := RingData.Valid.exists_limits hin.critical hD
  set p : ℝ → (Site → Bool) → ℝ := fun r => smearPoly D.poly D.test (Real.exp w * r) 0 with hpdef
  have hpring : ∀ᶠ r : ℝ in atTop, DependsOn (p r) (ringSites w (Real.exp w * r) 0 : Set Site) := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [coe_ringSites]
    exact dependsOn_smearPoly (by positivity) hs.supp 0
  have hploc : ∀ᶠ r : ℝ in atTop, IsLocal (p r) := hpring.mono fun r hr => isLocal_of_dependsOn hr
  have hout : ∀ r : ℝ, ∀ y ∈ ringSites w (Real.exp w * r) 0, r < ‖scaled 1 y‖ := fun r y hy => by
    have h1 := (mem_ringSites.mp hy).1
    rwa [sub_zero, mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h1
  have hpdep : ∀ᶠ r in atTop, DependsOn (p r) {y | r ≤ ‖scaled 1 y‖} :=
    hpring.mono fun r hr => dependsOn_weaken hr fun y hy => (hout r y (Finset.mem_coe.mp hy)).le
  obtain ⟨T, hT⟩ := h.exists_pairing_limit hin hQ hnear hploc hpdep
  refine ⟨w, MvPolynomial.C (T / v) * (Q - MvPolynomial.C m), hw0, hw1, ?_, ?_⟩
  · have hCm : ∀ x : ℝ, (MvPolynomial.C x : TestPoly) ∈ MvPolynomial.supported ℝ outTests := fun x =>
      Subalgebra.algebraMap_mem _ x
    exact Subalgebra.mul_mem _ (hCm _) (Subalgebra.sub_mem _ hQ (hCm _))
  -- the first ring
  set a₀ : ℝ := Real.exp w / (2 * (D.ratio : ℝ) ^ n) with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  have ha₀1 : a₀ ≤ 1 := by
    rw [ha₀, div_le_one (by positivity)]
    linarith
  have hpow : a₀ ^ θ ≤ (2 * (D.ratio : ℝ) ^ n) ^ E := by
    calc a₀ ^ θ ≤ a₀ ^ (-E) := Real.rpow_le_rpow_of_exponent_ge ha₀0 ha₀1 hθE
      _ ≤ ((2 * (D.ratio : ℝ) ^ n)⁻¹) ^ (-E) := by
          refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
          rw [ha₀, div_eq_mul_inv]
          exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp hw0.le)
      _ = _ := by rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
  have hratio : ∀ᶠ r : ℝ in atTop, Dn (a₀ * r) / Dn r < 2 * a₀ ^ θ := by
    have h1 : Tendsto (fun r : ℝ => (a₀, r)) atTop (ratioFilter a₀) := tendsto_const_nhds.prodMk tendsto_id
    exact ((hθ _ ha₀0).comp h1).eventually (gt_mem_nhds (by linarith [Real.rpow_pos_of_pos ha₀0 θ]))
  have hta : Tendsto (fun r : ℝ => a₀ * r) atTop atTop := tendsto_id.const_mul_atTop ha₀0
  have hts : Tendsto (fun r : ℝ => Real.exp w * r / (D.ratio : ℝ) ^ n) atTop atTop :=
    (tendsto_id.const_mul_atTop he).atTop_div_const hLn0
  have hlast : ∀ i : Fin 3, ∀ᶠ r in atTop, cNorm (fun σ => critMean (fun σ => labelBond (0, i) σ * p r σ) / Dn r
      / ProbabilityTheory.variance (p r) (couplingState (coupling criticalCoupling) : Measure (Site → Bool))
        * (p r σ - critMean (p r))
      - polyAt r 0 (MvPolynomial.C (T / v) * (Q - MvPolynomial.C m)) σ) ≤ κ / 2 := fun i =>
    (tendsto_multiple hin.critical hv hnear hploc hM hV (hT i)).eventually (ge_mem_nhds (by positivity))
  have hJ : IsCoupling 0 criticalCoupling (coupling criticalCoupling) := isCoupling_critical'
  have hQl := (criticalLimit_critical hin.critical (tendsto_id (α := ℝ) (x := atTop))).toScaledFamily.isLocal_polyAt
    (MvPolynomial.C (T / v) * (Q - MvPolynomial.C m))
  filter_upwards [eventually_all.mpr hlast, hratio, h.pos, h.compare, hta.eventually h.compare,
    hta.eventually_ge_atTop 4, eventually_ge_atTop 4, hts.eventually_ge_atTop D.base, hpring, hploc, hQl,
    hV.eventually (lt_mem_nhds hv)] with r hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr10 hr11 hr12 i
  simp only [id_eq] at hr11
  set s₀ : ℝ := Real.exp w * r / (D.ratio : ℝ) ^ n with hs₀
  set D' := D.rebase s₀ with hD'
  have hDv : D'.Valid E := hD.rebase hr8
  have hscale : D'.scale n = Real.exp w * r := by
    change s₀ * (D.ratio : ℝ) ^ n = _
    rw [hs₀, div_mul_cancel₀ _ hLn0.ne']
  have hring : D'.ring n 0 = ringSites w (Real.exp w * r) 0 := by
    change ringSites w (D'.scale n) 0 = _
    rw [hscale]
  have hunit : D'.unit (coupling criticalCoupling) 0 n
      = unitFunction (couplingState (coupling criticalCoupling) : Measure (Site → Bool)) (p r) := by
    change unitFunction _ (smearPoly D.poly D.test (D'.scale n) 0) = _
    rw [hscale]
  have hadj : Adjacent (0 : Site) (bondEnd (0, i)) := adjacent_bondEnd (0, i)
  set B := labelBond ((0 : Site), i) with hBdef
  have hBl : IsLocal B := isLocal_labelBond _
  have hBm : critMean B = 0 := couplingMean_centred _ (isLocal_bondSpin _ _)
  have hmem := hDv.toShape.bond_mem (coupling criticalCoupling) hadj 0
  have hmain := hDv.close_to_unit n hmem
  rw [hring, hunit] at hmain
  change cNorm (fun σ => predict _ _ B σ - _) ≤ _ at hmain
  -- the size on the first and on the last ring
  have hsize0 : D'.size (coupling criticalCoupling) 0 0 B ≤ K * critNorm (a₀ * r) := by
    refine (couplingNorm_predict_bond_le hJ hadj hr6 fun y hy => ?_).trans (hcomp _ _ hadj _).2
    have h1 := (mem_ringSites.mp hy).1
    have h2 : D'.scale 0 = s₀ := RingData.scale_zero D'
    change D'.scale 0 * Real.exp (-w) < _ at h1
    rw [h2] at h1
    refine le_trans ?_ h1.le
    have h3 : 1 / 2 ≤ Real.exp (-w) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ he he2
    calc a₀ * r = s₀ * (1 / 2) := by rw [ha₀, hs₀]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hsizen : D'.size (coupling criticalCoupling) 0 n B ≤ K * critNorm r := by
    refine (couplingNorm_predict_bond_le hJ hadj hr7 fun y hy => ?_).trans (hcomp _ _ hadj _).2
    rw [hring] at hy
    rw [sub_zero]
    exact (hout r y hy).le
  have hpart : |D'.part (coupling criticalCoupling) 0 n B| ≤ K * critNorm r := by
    obtain ⟨R, hR⟩ := exists_nat_ge (100 * D'.ratio * D'.scale n)
    exact (((hDv.good_critical R).numbers hDv.toShape hR 0).abs_part_le 0 n le_rfl B hmem).trans hsizen
  have hcr : critNorm r ≤ Dn r / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact hr4.1
  have hca : critNorm (a₀ * r) ≤ 2 * (2 * (D.ratio : ℝ) ^ n) ^ E * Dn r / c := by
    rw [le_div_iff₀ hc, mul_comm]
    refine hr5.1.trans ?_
    rw [div_lt_iff₀ hr3] at hr2
    refine hr2.le.trans ?_
    have h1 := hr3.le
    gcongr
  -- the two errors
  have herr : 2 * ((2 / 3) * ((1 + 2 * D'.eps) * (D'.ratio : ℝ) ^ (-E))) ^ n * D'.size (coupling criticalCoupling) 0 0 B
      + 14 * D'.eps * |D'.part (coupling criticalCoupling) 0 n B| ≤ κ / 2 * Dn r := by
    have h1 : 2 * ((2 / 3) * ((1 + 2 * D'.eps) * (D'.ratio : ℝ) ^ (-E))) ^ n * D'.size (coupling criticalCoupling) 0 0 B
        ≤ κ / 4 * Dn r := by
      have hε1 : (2 / 3) * (1 + 2 * D.eps) ≤ 3 / 4 := by linarith [hs.eps_le]
      have hε0 := hs.eps_pos
      have hLE : (0 : ℝ) < (D.ratio : ℝ) ^ (-E) := Real.rpow_pos_of_pos (by linarith) _
      have h2 : ((D.ratio : ℝ) ^ (-E)) ^ n * (2 * (D.ratio : ℝ) ^ n) ^ E = 2 ^ E := by
        rw [Real.mul_rpow (by norm_num) hLn0.le, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
          ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_left_comm, ← Real.rpow_add (by linarith),
          show -E * (n : ℝ) + n * E = 0 by ring, Real.rpow_zero, mul_one]
      calc _ ≤ 2 * ((3 / 4) * (D.ratio : ℝ) ^ (-E)) ^ n * (K * (2 * (2 * (D.ratio : ℝ) ^ n) ^ E * Dn r / c)) := by
            have h3 : 0 ≤ (2 / 3 : ℝ) * ((1 + 2 * D'.eps) * (D'.ratio : ℝ) ^ (-E)) :=
              mul_nonneg (by norm_num) (mul_nonneg (by change 0 ≤ 1 + 2 * D.eps; linarith) hLE.le)
            refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 ?_ n) two_pos.le)
              (hsize0.trans (mul_le_mul_of_nonneg_left hca hK0.le)) (RingData.size_nonneg _ _ _ _ _) (by positivity)
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hε1 hLE.le
        _ = 4 * K * (((D.ratio : ℝ) ^ (-E)) ^ n * (2 * (D.ratio : ℝ) ^ n) ^ E) / c * (3 / 4) ^ n * Dn r := by
            rw [mul_pow]
            ring
        _ = 4 * K * 2 ^ E / c * (3 / 4) ^ n * Dn r := by rw [h2]
        _ ≤ κ / 4 * Dn r := mul_le_mul_of_nonneg_right hn hr3.le
    have h2 : 14 * D'.eps * |D'.part (coupling criticalCoupling) 0 n B| ≤ κ / 4 * Dn r := by
      calc _ ≤ 14 * (κ * c / (56 * K)) * (K * (Dn r / c)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hDε (by norm_num))
              (hpart.trans (mul_le_mul_of_nonneg_left hcr hK0.le)) (abs_nonneg _) (by positivity)
        _ = κ / 4 * Dn r := by field_simp; ring
    linarith
  -- the multiple of the unit polynomial
  set μ := (couplingState (coupling criticalCoupling) : Measure (Site → Bool)) with hμ
  set V := ProbabilityTheory.variance (p r) μ with hVdef
  have hpartv : D'.part (coupling criticalCoupling) 0 n B = critMean (fun σ => B σ * p r σ) / √V := by
    have h1 : D'.part (coupling criticalCoupling) 0 n B
        = critMean fun σ => predict (coupling criticalCoupling) (ringSites w (Real.exp w * r) 0) B σ
          * unitFunction μ (p r) σ := by
      rw [← hring, ← hunit]
      rfl
    have hudep : DependsOn (unitFunction μ (p r)) (ringSites w (Real.exp w * r) 0 : Set Site) := fun σ τ hst => by
      rw [unitFunction, unitFunction, hr9 hst]
    rw [h1, critMean, couplingMean_predict_mul hJ hBl hudep]
    have h2 : (fun σ => B σ * unitFunction μ (p r) σ)
        = fun σ => (√V)⁻¹ * (B σ * p r σ) + (-(√V)⁻¹ * critMean (p r)) * B σ := by
      funext σ
      change B σ * ((p r σ - critMean (p r)) / √V) = _
      ring
    rw [h2, couplingMean_add _ ((hBl.mul' hr10).const_mul' _) (hBl.const_mul' _), couplingMean_const_mul,
      couplingMean_const_mul]
    change _ + _ * critMean B = _
    rw [hBm, mul_zero, add_zero]
    ring
  have hmul : (fun σ => D'.part (coupling criticalCoupling) 0 n B * unitFunction μ (p r) σ)
      = fun σ => Dn r * (critMean (fun σ => B σ * p r σ) / Dn r / V * (p r σ - critMean (p r))) := by
    funext σ
    rw [hpartv]
    change _ / √V * ((p r σ - critMean (p r)) / √V) = _
    have h1 : √V * √V = V := Real.mul_self_sqrt hr12.le
    have h2 : √V ≠ 0 := (Real.sqrt_pos.mpr hr12).ne'
    have h3 := hr3.ne'
    have h4 := hr12.ne'
    rw [div_mul_div_comm, h1]
    field_simp
  have hlocU : IsLocal fun σ => D'.part (coupling criticalCoupling) 0 n B * unitFunction μ (p r) σ := by
    rw [hmul]
    exact ((isLocal_minus hr10 (isLocal_const _)).const_mul' _).const_mul' _
  refine (cNorm_minus_le (isLocal_predict _ _ _) hlocU (hr11.const_mul' _)).trans ?_
  have h7 : cNorm (fun σ => D'.part (coupling criticalCoupling) 0 n B * unitFunction μ (p r) σ
      - Dn r * polyAt r 0 (MvPolynomial.C (T / v) * (Q - MvPolynomial.C m)) σ) ≤ κ / 2 * Dn r := by
    have h8 := congrFun hmul
    simp only [h8, ← mul_sub]
    rw [cNorm_const_mul, abs_of_pos hr3, mul_comm]
    exact mul_le_mul_of_nonneg_right (hr1 i) hr3.le
  calc _ ≤ κ / 2 * Dn r + κ / 2 * Dn r := add_le_add (hmain.trans herr) h7
    _ = κ * Dn r := by ring

end IsingMag
