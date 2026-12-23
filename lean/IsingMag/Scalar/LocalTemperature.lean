-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Scalar.RoughLimit
public import IsingMag.Scalar.ScalarRotation
public import IsingMag.Scalar.SphereVector
public import IsingMag.Units.ReturnProof
public import IsingMag.Radial.Main

/-!
# Proposition 5.2

* `bondNorm_between`: the number `d_r` lies between the norms of the predictions from the rims at `r + 1` and at `r`.
* `BondRule.norm_limit_eq`: if these norms converge in units of `D(r)`, the limit is the norm of the variable `V`.
* `local_temperature_of`: Proposition 5.2.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace ENNReal

namespace IsingMag

variable {Δ E b c C : ℝ} {φ : CTest} {Dn : ℝ → ℝ} {p k : ℕ}

/-! ### The normalization -/

theorem covariance_edgeSpin {F : (Site → Bool) → ℝ} (hF : IsLocal F) :
    ProbabilityTheory.covariance (edgeSpin (0, 0)) F (couplingState (coupling criticalCoupling) : Measure _)
      = critMean fun σ => labelBond (0, 0) σ * F σ := by
  have hb : IsLocal (edgeSpin (0, 0)) := isLocal_bondSpin _ _
  have h2 : ∀ {G : (Site → Bool) → ℝ}, IsLocal G → MemLp G 2 (couplingState (coupling criticalCoupling) : Measure _) :=
    fun {G} hG => (memLp_two_iff_integrable_sq (hG.integrable _).aestronglyMeasurable).mpr ((isLocal_sq hG).integrable _)
  rw [ProbabilityTheory.covariance_eq_sub (h2 hb) (h2 hF)]
  have h1 : (fun σ => labelBond (0, 0) σ * F σ) = fun σ => edgeSpin (0, 0) σ * F σ
      - couplingMean (coupling criticalCoupling) (edgeSpin (0, 0)) * F σ := funext fun σ => sub_mul _ _ _
  rw [h1, critMean, couplingMean_sub _ (hb.mul' hF) (hF.const_mul' _), couplingMean_const_mul]
  rfl

/-- The pairing of a bond with a function of the spins at the distances `≥ r` is the one of its prediction from the
rim. -/
theorem critMean_bond_far {r : ℝ} (hr : 4 ≤ r) {F : (Site → Bool) → ℝ} (hF : IsLocal F)
    (hFd : DependsOn F {y | r ≤ ‖scaled 1 y‖}) :
    (critMean fun σ => labelBond (0, 0) σ * F σ) = critMean fun σ => rimBond r (0, 0) σ * F σ :=
  couplingMean_mul_eq isCoupling_critical' (encloses_eRim 0 (by linarith : 0 ≤ r))
    (bond_eBall (J := coupling criticalCoupling) (adjacent_bondEnd (0, 0)) hr).dep hF
    (dependsOn_weaken hFd fun y hy hy' => by
      have h1 := mem_eBall.mp (Finset.mem_coe.mp hy')
      rw [sub_zero] at h1
      exact absurd h1 (not_lt.mpr hy))

/-- The covariance of a bond with a function of the spins at the distances `≥ r` whose second moment is at most one is
at most the norm of the prediction from the rim. -/
theorem covariance_edgeSpin_le {r : ℝ} (hr : 4 ≤ r) {F : (Site → Bool) → ℝ} (hF : IsLocal F)
    (hFd : DependsOn F {y | r ≤ ‖scaled 1 y‖}) (hF1 : couplingMean (coupling criticalCoupling) (fun σ => F σ ^ 2) ≤ 1) :
    ProbabilityTheory.covariance (edgeSpin (0, 0)) F (couplingState (coupling criticalCoupling) : Measure _)
      ≤ dirNorm 0 r := by
  rw [covariance_edgeSpin hF, critMean_bond_far hr hF hFd, dirNorm_eq hr]
  refine (le_abs_self _).trans ((abs_couplingMean_mul_le _ (isLocal_rimBond r ((0 : Site), (0 : Fin 3))) hF).trans ?_)
  refine mul_le_of_le_one_right (couplingNorm_nonneg _ _) ?_
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [couplingNorm_sq, one_pow]
  exact hF1

/-- The number `d_r` lies between the norms of the predictions from the rims at `r + 1` and at `r`. -/
theorem bondNorm_between {r : ℝ} (hr : 4 ≤ r) : dirNorm 0 (r + 1) ≤ bondNorm r ∧ bondNorm r ≤ dirNorm 0 r := by
  have hfar : ∀ F : (Site → Bool) → ℝ, DependsOn F {y | r < ‖scaled 1 y‖} → DependsOn F {y | r ≤ ‖scaled 1 y‖} :=
    fun F hFd => dependsOn_weaken hFd fun y hy => (show r < ‖scaled 1 y‖ from hy).le
  have hd0 : ∀ s : ℝ, 0 ≤ dirNorm 0 s := fun s => couplingNorm_nonneg _ _
  refine ⟨le_csSup ⟨dirNorm 0 r, ?_⟩ ?_, Real.sSup_le ?_ (hd0 r)⟩
  · rintro _ ⟨F, hF, hFd, hF1, rfl⟩
    exact covariance_edgeSpin_le hr hF (hfar F hFd) hF1
  · have hr1 : 4 ≤ r + 1 := by linarith
    have hu : IsLocal (rimBond (r + 1) (0, 0)) := isLocal_rimBond _ _
    have hud : DependsOn (rimBond (r + 1) (0, 0)) {y | r + 1 ≤ ‖scaled 1 y‖} := by
      refine dependsOn_weaken (dependsOn_predict _ _ _) fun y hy => ?_
      have h1 := (mem_eRim.mp (Finset.mem_coe.mp hy)).1
      rwa [sub_zero] at h1
    have hd1 := hd0 (r + 1)
    rw [dirNorm_eq hr1] at hd1 ⊢
    set d := cNorm (rimBond (r + 1) (0, 0)) with hdd
    have hsd : DependsOn (fun σ => d⁻¹ * rimBond (r + 1) (0, 0) σ) {y | r + 1 ≤ ‖scaled 1 y‖} :=
      fun σ τ h => congrArg (d⁻¹ * ·) (hud h)
    refine ⟨fun σ => d⁻¹ * rimBond (r + 1) (0, 0) σ, hu.const_mul' _, dependsOn_weaken hsd fun y hy => ?_, ?_, ?_⟩
    · exact (lt_add_one r).trans_le hy
    · have h1 : couplingMean (coupling criticalCoupling) (fun σ => (d⁻¹ * rimBond (r + 1) (0, 0) σ) ^ 2) = (d⁻¹ * d) ^ 2 := by
        simp only [mul_pow]
        rw [couplingMean_const_mul, hdd, cNorm, couplingNorm_sq]
      rw [h1]
      rcases hd1.eq_or_lt with h2 | h2
      · rw [← h2, mul_zero]
        norm_num
      · rw [inv_mul_cancel₀ h2.ne', one_pow]
    · rw [covariance_edgeSpin (hu.const_mul' _), critMean_bond_far hr1 (hu.const_mul' _) hsd]
      have h1 : (fun σ => rimBond (r + 1) (0, 0) σ * (d⁻¹ * rimBond (r + 1) (0, 0) σ))
          = fun σ => d⁻¹ * rimBond (r + 1) (0, 0) σ ^ 2 := funext fun σ => by ring
      rw [h1, critMean, couplingMean_const_mul, ← couplingNorm_sq]
      change d = d⁻¹ * d ^ 2
      rcases hd1.eq_or_lt with h2 | h2
      · rw [← h2]
        norm_num
      · field_simp
  · rintro _ ⟨F, hF, hFd, hF1, rfl⟩
    exact covariance_edgeSpin_le hr hF (hfar F hFd) hF1

/-- The number `d_r` has the same limit in units of `D(r)` as the norm of the prediction from the rim. -/
theorem BondRule.tendsto_bondNorm (h : BondRule b φ Dn c C) (hin : ThermalInputs Δ E) {N : ℝ}
    (hN : Tendsto (fun r => dirNorm 0 r / Dn r) atTop (𝓝 N)) : Tendsto (fun r => bondNorm r / Dn r) atTop (𝓝 N) := by
  obtain ⟨θ, -, -, hθ⟩ := h.exists_power hin
  have h1 : Tendsto (fun r => dirNorm 0 (r + 1) / Dn (r + 1) * (Dn (r + 1) / Dn r)) atTop (𝓝 (N * 1)) :=
    (hN.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)).mul (tendsto_unit_shift hθ 1)
  rw [mul_one] at h1
  have hpos := (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually h.pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 hN ?_ ?_
  · filter_upwards [h.pos, hpos, eventually_ge_atTop 4] with r h2 h3 h4
    simp only [id_eq] at h3
    rw [div_mul_div_cancel₀ h3.ne']
    exact div_le_div_of_nonneg_right (bondNorm_between h4).1 h2.le
  · filter_upwards [h.pos, eventually_ge_atTop 4] with r h2 h4
    exact div_le_div_of_nonneg_right (bondNorm_between h4).2 h2.le

theorem norm_toLp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ} (hF : MemLp F 2 μ) :
    ‖hF.toLp‖ = √(∫ ω, F ω ^ 2 ∂μ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_toLp_eq hF hF]
  simp only [sq]

/-- **The limit of the norm of the prediction, in units of `D(r)`, is the norm of `V`.** -/
theorem BondRule.norm_limit_eq (h : BondRule b φ Dn c C) (hin : ThermalInputs Δ E) {V : TemperedField → ℝ} {M : ℝ}
    (hV : BondVariable Dn V M) {N : ℝ} (hN : Tendsto (fun r => dirNorm 0 r / Dn r) atTop (𝓝 N)) :
    ∫ ω, V ω ^ 2 ∂criticalFieldLaw = N ^ 2 := by
  have hcri := hin.critical
  have hVm : MemLp V 2 criticalFieldLaw := MemLp.of_bound hV.measurable.aestronglyMeasurable M
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hV.bound ω)
  have hcrit := criticalLimit_critical hcri (tendsto_id (α := ℝ) (x := atTop))
  have key : ∀ κ : ℝ, 0 < κ → |N - √(∫ ω, V ω ^ 2 ∂criticalFieldLaw)| ≤ 2 * κ := by
    intro κ hκ
    obtain ⟨W, -, hW1, hW2⟩ := hV.approx κ hκ
    have hWm := memLp_polyField hcri W
    have h1 : |N - √(∫ ω, polyField W ω ^ 2 ∂criticalFieldLaw)| ≤ κ := by
      refine le_of_tendsto (hN.sub (tendsto_cNorm_polyAt hcri W)).abs ?_
      filter_upwards [hW2, h.pos, eventually_ge_atTop 4] with r h2 h3 h4
      have hl := isLocal_polyAt (by linarith : 0 < r) 0 W
      have h5 := (abs_cNorm_sub_le (isLocal_rimBond r ((0 : Site), (0 : Fin 3))) (hl.const_mul' (Dn r))).trans (h2 0)
      rw [cNorm_const_mul, abs_of_pos h3, ← dirNorm_eq h4] at h5
      rw [show dirNorm 0 r / Dn r - cNorm (polyAt r 0 W) = (dirNorm 0 r - Dn r * cNorm (polyAt r 0 W)) / Dn r by
        field_simp, abs_div, abs_of_pos h3, div_le_iff₀ h3]
      exact h5
    have h2 : |√(∫ ω, polyField W ω ^ 2 ∂criticalFieldLaw) - √(∫ ω, V ω ^ 2 ∂criticalFieldLaw)| ≤ κ := by
      rw [← norm_toLp_two hWm, ← norm_toLp_two hVm, abs_sub_comm]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [← MemLp.toLp_sub, norm_toLp_two]
      exact hW1
    have h3 := abs_sub_le N (√(∫ ω, polyField W ω ^ 2 ∂criticalFieldLaw)) (√(∫ ω, V ω ^ 2 ∂criticalFieldLaw))
    linarith
  have h1 : |N - √(∫ ω, V ω ^ 2 ∂criticalFieldLaw)| ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
    linarith [key (ε / 2) (by positivity)]
  rw [sub_eq_zero.mp (abs_nonpos_iff.mp h1), Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

/-! ### The variable of the unit vector -/

/-- A polynomial with tests outside the ball as a polynomial in finitely many smears. -/
theorem exists_finite_smears {W : TestPoly} (hW : W ∈ MvPolynomial.supported ℝ outTests) :
    ∃ (n : ℕ) (g : Fin n → 𝓢(Space, ℝ)) (P : MvPolynomial (Fin n) ℝ),
      (∀ i, HasCompactSupport (g i) ∧ tsupport (g i) ⊆ {x | 1 < ‖x‖}) ∧
        ∀ ω : TemperedField, MvPolynomial.eval (fun i => ω (g i)) P = polyField W ω := by
  rw [MvPolynomial.supported_eq_range_rename] at hW
  obtain ⟨q, rfl⟩ := hW
  obtain ⟨n, f, -, P, rfl⟩ := MvPolynomial.exists_fin_rename q
  refine ⟨n, fun i => (f i).1.1, P, fun i => ⟨(f i).1.2, (f i).2⟩, fun ω => ?_⟩
  change _ = MvPolynomial.eval (fun g : CTest => ω g.1) (MvPolynomial.rename Subtype.val (MvPolynomial.rename f P))
  rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename]
  rfl

/-- The inverted test is unique. -/
theorem eq_invTest (hm : TestMaps Δ) (f : OffTest) {g : 𝓢(Space, ℝ)} (hg : IsInverted Δ f.1 g) : g = (invTest Δ f).1 := by
  refine DFunLike.coe_injective (Continuous.ext_on (dense_compl_singleton (0 : Space)) g.continuous
    (invTest Δ f).1.continuous fun x hx => ?_)
  rw [hg x hx, isInversionMap_invTest hm f x hx]

section Vector

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H}

theorem BondVariable.isSphereVariable {V : TemperedField → ℝ} {M : ℝ} (hV : BondVariable Dn V M) (hm : TestMaps Δ) {w : H}
    (hpair : ∀ (n : ℕ) (f : Fin n → OffTest), (∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) →
      ∫ ω, polyField (invPoly Δ f) ω * V ω ∂criticalFieldLaw = ⟪w, vec n fun i => (f i).1⟫_ℝ) {N : ℝ} (hN : 0 < N) :
    IsSphereVariable Δ vec (N⁻¹ • w) fun ω => N⁻¹ * V ω where
  measurable := hV.measurable.const_mul _
  bounded := ⟨N⁻¹ * M, fun ω => by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hN)]
    exact mul_le_mul_of_nonneg_left (hV.bound ω) (inv_pos.mpr hN).le⟩
  outside := fun κ hκ => by
    have hκ' : 0 < N * √κ := mul_pos hN (Real.sqrt_pos.mpr hκ)
    obtain ⟨W, hWs, hW, -⟩ := hV.approx _ hκ'
    obtain ⟨n, g, P, hg, hP⟩ := exists_finite_smears hWs
    refine ⟨n, g, MvPolynomial.C N⁻¹ * P, hg, ?_⟩
    have h1 : ∀ ω : TemperedField, (N⁻¹ * V ω - MvPolynomial.eval (fun i => ω (g i)) (MvPolynomial.C N⁻¹ * P)) ^ 2
        = N⁻¹ ^ 2 * (V ω - polyField W ω) ^ 2 := fun ω => by
      rw [map_mul, MvPolynomial.eval_C, hP]
      ring
    simp only [h1]
    rw [integral_const_mul]
    have h2 := (Real.sqrt_le_left hκ'.le).mp hW
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    rw [mul_pow, Real.sq_sqrt hκ.le]
    field_simp
  pairing := fun n f g hf hg => by
    let f' : Fin n → OffTest := fun i => ⟨f i, (hf i).1, fun h0 => ((hf i).2 h0).1 rfl⟩
    have h1 : ∀ i, g i = (invTest Δ (f' i)).1 := fun i => eq_invTest hm (f' i) (hg i)
    have h2 := hpair n f' fun i x hx => ((hf i).2 hx).2
    rw [real_inner_smul_left]
    change _ = N⁻¹ * ⟪w, vec n fun i => (f' i).1⟫_ℝ
    rw [← h2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [polyField_invPoly, ← h1]
    ring

end Vector

/-- The joint cumulant is linear in each local field. -/
theorem fieldCumulant_scale (E : ℝ) (V : TemperedField → ℝ) (ε u : ℝ) (g : Fin p → CTest) (y : Fin k → Space) :
    jointCumulant criticalFieldLaw (Fin.cons (fun ω => ∏ i, ω (g i).1)
      fun j ω => ε ^ (-E) * (u * V (zoomField Δ ε (y j) ω)) : Fin (k + 1) → TemperedField → ℝ)
      = u ^ k * fieldCumulant Δ (-E) V ε (testsPoly g) y := by
  set X : Fin (k + 1) → TemperedField → ℝ := Fin.cons (polyField (testsPoly g))
    fun j ω => ε ^ (-E) * V (zoomField Δ ε (y j) ω) with hX
  set a : Fin (k + 1) → ℝ := Fin.cons 1 fun _ => u with ha
  have h1 : ∀ B : Finset (Fin (k + 1)), ∫ ω, ∏ i ∈ B, (Fin.cons (fun ω => ∏ i, ω (g i).1)
      fun j ω => ε ^ (-E) * (u * V (zoomField Δ ε (y j) ω)) : Fin (k + 1) → TemperedField → ℝ) i ω ∂criticalFieldLaw
        = (∏ i ∈ B, a i) * ∫ ω, ∏ i ∈ B, X i ω ∂criticalFieldLaw := fun B => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [hX, ha, Fin.cons_zero, one_mul, polyField_testsPoly]
    · simp only [hX, ha, Fin.cons_succ]
      ring
  rw [fieldCumulant, jointCumulant_eq_cumulantOf, jointCumulant_eq_cumulantOf]
  simp only [h1]
  rw [cumulantOf_scale]
  congr 1
  simp only [ha, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- The sum over the bonds as a sum over a finite set. -/
theorem finsum_ballEdges {K r : ℝ} (hr : 0 < r) (G : (Site → Bool) → ℝ) :
    ∑ᶠ e ∈ {e : Fin k → Site × Fin 3 | ∀ j, e j ∈ ballEdges K r},
      jointCumulant (couplingState (coupling criticalCoupling) : Measure (Site → Bool)) (Fin.cons G fun j => edgeSpin (e j))
      = ballBondSum K r G k 0 := by
  classical
  have h1 : {e : Fin k → Site × Fin 3 | ∀ j, e j ∈ ballEdges K r} = ↑(tuples k (sharpBonds K r)) := by
    ext e
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    simp only [mem_sharpBonds hr]
    rfl
  have hball : ballCoupling K r 0 = coupling criticalCoupling := by
    rw [ballCoupling_eq]
    funext u v
    rw [zero_mul, sub_zero]
  rw [h1, finsum_mem_coe_finset, ballBondSum, hball]
  rfl

/-- **Proposition 5.2.** -/
theorem local_temperature_of {Δ : ℝ} (hprint : PrintedResults Δ) : LocalTemperature Δ := by
  intro H _ _ _ vec hvec E hE
  have hr := hprint.radial H vec hvec
  obtain ⟨-, hall⟩ := first_energy_is_simple Δ hprint.critical hprint.correlations
  obtain ⟨E', hE', v, hv0, hsimple, -, -, C₀, hC₀, hcoup⟩ :=
    hall H vec hvec hr.discrete hr.first hr.generators hr.scalar
  obtain rfl : E' = E := hE'.unique hE
  have hin : ThermalInputs Δ E' := ⟨hprint.critical, hprint.critical.odds, hr.bond E' hE, hr.transport E' hE ⟨v, hv0, hsimple⟩⟩
  obtain ⟨Ψ, Ψ₂, Q₀, hS, -⟩ := exists_radialSetup hin.critical hprint.correlations hvec hr.discrete hr.first hr.generators
    hr.scalar hE
  have hβ : 0 < criticalCoupling := criticalCoupling_pos hin.critical
  obtain ⟨b, φ, Dn, c, C, h⟩ := exists_bondRule hin
  obtain ⟨V, M, hV⟩ := h.exists_bondVariable hin
  obtain ⟨θ, -, -, hθ⟩ := h.exists_power hin
  have hvs := (hsimple v).mpr ⟨1, (one_smul ℝ v).symm⟩
  obtain ⟨q, hq, hpair⟩ := h.exists_variable_vector hin hV hθ hS hvs.1 hv0 hvs.2 fun w hw1 hw2 => (hsimple w).mp ⟨hw1, hw2⟩
  have hw := (hsimple (q • v)).mpr ⟨q, rfl⟩
  have hw0 : q • v ≠ 0 := smul_ne_zero hq hv0
  obtain rfl : θ = -E' := h.exponent_eq hin hV hθ hS hw.1 hw0 hpair
  obtain ⟨N, hN, hNlim⟩ := h.exists_norm_limit hin
  have hsq := h.norm_limit_eq hin hV (hNlim 0)
  have hN' : 0 < N⁻¹ := inv_pos.mpr hN
  have hcoupw : HasPairCoupling Δ vec E' (q • v) (q * C₀) := fun f g hf hg hfg => by
    rw [real_inner_smul_left, hcoup f g hf hg hfg, mul_assoc]
  have hCpos := h.coupling_pos hin hV hθ hS hpair (mul_ne_zero hq hC₀) hcoupw
  have hv1 := (hsimple (N⁻¹ • q • v)).mpr ⟨N⁻¹ * q, smul_smul _ _ _⟩
  refine ⟨?_, fun K r t _ ht => tendsto_couplingState (isCoupling_ballCoupling ht), N⁻¹ • q • v, fun ω => N⁻¹ * V ω, hv1.1, hv1.2, hV.isSphereVariable hS.maps hpair hN, ?_,
    ⟨N⁻¹ * (q * C₀), mul_pos hN' hCpos, fun f g hf hg hfg => by
      rw [real_inner_smul_left, hcoupw f g hf hg hfg]
      ring⟩, fun p k hk => ?_⟩
  · exact tendsto_boxLaw criticalCoupling_nonneg (critical_plusMean hin.critical) 0 eventually_cube_subset
      fun m => Eventually.of_forall fun _ _ _ => rfl
  · change ∫ ω, (N⁻¹ * V ω) ^ 2 ∂criticalFieldLaw = 1
    simp only [mul_pow]
    rw [integral_const_mul, hsq, ← mul_pow, inv_mul_cancel₀ hN.ne', one_pow]
  obtain ⟨c₀, hc₀m, hc₀l⟩ := h.exists_correlation hin hV hθ p k
  have hc₀ : KernelLimit Dn c₀ := ⟨hc₀m, fun L => (hc₀l L).1, fun L => (hc₀l L).2⟩
  refine ⟨fun x y => N⁻¹ ^ k * c₀ (x, y), ?_, ?_⟩
  · intro ε g hε hg
    set gC : Fin p → CTest := fun i => ⟨g i, hg i⟩ with hgC
    filter_upwards [h.correlation_pairing hin hV hθ hc₀ hε gC] with y hy hy1 hy2
    obtain ⟨h1, h2⟩ := hy ⟨hy1, hy2⟩
    have h3 : (fun x : Fin p → Space => (∏ i, g i (x i)) * (N⁻¹ ^ k * c₀ (x, y)))
        = fun x => N⁻¹ ^ k * ((∏ i, (gC i).1 (x i)) * c₀ (x, y)) := by
      funext x
      simp only [hgC]
      ring
    rw [h3]
    refine ⟨h1.const_mul _, ?_⟩
    rw [integral_const_mul, h2, ← fieldCumulant_scale]
    rfl
  · intro K f hK hf S I
    choose hfb hf0 hfc using hf
    choose Nf hNf using hfb
    have hNf0 : ∀ i, |Nf i| ≤ ∑ j, |Nf j| := fun i =>
      Finset.single_le_sum (f := fun j => |Nf j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have hrough : ∀ i, RoughTest K (∑ j, |Nf j|) (f i) := fun i =>
      ⟨fun x => (hNf i x).trans ((le_abs_self _).trans (hNf0 i)), hf0 i, hfc i⟩
    obtain ⟨hint, hlim⟩ := h.tendsto_rough hc₀ hK (Finset.sum_nonneg fun _ _ => abs_nonneg _) hrough
    have hSr : ∀ r : ℝ, 0 < r → S r = ballBondSum K r (smearProd r f) k 0 := fun r hr0 => finsum_ballEdges hr0 _
    have hform : ∀ q : Slots p k, (∏ i, f i (q.1 i)) * (N⁻¹ ^ k * c₀ (q.1, q.2)) = N⁻¹ ^ k * ((∏ i, f i (q.1 i)) * c₀ q) :=
      fun q => mul_left_comm _ _ _
    refine ⟨?_, ?_, fun g => ?_, ?_⟩
    · simp only [hform]
      exact hint.const_mul _
    · have h1 : Tendsto (fun r => bondNorm r / Dn r) atTop (𝓝 N) := h.tendsto_bondNorm hin (hNlim 0)
      have h2 := hlim.mul ((h1.inv₀ hN.ne').pow k)
      have h3 : 3 ^ k * (∫ q in {q : Slots p k | ∀ j, ‖q.2 j‖ ≤ K}, (∏ i, f i (q.1 i)) * c₀ q) * N⁻¹ ^ k
          = 3 ^ k * I (.refl ℝ Space) := by
        have h4 : I (.refl ℝ Space) = ∫ q in {q : Slots p k | ∀ j, ‖q.2 j‖ ≤ K}, N⁻¹ ^ k * ((∏ i, f i (q.1 i)) * c₀ q) :=
          integral_congr_ae (Eventually.of_forall fun q => hform q)
        rw [h4, integral_const_mul]
        ring
      rw [h3] at h2
      refine h2.congr' ?_
      filter_upwards [h.pos, eventually_ge_atTop 4] with r h4 h5
      rw [hSr r (by linarith), inv_div, div_pow, div_mul_div_comm, mul_pow, mul_pow]
      field_simp
    · have hT : MeasurableSet {q : Slots p k | ∀ j, ‖q.2 j‖ ≤ K} := measurableSet_bondBall K
      have hturn := h.correlation_turn hin hV hθ hc₀ g
      have h1 : I g = ∫ q : Slots p k, ({q : Slots p k | ∀ j, ‖q.2 j‖ ≤ K}.indicator
          fun q => (∏ i, f i (q.1 i)) * (N⁻¹ ^ k * c₀ (q.1, q.2))) (turnSlots g q) := by
        change ∫ q in {q : Slots p k | ∀ j, ‖q.2 j‖ ≤ K}, (∏ i, f i (g (q.1 i))) * (N⁻¹ ^ k * c₀ (q.1, q.2)) = _
        rw [← integral_indicator hT]
        refine integral_congr_ae ?_
        filter_upwards [hturn] with z hz
        have h2 : turnSlots g z ∈ {q : Slots p k | ∀ j, ‖q.2 j‖ ≤ K} ↔ z ∈ {q : Slots p k | ∀ j, ‖q.2 j‖ ≤ K} := by
          simp only [mem_setOf_eq, turnSlots_apply, LinearIsometryEquiv.norm_map]
        by_cases hzT : z ∈ {q : Slots p k | ∀ j, ‖q.2 j‖ ≤ K}
        · rw [indicator_of_mem hzT, indicator_of_mem (h2.mpr hzT)]
          change _ = (∏ i, f i (g (z.1 i))) * (N⁻¹ ^ k * c₀ (turnSlots g z))
          rw [hz]
        · rw [indicator_of_notMem hzT, indicator_of_notMem fun h3 => hzT (h2.mp h3)]
      rw [h1, (measurePreserving_turnSlots g).integral_comp (turnSlots g).measurableEmbedding, integral_indicator hT]
      rfl
    · filter_upwards [eventually_gt_atTop 0] with r hr0
      rw [hSr r hr0]
      exact ⟨contDiffWithinAt_ballCoupling hr0 hβ (isLocal_roughProd hr0 hf0) k,
        iteratedDerivWithin_ballCoupling hr0 hβ (isLocal_roughProd hr0 hf0) k⟩

end IsingMag
