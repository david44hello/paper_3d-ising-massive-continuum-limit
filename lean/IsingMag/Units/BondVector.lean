-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.DilationLimit
public import IsingMag.Units.BondFactor
public import IsingMag.Units.ColdFamily

/-!
# The vector of the bond

The bond polynomials are multiples of dilations of one polynomial.  So their vectors in the radial space tend to
a nonzero multiple of the vector of the first even energy.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

theorem toTest_C (a : ℝ) : toTest (MvPolynomial.C a) = MvPolynomial.C a := MvPolynomial.rename_C _ _

/-- The scaled test as a moved test. -/
theorem moveTest_toC (hm : TestMaps Δ) {s : ℝ} (hs : 0 < s) (f : OffTest) :
    moveTest Δ s 0 f.toC = (scaleTest Δ s f).toC := by
  refine Subtype.ext (SchwartzMap.ext fun x => ?_)
  rw [moveTest_apply Δ hs, sub_zero]
  change _ = (scaleTest Δ s f).1 x
  rw [scaleTest_apply hm hs, yh]
  congr 2
  ring

theorem toTest_scale (hm : TestMaps Δ) {s : ℝ} (hs : 0 < s) (p : FieldPoly (Fin 1)) :
    toTest (mapTests (scaleTest Δ s) p) = MvPolynomial.rename (moveTest Δ s 0) (toTest p) := by
  rw [toTest, mapTests, MvPolynomial.rename_rename, MvPolynomial.rename_rename]
  congr 1
  congr 1
  funext x
  exact (moveTest_toC hm hs x.2).symm

theorem region_scale (hm : TestMaps Δ) {s b : ℝ} (hs : 0 < s) {p : FieldPoly (Fin 1)}
    (hp : InRegion {x | ‖x‖ ≤ b} p) : InRegion {x | ‖x‖ ≤ s * b} (mapTests (scaleTest Δ s) p) :=
  InRegion.map (fun f hf x hx => by
    have h1 := hf (mem_tsupport_scaleTest hm hs hx)
    change ‖s⁻¹ • x‖ ≤ b at h1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs] at h1
    exact h1) hp

theorem region_scale_out (hm : TestMaps Δ) {s b : ℝ} (hs : 0 < s) {p : FieldPoly (Fin 1)}
    (hp : InRegion {x | b ≤ ‖x‖} p) : InRegion {x | s * b ≤ ‖x‖} (mapTests (scaleTest Δ s) p) :=
  InRegion.map (fun f hf x hx => by
    have h1 := hf (mem_tsupport_scaleTest hm hs hx)
    change b ≤ ‖s⁻¹ • x‖ at h1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, le_inv_mul_iff₀ hs] at h1
    exact h1) hp

theorem region_inv_out (hm : TestMaps Δ) {b : ℝ} (hb : 1 < b) {p : FieldPoly (Fin 1)}
    (hp : InRegion {x | b ≤ ‖x‖} p) : InRegion unitBall (mapTests (invTest Δ) p) :=
  InRegion.map (fun f hf x hx => by
    obtain ⟨h0, h1⟩ := mem_tsupport_invTest hm hx
    have h2 : b ≤ ‖invPoint x‖ := hf h1
    rw [norm_invPoint] at h2
    have h3 : 0 < ‖x‖ := norm_pos_iff.mpr h0
    change ‖x‖ < 1
    by_contra hge
    have h4 := inv_le_one_of_one_le₀ (not_lt.mp hge)
    linarith) hp

theorem InRegion.ball_of_le {b : ℝ} (hb : b < 1) {p : FieldPoly (Fin 1)} (hp : InRegion {x | ‖x‖ ≤ b} p) :
    InRegion unitBall p := hp.mono fun x (hx : ‖x‖ ≤ b) => lt_of_le_of_lt hx hb

theorem mapTests_C (θ : OffTest → OffTest) (a : ℝ) :
    mapTests θ (MvPolynomial.C a : FieldPoly (Fin 1)) = MvPolynomial.C a := MvPolynomial.rename_C _ _

theorem mapTests_scale_scale (hm : TestMaps Δ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (p : FieldPoly (Fin 1)) :
    mapTests (scaleTest Δ s) (mapTests (scaleTest Δ t) p) = mapTests (scaleTest Δ (s * t)) p := by
  rw [mapTests_comp]
  congr 1
  congr 1
  funext f
  exact scaleTest_scaleTest hm hs ht f

theorem fieldMean_sub' (hi : PolyIntegrable) (p q : FieldPoly (Fin 1)) :
    fieldMean (p - q) = fieldMean p - fieldMean q := by
  rw [fieldMean, fieldMean, fieldMean, ← integral_sub (point_integrable_fieldEval hi p) (point_integrable_fieldEval hi q)]
  simp only [point_fieldEval_sub]

theorem fieldMean_C_mul (a : ℝ) (p : FieldPoly (Fin 1)) :
    fieldMean (MvPolynomial.C a * p) = a * fieldMean p := by
  rw [fieldMean, fieldMean, ← integral_const_mul]
  simp only [point_fieldEval_mul, point_fieldEval_C]

theorem fieldMean_C (a : ℝ) : fieldMean (MvPolynomial.C a : FieldPoly (Fin 1)) = a := by
  rw [fieldMean]
  simp [point_fieldEval_C]

/-- **The vector of the bond.** -/
theorem exists_bond_vector (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hin : ThermalInputs Δ E) {v : H}
    (hv : HasEnergy Δ vec E v) (hv0 : v ≠ 0) (hve : IsSpinEven vec v)
    (hsimple : ∀ w : H, HasEnergy Δ vec E w → IsSpinEven vec w → ∃ a : ℝ, w = a • v) :
    ∃ (c : ℝ) (φ : CTest) (b c₁ C₁ : ℝ), c ≠ 0 ∧ IsShellTest b φ ∧ 0 < c₁ ∧ 0 < C₁ ∧
      (∀ {ι : Type} (l : Filter ι) (β R : ι → ℝ), NearCritical l β R → ∀ᶠ i in l, ∀ x', Adjacent 0 x' →
        0 < predNorm (coupling (β i)) 0 x' (R i) ∧
        c₁ * predNorm (coupling (β i)) 0 x' (R i) ≤ bondPair (coupling (β i)) x' φ (R i) ∧
        bondPair (coupling (β i)) x' φ (R i) ≤ C₁ * predNorm (coupling (β i)) 0 x' (R i)) ∧
      ∀ κ : ℝ, 0 < κ → ∃ P : FieldPoly (Fin 1), InRegion unitBall P ∧ ‖Ψ P - c • v‖ ≤ κ ∧
        ∀ {ι : Type} (l : Filter ι) (β R : ι → ℝ), NearCritical l β R →
        ∀ᶠ i in l, ∀ x', Adjacent 0 x' → ∀ F : (Site → Bool) → ℝ, IsLocal F →
          DependsOn F {y | R i ≤ ‖scaled 1 (y - 0)‖} →
            |(couplingMean (coupling (β i)) fun σ => centred (coupling (β i)) (bondSpin 0 x') σ * F σ)
              - bondPair (coupling (β i)) x' φ (R i) * couplingMean (coupling (β i)) fun σ =>
                polyAt (R i) 0 (toTest P) σ * F σ|
              ≤ κ * bondPair (coupling (β i)) x' φ (R i) * couplingNorm (coupling (β i)) F := by
  classical
  obtain ⟨D, hD, φ, b, c₁, C₁, c₂, hφ, hc₁, hC₁, hc₂, hfac, hbd, hrule⟩ := exists_bondFactor hin
  have hm := h.maps
  have hE : 0 < E := h.least.1.1
  -- the polynomial of the ring as a polynomial with tests off the origin
  have hsupp : ∀ i x, x ∈ tsupport (D.test i) → 0 < ‖x‖ ∧ ‖x‖ ≤ 2 := fun i x hx => by
    have h1 := hD.supp i hx
    exact ⟨(Real.exp_pos _).trans h1.1, h1.2.le.trans (RingData.exp_width_le hD)⟩
  let off : Fin D.arity → OffTest := fun i => ⟨D.test i, hD.hasCompactSupport i, fun h0 => by
    have h1 := (hsupp i 0 h0).1
    rw [norm_zero] at h1
    exact lt_irrefl _ h1⟩
  let b₀ : FieldPoly (Fin 1) := MvPolynomial.rename (fun i => ((0 : Fin 1), off i)) D.poly
  have hb₀ : InRegion {x | ‖x‖ ≤ 2} b₀ := by
    rw [InRegion, MvPolynomial.mem_supported]
    intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ (Finset.mem_coe.mp hw))
    exact fun x hx => (hsupp i x hx).2
  have hbase : toTest b₀ = D.basePoly hD := by
    rw [toTest, RingData.basePoly, MvPolynomial.rename_rename]
    rfl
  set m := limitMean (D.basePoly hD) with hmdef
  have hm₀ : fieldMean b₀ = m := by rw [← limitMean_toTest, hbase]
  have hring : ∀ Λ : ℝ, 0 < Λ → D.ringPoly hD Δ Λ (LinearIsometryEquiv.refl ℝ Space)
      = toTest (mapTests (scaleTest Δ Λ⁻¹) b₀) := fun Λ hΛ => by
    rw [RingData.ringPoly_refl, toTest_scale hm (inv_pos.mpr hΛ), hbase]
  let U : ℝ → FieldPoly (Fin 1) := fun s => mapTests (scaleTest Δ s) b₀ - MvPolynomial.C m
  have hU : ∀ s : ℝ, 0 < s → s ≤ 1 / 4 → InRegion unitBall (U s) := fun s hs hs1 =>
    ((region_scale hm hs hb₀).ball_of_le (by linarith)).sub (InRegion.C m)
  have hUmean : ∀ s : ℝ, 0 < s → fieldMean (U s) = 0 := fun s hs => by
    rw [fieldMean_sub' h.integrable, fieldMean_C,
      (h.invariance 1 _ (Or.inr (Or.inl ⟨s, hs, isScalingMap_scaleTest hm hs⟩)) b₀).1, hm₀, sub_self]
  let x : H := Ψ (U (1 / 4))
  have hquarter : (0 : ℝ) < 1 / 4 := by norm_num
  have hscale : ∀ s : ℝ, 0 < s → s ≤ 1 → scaleOp Δ Ψ s x = Ψ (U (s * (1 / 4))) := fun s hs hs1 => by
    rw [(scaleOp_spec h.scaling hm h.one hs hs1).2.2 _ (hU _ hquarter le_rfl)]
    simp only [U, map_sub, mapTests_C, mapTests_scale_scale hm hs hquarter]
  have hxΩ : ⟪Ψ 1, x⟫_ℝ = 0 := by
    rw [inner_realization hm h.one InRegion.one (hU _ hquarter le_rfl), map_one, one_mul]
    exact hUmean _ hquarter
  have hxe : IsSpinEven vec x := h.spinEven_iff.mpr (by
    have hneg : ∀ f : OffTest, tsupport ((-f).1 : Space → ℝ) ⊆ tsupport (f.1 : Space → ℝ) := fun f => by
      refine tsupport_subset_of_eq_zero (isClosed_tsupport _) fun y hy => ?_
      change -(f.1 y) = 0
      rw [image_eq_zero_of_notMem_tsupport hy, neg_zero]
    rw [h.flipOp_apply (hU _ hquarter le_rfl)]
    refine realization_congr hm h.one (InRegion.map (fun f hf => (hneg f).trans hf) (hU _ hquarter le_rfl))
      (hU _ hquarter le_rfl) fun ω => ?_
    have hform : U (1 / 4) = MvPolynomial.rename (fun i => ((0 : Fin 1), scaleTest Δ (1 / 4) (off i))) D.poly
        - MvPolynomial.C m := by
      simp only [U, b₀, mapTests, MvPolynomial.rename_rename]
      rfl
    rw [fieldEval_mapTests, hform]
    simp only [fieldEval, map_sub, MvPolynomial.eval_rename, MvPolynomial.eval_C]
    congr 1
    have h1 := eval_neg_of_even hD.even fun i => ω 0 (scaleTest Δ (1 / 4) (off i)).1
    refine Eq.trans ?_ h1
    congr 1
    congr 1
    funext i
    exact map_neg (ω 0) _)
  -- the normalization as a matrix element
  have hφ0 : tsupport (φ.1 : Space → ℝ) ⊆ {y | 1 ≤ ‖y‖} :=
    tsupport_subset_of_eq_zero (isClosed_le continuous_const continuous_norm) fun y hy =>
      hφ.zero y (not_le.mp hy).le
  let φo : OffTest := ⟨φ.1, φ.2, fun h0 => by
    have h1 : (1 : ℝ) ≤ ‖(0 : Space)‖ := hφ0 h0
    rw [norm_zero] at h1
    linarith⟩
  let sq : FieldPoly (Fin 1) := MvPolynomial.X (0, φo) * MvPolynomial.X (0, φo)
  have hsqt : toTest sq = squarePoly φ := by
    simp only [sq, toTest, map_mul, MvPolynomial.rename_X]
    rfl
  have hsqr : InRegion {y : Space | 1 ≤ ‖y‖} sq := (InRegion.X hφ0).mul (InRegion.X hφ0)
  let W : FieldPoly (Fin 1) := mapTests (invTest Δ) (mapTests (scaleTest Δ 2) sq)
  have hW : InRegion unitBall W := region_inv_out hm (b := 2 * 1) (by norm_num) (region_scale_out hm two_pos hsqr)
  have hfval : ∀ Λ : ℝ, 8 ≤ Λ → D.ringFactor hD Δ Λ φ = ⟪Ψ W, scaleOp Δ Ψ (8 / Λ) x⟫_ℝ := fun Λ hΛ => by
    have hΛ0 : 0 < Λ := by linarith
    have hs : 0 < 8 / Λ := by positivity
    have hs1 : 8 / Λ ≤ 1 := (div_le_one hΛ0).mpr hΛ
    have h2 : 8 / Λ * (1 / 4) = 2 * Λ⁻¹ := by field_simp; norm_num
    rw [hscale _ hs hs1, inner_realization hm h.one hW (hU _ (by positivity) (by nlinarith))]
    have h3 : mapTests (invTest Δ) W = mapTests (scaleTest Δ 2) sq := by
      simp only [W]
      rw [mapTests_comp]
      simp only [invTest_invTest hm]
      exact mapTests_id _
    have h4 : U (8 / Λ * (1 / 4)) = mapTests (scaleTest Δ 2) (mapTests (scaleTest Δ Λ⁻¹) b₀ - MvPolynomial.C m) := by
      simp only [U, map_sub, mapTests_C, mapTests_scale_scale hm two_pos (inv_pos.mpr hΛ0), h2]
    rw [h3, h4, ← map_mul, (h.invariance 1 _ (Or.inr (Or.inl ⟨2, two_pos, isScalingMap_scaleTest hm two_pos⟩)) _).1,
      mul_sub, fieldMean_sub' h.integrable, mul_comm sq (MvPolynomial.C m), fieldMean_C_mul, RingData.ringFactor,
      hring Λ hΛ0, ← hsqt, ← map_mul, limitMean_toTest, limitMean_toTest, mul_comm sq]
  -- the limits
  have hsmall : ∀ a : ℝ, 0 < a → Tendsto (fun Λ : ℝ => a / Λ) atTop (𝓝[>] 0) := fun a ha => by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with Λ hΛ
    exact div_pos ha hΛ
  have hfirst := h.tendsto_scaleOp_first hv hv0 hve hsimple hxe hxΩ
  set a := ⟪v, x⟫_ℝ / ⟪v, v⟫_ℝ with ha
  have hg1 : Tendsto (fun Λ : ℝ => ((8 / Λ) ^ E)⁻¹ * D.ringFactor hD Δ Λ φ) atTop (𝓝 ⟪Ψ W, a • v⟫_ℝ) := by
    have h1 := (tendsto_const_nhds (x := Ψ W)).inner (𝕜 := ℝ) (hfirst.comp (hsmall 8 (by norm_num)))
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 8] with Λ hΛ
    rw [hfval Λ hΛ, Function.comp_apply, real_inner_smul_right]
  set f₀ := ⟪Ψ W, a • v⟫_ℝ with hf₀
  have hf0 : f₀ ≠ 0 := by
    have h1 : c₂ * 8 ^ (-E) ≤ |f₀| := by
      refine ge_of_tendsto hg1.abs ?_
      filter_upwards [hfac, eventually_gt_atTop 0] with Λ hΛ hΛ0
      rw [abs_mul, abs_of_pos (by positivity)]
      calc c₂ * 8 ^ (-E) = ((8 / Λ) ^ E)⁻¹ * (c₂ * Λ ^ (-E)) := by
            rw [Real.div_rpow (by norm_num) hΛ0.le, Real.rpow_neg (by norm_num), Real.rpow_neg hΛ0.le]
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hΛ (by positivity)
    exact abs_pos.mp (lt_of_lt_of_le (by positivity) h1)
  have ha0 : a ≠ 0 := by
    rintro h0
    refine hf0 ?_
    rw [hf₀, h0, zero_smul, inner_zero_right]
  let P : ℝ → FieldPoly (Fin 1) := fun Λ => MvPolynomial.C (D.ringFactor hD Δ Λ φ)⁻¹
    * (mapTests (scaleTest Δ Λ⁻¹) b₀ - MvPolynomial.C m)
  have hPt : ∀ Λ : ℝ, 0 < Λ → toTest (P Λ) = bondPoly D hD Δ Λ φ := fun Λ hΛ => by
    simp only [P, bondPoly, map_mul, map_sub, toTest_C, hring Λ hΛ, hmdef]
  have hPv : ∀ Λ : ℝ, 4 ≤ Λ → Ψ (P Λ) = (D.ringFactor hD Δ Λ φ)⁻¹ • scaleOp Δ Ψ (4 / Λ) x := fun Λ hΛ => by
    have hΛ0 : 0 < Λ := by linarith
    have h2 : 4 / Λ * (1 / 4) = Λ⁻¹ := by field_simp
    rw [hscale _ (by positivity) ((div_le_one hΛ0).mpr hΛ), h2, ← map_smul, MvPolynomial.smul_eq_C_mul]
  set c := f₀⁻¹ * (2 ^ (-E) * a) with hc
  have hPlim : Tendsto (fun Λ : ℝ => Ψ (P Λ)) atTop (𝓝 (c • v)) := by
    have h1 := (hg1.inv₀ hf0).smul ((hfirst.comp (hsmall 4 (by norm_num))).const_smul ((2 : ℝ) ^ (-E)))
    have h5 : f₀⁻¹ • (2 : ℝ) ^ (-E) • a • v = c • v := by rw [hc, smul_smul, smul_smul, mul_assoc]
    rw [h5] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 4] with Λ hΛ
    have hΛ0 : 0 < Λ := by linarith
    rw [hPv Λ hΛ, Function.comp_apply, smul_smul, smul_smul]
    congr 1
    have h2 : (8 / Λ) ^ E = 2 ^ E * (4 / Λ) ^ E := by
      rw [← Real.mul_rpow two_pos.le (by positivity)]
      congr 1
      ring
    have h3 : (0 : ℝ) < (4 / Λ) ^ E := by positivity
    have h4 : (0 : ℝ) < 2 ^ E := by positivity
    rw [mul_inv, inv_inv, h2, Real.rpow_neg two_pos.le]
    field_simp
  refine ⟨c, φ, b, c₁, C₁, ?_, hφ, hc₁, hC₁, hbd, fun κ hκ => ?_⟩
  · exact mul_ne_zero (inv_ne_zero hf0) (mul_ne_zero (by positivity) ha0)
  · have h1 : ∀ᶠ Λ : ℝ in atTop, ‖Ψ (P Λ) - c • v‖ ≤ κ := by
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp hPlim).eventually (gt_mem_nhds hκ)
      exact h2.mono fun _ h => h.le
    obtain ⟨Λ, ⟨hΛ1, hΛ2⟩, hΛ⟩ := ((h1.and (hrule κ hκ)).and (eventually_ge_atTop 8)).exists
    have hΛ0 : 0 < Λ := by linarith
    refine ⟨P Λ, (InRegion.C _).mul (hU _ (inv_pos.mpr hΛ0) ?_), hΛ1, fun {ι} l β R hf => ?_⟩
    · rw [one_div]
      exact inv_anti₀ (by norm_num) (by linarith)
    · have h2 := hΛ2 l β R hf
      simpa only [hPt Λ hΛ0] using h2

end IsingMag
