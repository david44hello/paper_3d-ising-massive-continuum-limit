-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.ReturnOverlap
public import IsingMag.Units.OverlapColdProduct
public import IsingMag.Radial.Mixing

/-!
# The vectors of a return family are orthogonal to the bond for all overlaps

Step C of the return to a bond: the operators of products of overlaps in a shell have the matrix element zero
between `w a ∧ Ω` and `v ∧ Ω`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

variable {Δ E : ℝ} {ι : Type} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

/-! ### The wedge with the vacuum -/

omit [CompleteSpace H] in
theorem RadialSetup.wedge_sub (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (x y : H) :
    wedgeVacuum vec (x - y) = wedgeVacuum vec x - wedgeVacuum vec y := by
  rw [h.wedgeVacuum_eq, h.wedgeVacuum_eq, h.wedgeVacuum_eq, pairVec_sub_left, pairVec_sub_right]
  abel

omit [CompleteSpace H] in
theorem RadialSetup.wedge_smul (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (c : ℝ) (x : H) :
    wedgeVacuum vec (c • x) = c • wedgeVacuum vec x := by
  rw [h.wedgeVacuum_eq, h.wedgeVacuum_eq, pairVec_smul_left, pairVec_smul_right, smul_sub]

theorem RadialSetup.norm_wedge_le (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (x : H) : ‖wedgeVacuum vec x‖ ≤ 2 * ‖x‖ := by
  have h1 : ‖Ψ 1‖ = 1 := by
    have h2 := h.vacuum_ne_zero
    rw [real_inner_self_eq_norm_sq] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  rw [h.wedgeVacuum_eq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pairVec, norm_pairVec, h1]
  linarith

omit [CompleteSpace H] in
/-- The wedge of the vector of a polynomial. -/
theorem RadialSetup.wedge_poly (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (P : FieldPoly (Fin 1)) :
    wedgeVacuum vec (Ψ P) = Ψ₂ (ofCopy 0 P - ofCopy 1 P) := by
  have h1 := h.two_pair P 1
  have h2 := h.two_pair 1 P
  rw [map_one, mul_one] at h1
  rw [map_one, one_mul] at h2
  rw [map_sub, h1, h2, h.wedgeVacuum_eq]

/-! ### The matrix element of a polynomial -/

variable {l : Filter ι} {β R : ι → ℝ} {C₁ : ℝ} {G : ι → (Site → Bool) → ℝ}

/-- The matrix element with the vector of a polynomial that satisfies the rule of the bond. -/
theorem OriginFamily.abs_matrix_poly_le [l.NeBot] (h : OriginFamily l β R C₁ G) (hin : ThermalInputs Δ E)
    (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) {w : H} (hw : ∀ U : FieldPoly (Fin 1), InRegion unitBall U →
      Tendsto (fun i => couplingMean (coupling (β i)) fun σ => polyAt (R i) 0 (toTest U) σ * G i σ) l (𝓝 ⟪w, Ψ U⟫_ℝ))
    {s a b : ℝ} (hs : 0 < s) (hsa : s < a) (hab : a ≤ b) (hb : b < 1) {q : FieldPoly (Fin 2)}
    (hq : InRegion (closedShell a b) q) {P : FieldPoly (Fin 1)} (hP : InRegion unitBall P) {B : ℝ}
    (hB : ∀ᶠ i in l, |∫ σ, pairAt (R i) q σ * ((polyAt (s * R i) 0 (toTest P) (σ 0) - polyAt (s * R i) 0 (toTest P) (σ 1))
      * (G i (σ 0) - G i (σ 1))) ∂pairLaw (β i)| ≤ B) :
    |⟪wedgeVacuum vec w, shellOp Δ Ψ₂ s q (wedgeVacuum vec (Ψ P))⟫_ℝ| ≤ B := by
  have hs1 : s ≤ 1 := (hsa.trans_le (hab.trans hb.le)).le
  have hm := hS.maps
  have hball := closedShell_subset_unitBall (a := a) hb
  set P' := mapTests (scaleTest Δ s) P with hP'
  have hP'r : InRegion unitBall P' := hP.scale_unitBall hm hs hs1
  have hU : InRegion unitBall (ofCopy 0 P - ofCopy 1 P) := (hP.copyPoly 0).sub (hP.copyPoly 1)
  have hmap : mapTests (scaleTest Δ s) (ofCopy 0 P - ofCopy 1 P) = ofCopy 0 P' - ofCopy 1 P' := by
    rw [map_sub, ofCopy_eq, ofCopy_eq, mapTests_copyPoly, mapTests_copyPoly]
    rfl
  rw [hS.wedge_poly, shellOp_apply hS.shell hm hS.two hs hsa hab hb hq hU, hmap]
  have hZ : InRegion unitBall (q * (ofCopy 0 P' - ofCopy 1 P')) :=
    (hq.mono hball).mul ((hP'r.copyPoly 0).sub (hP'r.copyPoly 1))
  have h1 := h.tendsto_bracket hin hS hw hZ
  have hnear := (h.cold.near hin).limit.toScaledFamily.near_polyAt_move hin.critical (ρ := fun i => s * R i)
    (x := fun _ => 0) (y := 0) hs
    ((tendsto_const_nhds (x := s)).congr' ((h.cold.scale.eventually_gt_atTop 0).mono fun i hi =>
      (mul_div_cancel_right₀ s (ne_of_gt hi)).symm)) (by
        have h0 : ∀ i, scaled (R i) 0 = 0 := fun i => by
          ext j
          simp [scaled]
        simp only [h0]
        exact tendsto_const_nhds) (toTest P)
  rw [← toTest_scale hm hs P] at hnear
  have hl1 : ∀ᶠ i in l, IsLocal (polyAt (s * R i) 0 (toTest P)) :=
    (h.cold.scale.eventually_gt_atTop 0).mono fun i hi => isLocal_polyAt (mul_pos hs hi) 0 _
  have hl2 : ∀ᶠ i in l, IsLocal (polyAt (R i) 0 (toTest P')) :=
    (h.cold.scale.eventually_gt_atTop 0).mono fun i hi => isLocal_polyAt hi 0 _
  have h2 := h.tendsto_bracket_near hin hS.integrable hq hl1 hl2 hnear
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine le_of_tendsto h3.abs ?_
  filter_upwards [hB, hl1, hl2, h.loc, h.cold.scale.eventually_gt_atTop 0] with i hBi h1i h2i hloc hr
  refine le_trans (le_of_eq (congrArg _ ?_)) hBi
  have hqc := continuous_pairAt hr q
  have hG := continuous_diff hloc.continuous
  rw [bracket]
  refine (pairLaw_integral_add (hF := ?_) (hK := ?_)).symm.trans ?_
  · exact (continuous_pairAt hr _).mul hG
  · exact hqc.mul (((h1i.continuous.comp (continuous_apply 0)).sub (h2i.continuous.comp (continuous_apply 0))).sub
      ((h1i.continuous.comp (continuous_apply 1)).sub (h2i.continuous.comp (continuous_apply 1))) |>.mul hG)
  · refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    beta_reduce
    rw [pairAt_mul, pairAt_sub, pairAt_ofCopy, pairAt_ofCopy]
    ring

/-- The matrix element with the vector of the bond. -/
theorem OriginFamily.exists_abs_matrix_le [l.NeBot] (h : OriginFamily l β R C₁ G) (hin : ThermalInputs Δ E)
    (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) {w : H} (hw : ∀ U : FieldPoly (Fin 1), InRegion unitBall U →
      Tendsto (fun i => couplingMean (coupling (β i)) fun σ => polyAt (R i) 0 (toTest U) σ * G i σ) l (𝓝 ⟪w, Ψ U⟫_ℝ))
    {v : H} (hv : HasEnergy Δ vec E v) (hv0 : v ≠ 0) (hve : IsSpinEven vec v)
    (hsimple : ∀ w : H, HasEnergy Δ vec E w → IsSpinEven vec w → ∃ a : ℝ, w = a • v)
    {s a b : ℝ} (hs : 0 < s) (hsa : s < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (φ : Fin m → OffTest), (∀ j, tsupport ((φ j).1 : Space → ℝ) ⊆ closedShell a b) →
      ∀ q : FieldPoly (Fin 2), InRegion (closedShell a b) q → ∀ η : ℝ, 0 < η →
        (∀ᶠ i in l, ∫ σ, (∏ j, radial_latticeOverlap (R i) (φ j).1 σ - pairAt (R i) q σ) ^ 2 ∂pairLaw (β i) ≤ η ^ 2) →
          |⟪wedgeVacuum vec w, shellOp Δ Ψ₂ s q (wedgeVacuum vec v)⟫_ℝ| ≤ C * η := by
  obtain ⟨c, φ₀, b₀, c₁, C₂, hc, -, hc₁, -, hD, hrule⟩ := exists_bond_vector hS hin hv hv0 hve hsimple
  have hC₁ := h.const_pos
  have hnc := (h.cold.rescale hin hs).near hin
  have hDi := hD l β _ hnc
  refine ⟨(12 * C₁ + 1) / c₁ / |c|, by positivity, fun m φ hφ q hq η hη hnear => ?_⟩
  have hbr := h.overlap_bracket hin hS.integrable hs hsa hab hb hφ hq hη hnear
  set T := shellOp Δ Ψ₂ s q with hT
  set W := wedgeVacuum vec w with hW
  set L := 4 * C₁ * √(|fieldMean (q * q)| + 1) + ‖W‖ * (‖T‖ * 2) with hL
  have hL0 : 0 ≤ L := by positivity
  have key : ∀ κ : ℝ, 0 < κ → |c| * |⟪W, T (wedgeVacuum vec v)⟫_ℝ| ≤ (12 * C₁ + 1) * η / c₁ + κ * L := by
    intro κ hκ
    obtain ⟨P, hP, hPv, hPr⟩ := hrule κ hκ
    have hr1 := hPr l β _ hnc
    have hlP : ∀ᶠ i in l, IsLocal (polyAt (s * R i) 0 (toTest P)) :=
      (h.cold.scale.eventually_gt_atTop 0).mono fun i hi => isLocal_polyAt (mul_pos hs hi) 0 _
    have h1 := h.abs_rule_bracket_le hin hS.integrable hs hsa hab hb hq hlP
      (D := fun i => bondPair (coupling (β i)) (axisPoint 1) φ₀ (s * R i)) hc₁ hκ.le (by positivity)
      (hDi.mono fun i hi => by
        obtain ⟨h2, h3, -⟩ := hi _ adjacent_zero_axisPoint
        exact ⟨(mul_pos hc₁ h2).trans_le h3, h3⟩)
      (hr1.mono fun i hi F hF hFS => hi _ adjacent_zero_axisPoint F hF hFS) hbr
    have h2 := h.abs_matrix_poly_le hin hS hw hs hsa hab hb hq hP h1
    have h3 : ⟪W, T (wedgeVacuum vec (Ψ P - c • v))⟫_ℝ
        = ⟪W, T (wedgeVacuum vec (Ψ P))⟫_ℝ - c * ⟪W, T (wedgeVacuum vec v)⟫_ℝ := by
      rw [hS.wedge_sub, hS.wedge_smul, map_sub, map_smul, inner_sub_right, real_inner_smul_right]
    have h4 : |⟪W, T (wedgeVacuum vec (Ψ P - c • v))⟫_ℝ| ≤ ‖W‖ * (‖T‖ * (2 * κ)) := by
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (hS.norm_wedge_le _).trans (by linarith)
    have h5 : c * ⟪W, T (wedgeVacuum vec v)⟫_ℝ
        = ⟪W, T (wedgeVacuum vec (Ψ P))⟫_ℝ - ⟪W, T (wedgeVacuum vec (Ψ P - c • v))⟫_ℝ := by rw [h3]; ring
    rw [← abs_mul, h5]
    refine (abs_sub _ _).trans ((add_le_add h2 h4).trans (le_of_eq ?_))
    rw [hL]
    ring
  have h6 : |c| * |⟪W, T (wedgeVacuum vec v)⟫_ℝ| ≤ (12 * C₁ + 1) * η / c₁ := by
    refine le_of_forall_pos_le_add fun ε hε => (key (ε / (L + 1)) (by positivity)).trans ?_
    have h7 : ε / (L + 1) * L ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hc0 : 0 < |c| := abs_pos.mpr hc
  rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc₁ hc0)]
  rw [le_div_iff₀ hc₁] at h6
  linarith

/-! ### The family about a point -/

/-- A function that depends on the spins of a ball is local. -/
theorem isLocal_of_ball {f : (Site → Bool) → ℝ} {r : ℝ} (hf : DependsOn f {y : Site | ‖y‖ ≤ r}) : IsLocal f := by
  refine isLocal_of_dependsOn (A := closedCube 0 ⌈r⌉₊) (dependsOn_mono hf fun y hy => ?_)
  rw [Finset.mem_coe, mem_closedCube_iff, dist_zero_right]
  exact (show ‖y‖ ≤ r from hy).trans (Nat.le_ceil r)

theorem bondSpin_shiftConf (x : Site) (σ : Site → Bool) :
    bondSpin x (x + axisPoint 1) (shiftConf x σ) = bondSpin 0 (axisPoint 1) σ := by
  rw [bondSpin, bondSpin, shiftConf, shiftConf, sub_self, add_sub_cancel_left]

theorem ReturnFamily.origin {ρ : ι → ℕ} {g : ι → (Site → Bool) → ℝ} (h : ReturnFamily l β ρ C₁ g)
    (hin : ThermalInputs Δ E) {a : Space} (ha : ‖a‖ ≤ 1 / 2) :
    OriginFamily l β (fun i => ((4 * ρ i : ℕ) : ℝ)) C₁ fun i σ => g i (shiftConf (siteAt (ρ i) a) σ) := by
  have hcast : ∀ i, ((4 * ρ i : ℕ) : ℝ) = 4 * (ρ i : ℝ) := fun i => by push_cast; ring
  exact
    { cold := h.cold_four hin
      const_pos := h.const_pos
      bound := h.bound.mono fun i hi σ => hi _
      loc := h.loc.mono fun i hi => isLocal_shift hi _
      far := by
        filter_upwards [h.far, h.radius_ge 1] with i hi hρ σ σ' hs
        refine hi fun y hy => hs _ ?_
        change ((4 * ρ i : ℕ) : ℝ) ≤ ‖y - siteAt (ρ i) a‖
        have h1 := norm_siteAt_le hρ ha
        have h2 : 40 * (ρ i : ℝ) ≤ ‖y‖ := hy
        have h3 := norm_sub_norm_le y (siteAt (ρ i) a)
        have h4 : (0 : ℝ) ≤ ρ i := Nat.cast_nonneg _
        rw [hcast]
        linarith
      mean := by
        filter_upwards [h.mean, h.cold.nonneg, h.loc] with i hi h0 hl
        rw [← hi, couplingMean_shift h0 (siteAt (ρ i) a) hl]
        rfl
      bond := fun ε hε => by
        filter_upwards [h.bond ε hε, h.cold.nonneg, h.loc, h.radius_ge 1] with i hi h0 hl hρ
        have h1 := hi (siteAt (ρ i) a) (siteAt (ρ i) a + axisPoint 1) (adjacent_add_axisPoint _) (norm_siteAt_le hρ ha)
        rw [couplingMean_shift h0 (siteAt (ρ i) a) ((isLocal_bondSpin _ _).mul' hl)] at h1
        rw [hcast, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
        refine le_trans (le_of_eq (congrArg _ (funext fun σ => ?_))) h1
        rw [← bondSpin_shiftConf (siteAt (ρ i) a) σ]
        rfl
      overlap := by
        filter_upwards [h.overlap, h.cold.nonneg, h.loc, h.radius_ge 1] with i hi h0 hl hρ f hf0 hf
        have hx := norm_siteAt_le hρ ha
        set x := siteAt (ρ i) a with hxdef
        have hf' : DependsOn (fun ω : Site → Bool => f fun y => ω (y + x)) {y : Site | ‖y‖ ≤ 12 * (ρ i : ℝ)} :=
          fun ω ω' hω => hf fun y hy => hω _ (by
            change ‖y + x‖ ≤ 12 * (ρ i : ℝ)
            have h1 : ‖y‖ ≤ 2 * ((4 * ρ i : ℕ) : ℝ) := hy
            rw [hcast] at h1
            linarith [norm_add_le y x])
        have h1 := hi x (x + axisPoint 1) (adjacent_add_axisPoint _) hx _ (fun ω => hf0 _) hf'
        have hfl := (isLocal_of_ball hf').continuous.comp continuous_spinOverlap
        have hcont : Continuous fun σ : Fin 2 → Site → Bool => (fun ω : Site → Bool => f fun y => ω (y + x)) (spinOverlap σ)
            * ((bondSpin x (x + axisPoint 1) (σ 0) - bondSpin x (x + axisPoint 1) (σ 1)) * (g i (σ 0) - g i (σ 1))) :=
          hfl.mul ((continuous_diff (isLocal_bondSpin _ _).continuous).mul (continuous_diff hl.continuous))
        have h2 := integral_shiftBoth (β := β i) h0 x hcont
        refine le_trans h1 (le_of_eq (h2.symm.trans ?_))
        refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
        beta_reduce
        rw [show shiftBoth x σ 0 = shiftConf x (σ 0) from rfl, show shiftBoth x σ 1 = shiftConf x (σ 1) from rfl,
          bondSpin_shiftConf, bondSpin_shiftConf]
        congr 2
        funext v
        simp only [spinOverlap, shiftBoth, shiftConf, add_sub_cancel_right] }

theorem ReturnFamily.value_eq {ρ : ι → ℕ} {g : ι → (Site → Bool) → ℝ} (h : ReturnFamily l β ρ C₁ g) (a : Space)
    (U : FieldPoly (Fin 1)) : ∀ᶠ i in l, value β ρ g a U i = couplingMean (coupling (β i)) fun σ =>
      polyAt ((4 * ρ i : ℕ) : ℝ) 0 (toTest U) σ * g i (shiftConf (siteAt (ρ i) a) σ) := by
  filter_upwards [h.eventually_goodAt] with i hi
  rw [value, couplingMean_shift hi.nonneg (siteAt (ρ i) a) ((isLocal_polyAt hi.radius_pos _ _).mul' hi.loc)]
  refine congrArg _ (funext fun σ => ?_)
  rw [polyAt_shift]
  rfl

/-! ### Step C -/

/-- Products of overlaps with separated tests are square integrable. -/
theorem memLp_overlap_product (hin : CriticalInputs Δ) {m : ℕ} {x : Fin m → Space} {r : ℝ} (hr : 0 < r)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (x i) (2 * r)) (Metric.closedBall (x j) (2 * r)))
    {φ : Fin m → OffTest} (hφ : ∀ j, tsupport ((φ j).1 : Space → ℝ) ⊆ Metric.ball (x j) r)
    {q : Fin m → (Fin 2 → TemperedField) → ℝ} (hq : ∀ j, IsOverlapLimit (φ j) (q j)) :
    MemLp (fun ω => ∏ j, q j ω) 2 (copiesLaw (Fin 2)) := by
  have hsub : ∀ j, Metric.closedBall (x j) r ⊆ Metric.closedBall (x j) (2 * r) := fun j =>
    Metric.closedBall_subset_closedBall (by linarith)
  obtain ⟨C, -, hC⟩ := separated_mixing hin 2 m x r hr fun i j hij => (hdisj i j hij).mono (hsub i) (hsub j)
  exact (mixing_sq hin (C := C) hC fun j =>
    (isSqLimit_overlap hin (hq j) Metric.isOpen_ball (hφ j)).mono Metric.ball_subset_closedBall).1

/-- A mean of absolute values from a mean of squares. -/
theorem integral_abs_le_of_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → ℝ}
    (hF : MemLp F 2 μ) {η : ℝ} (hη : 0 < η) (h : ∫ ω, F ω ^ 2 ∂μ ≤ η ^ 2) : ∫ ω, |F ω| ∂μ ≤ η := by
  have h1 : ∫ ω, |F ω| ∂μ ≤ ∫ ω, (η / 2 + F ω ^ 2 / (2 * η)) ∂μ :=
    integral_mono (hF.integrable one_le_two).abs ((integrable_const _).add (hF.integrable_sq.div_const _))
      fun ω => abs_le_add_sq hη _
  refine h1.trans ?_
  rw [integral_add (integrable_const _) (hF.integrable_sq.div_const _), integral_const, probReal_univ, one_smul,
    integral_div]
  have h2 : (∫ ω, F ω ^ 2 ∂μ) / (2 * η) ≤ η / 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc ∫ ω, F ω ^ 2 ∂μ ≤ η ^ 2 := h
      _ = η / 2 * (2 * η) := by ring
  linarith

/-- The vectors of a return family are orthogonal to the vector of the bond for all operators of overlaps. -/
theorem ReturnFamily.overlap_orthogonal [l.NeBot] {ρ : ι → ℕ} {g : ι → (Site → Bool) → ℝ} (h : ReturnFamily l β ρ C₁ g)
    (hin : ThermalInputs Δ E) (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) (hQ : ∀ φ, IsOverlapLimit φ (Q φ)) {a : Space}
    (ha : ‖a‖ ≤ 1 / 2) {w : H} (hw : ∀ U : FieldPoly (Fin 1), InRegion unitBall U →
      Tendsto (value β ρ g a U) l (𝓝 ⟪w, Ψ U⟫_ℝ))
    {v : H} (hv : HasEnergy Δ vec E v) (hv0 : v ≠ 0) (hve : IsSpinEven vec v)
    (hsimple : ∀ w : H, HasEnergy Δ vec E w → IsSpinEven vec w → ∃ a : ℝ, w = a • v) :
    OverlapOrthogonal Δ vec Ψ₂ Q v w := by
  intro m x r s a' b φ θ hr hs hsa hab hb hθ hdisj hball hsupp p T hp hlim hT
  have hO := h.origin hin ha
  have hw' := fun U hU => (hw U hU).congr' (h.value_eq a U)
  obtain ⟨C, hC, hmat⟩ := hO.exists_abs_matrix_le hin hS hw' hv hv0 hve hsimple hs hsa hab hb
  obtain ⟨C', hC', hop⟩ := exists_norm_shellOp_le hS.shell hS.maps hS.two hs hsa hab hb
  have hθ' := scaleTest_unique hS.maps hs hθ
  have hTk : ∀ k, T k = shellOp Δ Ψ₂ s (p k) := fun k =>
    eq_shellOp hS.shell hS.maps hS.two hs hsa hab hb (hp k) fun U hU => by rw [hT k U hU, hθ']
  set W := wedgeVacuum vec w with hW
  set V := wedgeVacuum vec v with hV
  set L := ‖W‖ * (C' * ‖V‖) with hL
  have hL0 : 0 ≤ L := by positivity
  have hmem := memLp_overlap_product hin.critical hr hdisj hsupp fun j => hQ (φ j)
  have hsub : ∀ j, Metric.ball (x j) r ⊆ closedShell a' b := fun j => Metric.ball_subset_closedBall.trans (hball j)
  have key : ∀ η : ℝ, 0 < η → ∀ k, |⟪W, T k V⟫_ℝ|
      ≤ (C + L) * η + L * ∫ ω, |∏ j, Q (φ j) ω - fieldEval (p k) ω| ∂copiesLaw (Fin 2) := by
    intro η hη k
    obtain ⟨q, hq, hqQ, hqL⟩ := exists_overlap_product_near hin hr hdisj hsupp (fun j => hQ (φ j)) (pow_pos hη 2)
    have hqr : InRegion (closedShell a' b) (∏ j, q j) := InRegion.prod fun j _ => by
      obtain ⟨N, c, f, g', hfg, heq⟩ := (hq j).exists_pairPoly
      rw [heq]
      exact inRegion_pairPoly c f g' fun i => ⟨(hfg i).1.trans (hsub j), (hfg i).2.trans (hsub j)⟩
    have h1 := hmat (2 * m) φ (fun j => (hsupp j).trans (hsub j)) (∏ j, q j) hqr η hη (by
      filter_upwards [hqL hO.cold, hO.cold.scale.eventually_ge_atTop 1] with i hi hR
      simpa only [fieldEval_blockPair hR] using hi)
    have h2 : absMean (p k - ∏ j, q j) ≤ (∫ ω, |∏ j, Q (φ j) ω - fieldEval (p k) ω| ∂copiesLaw (Fin 2)) + η := by
      have hd : MemLp (fun ω => ∏ j, Q (φ j) ω - fieldEval (∏ j, q j) ω) 2 (copiesLaw (Fin 2)) :=
        hmem.sub (memLp_fieldEval hin.critical _)
      have hd' : MemLp (fun ω => ∏ j, Q (φ j) ω - fieldEval (p k) ω) 2 (copiesLaw (Fin 2)) :=
        hmem.sub (memLp_fieldEval hin.critical _)
      have h3 := integral_abs_le_of_sq hd hη hqQ
      refine le_trans ?_ (add_le_add_right h3 _)
      rw [← integral_add (hd'.integrable one_le_two).abs (hd.integrable one_le_two).abs]
      refine integral_mono ((memLp_fieldEval hin.critical _).integrable one_le_two).abs
        ((hd'.integrable one_le_two).abs.add (hd.integrable one_le_two).abs) fun ω => ?_
      beta_reduce
      rw [show fieldEval (p k - ∏ j, q j) ω = fieldEval (p k) ω - fieldEval (∏ j, q j) ω from map_sub _ _ _]
      have h4 := abs_sub_le (fieldEval (p k) ω) (∏ j, Q (φ j) ω) (fieldEval (∏ j, q j) ω)
      rwa [abs_sub_comm (fieldEval (p k) ω) (∏ j, Q (φ j) ω)] at h4
    have h5 : ⟪W, T k V⟫_ℝ = ⟪W, shellOp Δ Ψ₂ s (∏ j, q j) V⟫_ℝ + ⟪W, shellOp Δ Ψ₂ s (p k - ∏ j, q j) V⟫_ℝ := by
      rw [shellOp_sub hS.shell hS.maps hS.two hs hsa hab hb (hp k) hqr, ContinuousLinearMap.sub_apply, inner_sub_right,
        hTk k]
      ring
    have h6 : |⟪W, shellOp Δ Ψ₂ s (p k - ∏ j, q j) V⟫_ℝ| ≤ L * absMean (p k - ∏ j, q j) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc ‖W‖ * ‖shellOp Δ Ψ₂ s (p k - ∏ j, q j) V‖ ≤ ‖W‖ * (C' * absMean (p k - ∏ j, q j) * ‖V‖) :=
            mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hop _ ((hp k).sub hqr)) (norm_nonneg _))) (norm_nonneg _)
        _ = _ := by rw [hL]; ring
    rw [h5]
    refine (abs_add_le _ _).trans ?_
    have h7 := mul_le_mul_of_nonneg_left h2 hL0
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := hlim.const_mul L
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (gt_mem_nhds (half_pos hε))] with k hk
  rw [Real.dist_eq, sub_zero]
  have h2 := key (ε / (2 * (C + L + 1))) (by positivity) k
  have h3 : (C + L) * (ε / (2 * (C + L + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

end IsingMag
