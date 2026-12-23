-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.OverlapBracket

/-!
# Operators of overlaps between the bond and a return family

The matrix element of a polynomial `q` of a shell between `w ∧ Ω` and `v ∧ Ω`, `v` the vector of the bond, is at
most a constant times the distance of `q` to a product of overlaps.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

theorem norm_scaled_one {r : ℝ} (hr : 0 < r) (y : Site) : ‖scaled 1 (y - 0)‖ = r * ‖scaled r y‖ := by
  have h4 : scaled 1 (y - 0) = r • scaled r y := by
    ext i
    simp only [scaled, div_one, PiLp.smul_apply, smul_eq_mul, sub_zero]
    field_simp
  rw [h4, norm_smul, Real.norm_of_nonneg hr.le]

theorem norm_le_scaled_one (y : Site) : ‖y‖ ≤ ‖scaled 1 (y - 0)‖ := by
  have h6 := dist_le_norm_scaled 0 y
  rwa [dist_zero_right] at h6

variable {Δ E : ℝ} {ι : Type} {l : Filter ι} {β R : ι → ℝ} {C₁ : ℝ} {G : ι → (Site → Bool) → ℝ}

/-- The bracket of the bond with a polynomial of a shell that is near a product of overlaps. -/
theorem OriginFamily.overlap_bracket (h : OriginFamily l β R C₁ G) (hin : ThermalInputs Δ E) (hi : PolyIntegrable)
    {s a b : ℝ} (hs : 0 < s) (hsa : s < a) (hab : a ≤ b) (hb : b < 1) {m : ℕ} {φ : Fin m → OffTest}
    (hφ : ∀ j, tsupport ((φ j).1 : Space → ℝ) ⊆ closedShell a b) {q : FieldPoly (Fin 2)}
    (hq : InRegion (closedShell a b) q) {η : ℝ} (hη : 0 < η)
    (hnear : ∀ᶠ i in l, ∫ σ, (∏ j, radial_latticeOverlap (R i) (φ j).1 σ - pairAt (R i) q σ) ^ 2 ∂pairLaw (β i)
      ≤ η ^ 2) :
    ∀ᶠ i in l, |∫ σ, pairAt (R i) q σ * ((bondSpin 0 (axisPoint 1) (σ 0) - bondSpin 0 (axisPoint 1) (σ 1))
      * (G i (σ 0) - G i (σ 1))) ∂pairLaw (β i)|
        ≤ (12 * C₁ + 1) * η * predNorm (coupling (β i)) 0 (axisPoint 1) (s * R i) := by
  obtain ⟨C, hC, hcrit⟩ := h.cold.critNorm_le hin hs
  have hC₁ := h.const_pos
  set Q₄ := |fieldMean (q * q * (q * q))| + 1 with hQ₄
  have hQ0 : 0 < Q₄ := by positivity
  set K := √Q₄ / η with hK
  have hK0 : 0 < K := by positivity
  have h4 := (h.cold.tendsto_pairMean hin hi ((hq.mul hq).mul (hq.mul hq))).eventually_le_const
    (show fieldMean (q * q * (q * q)) < Q₄ by linarith [le_abs_self (fieldMean (q * q * (q * q)))])
  filter_upwards [h.cold.nonneg, h.cold.le, h.bound, h.loc, h.far, h.mean, h.bond (η / (2 * K * C)) (by positivity),
    h.overlap, hnear, h4, hcrit, h.cold.scale.eventually_ge_atTop (4 / s), h.cold.scale.eventually_ge_atTop 1]
    with i h0 h1 hbd hloc hfar hmean hbond hpos hn hq4 hcr hR4 hR1
  have hr : 0 < R i := by linarith
  have hr4 : 4 ≤ s * R i := by rwa [div_le_iff₀' hs] at hR4
  have hJ : IsCoupling 0 criticalCoupling (coupling (β i)) := isCoupling_coupling h0 h1
  have hsr : s * R i ≤ R i := by nlinarith
  have hshell : ∀ y : Site, scaled (R i) y ∈ closedShell a b → y ∈ {y : Site | s * R i ≤ ‖scaled 1 (y - 0)‖} := fun y hy => by
    change s * R i ≤ ‖scaled 1 (y - 0)‖
    rw [norm_scaled_one hr]
    have := hy.1
    nlinarith
  have hdep := dependsOn_overlapProd (R i) φ hφ
  set pN := predNorm (coupling (β i)) 0 (axisPoint 1) (s * R i) with hpN
  have hpN0 : 0 ≤ pN := predNorm_nonneg _ _ _ _
  have hdiff : ∀ σ : Fin 2 → Site → Bool, bondSpin 0 (axisPoint 1) (σ 0) - bondSpin 0 (axisPoint 1) (σ 1)
      = centred (coupling (β i)) (bondSpin 0 (axisPoint 1)) (σ 0) - centred (coupling (β i)) (bondSpin 0 (axisPoint 1)) (σ 1) :=
    fun σ => by simp only [centred, sub_sub_sub_cancel_right]
  simp only [hdiff] at hpos ⊢
  have hAl := isLocal_centred_bondSpin (coupling (β i)) 0 (axisPoint 1)
  have hone : ∫ σ, (centred (coupling (β i)) (bondSpin 0 (axisPoint 1)) (σ 0)
      - centred (coupling (β i)) (bondSpin 0 (axisPoint 1)) (σ 1)) * (G i (σ 0) - G i (σ 1)) ∂pairLaw (β i)
      ≤ 2 * (η / (2 * K * C) * (C * pN)) := by
    rw [integral_diff_mul hAl.continuous hloc.continuous hmean]
    have h5 : (couplingMean (coupling (β i)) fun σ => centred (coupling (β i)) (bondSpin 0 (axisPoint 1)) σ * G i σ)
        = couplingMean (coupling (β i)) fun σ => bondSpin 0 (axisPoint 1) σ * G i σ := by
      simp only [centred, sub_mul]
      rw [couplingMean_sub _ ((isLocal_bondSpin _ _).mul' hloc) (hloc.const_mul' _), couplingMean_const_mul, hmean,
        mul_zero, sub_zero]
    rw [h5]
    refine mul_le_mul_of_nonneg_left (hbond.trans ?_) two_pos.le
    exact mul_le_mul_of_nonneg_left hcr (by positivity)
  have hprod : ∀ σ : Fin 2 → Site → Bool, ∏ j, radial_latticeOverlap (R i) (φ j).1 σ
      = (fun ω => ∏ j, overlapSum (R i) (φ j).1 ω) (spinOverlap σ) := fun σ =>
    Finset.prod_congr rfl fun j _ => latticeOverlap_eq _ _ _
  simp only [hprod] at hn
  refine abs_near_bracket_le (S := {y : Site | s * R i ≤ ‖scaled 1 (y - 0)‖}) (S₂ := {y : Site | ‖y‖ ≤ 2 * R i})
    hAl.continuous hloc (dependsOn_mono hfar fun y hy => ?_) hC₁ hbd hpN0
    (fun F hF hFS => abs_bond_pair_le hJ adjacent_zero_axisPoint hr4 hF hFS)
    (isLocal_overlapProd (R i) φ) (dependsOn_mono hdep hshell) (dependsOn_mono hdep fun y hy => ?_) hpos hone
    (farPair_pairAt hr hq hshell) hη hK0 ?_ hn (le_of_eq (by field_simp))
  · exact hsr.trans ((show R i ≤ ‖y‖ from hy).trans (norm_le_scaled_one y))
  · refine (norm_le_scaled_one y).trans ?_
    rw [norm_scaled_one hr]
    have : ‖scaled (R i) y‖ ≤ b := hy.2
    nlinarith
  · have h5 : (K * η) ^ 2 = Q₄ := by rw [hK, div_mul_cancel₀ _ hη.ne', Real.sq_sqrt hQ0.le]
    rw [h5]
    refine le_trans (le_of_eq ?_) hq4
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    change pairAt (R i) q σ ^ 4 = pairAt (R i) (q * q * (q * q)) σ
    rw [pairAt_mul, pairAt_mul]
    ring

/-- Two families of functions of one copy that are near give near brackets. -/
theorem OriginFamily.tendsto_bracket_near (h : OriginFamily l β R C₁ G) (hin : ThermalInputs Δ E) (hi : PolyIntegrable)
    {U : Set Space} {q : FieldPoly (Fin 2)} (hq : InRegion U q) {A B : ι → (Site → Bool) → ℝ}
    (hA : ∀ᶠ i in l, IsLocal (A i)) (hB : ∀ᶠ i in l, IsLocal (B i))
    (hAB : IsNear l (fun i => coupling (β i)) A B) :
    Tendsto (fun i => ∫ σ, pairAt (R i) q σ * (((A i (σ 0) - B i (σ 0)) - (A i (σ 1) - B i (σ 1)))
      * (G i (σ 0) - G i (σ 1))) ∂pairLaw (β i)) l (𝓝 0) := by
  have hC₁ := h.const_pos
  set N := √(|fieldMean (q * q)| + 1) with hN
  have hN0 : 0 < N := by positivity
  have h2 := (h.cold.tendsto_pairMean hin hi (hq.mul hq)).eventually_le_const
    (show fieldMean (q * q) < |fieldMean (q * q)| + 1 by linarith [le_abs_self (fieldMean (q * q))])
  have h3 : Tendsto (fun i => couplingNorm (coupling (β i)) fun σ => A i σ - B i σ) l (𝓝 0) := by
    have h4 := (hAB.lim 2 one_le_two).sqrt
    rw [Real.sqrt_zero] at h4
    refine h4.congr fun i => ?_
    simp only [sq_abs]
    rw [← couplingNorm_sq, Real.sqrt_sq (couplingNorm_nonneg _ _)]
  have h5 := (h3.const_mul (4 * C₁)).mul_const N
  rw [mul_zero, zero_mul] at h5
  refine squeeze_zero_norm' ?_ h5
  filter_upwards [hA, hB, h.bound, h.loc, h2, h.cold.scale.eventually_gt_atTop 0] with i hAi hBi hbd hloc hq2 hr
  rw [Real.norm_eq_abs]
  have hD : IsLocal fun σ => A i σ - B i σ := isLocal_sub' hAi hBi
  refine abs_bracket_le (S := univ) (A := fun σ => A i σ - B i σ) hD.continuous hloc
    (fun σ τ hs => congrArg _ (funext fun x => hs x (mem_univ x))) hC₁ hbd (couplingNorm_nonneg _ _) hN0
    (fun F hF _ => abs_couplingMean_mul_le _ hD hF) (farPair_pairAt hr hq fun _ _ => mem_univ _) ?_
  rw [hN, Real.sq_sqrt (by positivity)]
  refine le_trans (le_of_eq ?_) hq2
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  change pairAt (R i) q σ ^ 2 = pairAt (R i) (q * q) σ
  rw [pairAt_mul, sq]

/-- The bracket of a polynomial with the rule of the bond at the radius `s R`. -/
theorem OriginFamily.abs_rule_bracket_le (h : OriginFamily l β R C₁ G) (hin : ThermalInputs Δ E) (hi : PolyIntegrable)
    {s a b : ℝ} (hs : 0 < s) (hsa : s < a) (hab : a ≤ b) (hb : b < 1) {q : FieldPoly (Fin 2)}
    (hq : InRegion (closedShell a b) q) {P : ι → (Site → Bool) → ℝ} (hP : ∀ᶠ i in l, IsLocal (P i)) {D : ι → ℝ}
    {c₁ κ Cq : ℝ} (hc₁ : 0 < c₁) (hκ : 0 ≤ κ) (hCq : 0 ≤ Cq)
    (hD : ∀ᶠ i in l, 0 < D i ∧ c₁ * predNorm (coupling (β i)) 0 (axisPoint 1) (s * R i) ≤ D i)
    (hrule : ∀ᶠ i in l, ∀ F : (Site → Bool) → ℝ, IsLocal F → DependsOn F {y : Site | s * R i ≤ ‖scaled 1 (y - 0)‖} →
      |(couplingMean (coupling (β i)) fun σ => centred (coupling (β i)) (bondSpin 0 (axisPoint 1)) σ * F σ)
        - D i * couplingMean (coupling (β i)) fun σ => P i σ * F σ| ≤ κ * D i * couplingNorm (coupling (β i)) F)
    (hbr : ∀ᶠ i in l, |∫ σ, pairAt (R i) q σ * ((bondSpin 0 (axisPoint 1) (σ 0) - bondSpin 0 (axisPoint 1) (σ 1))
      * (G i (σ 0) - G i (σ 1))) ∂pairLaw (β i)| ≤ Cq * predNorm (coupling (β i)) 0 (axisPoint 1) (s * R i)) :
    ∀ᶠ i in l, |∫ σ, pairAt (R i) q σ * ((P i (σ 0) - P i (σ 1)) * (G i (σ 0) - G i (σ 1))) ∂pairLaw (β i)|
      ≤ Cq / c₁ + 4 * C₁ * κ * √(|fieldMean (q * q)| + 1) := by
  have hC₁ := h.const_pos
  set N := √(|fieldMean (q * q)| + 1) with hN
  have hN0 : 0 < N := by positivity
  have h2 := (h.cold.tendsto_pairMean hin hi (hq.mul hq)).eventually_le_const
    (show fieldMean (q * q) < |fieldMean (q * q)| + 1 by linarith [le_abs_self (fieldMean (q * q))])
  filter_upwards [hP, h.bound, h.loc, h.far, h2, hD, hrule, hbr, h.cold.scale.eventually_ge_atTop 1]
    with i hPi hbd hloc hfar hq2 hDi hri hbi hR1
  have hr : 0 < R i := by linarith
  have hsr : s * R i ≤ R i := by nlinarith
  obtain ⟨hD0, hDc⟩ := hDi
  have hBl := isLocal_centred_bondSpin (coupling (β i)) 0 (axisPoint 1)
  set A : (Site → Bool) → ℝ := fun σ => centred (coupling (β i)) (bondSpin 0 (axisPoint 1)) σ - D i * P i σ with hA
  have hAl : IsLocal A := isLocal_sub' hBl (hPi.const_mul' _)
  have hshell : ∀ y : Site, scaled (R i) y ∈ closedShell a b → y ∈ {y : Site | s * R i ≤ ‖scaled 1 (y - 0)‖} := fun y hy => by
    change s * R i ≤ ‖scaled 1 (y - 0)‖
    rw [norm_scaled_one hr]
    have := hy.1
    nlinarith
  have hqF := farPair_pairAt (S := {y : Site | s * R i ≤ ‖scaled 1 (y - 0)‖}) hr hq hshell
  have h3 := abs_bracket_le (S := {y : Site | s * R i ≤ ‖scaled 1 (y - 0)‖}) (M := κ * D i) (N := N) (β := β i)
    hAl.continuous hloc
    (dependsOn_mono hfar fun y hy => hsr.trans ((show R i ≤ ‖y‖ from hy).trans (norm_le_scaled_one y))) hC₁ hbd
    (by positivity) hN0 (fun F hF hFS => by
      have h4 := hri F hF hFS
      have h5 : (couplingMean (coupling (β i)) fun σ => A σ * F σ)
          = (couplingMean (coupling (β i)) fun σ => centred (coupling (β i)) (bondSpin 0 (axisPoint 1)) σ * F σ)
            - D i * couplingMean (coupling (β i)) fun σ => P i σ * F σ := by
        rw [← couplingMean_const_mul, ← couplingMean_sub _ (hBl.mul' hF) ((hPi.mul' hF).const_mul' _)]
        refine congrArg _ (funext fun σ => ?_)
        simp only [hA]
        ring
      rwa [h5]) hqF (by
      rw [hN, Real.sq_sqrt (by positivity)]
      refine le_trans (le_of_eq ?_) hq2
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      change pairAt (R i) q σ ^ 2 = pairAt (R i) (q * q) σ
      rw [pairAt_mul, sq])
  have hcB : Continuous fun σ : Fin 2 → Site → Bool => pairAt (R i) q σ
      * ((bondSpin 0 (axisPoint 1) (σ 0) - bondSpin 0 (axisPoint 1) (σ 1)) * (G i (σ 0) - G i (σ 1))) :=
    hqF.cont.mul ((continuous_diff (isLocal_bondSpin _ _).continuous).mul (continuous_diff hloc.continuous))
  have hcA : Continuous fun σ : Fin 2 → Site → Bool => pairAt (R i) q σ
      * ((A (σ 0) - A (σ 1)) * (G i (σ 0) - G i (σ 1))) :=
    hqF.cont.mul ((continuous_diff hAl.continuous).mul (continuous_diff hloc.continuous))
  have h6 : D i * ∫ σ, pairAt (R i) q σ * ((P i (σ 0) - P i (σ 1)) * (G i (σ 0) - G i (σ 1))) ∂pairLaw (β i)
      = ∫ σ, pairAt (R i) q σ * ((bondSpin 0 (axisPoint 1) (σ 0) - bondSpin 0 (axisPoint 1) (σ 1))
          * (G i (σ 0) - G i (σ 1))) ∂pairLaw (β i)
        - ∫ σ, pairAt (R i) q σ * ((A (σ 0) - A (σ 1)) * (G i (σ 0) - G i (σ 1))) ∂pairLaw (β i) := by
    rw [← pairLaw_integral_sub hcB hcA, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [hA, centred]
    ring
  have h7 : D i * |∫ σ, pairAt (R i) q σ * ((P i (σ 0) - P i (σ 1)) * (G i (σ 0) - G i (σ 1))) ∂pairLaw (β i)|
      ≤ D i * (Cq / c₁ + 4 * C₁ * κ * N) := by
    rw [← abs_of_pos hD0, ← abs_mul, h6, abs_of_pos hD0]
    refine (abs_sub _ _).trans ?_
    have h8 : Cq * predNorm (coupling (β i)) 0 (axisPoint 1) (s * R i) ≤ D i * (Cq / c₁) := by
      rw [mul_div_assoc', le_div_iff₀ hc₁]
      nlinarith
    calc _ ≤ Cq * predNorm (coupling (β i)) 0 (axisPoint 1) (s * R i) + 4 * C₁ * (κ * D i) * N := add_le_add hbi h3
      _ ≤ D i * (Cq / c₁) + 4 * C₁ * (κ * D i) * N := by linarith
      _ = _ := by ring
  exact le_of_mul_le_mul_left h7 hD0

end IsingMag
