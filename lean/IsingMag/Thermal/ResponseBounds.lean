-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.OddsBounds
public import IsingMag.Thermal.CouplingChange
public import IsingMag.Thermal.LineAlgebra
public import IsingMag.Thermal.RingSetup

/-!
# The response of a bond along the chain of rings

* `ResponseBounds.mono`: the constant can be enlarged.
* `RingData.Setup.responseBounds`: the bounds for the response of bonds, with the tolerance, the range of the
  coupling and the first radius of the common choices, for every large constant.
* `exists_responseBounds`: the bounds from the printed results.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {Δ E : ℝ}

theorem predNorm_ratio_nonneg (J : Site → Site → ℝ) (x x' : Site) (r u : ℝ) :
    0 ≤ predNorm J x x' r / predNorm J x x' u :=
  div_nonneg (predNorm_nonneg _ _ _ _) (predNorm_nonneg _ _ _ _)

namespace RingData

variable {D : RingData} {t₁ : ℝ} {R₁ m₁ : ℕ} {c : ℝ}

/-- The response of bonds for the common choices, for every large constant. -/
theorem Setup.responseBounds (h : D.Setup E t₁ R₁ m₁ c) (hE : 1 < E) (hodds : WeakOdds) :
    ∃ C₀ : ℝ, ∀ C, C₀ ≤ C → ResponseBounds E D.delta t₁ R₁ C := by
  obtain ⟨K, hK, hrim⟩ := exists_rim_bound hodds
  have hE0 : 0 < E := by linarith
  have hv := h.valid
  have hs := hv.toShape
  have hc := h.const_pos
  have hcρ : 0 < c * D.rho E ^ 2 := mul_pos hc (pow_pos hs.rho_pos 2)
  have hA := hs.ratioConst_nonneg (E := E) hc
  have hP := hs.pairConst_nonneg (E := E) hc
  have hX := hs.exteriorConst_nonneg (E := E) hc hK
  have hQ := hs.reachConst_nonneg
  have hB : 0 ≤ 8 / (c * D.rho E ^ 2) := by positivity
  have hY : 0 ≤ D.exteriorConst E c K * (8 / (c * D.rho E ^ 2)) := mul_nonneg hX hB
  refine ⟨1 + D.ratioConst E c + D.pairConst E c + D.exteriorConst E c K + 8 / (c * D.rho E ^ 2)
    + D.exteriorConst E c K * (8 / (c * D.rho E ^ 2)) + D.reachConst, fun C hC => ?_⟩
  have hrad {r : ℝ} {R : ℕ} (hr : 0 ≤ r) (h1 : C * r ≤ R) : D.reachConst * r ≤ R :=
    (mul_le_mul_of_nonneg_right (by linarith) hr).trans h1
  -- the prediction at the radius four is bounded below
  have hfour : ∀ t R, Admissible D.delta t₁ R₁ t R →
      ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J → ∀ x x', Adjacent x x' →
        c * D.rho E ^ 2 ≤ predNorm J x x' 4 := by
    intro t R ht J hJ x x' hx
    have h1 := h.reaches_four t R ht J hJ x
    have h2 := h1.le_predNorm hs (h.coupling ht hJ) hc le_rfl hx
    obtain ⟨m, -, -, hn, -⟩ := h1
    rwa [hs.level_four, hn.line_zero, mul_one] at h2
  refine ⟨hv.delta_pos, h.time_pos, h.time_le, by linarith,
    fun t R ht J hJ x x' hx u r hu hur hr => ?_, fun t R ht J hJ x x' hx u r hu hur hr => ?_,
    fun t R ht J hJ x x' hx => ?_, fun t R ht J hJ x x' x'' hx hx' r hr4 hr => ?_,
    fun t R ht J hJ x x' hx u r hu hur hr f g hf hg hg' => ?_,
    fun t R ht J hJ x x' hx u r hu hur hr f hf S hS τ => ?_,
    fun t R ht J hJ x x' hx r hr8 hr S hS τ => ?_⟩
  · have h1 := h.reaches t R ht J hJ x r (by linarith) (hrad (by linarith) hr)
    refine (h1.ratio_lower hv hE0 (h.coupling ht hJ) hc hu hur hx).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)) (predNorm_nonneg _ _ _ _)
  · have h1 := h.reaches t R ht J hJ x r (by linarith) (hrad (by linarith) hr)
    refine (h1.ratio_upper hv hE (h.coupling ht hJ) hc hu hur hx).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)) (predNorm_nonneg _ _ _ _)
  · have h1 := hfour t R ht J hJ x x' hx
    have h2 : 8 / (c * D.rho E ^ 2) * predNorm J x x' 4 ≤ C * predNorm J x x' 4 :=
      mul_le_mul_of_nonneg_right (by linarith) (predNorm_nonneg _ _ _ _)
    refine le_trans ?_ h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hcρ]
    linarith
  · have h1 := h.reaches t R ht J hJ x r (by linarith) (hrad (by linarith) hr)
    have h2 := h1.predNorm_le hs (h.coupling ht hJ) hr4 hx
    have h3 := h1.le_predNorm hs (h.coupling ht hJ) hc hr4 hx'
    have h4 : 8 / (c * D.rho E ^ 2) * predNorm J x x'' r ≤ C * predNorm J x x'' r :=
      mul_le_mul_of_nonneg_right (by linarith) (predNorm_nonneg _ _ _ _)
    refine le_trans ?_ h4
    rw [div_mul_eq_mul_div, le_div_iff₀ hcρ]
    nlinarith
  · have h1 := h.reaches t R ht J hJ x r (by linarith) (hrad (by linarith) hr)
    refine (h1.abs_pair_le hv hE0 (h.coupling ht hJ) hc hu hur hx hf hg hg').trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith) (predNorm_ratio_nonneg _ _ _ _ _)) (stateNorm_nonneg _ _)) (stateNorm_nonneg _ _)
  · have h1 := h.reaches t R ht J hJ x r (by linarith) (hrad (by linarith) hr)
    refine (h1.exterior_le hv hE0 (h.coupling ht hJ) hc hK hrim hu hur hx hf hS τ).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (predNorm_ratio_nonneg _ _ _ _ _)) (stateNorm_nonneg _ _)
  · have h1 := h.reaches t R ht J hJ x r (by linarith) (hrad (by linarith) hr)
    have hf : IsCentredEven (couplingState J : Measure (Site → Bool)) {y | ‖scaled 1 (y - x)‖ ≤ 4}
        (centred J (bondSpin x x')) :=
      isCentredEven_bond hx fun y hy => hy.trans (show (1 : ℝ) ≤ 4 by norm_num)
    have h2 := h1.exterior_le hv hE0 (h.coupling ht hJ) hc hK hrim le_rfl (by linarith) hx hf hS τ
    have h3 := hfour t R ht J hJ x x' hx
    have h4 := couplingNorm_centred_bond_le J x x'
    have h5 := predNorm_nonneg J x x' r
    have h6 : predNorm J x x' r / predNorm J x x' 4 ≤ predNorm J x x' r / (c * D.rho E ^ 2) :=
      div_le_div_of_nonneg_left h5 hcρ h3
    have h7 : D.exteriorConst E c K * (8 / (c * D.rho E ^ 2)) * predNorm J x x' r
        ≤ C * predNorm J x x' r := mul_le_mul_of_nonneg_right (by linarith) h5
    refine h2.trans (le_trans ?_ h7)
    have h8 : D.exteriorConst E c K * (predNorm J x x' r / predNorm J x x' 4)
        ≤ D.exteriorConst E c K * (predNorm J x x' r / (c * D.rho E ^ 2)) :=
      mul_le_mul_of_nonneg_left h6 hX
    have h9 : 0 ≤ D.exteriorConst E c K * (predNorm J x x' r / (c * D.rho E ^ 2)) :=
      mul_nonneg hX (div_nonneg h5 hcρ.le)
    refine (mul_le_mul h8 h4 (stateNorm_nonneg _ _) h9).trans ?_
    have h10 : D.exteriorConst E c K * (8 / (c * D.rho E ^ 2)) * predNorm J x x' r
        = D.exteriorConst E c K * (predNorm J x x' r / (c * D.rho E ^ 2)) * 8 := by ring
    rw [h10]
    linarith

end RingData

/-- The response of bonds follows the leading line, for all couplings close to the critical one. -/
theorem exists_responseBounds {Δ E : ℝ} (hin : ThermalInputs Δ E) :
    ∃ (δ₀ t₁ : ℝ) (R₁ : ℕ) (C : ℝ), ResponseBounds E δ₀ t₁ R₁ C := by
  obtain ⟨D, t₁, R₁, m₁, c, h⟩ := exists_setup hin
  obtain ⟨C₀, hC⟩ := h.responseBounds hin.bond.one_lt hin.odds
  exact ⟨D.delta, t₁, R₁, C₀, hC C₀ le_rfl⟩

end IsingMag
