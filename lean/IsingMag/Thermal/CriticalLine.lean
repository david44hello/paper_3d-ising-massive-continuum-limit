-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.ResponseLine

/-!
# At the critical coupling one multiple of a bond serves all radii

`ResponseLine.critical`: for a centred even function `f` of the spins within distance `u` of `x` there is
one number `b` such that `f - b (B - E B)`, with a bond `B` at `x`, has correlations with all functions at
distance at least `r` that are smaller than those of a bond by the factor `(u / r)^ω`, for every `r ≥ u`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {E : ℝ} {J : Site → Site → ℝ} {f g B : (Site → Bool) → ℝ} {x x' : Site}

theorem couplingMean_sub_mul (J : Site → Site → ℝ) (hf : IsLocal f) (hB : IsLocal B) (hg : IsLocal g)
    (b : ℝ) : (couplingMean J fun σ => (f σ - b * B σ) * g σ)
      = (couplingMean J fun σ => f σ * g σ) - b * couplingMean J fun σ => B σ * g σ := by
  have h1 := (hf.prod_mul hg).integrable (couplingState J : Measure (Site → Bool))
  have h2 := (hB.prod_mul hg).integrable (couplingState J : Measure (Site → Bool))
  rw [couplingMean, couplingMean, couplingMean, ← integral_const_mul,
    ← integral_sub h1 (h2.const_mul b)]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  change (_ - _) * _ = _ * _ - _ * (_ * _)
  ring

theorem bond_eBall (hx : Adjacent x x') {r : ℝ} (hr : 4 ≤ r) :
    IsCentredEven (couplingState J : Measure (Site → Bool))
      ((eBall x r ∪ eRim x r : Finset Site) : Set Site) (centred J (bondSpin x x')) :=
  isCentredEven_bond hx fun y hy =>
    Finset.mem_coe.mpr (Finset.mem_union_left _ (mem_eBall.mpr (by linarith)))

/-- The correlation of a bond with a function at distance at least `r`. -/
theorem abs_bond_pair_le (hJ : IsCoupling 0 criticalCoupling J) (hx : Adjacent x x') {r : ℝ}
    (hr : 4 ≤ r) (hg : IsLocal g) (hg' : DependsOn g {y | r ≤ ‖scaled 1 (y - x)‖}) :
    |couplingMean J fun σ => centred J (bondSpin x x') σ * g σ|
      ≤ predNorm J x x' r * couplingNorm J g := by
  rw [couplingMean_mul_eq hJ (encloses_eRim x (by linarith)) (bond_eBall hx hr).dep hg
    (fun σ τ hs => hg' fun y hy => hs y fun hy' =>
      absurd (mem_eBall.mp (Finset.mem_coe.mp hy')) (not_lt.mpr hy)), predNorm, max_eq_left hr]
  exact abs_integral_mul_le (isLocal_of_dependsOn (dependsOn_predict J _ _)) hg

/-- The correlation of a bond with its own prediction. -/
theorem bond_pair_predict (hJ : IsCoupling 0 criticalCoupling J) (hx : Adjacent x x') {r : ℝ}
    (hr : 4 ≤ r) :
    (couplingMean J fun σ => centred J (bondSpin x x') σ
      * predict J (eRim x r) (centred J (bondSpin x x')) σ) = predNorm J x x' r ^ 2 := by
  rw [predNorm, max_eq_left hr]
  exact (couplingNorm_predict_sq hJ (eRim x r) (bond_eBall hx hr).isLocal).symm

variable {δ₀ t₁ C C₁ ω : ℝ} {R₁ : ℕ}

/-- The multiple that belongs to the radius `ρ` serves all smaller radii, with a larger constant. -/
theorem ResponseLine.multiple_below (h : ResponseLine δ₀ t₁ R₁ C ω) {t : ℝ} {R : ℕ}
    (ht : Admissible δ₀ t₁ R₁ t R) (hJ : IsCoupling (criticalCoupling - t) criticalCoupling J)
    (hJ0 : IsCoupling 0 criticalCoupling J) (hx : Adjacent x x') {u ρ : ℝ} (hu : 4 ≤ u) (huρ : u ≤ ρ)
    (hρ : C * ρ ≤ R) (hDu : 0 < predNorm J x x' u) (hDρ : 0 < predNorm J x x' ρ)
    (hf : IsCentredEven (couplingState J : Measure (Site → Bool)) {y | ‖scaled 1 (y - x)‖ ≤ u} f)
    (hfl : IsLocal f) :
    ∃ b : ℝ, |b| * predNorm J x x' u ≤ C * couplingNorm J f ∧
      ∀ r : ℝ, u ≤ r → r ≤ ρ → ∀ g : (Site → Bool) → ℝ, IsLocal g →
        DependsOn g {y | r ≤ ‖scaled 1 (y - x)‖} →
          |couplingMean J fun σ => (f σ - b * centred J (bondSpin x x') σ) * g σ|
            ≤ 3 * C * (u / r) ^ ω * (predNorm J x x' r / predNorm J x x' u) * couplingNorm J f
              * couplingNorm J g := by
  have hC := h.one_le
  have hbl : IsLocal (centred J (bondSpin x x')) := (bond_eBall (J := J) hx hu).isLocal
  obtain ⟨b, hb, h1⟩ := h.multiple t R ht J hJ x x' hx u ρ hu huρ hρ f hf
  refine ⟨b, hb, fun r hur hrρ g hg hg' => ?_⟩
  obtain ⟨b', -, h2⟩ := h.multiple t R ht J hJ x x' hx u r hu hur
    ((mul_le_mul_of_nonneg_left hrρ (by linarith)).trans hρ) f hf
  have hnf := stateNorm_nonneg (couplingState J : Measure (Site → Bool)) f
  have hng := stateNorm_nonneg (couplingState J : Measure (Site → Bool)) g
  have hq : 0 ≤ (u / r) ^ ω := Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
  have hqq : (u / ρ) ^ ω ≤ (u / r) ^ ω :=
    Real.rpow_le_rpow (div_nonneg (by linarith) (by linarith))
      (div_le_div_of_nonneg_left (by linarith) (by linarith) hrρ) h.rate_pos.le
  -- compare the two multiples by the prediction of the bond at the radius `ρ`
  have hpl := isLocal_of_dependsOn (dependsOn_predict J (eRim x ρ) (centred J (bondSpin x x')))
  have hpd : DependsOn (predict J (eRim x ρ) (centred J (bondSpin x x')))
      {y | ρ ≤ ‖scaled 1 (y - x)‖} := fun σ τ hs =>
    dependsOn_predict J (eRim x ρ) _ fun y hy => hs y (mem_eRim.mp (Finset.mem_coe.mp hy)).1
  have hpn : couplingNorm J (predict J (eRim x ρ) (centred J (bondSpin x x'))) = predNorm J x x' ρ := by
    rw [predNorm, max_eq_left (hu.trans huρ)]
  have g1 := h1 ρ le_rfl hρ _ hpl hpd
  have g2 := h2 ρ hrρ hρ _ hpl hpd
  rw [couplingMean_sub_mul J hfl hbl hpl, bond_pair_predict hJ0 hx (hu.trans huρ), hpn] at g1 g2
  obtain ⟨M, hM⟩ : ∃ M, M = C * (u / r) ^ ω * couplingNorm J f / predNorm J x x' u := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) hq) hnf) hDu.le
  have g2' : C * (u / r) ^ ω * (predNorm J x x' ρ / predNorm J x x' u) * couplingNorm J f
      * predNorm J x x' ρ = M * predNorm J x x' ρ ^ 2 := by
    rw [hM]
    ring
  have g1' : C * (u / ρ) ^ ω * (predNorm J x x' ρ / predNorm J x x' u) * couplingNorm J f
      * predNorm J x x' ρ ≤ M * predNorm J x x' ρ ^ 2 := by
    rw [← g2']
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hqq (by linarith)) (predNorm_ratio_nonneg _ _ _ _ _)) hnf) hDρ.le
  have g3 : |b' - b| ≤ 2 * M := by
    have k1 := g1.trans g1'
    have k2 := g2.trans g2'.le
    have k3 : (b' - b) * predNorm J x x' ρ ^ 2
        = ((couplingMean J fun σ => f σ * predict J (eRim x ρ) (centred J (bondSpin x x')) σ)
            - b * predNorm J x x' ρ ^ 2)
          - ((couplingMean J fun σ => f σ * predict J (eRim x ρ) (centred J (bondSpin x x')) σ)
            - b' * predNorm J x x' ρ ^ 2) := by ring
    have k4 : |(b' - b) * predNorm J x x' ρ ^ 2| ≤ 2 * M * predNorm J x x' ρ ^ 2 := by
      rw [k3]
      refine (abs_sub _ _).trans ?_
      linarith
    rw [abs_mul, abs_of_nonneg (sq_nonneg (predNorm J x x' ρ))] at k4
    exact le_of_mul_le_mul_right k4 (pow_pos hDρ 2)
  have g4 := h2 r le_rfl ((mul_le_mul_of_nonneg_left hrρ (by linarith)).trans hρ) g hg hg'
  have g5 := abs_bond_pair_le hJ0 hx (hu.trans hur) hg hg'
  have g6 : (couplingMean J fun σ => (f σ - b * centred J (bondSpin x x') σ) * g σ)
      = (couplingMean J fun σ => (f σ - b' * centred J (bondSpin x x') σ) * g σ)
        + (b' - b) * couplingMean J fun σ => centred J (bondSpin x x') σ * g σ := by
    rw [couplingMean_sub_mul J hfl hbl hg, couplingMean_sub_mul J hfl hbl hg]
    ring
  rw [g6]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have g7 := mul_le_mul g3 g5 (abs_nonneg _) (by positivity)
  have g8 : 2 * M * (predNorm J x x' r * couplingNorm J g)
      = 2 * (C * (u / r) ^ ω * (predNorm J x x' r / predNorm J x x' u) * couplingNorm J f
        * couplingNorm J g) := by
    rw [hM]
    ring
  rw [g8] at g7
  linarith

end IsingMag
