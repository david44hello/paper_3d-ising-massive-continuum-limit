-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.BondPolynomialMain
public import IsingMag.Limit.BondRatio
public import IsingMag.Thermal.BondOnLine

/-!
# The exponent of the bond and the size of its normalization

* `BondRule.power_ge`: the exponent `θ` of `D(a r) / D(r) → a^θ` is at least `-E`.
* `exists_bondFactor`: along `Λ → ∞` the bond polynomials approximate the bond with errors that tend to zero, and
  their normalizations `f_Λ` satisfy `|f_Λ| ≥ c Λ^(-E)`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E : ℝ}

/-- The covariance of two far bonds is at most the product of the norms of their predictions. -/
theorem abs_bondCov_le {J : Site → Site → ℝ} (hJ : IsCoupling 0 criticalCoupling J) {x' y y' : Site}
    (hx : Adjacent 0 x') (hy : Adjacent y y') {ρ : ℝ} (hρ : 4 ≤ ρ) (hfar : 2 * ρ + 2 ≤ ‖scaled 1 (y - 0)‖) :
    |couplingMean J fun σ => centred J (bondSpin 0 x') σ * centred J (bondSpin y y') σ|
      ≤ predNorm J 0 x' ρ * predNorm J y y' ρ := by
  have hρ1 : 1 < ρ := by linarith
  have hρ0 : 0 ≤ ρ := by linarith
  have hloc := isLocal_centred_bondSpin J
  have hsep : ∀ z, ‖scaled 1 (z - 0)‖ < ρ + 1 → z ∉ eBall y ρ := fun z hz hz' => by
    have h1 := norm_scaled_sub_le 0 y z
    have h2 := mem_eBall.mp hz'
    have h3 : ‖scaled 1 (y - z)‖ = ‖scaled 1 (z - y)‖ := by
      rw [show scaled 1 (y - z) = -scaled 1 (z - y) by ext i; simp [scaled], norm_neg]
    linarith
  have h1 : (couplingMean J fun σ => centred J (bondSpin 0 x') σ * centred J (bondSpin y y') σ)
      = couplingMean J fun σ => predict J (eRim 0 ρ) (centred J (bondSpin 0 x')) σ
        * centred J (bondSpin y y') σ := by
    refine couplingMean_mul_eq hJ (encloses_eRim 0 hρ0) (dependsOn_bond_ball hx hρ1 _) (hloc y y') ?_
    intro σ τ h
    refine dependsOn_bond_ball hy hρ1 ∅ fun z hz => h z ?_
    rw [Finset.union_empty] at hz
    intro hz'
    refine hsep z ?_ hz
    linarith [mem_eBall.mp hz']
  have h2 : (couplingMean J fun σ => centred J (bondSpin y y') σ
        * predict J (eRim 0 ρ) (centred J (bondSpin 0 x')) σ)
      = couplingMean J fun σ => predict J (eRim y ρ) (centred J (bondSpin y y')) σ
        * predict J (eRim 0 ρ) (centred J (bondSpin 0 x')) σ := by
    refine couplingMean_mul_eq hJ (encloses_eRim y hρ0) (dependsOn_bond_ball hy hρ1 _) (isLocal_predict _ _ _) ?_
    intro σ τ h
    refine dependsOn_predict J (eRim 0 ρ) _ fun z hz => h z ?_
    exact hsep z (mem_eRim.mp hz).2
  have h3 := abs_couplingMean_mul_le J (isLocal_predict J (eRim y ρ) (centred J (bondSpin y y')))
    (isLocal_predict J (eRim 0 ρ) (centred J (bondSpin 0 x')))
  rw [h1]
  simp only [mul_comm (predict J (eRim 0 ρ) (centred J (bondSpin 0 x')) _)]
  rw [h2, predNorm, predNorm, max_eq_left hρ, mul_comm (couplingNorm J _)]
  exact h3

theorem norm_scaled_axisPoint_ge (n : ℕ) : (n : ℝ) ≤ ‖scaled 1 (axisPoint n - 0)‖ := by
  have h1 := abs_coord_le_norm_scaled (axisPoint n - 0) 0
  simpa [axisPoint] using h1

/-- The exponent of the bond is at least `-E`. -/
theorem BondRule.power_ge {b c C : ℝ} {φ : CTest} {D : ℝ → ℝ} (h : BondRule b φ D c C) (hin : ThermalInputs Δ E)
    {θ : ℝ} (hθ : ∀ a, 0 < a → Tendsto (fun p : ℝ × ℝ => D (p.1 * p.2) / D p.2) (ratioFilter a) (𝓝 (a ^ θ))) :
    -E ≤ θ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨δ₀, t₁, R₁, C₁, hrb⟩ := exists_responseBounds hin
  obtain ⟨K, hK, hcomp⟩ := exists_critical_comparable hrb
  have hJ : IsCoupling 0 criticalCoupling (coupling criticalCoupling) :=
    isCoupling_coupling criticalCoupling_nonneg le_rfl
  set ε := (-E - θ) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  -- the growth over one dyadic step
  have hstep : ∀ᶠ r : ℝ in atTop, D (2 * r) / D r < 2 ^ (θ + ε) := by
    have h1 : Tendsto (fun r : ℝ => ((2 : ℝ), r)) atTop (ratioFilter 2) := tendsto_const_nhds.prodMk tendsto_id
    refine ((hθ 2 two_pos).comp h1).eventually (gt_mem_nhds ?_)
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.mp ((hstep.and h.pos).and h.compare)
  obtain ⟨n₀, hn₀⟩ := hin.bond.bound ε hε0
  let r₀ : ℕ := max (max ⌈r₁⌉₊ n₀) 4
  have hr₀1 : r₁ ≤ r₀ := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_left _ 4))
  have hr₀2 : n₀ ≤ r₀ := (le_max_right _ _).trans (le_max_left _ 4)
  have hr₀4 : (4 : ℝ) ≤ r₀ := by exact_mod_cast le_max_right _ 4
  have hr0 : (0 : ℝ) < r₀ := by linarith
  have hge : ∀ k : ℕ, (r₀ : ℝ) ≤ 2 ^ k * r₀ := fun k => le_mul_of_one_le_left hr0.le (one_le_pow₀ one_le_two)
  have hpow : ∀ k : ℕ, D (2 ^ k * r₀) ≤ (2 ^ (θ + ε)) ^ k * D r₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hr₁ (2 ^ k * r₀) (hr₀1.trans (hge k))
      have h2 := (div_lt_iff₀ h1.1.2).mp h1.1.1
      calc D (2 ^ (k + 1) * r₀) = D (2 * (2 ^ k * r₀)) := by congr 1; ring
        _ ≤ 2 ^ (θ + ε) * D (2 ^ k * r₀) := h2.le
        _ ≤ 2 ^ (θ + ε) * ((2 ^ (θ + ε)) ^ k * D r₀) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = _ := by ring
  -- the printed lower bound at the distance `4 · 2^k r₀`
  have hmain : ∀ k : ℕ, ((4 : ℝ) * r₀) ^ (-(2 * E) - ε) * (2 ^ (-(2 * E) - ε)) ^ k
      ≤ K / c ^ 2 * D r₀ ^ 2 * ((2 ^ (θ + ε)) ^ 2) ^ k := by
    intro k
    set n : ℕ := 4 * (2 ^ k * r₀) with hn
    have hncast : (n : ℝ) = 4 * (2 ^ k * r₀) := by rw [hn]; push_cast; ring
    have hle : n₀ ≤ n := hr₀2.trans (by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      nlinarith)
    have hadj0 : Adjacent 0 (axisPoint 1) := adjacent_zero_axisPoint
    have hadj1 : Adjacent (axisPoint n) (axisPoint n + axisPoint 1) := adjacent_add_axisPoint _
    have hdist : dist (0 : Site) (axisPoint n) = n := by
      rw [dist_zero_left]
      exact norm_axisPoint n
    have h1 := hn₀ n 0 (axisPoint 1) (axisPoint n) (axisPoint n + axisPoint 1) hle hdist hadj0 hadj1
    set ρ : ℝ := 2 ^ k * r₀ with hρ
    have hρ4 : 4 ≤ ρ := hr₀4.trans (hge k)
    have h2 := abs_bondCov_le hJ hadj0 hadj1 hρ4 (by
      refine le_trans ?_ (norm_scaled_axisPoint_ge n)
      rw [hncast]
      linarith)
    have h3 : (couplingMean (coupling criticalCoupling) fun σ => centred (coupling criticalCoupling) (bondSpin 0 (axisPoint 1)) σ
          * centred (coupling criticalCoupling) (bondSpin (axisPoint n) (axisPoint n + axisPoint 1)) σ)
        = criticalCorr 4 ![0, axisPoint 1, axisPoint n, axisPoint n + axisPoint 1]
          - criticalCorr 2 ![0, axisPoint 1] * criticalCorr 2 ![axisPoint n, axisPoint n + axisPoint 1] := by
      rw [← couplingMean_critical_bonds criticalCoupling_nonneg]
      simp only [centred]
      have hb := isLocal_bondSpin (0 : Site) (axisPoint 1)
      have hb' := isLocal_bondSpin (axisPoint n) (axisPoint n + axisPoint 1)
      set m₁ := couplingMean (coupling criticalCoupling) (bondSpin 0 (axisPoint 1))
      set m₂ := couplingMean (coupling criticalCoupling) (bondSpin (axisPoint n) (axisPoint n + axisPoint 1))
      have h4 : (fun σ => (bondSpin 0 (axisPoint 1) σ - m₁) * (bondSpin (axisPoint n) (axisPoint n + axisPoint 1) σ - m₂))
          = fun σ => bondSpin 0 (axisPoint 1) σ * bondSpin (axisPoint n) (axisPoint n + axisPoint 1) σ
            + ((-m₂) * bondSpin 0 (axisPoint 1) σ + ((-m₁) * bondSpin (axisPoint n) (axisPoint n + axisPoint 1) σ
              + m₁ * m₂)) := by
        funext σ
        ring
      rw [h4, couplingMean_add _ (hb.mul' hb') ((hb.const_mul' _).add' ((hb'.const_mul' _).add' (isLocal_const _))),
        couplingMean_add _ (hb.const_mul' _) ((hb'.const_mul' _).add' (isLocal_const _)),
        couplingMean_add _ (hb'.const_mul' _) (isLocal_const _), couplingMean_const, couplingMean_const_mul,
        couplingMean_const_mul]
      ring
    rw [h3] at h2
    have h5 := hr₁ ρ (hr₀1.trans (hge k))
    have h6 : critNorm ρ ≤ D ρ / c := by
      rw [le_div_iff₀ h.low, mul_comm]
      exact h5.2.1
    have hcrit0 : 0 ≤ critNorm ρ := predNorm_nonneg _ _ _ _
    have h7 := (hcomp (axisPoint n) (axisPoint n + axisPoint 1) hadj1 ρ).2
    have h8 : predNorm (coupling criticalCoupling) 0 (axisPoint 1) ρ = critNorm ρ := rfl
    have hc := h.low
    calc ((4 : ℝ) * r₀) ^ (-(2 * E) - ε) * (2 ^ (-(2 * E) - ε)) ^ k = (n : ℝ) ^ (-(2 * E) - ε) := by
          rw [hncast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm (-(2 * E) - ε) (k : ℝ),
            Real.rpow_mul two_pos.le, Real.rpow_natCast, ← Real.mul_rpow (by positivity) (by positivity)]
          congr 1
          ring
      _ ≤ critNorm ρ * (K * critNorm ρ) := (h1.trans ((le_abs_self _).trans h2)).trans (by
          rw [h8]
          exact mul_le_mul_of_nonneg_left h7 hcrit0)
      _ = K * critNorm ρ ^ 2 := by ring
      _ ≤ K * (D ρ / c) ^ 2 := by gcongr
      _ ≤ K * ((2 ^ (θ + ε)) ^ k * D r₀ / c) ^ 2 := by
          have h9 : 0 ≤ D ρ := h5.1.2.le
          have h10 := hpow k
          gcongr
      _ = _ := by rw [← pow_mul, mul_comm 2 k, pow_mul]; field_simp
  -- comparison of the exponential rates
  have hu : ((2 : ℝ) ^ (θ + ε)) ^ 2 = 2 ^ (-(2 * E) - 2 * ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    congr 1
    rw [hε]
    push_cast
    ring
  have hw : (2 : ℝ) ^ (-(2 * E) - ε) = 2 ^ (-(2 * E) - 2 * ε) * 2 ^ ε := by
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  have hB : 0 < ((4 : ℝ) * r₀) ^ (-(2 * E) - ε) := by positivity
  have h1w : (1 : ℝ) < 2 ^ ε := Real.one_lt_rpow one_lt_two hε0
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h1w).eventually_gt_atTop
    (K / c ^ 2 * D r₀ ^ 2 / ((4 : ℝ) * r₀) ^ (-(2 * E) - ε))).exists
  have h2 := hmain k
  rw [hu, hw, mul_pow] at h2
  have h3 : (0 : ℝ) < (2 ^ (-(2 * E) - 2 * ε)) ^ k := by positivity
  rw [div_lt_iff₀ hB] at hk
  have h4 : ((4 : ℝ) * r₀) ^ (-(2 * E) - ε) * (2 ^ ε) ^ k ≤ K / c ^ 2 * D r₀ ^ 2 := by
    refine le_of_mul_le_mul_right ?_ h3
    calc _ = ((4 : ℝ) * r₀) ^ (-(2 * E) - ε) * ((2 ^ (-(2 * E) - 2 * ε)) ^ k * (2 ^ ε) ^ k) := by ring
      _ ≤ _ := h2
  linarith

/-- The bond polynomials for `Λ → ∞`: errors that tend to zero, and normalizations of size at least
`c Λ^(-E)`. -/
theorem exists_bondFactor (hin : ThermalInputs Δ E) :
    ∃ (D : RingData) (hD : D.Shape) (φ : CTest) (b c₁ C₁ c₂ : ℝ), IsShellTest b φ ∧ 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧
      (∀ᶠ Λ : ℝ in atTop, c₂ * Λ ^ (-E) ≤ |D.ringFactor hD Δ Λ φ|) ∧
      (∀ {ι : Type} (l : Filter ι) (β R : ι → ℝ), NearCritical l β R → ∀ᶠ i in l, ∀ x', Adjacent 0 x' →
        0 < predNorm (coupling (β i)) 0 x' (R i) ∧
        c₁ * predNorm (coupling (β i)) 0 x' (R i) ≤ bondPair (coupling (β i)) x' φ (R i) ∧
        bondPair (coupling (β i)) x' φ (R i) ≤ C₁ * predNorm (coupling (β i)) 0 x' (R i)) ∧
      ∀ κ : ℝ, 0 < κ → ∀ᶠ Λ : ℝ in atTop, ∀ {ι : Type} (l : Filter ι) (β R : ι → ℝ), NearCritical l β R →
        ∀ᶠ i in l, ∀ x', Adjacent 0 x' → ∀ F : (Site → Bool) → ℝ, IsLocal F →
          DependsOn F {y | R i ≤ ‖scaled 1 (y - 0)‖} →
            |(couplingMean (coupling (β i)) fun σ => centred (coupling (β i)) (bondSpin 0 x') σ * F σ)
              - bondPair (coupling (β i)) x' φ (R i) * couplingMean (coupling (β i)) fun σ =>
                polyAt (R i) 0 (bondPoly D hD Δ Λ φ) σ * F σ|
              ≤ κ * bondPair (coupling (β i)) x' φ (R i) * couplingNorm (coupling (β i)) F := by
  obtain ⟨D, φ, t₁, R₁, C, ω, c₀, c₁, K, r₀, h⟩ := exists_bondSetup hin
  obtain ⟨hc₀, hc₁, hK, hr₀⟩ := h.low
  have hC := h.resp.one_le
  have hω := h.resp_line.rate_pos
  set CF := |limitMean (squarePoly φ * squarePoly φ)| + 2 with hCF
  set Mp := |limitMean (D.basePoly h.shape * D.basePoly h.shape)| + 2 with hMp
  have hCF0 : 0 < CF := by positivity
  have hMp0 : 0 < Mp := by positivity
  have hsmall : ∀ X ε : ℝ, 0 < ε → ∀ᶠ Λ : ℝ in atTop, (2 / Λ) ^ ω * X ≤ ε := fun X ε hε => by
    have h1 : Tendsto (fun Λ : ℝ => (2 / Λ) ^ ω * X) atTop (𝓝 0) := by
      have h2 : Tendsto (fun Λ : ℝ => 2 / Λ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      have h3 := (h2.rpow_const (p := ω) (Or.inr hω.le)).mul_const X
      rwa [Real.zero_rpow hω.ne', zero_mul] at h3
    exact (h1.eventually (gt_mem_nhds hε)).mono fun _ h => h.le
  have hηev : ∀ᶠ Λ : ℝ in atTop, 3 * C * (2 / Λ) ^ ω * CF ≤ c₀ * c₁ / 2 := by
    filter_upwards [hsmall (3 * C * CF) (c₀ * c₁ / 2) (by positivity)] with Λ hΛ
    calc 3 * C * (2 / Λ) ^ ω * CF = (2 / Λ) ^ ω * (3 * C * CF) := by ring
      _ ≤ _ := hΛ
  obtain ⟨b', φ', D', c', C', hrule⟩ := exists_bondRule hin
  obtain ⟨θ, -, -, hθ⟩ := hrule.exists_power hin
  have hθE := hrule.power_ge hin hθ
  have hc' := hrule.low
  have hC' := hrule.high
  have hE : 0 < E := one_pos.trans hin.bond.one_lt
  refine ⟨D, h.shape, φ, D.shellRadius, c₁, CF, c₀ * c₁ / 8 * (c' / C' / 2), h.shell, hc₁, hCF0, by positivity,
    ?_, ?_, ?_⟩
  · filter_upwards [hηev, eventually_ge_atTop 2, eventually_ge_atTop K] with Λ hη hΛ hKΛ
    have hΛ0 : 0 < Λ := by linarith
    have hcrit : NearCritical atTop (fun _ : ℝ => criticalCoupling) (fun r : ℝ => r) :=
      nearCritical_critical hin.critical tendsto_id
    have ha : 0 < Λ / 2 := by positivity
    have hinner : Tendsto (fun r : ℝ => 2 / Λ * r) atTop atTop := tendsto_id.const_mul_atTop (by positivity)
    have h1 : Tendsto (fun r : ℝ => (Λ / 2, 2 / Λ * r)) atTop (ratioFilter (Λ / 2)) :=
      tendsto_const_nhds.prodMk hinner
    have h2 := ((hθ _ ha).comp h1).eventually (lt_mem_nhds (half_lt_self (Real.rpow_pos_of_pos ha θ)))
    obtain ⟨r, ⟨⟨hr1, hr2⟩, hr3, hr4⟩, hr5, hr6⟩ := (((h2.and
      (h.factor_lower hin hΛ hKΛ hCF.symm.le hη hcrit)).and (hrule.compare.and (hinner.eventually hrule.compare))).and
        ((hinner.eventually hrule.pos).and hrule.pos)).exists
    have h3 := hr2 (axisPoint 1) adjacent_zero_axisPoint
    simp only [Function.comp_apply] at hr1
    rw [show Λ / 2 * (2 / Λ * r) = r by field_simp] at hr1
    have h4 : predNorm (coupling criticalCoupling) 0 (axisPoint 1) r = critNorm r := rfl
    have h5 : predNorm (coupling criticalCoupling) 0 (axisPoint 1) (2 / Λ * r) = critNorm (2 / Λ * r) := rfl
    rw [h4, h5] at h3
    have h6 : 0 < critNorm (2 / Λ * r) := by
      by_contra hno
      have := hr4.2
      nlinarith [not_lt.mp hno]
    have h7 : D' r / C' ≤ critNorm r := by
      rw [div_le_iff₀ hC', mul_comm]
      exact hr3.2
    have h8 : critNorm (2 / Λ * r) ≤ D' (2 / Λ * r) / c' := by
      rw [le_div_iff₀ hc', mul_comm]
      exact hr4.1
    have h9 : c' / C' * (D' r / D' (2 / Λ * r)) ≤ critNorm r / critNorm (2 / Λ * r) := by
      rw [le_div_iff₀ h6]
      have h11 : D' (2 / Λ * r) ≠ 0 := hr5.ne'
      calc c' / C' * (D' r / D' (2 / Λ * r)) * critNorm (2 / Λ * r)
          ≤ c' / C' * (D' r / D' (2 / Λ * r)) * (D' (2 / Λ * r) / c') :=
            mul_le_mul_of_nonneg_left h8 (by positivity)
        _ = D' r / C' := by
            generalize D' (2 / Λ * r) = d at h11
            field_simp
        _ ≤ _ := h7
    have h10 : Λ ^ (-E) ≤ (Λ / 2) ^ θ := by
      calc Λ ^ (-E) ≤ (Λ / 2) ^ (-E) := Real.rpow_le_rpow_of_nonpos ha (by linarith) (by linarith)
        _ ≤ (Λ / 2) ^ θ := Real.rpow_le_rpow_of_exponent_le (by linarith) hθE
    calc c₀ * c₁ / 8 * (c' / C' / 2) * Λ ^ (-E) ≤ c₀ * c₁ / 8 * (c' / C' / 2) * (Λ / 2) ^ θ := by gcongr
      _ = c₀ * c₁ / 8 * (c' / C' * ((Λ / 2) ^ θ / 2)) := by ring
      _ ≤ c₀ * c₁ / 8 * (c' / C' * (D' r / D' (2 / Λ * r))) := by gcongr
      _ ≤ c₀ * c₁ / 8 * (critNorm r / critNorm (2 / Λ * r)) := by gcongr
      _ ≤ _ := h3
  · intro ι l β R hf
    filter_upwards [h.eventually_good 2 hf, hf.limit.eventually_norm_le hin.critical (squarePoly φ)]
      with i ⟨N, hg⟩ hF x' hx
    obtain ⟨hr0, hr4, -, -, -, -, -, hx'⟩ := h.numbers hin.bond le_rfl hg
    obtain ⟨hd, -, hD, -⟩ := hx' x' hx
    have hJ0 := h.resp.isCoupling hg.adm (isCoupling_family hg.le)
    refine ⟨hd, hD, (le_abs_self _).trans ((abs_bondPair_le hJ0 hx hr4 h.shell).trans ?_)⟩
    rw [mul_comm CF]
    exact mul_le_mul_of_nonneg_left hF hd.le
  · intro κ hκ
    filter_upwards [hηev, eventually_ge_atTop 2, eventually_ge_atTop K,
      hsmall (6 * C * Mp * CF) (κ * (c₀ * c₁ / 8) * c₁ / 2) (by positivity)] with Λ hη hΛ hKΛ hη2 ι l β R hf
    have hη' : 2 * (3 * C * (2 / Λ) ^ ω) * Mp * CF ≤ κ * (c₀ * c₁ / 8) * c₁ / 2 := by
      calc 2 * (3 * C * (2 / Λ) ^ ω) * Mp * CF = (2 / Λ) ^ ω * (6 * C * Mp * CF) := by ring
        _ ≤ _ := hη2
    have h1 := h.main hin hΛ hKΛ hκ hCF.symm hMp.symm hη hη' (LinearIsometryEquiv.refl ℝ Space) hf
    simpa only [rename_pull_refl] using h1

end IsingMag
