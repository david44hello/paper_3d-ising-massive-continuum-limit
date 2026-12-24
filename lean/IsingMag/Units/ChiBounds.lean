-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.BondResponse
public import IsingMag.Units.ChiIncrement
public import IsingMag.Thermal.UnitUpper

/-!
# The susceptibility in units of the first loss

Let `N` be the first loss at `β_c - t` with the tolerance `δ`, and `U_N = cubeSum N`.
* `unit71_critical_le_two_mul`: below the first loss the critical pair function is at most twice the one at `β`.
* `unit71_cubeSum_le_chi`: `U_N ≤ 16 K χ`.
* `unit71_exists_chi_upper`: `χ ≤ C U_N`, under the return to a bond.  On the interval `[β_c - t, β_c - t / 2]`
  the quantity `y = χ / U_r`, with `r` a fixed fraction of `N`, has increments of at least a multiple of
  `W(r) y ^ (1 + 1 / 81)` times the length, as long as it is large.  As `t W(N)` is bounded from below, `y` is
  bounded at `β_c - t`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {β : ℝ}

theorem unit71_critical_le_two_mul {ε K δ : ℝ} (hA : AvgBounds criticalCoupling ε K) (hβ : 0 ≤ β)
    (hδ : 2 * K * δ ≤ 1) {R : ℕ} (hs : IsStableThrough β δ R) {x : Site} (hx : ‖x‖ ≤ R) :
    criticalCorr 2 ![0, x] ≤ 2 * thermalPair β x := by
  obtain ⟨n, hn⟩ := exists_norm_eq x
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have hx0 : x = 0 := by rw [← norm_eq_zero, hn, h0, Nat.cast_zero]
    rw [hx0, gap_thermalPair_zero hβ]
    have h1 : criticalCorr 2 ![0, 0] = 1 := pair_self criticalCoupling_nonneg 0
    rw [h1]
    norm_num
  · have hnR : n ≤ R := by rw [hn] at hx; exact_mod_cast hx
    have h1 := hs x n h0 hnR hn
    have h2 : cubeAverage criticalCorr n ≤ K * criticalCorr 2 ![0, x] := hA.le_pair x n h0 hn
    have hAn := unit71_avg_pos h0
    have hK := hA.one_le
    have h3 : 0 ≤ criticalCorr 2 ![0, x] := stateCorr_nonneg criticalCoupling_nonneg _
    have h4 : 2 * (δ * cubeAverage criticalCorr n) ≤ criticalCorr 2 ![0, x] := by
      rcases le_total 0 δ with h5 | h5
      · calc 2 * (δ * cubeAverage criticalCorr n) ≤ 2 * (δ * (K * criticalCorr 2 ![0, x])) := by gcongr
          _ = 2 * K * δ * criticalCorr 2 ![0, x] := by ring
          _ ≤ 1 * criticalCorr 2 ![0, x] := mul_le_mul_of_nonneg_right hδ h3
          _ = _ := one_mul _
      · have : δ * cubeAverage criticalCorr n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h5 hAn.le
        linarith
    linarith

theorem unit71_cubeSum_eq {r : ℕ} (hr : 1 ≤ r) : cubeSum r = ∑ x ∈ cube r, criticalCorr 2 ![0, x] :=
  (chi_eq criticalCoupling hr).symm

theorem unit71_cubeSum_pos {r : ℕ} (hr : 1 ≤ r) : 0 < cubeSum r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  exact mul_pos (by positivity) (unit71_avg_pos hr)

theorem unit71_cubeSum_mono {r R : ℕ} (hr : 1 ≤ r) (h : r ≤ R) : cubeSum r ≤ cubeSum R := by
  rw [unit71_cubeSum_eq hr, unit71_cubeSum_eq (hr.trans h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (cube_mono h) fun x _ _ =>
    stateCorr_nonneg criticalCoupling_nonneg _

/-- **The susceptibility from below.** -/
theorem unit71_cubeSum_le_chi {ε K δ : ℝ} (hA : AvgBounds criticalCoupling ε K) (hβ : 0 ≤ β)
    (hs : Summable (thermalPair β)) (hδ : 2 * K * δ ≤ 1) {N : ℕ} (hN : 2 ≤ N)
    (hst : IsStableThrough β δ (N - 1)) : cubeSum N ≤ 16 * K * thermalChi β := by
  have hK := hA.one_le
  have h1 : cubeSum (N - 1) ≤ 2 * thermalChi β := by
    rw [unit71_cubeSum_eq (by omega)]
    refine (Finset.sum_le_sum fun x hx => unit71_critical_le_two_mul hA hβ hδ hst
      (mem_cube_iff_norm.mp hx)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun x _ => gap_thermalPair_nonneg hβ x) (by norm_num)
  have h2 : cubeSum N ≤ cubeSum (2 * (N - 1)) := unit71_cubeSum_mono (by omega) (by omega)
  have h3 := unit71_cubeSum_mul_le hA (r := N - 1) (l := 2) (by omega) (by norm_num)
  calc cubeSum N ≤ ((2 : ℕ) : ℝ) ^ 3 * K * cubeSum (N - 1) := h2.trans h3
    _ ≤ ((2 : ℕ) : ℝ) ^ 3 * K * (2 * thermalChi β) := by gcongr
    _ = _ := by push_cast; ring

/-- The increments of the susceptibility in units of `U_r`. -/
theorem unit71_excess_increment (hfin : FiniteSusceptibility) {r : ℕ} (hr : 1 ≤ r) {D g₁ b₁ b₂ : ℝ}
    (hD : 0 < D) (hg₁ : 1 ≤ g₁) (hb₁ : 0 ≤ b₁) (hb₂ : b₂ < criticalCoupling)
    (hbig : g₁ ^ 81 * cubeSum r ≤ thermalChi b₁)
    (hresp : ∀ b g : ℝ, b₁ ≤ b → b ≤ b₂ → g₁ ≤ g → g ^ 81 * cubeSum r = thermalChi b →
      critNorm r / cubeAverage criticalCorr r * thermalChi b ^ 2
        ≤ D * (g ^ 80 * pairResponse b (axisPoint 1))) :
    ∀ s t, b₁ ≤ s → s ≤ t → t ≤ b₂ → thermalChi s / cubeSum r
      + critWeight r / D * (t - s) * (thermalChi s / cubeSum r) ^ (1 + ((81 : ℕ) : ℝ)⁻¹)
        ≤ thermalChi t / cubeSum r := by
  intro s t hs hst ht
  have hU := unit71_cubeSum_pos hr
  have hAr := unit71_avg_pos hr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hd0 : 0 ≤ critNorm r := predNorm_nonneg _ _ _ _
  have hs0 : 0 ≤ s := hb₁.trans hs
  have hmono : ∀ b, s ≤ b → b ≤ b₂ → thermalChi s ≤ thermalChi b := fun b h1 h2 =>
    unit71_chi_mono hfin hs0 h1 (h2.trans_lt hb₂)
  have hys : g₁ ^ 81 ≤ thermalChi s / cubeSum r := by
    rw [le_div_iff₀ hU]
    exact hbig.trans (unit71_chi_mono hfin hb₁ hs ((hst.trans ht).trans_lt hb₂))
  set y := thermalChi s / cubeSum r with hy
  have hg81 : 1 ≤ g₁ ^ 81 := one_le_pow₀ hg₁
  have hy0 : 0 < y := by linarith
  -- the response of a bond on the interval
  have hκ : ∀ b, s ≤ b → b ≤ t →
      critNorm r / cubeAverage criticalCorr r * cubeSum r ^ 2 / D * y ^ (1 + ((81 : ℕ) : ℝ)⁻¹)
        ≤ pairResponse b (axisPoint 1) := fun b h1 h2 => by
    set z := thermalChi b / cubeSum r with hz
    have hyz : y ≤ z := div_le_div_of_nonneg_right (hmono b h1 (h2.trans ht)) hU.le
    have hz0 : 0 < z := hy0.trans_le hyz
    set g := z ^ (((81 : ℕ) : ℝ)⁻¹) with hg
    have hgz : g ^ 81 = z := Real.rpow_inv_natCast_pow hz0.le (by norm_num)
    have hg0 : 0 < g := Real.rpow_pos_of_pos hz0 _
    have hgg : g₁ ≤ g := by
      refine le_of_pow_le_pow_left₀ (n := 81) (by norm_num) hg0.le ?_
      rw [hgz]
      exact hys.trans hyz
    have hχ : thermalChi b = z * cubeSum r := (div_mul_cancel₀ _ hU.ne').symm
    have h3 := hresp b g (hs.trans h1) (h2.trans ht) hgg (by rw [hgz, ← hχ])
    have h4 : thermalChi b ^ 2 = g ^ 80 * (cubeSum r ^ 2 * z ^ (1 + ((81 : ℕ) : ℝ)⁻¹)) := by
      rw [Real.rpow_add hz0, Real.rpow_one, ← hg, hχ, ← hgz]
      ring
    have h5 : z ^ (1 + ((81 : ℕ) : ℝ)⁻¹) ≥ y ^ (1 + ((81 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow hy0.le hyz (by positivity)
    rw [h4] at h3
    have h6 : g ^ 80 * (critNorm r / cubeAverage criticalCorr r * (cubeSum r ^ 2 * z ^ (1 + ((81 : ℕ) : ℝ)⁻¹)))
        ≤ g ^ 80 * (D * pairResponse b (axisPoint 1)) := by linarith
    have h7 := le_of_mul_le_mul_left h6 (by positivity)
    calc critNorm r / cubeAverage criticalCorr r * cubeSum r ^ 2 / D * y ^ (1 + ((81 : ℕ) : ℝ)⁻¹)
        ≤ critNorm r / cubeAverage criticalCorr r * cubeSum r ^ 2 / D * z ^ (1 + ((81 : ℕ) : ℝ)⁻¹) := by
          gcongr
      _ = (critNorm r / cubeAverage criticalCorr r * (cubeSum r ^ 2 * z ^ (1 + ((81 : ℕ) : ℝ)⁻¹))) / D := by
          ring
      _ ≤ pairResponse b (axisPoint 1) := by
          rw [div_le_iff₀ hD]
          linarith
  have h8 := unit71_chi_increment hfin hs0 hst (ht.trans_lt hb₂) hκ
  rw [le_div_iff₀ hU, add_mul, hy, div_mul_cancel₀ _ hU.ne', ← hy]
  have h9 : critWeight r / D * (t - s) * y ^ (1 + ((81 : ℕ) : ℝ)⁻¹) * cubeSum r
      = critNorm r / cubeAverage criticalCorr r * cubeSum r ^ 2 / D * y ^ (1 + ((81 : ℕ) : ℝ)⁻¹) * (t - s) := by
    rw [critWeight, cubeSum]
    field_simp
  rw [h9]
  linarith

/-- **The susceptibility from above.** -/
theorem unit71_exists_chi_upper {Δ E δ₁ t₁ C₁ δ : ℝ} (hin : ThermalInputs Δ E) (hcit : SubcriticalInputs)
    (hunit : UnitBounds δ₁ t₁ C₁) (hδ0 : 0 < δ) (hδ₁ : δ ≤ δ₁)
    (hsetup : ∃ (C Cp δ₂ t₂ : ℝ) (r₁ : ℕ), 0 < C ∧ δ ≤ δ₂ ∧ 0 < t₂ ∧ t₂ ≤ criticalCoupling ∧ 1 ≤ r₁ ∧
      ∀ t β : ℝ, 0 < t → t < t₂ → criticalCoupling - t ≤ β → β < criticalCoupling → ∀ r : ℕ, r₁ ≤ r →
        IsStableThrough (criticalCoupling - t) δ₂ (1000 * r) → ResponseSetup β C Cp r)
    (hret : ReturnToBond δ) :
    ∃ t₀ C : ℝ, 0 < t₀ ∧ 0 < C ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      thermalChi (criticalCoupling - t) ≤ C * cubeSum (firstLoss (criticalCoupling - t) δ) := by
  obtain ⟨C, Cp, δ₂, t₂, r₁, hC, hδ₂, ht₂, ht₂c, hr₁, hsetup'⟩ := hsetup
  obtain ⟨ε, K, hA⟩ := exists_avgBounds criticalCoupling_nonneg hin.critical.pair hin.critical.ratio
  obtain ⟨g₁, D, t₃, r₂, hg₁, hD, ht₃, hr₂, hresp⟩ := unit71_bond_response (Cp := Cp) hin.critical hA hC hret
  obtain ⟨δ₀, t₄, R₁, C₂, hb⟩ := exists_responseBounds hin
  obtain ⟨Cg, hCg, hgrow⟩ := critWeight_growth hin.bond hb
  obtain ⟨t₅, α, ht₅, hα, hloss⟩ := hunit.loss δ hδ0 hδ₁
  have hlarge := (hunit.tendsto δ hδ0 hδ₁).eventually (eventually_ge_atTop (2000 * (r₁ + r₂) + 2000))
  obtain ⟨t₆, ht₆, hlarge'⟩ : ∃ t₆ > 0, ∀ t, 0 < t → t < t₆ →
      2000 * (r₁ + r₂) + 2000 ≤ firstLoss (criticalCoupling - t) δ := by
    obtain ⟨u, hu, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hlarge
    exact ⟨u, hu, fun t h1 h2 => h ⟨h1, h2⟩⟩
  set ϑ := 1 - (2 : ℝ) ^ (-((81 : ℕ) : ℝ)⁻¹) with hϑ
  have hϑ0 : 0 < ϑ := by
    have : (2 : ℝ) ^ (-((81 : ℕ) : ℝ)⁻¹) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    linarith
  set B := 2 * D * (Cg * (4000 : ℝ) ^ (201 / 100 : ℝ)) / (α * ϑ) with hB
  have hB0 : 0 < B := by positivity
  refine ⟨min (min t₂ t₃) (min t₅ t₆), g₁ ^ 81 + B ^ 81, by positivity, by positivity,
    fun t ht0 ht => ?_⟩
  have ht2 : t < t₂ := ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht3 : t < t₃ := ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ht5 : t < t₅ := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht6 : t < t₆ := ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hns, hN1, hαN, -⟩ := hloss t ht0 ht5.le
  set N := firstLoss (criticalCoupling - t) δ with hN
  have hNbig := hlarge' t ht0 ht6
  rw [← hN] at hNbig
  set r := N / 2000 with hr
  have hrN : 2000 * r ≤ N := Nat.mul_div_le N 2000
  have hrr : r₁ + r₂ ≤ r := by omega
  have hNr : N ≤ 4000 * r := by omega
  have hr1 : 1 ≤ r := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  have hU := unit71_cubeSum_pos hr1
  have hUN : cubeSum r ≤ cubeSum N := unit71_cubeSum_mono hr1 (by omega)
  have hUN0 := hU.trans_le hUN
  -- the window is stable
  have hstable : IsStableThrough (criticalCoupling - t) δ₂ (1000 * r) :=
    ((unit_firstLoss_spec ⟨N, hns⟩).2.2 _ (by rw [← hN]; omega)).mono_tolerance hδ₂
  set b₁ := criticalCoupling - t with hb₁
  set b₂ := criticalCoupling - t / 2 with hb₂
  have hb₁0 : 0 ≤ b₁ := by linarith
  by_cases hcase : thermalChi b₁ ≤ g₁ ^ 81 * cubeSum r
  · calc thermalChi b₁ ≤ g₁ ^ 81 * cubeSum r := hcase
      _ ≤ g₁ ^ 81 * cubeSum N := by gcongr
      _ ≤ _ := by
          have : 0 ≤ B ^ 81 * cubeSum N := by positivity
          linarith
  push Not at hcase
  have hinc := unit71_excess_increment (b₁ := b₁) (b₂ := b₂) hcit.finite hr1 hD hg₁ hb₁0
    (by rw [hb₂]; linarith) hcase.le fun b g h1 h2 h3 h4 =>
      hresp t b ht0 ht3 h1 (by rw [hb₂] at h2; linarith) r (by omega) hrN
        (hsetup' t b ht0 ht2 h1 (by rw [hb₂] at h2; linarith) r (by omega) hstable) g h3 h4
  have hW : t * critWeight N ≤ Cg * (4000 : ℝ) ^ (201 / 100 : ℝ) * (t * critWeight r) := by
    have h1 := (hgrow r N (by exact_mod_cast hr1) (by exact_mod_cast (show r ≤ N by omega))).2
    have h2 : ((N : ℝ) / r) ^ (201 / 100 : ℝ) ≤ (4000 : ℝ) ^ (201 / 100 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      rw [div_le_iff₀ hr0]
      exact_mod_cast hNr
    have h3 : 0 ≤ critWeight r := critWeight_nonneg hb hr0.le
    calc t * critWeight N ≤ t * (Cg * ((N : ℝ) / r) ^ (201 / 100 : ℝ) * critWeight r) := by gcongr
      _ ≤ t * (Cg * (4000 : ℝ) ^ (201 / 100 : ℝ) * critWeight r) := by gcongr
      _ = _ := by ring
  have hWr : 0 < critWeight r := critWeight_pos hb hr0
  set y := thermalChi b₁ / cubeSum r with hy
  have hy0 : 0 < y := by
    have h1 : 0 < g₁ ^ 81 * cubeSum r := by positivity
    exact div_pos (h1.trans hcase) hU
  have hend := unit71_bounded_of_increment (y := fun b => thermalChi b / cubeSum r) (a := b₁) (b := b₂)
    (c := critWeight r / D) (q := ((81 : ℕ) : ℝ)⁻¹) (by rw [hb₁, hb₂]; linarith) (by positivity)
    (by positivity) hy0 hinc
  rw [show b₂ - b₁ = t / 2 by rw [hb₁, hb₂]; ring, ← hϑ, ← hy] at hend
  set g := y ^ (((81 : ℕ) : ℝ)⁻¹) with hg
  have hg0 : 0 < g := Real.rpow_pos_of_pos hy0 _
  have hgy : g ^ 81 = y := Real.rpow_inv_natCast_pow hy0.le (by norm_num)
  have hgB : g ≤ B := by
    have h1 : t * critWeight r * ϑ * g ≤ 2 * D := by
      have h2 : critWeight r / D * (t / 2) * ϑ * g = t * critWeight r * ϑ * g / (2 * D) := by
        field_simp
      rw [h2, div_le_one (by positivity)] at hend
      exact hend
    rw [hB, le_div_iff₀ (by positivity)]
    calc g * (α * ϑ) ≤ g * (t * critWeight N * ϑ) := by gcongr
      _ ≤ g * (Cg * (4000 : ℝ) ^ (201 / 100 : ℝ) * (t * critWeight r) * ϑ) := by gcongr
      _ = Cg * (4000 : ℝ) ^ (201 / 100 : ℝ) * (t * critWeight r * ϑ * g) := by ring
      _ ≤ Cg * (4000 : ℝ) ^ (201 / 100 : ℝ) * (2 * D) := by gcongr
      _ = _ := by ring
  have hχ : thermalChi b₁ = y * cubeSum r := (div_mul_cancel₀ _ hU.ne').symm
  calc thermalChi b₁ = g ^ 81 * cubeSum r := by rw [hgy, ← hχ]
    _ ≤ B ^ 81 * cubeSum N := by gcongr
    _ ≤ _ := by
        have : 0 ≤ g₁ ^ 81 * cubeSum N := by positivity
        linarith

end IsingMag
