-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.ThermalInterfaces

/-!
# From the first loss to the second moment length

Theorem 7.1 compares `χ` and the correlation lengths with the first loss `N` at a small tolerance.
`ThermalUnits.of_firstLoss` turns these bounds, with the tail of the pair function at the scale `N`, into the
form `ThermalUnits` at the scale `ξ`.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingMag

variable {Δ E : ℝ}

/-- The weight of a bond at comparable scales is comparable. -/
theorem mass_critWeight_compare (hin : ThermalInputs Δ E) {a : ℝ} (ha : 1 ≤ a) : ∃ D : ℝ, 0 < D ∧
    ∀ u r : ℝ, 1 ≤ u → 1 ≤ r → u ≤ a * r → critWeight u ≤ D * critWeight r := by
  obtain ⟨δ₀, t₁, R₁, C₁, hb⟩ := exists_responseBounds hin
  obtain ⟨C, hC, h⟩ := critWeight_growth hin.bond hb
  obtain ⟨C', hC', h'⟩ := exists_critWeight_le hin.bond hb
  refine ⟨max C' (C * a ^ (201 / 100 : ℝ)), lt_max_of_lt_left (by linarith), fun u r hu hr hur => ?_⟩
  have hr0 : 0 < r := by linarith
  have hw := critWeight_nonneg hb hr0.le
  rcases le_total u r with hle | hle
  · exact (h' u r hu hle).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)
  · refine (h r u hr hle).2.trans (mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) hw)
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hr0).mpr hur) (by norm_num)

/-- The averages `A_r` at comparable scales are comparable. -/
theorem mass_average_compare (hin : CriticalInputs Δ) {a : ℝ} (ha : 1 ≤ a) : ∃ D : ℝ, 0 < D ∧
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (n : ℝ) ≤ a * m →
      cubeAverage criticalCorr m ≤ D * cubeAverage criticalCorr n := by
  have hβc := criticalCoupling_nonneg
  obtain ⟨ε, K, hA⟩ := exists_avgBounds hβc hin.pair hin.ratio
  have hK : 0 < K := by linarith [hA.one_le]
  refine ⟨K * a ^ (3 / 2 : ℝ), by positivity, fun m n hm hn hnm => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hA0 : 0 ≤ cubeAverage criticalCorr n := (avg_pos hβc hn).le
  have ha1 : 1 ≤ a ^ (3 / 2 : ℝ) := Real.one_le_rpow ha (by norm_num)
  rcases le_total m n with hle | hle
  · refine (hA.growth m n hm hle).trans (mul_le_mul_of_nonneg_right ?_ hA0)
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hm0).mpr hnm) (by norm_num)
  · refine (hA.avg_le hβc hn hle).trans (mul_le_mul_of_nonneg_right ?_ hA0)
    exact le_mul_of_one_le_right hK.le ha1

/-- The bounds of Theorem 7.1 at the scale of the first loss `N` at the tolerance `δ`: `χ` is comparable to
`U_N`, `ξ` to `N`, and beyond the scale `N` the pair function is at most a constant times `A_N` times an
exponential on the scale `N`. -/
def LossUnits (δ : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ β in 𝓝[<] criticalCoupling,
    (c * cubeSum (firstLoss β δ) ≤ thermalChi β ∧ thermalChi β ≤ C * cubeSum (firstLoss β δ)) ∧
    (c * firstLoss β δ ≤ thermalLength β ∧ thermalLength β ≤ C * firstLoss β δ) ∧
    ∀ x : Site, C * firstLoss β δ ≤ ‖x‖ → thermalPair β x
      ≤ C * cubeAverage criticalCorr (firstLoss β δ) * Real.exp (-(c * ‖x‖ / firstLoss β δ))

/-- **From the first loss to the second moment length.** -/
theorem ThermalUnits.of_firstLoss (hin : ThermalInputs Δ E)
    (h : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → LossUnits δ) : ThermalUnits := by
  obtain ⟨δ₀, hδ₀, h⟩ := h
  obtain ⟨δ₁, t₁, D, hUB⟩ := exists_unitBounds hin
  set δ := min δ₀ δ₁ with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ hUB.delta_pos
  obtain ⟨c, C, hc, hC, hev⟩ := h δ hδ0 (min_le_left _ _)
  obtain ⟨t₀, w, ht₀, hw, hloss⟩ := hUB.loss δ hδ0 (min_le_right _ _)
  have ht : Tendsto (fun β : ℝ => criticalCoupling - β) (𝓝[<] criticalCoupling) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun β hβ => sub_pos.mpr hβ⟩
    have h1 : Tendsto (fun β : ℝ => criticalCoupling - β) (𝓝 criticalCoupling)
        (𝓝 (criticalCoupling - criticalCoupling)) := tendsto_const_nhds.sub tendsto_id
    rw [sub_self] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hN : Tendsto (fun β => (firstLoss β δ : ℝ)) (𝓝[<] criticalCoupling) atTop := by
    have h1 := (hUB.tendsto δ hδ0 (min_le_right _ _)).comp ht
    simp only [Function.comp_def, sub_sub_cancel] at h1
    exact tendsto_natCast_atTop_atTop.comp h1
  have hloss' : ∀ᶠ β in 𝓝[<] criticalCoupling, 0 < criticalCoupling - β ∧ 1 ≤ firstLoss β δ ∧
      w ≤ (criticalCoupling - β) * critWeight (firstLoss β δ) ∧
      (criticalCoupling - β) * critWeight (firstLoss β δ) ≤ D := by
    filter_upwards [ht (Ioc_mem_nhdsGT ht₀)] with β hβ
    have h1 := hloss _ hβ.1 hβ.2
    rw [sub_sub_cancel] at h1
    exact ⟨hβ.1, h1.2.1, h1.2.2.1, h1.2.2.2⟩
  have hξ : Tendsto thermalLength (𝓝[<] criticalCoupling) atTop :=
    tendsto_atTop_mono' _ (hev.mono fun β hβ => hβ.2.1.1) (hN.const_mul_atTop hc)
  -- the scales are comparable with the factor `a`
  set a : ℝ := max 1 (max (1 / c) C) with ha
  have ha1 : 1 ≤ a := le_max_left _ _
  have hac : 1 / c ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have haC : C ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨W, hW, hWc⟩ := mass_critWeight_compare hin ha1
  obtain ⟨B, hB, hBc⟩ := mass_average_compare hin.critical (a := 2 * a) (by linarith)
  have hcomp : ∀ᶠ β in 𝓝[<] criticalCoupling, 1 ≤ thermalLength β ∧ 1 ≤ ⌊thermalLength β⌋₊ ∧
      (firstLoss β δ : ℝ) ≤ a * thermalLength β ∧ thermalLength β ≤ a * firstLoss β δ ∧
      cubeAverage criticalCorr (firstLoss β δ) ≤ B * cubeAverage criticalCorr ⌊thermalLength β⌋₊ ∧
      cubeAverage criticalCorr ⌊thermalLength β⌋₊ ≤ B * cubeAverage criticalCorr (firstLoss β δ) := by
    filter_upwards [hev, hloss', hξ.eventually_ge_atTop 1] with β h1 h2 h3
    have hN1 : (1 : ℝ) ≤ firstLoss β δ := by exact_mod_cast h2.2.1
    have hfl : 1 ≤ ⌊thermalLength β⌋₊ := Nat.one_le_floor_iff _ |>.mpr h3
    have hfl1 : (1 : ℝ) ≤ ⌊thermalLength β⌋₊ := by exact_mod_cast hfl
    have e1 : (firstLoss β δ : ℝ) ≤ a * thermalLength β := by
      calc (firstLoss β δ : ℝ) = 1 / c * (c * firstLoss β δ) := by field_simp
        _ ≤ 1 / c * thermalLength β := mul_le_mul_of_nonneg_left h1.2.1.1 (by positivity)
        _ ≤ a * thermalLength β := mul_le_mul_of_nonneg_right hac (by linarith)
    have e2 : thermalLength β ≤ a * firstLoss β δ :=
      h1.2.1.2.trans (mul_le_mul_of_nonneg_right haC (by linarith))
    have e3 : (⌊thermalLength β⌋₊ : ℝ) ≤ thermalLength β := Nat.floor_le (by linarith)
    have e4 : thermalLength β ≤ 2 * ⌊thermalLength β⌋₊ := by
      have := (Nat.lt_floor_add_one (thermalLength β)).le
      linarith
    refine ⟨h3, hfl, e1, e2, hBc _ _ h2.2.1 hfl ?_, hBc _ _ hfl h2.2.1 ?_⟩
    · refine (e3.trans e2).trans ?_
      nlinarith
    · refine e1.trans ?_
      nlinarith
  refine ⟨hξ, ⟨w / W, W * D, by positivity, ?_⟩, ⟨c / (B * a ^ 3), C * (a ^ 3 * B), by positivity, ?_⟩,
    ⟨min 1 (c / a), max (C * a) (C * B), lt_min one_pos (by positivity), lt_max_of_lt_left (by positivity),
      ?_⟩⟩
  · filter_upwards [hloss', hcomp] with β h1 h2
    have hN1 : (1 : ℝ) ≤ firstLoss β δ := by exact_mod_cast h1.2.1
    have e1 := hWc _ _ hN1 h2.1 h2.2.2.1
    have e2 := hWc _ _ h2.1 hN1 h2.2.2.2.1
    constructor
    · rw [div_le_iff₀ hW]
      calc w ≤ (criticalCoupling - β) * critWeight (firstLoss β δ) := h1.2.2.1
        _ ≤ (criticalCoupling - β) * (W * critWeight (thermalLength β)) :=
            mul_le_mul_of_nonneg_left e1 h1.1.le
        _ = _ := by ring
    · calc (criticalCoupling - β) * critWeight (thermalLength β)
          ≤ (criticalCoupling - β) * (W * critWeight (firstLoss β δ)) :=
            mul_le_mul_of_nonneg_left e2 h1.1.le
        _ = W * ((criticalCoupling - β) * critWeight (firstLoss β δ)) := by ring
        _ ≤ W * D := mul_le_mul_of_nonneg_left h1.2.2.2 hW.le
  · filter_upwards [hev, hloss', hcomp] with β h1 h2 h3
    have hN1 : (1 : ℝ) ≤ firstLoss β δ := by exact_mod_cast h2.2.1
    have hξ0 : 0 ≤ thermalLength β := by linarith [h3.1]
    have hA0 : 0 ≤ cubeAverage criticalCorr ⌊thermalLength β⌋₊ := (avg_pos criticalCoupling_nonneg h3.2.1).le
    have hA1 : 0 ≤ cubeAverage criticalCorr (firstLoss β δ) := (avg_pos criticalCoupling_nonneg h2.2.1).le
    obtain ⟨-, -, e1, e2, e3, e4⟩ := h3
    constructor
    · refine le_trans ?_ h1.1.1
      rw [cubeSum, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc c * (thermalLength β ^ 3 * cubeAverage criticalCorr ⌊thermalLength β⌋₊)
          ≤ c * ((a * firstLoss β δ) ^ 3 * (B * cubeAverage criticalCorr (firstLoss β δ))) := by gcongr
        _ = _ := by ring
    · refine h1.1.2.trans ?_
      rw [cubeSum, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      calc (firstLoss β δ : ℝ) ^ 3 * cubeAverage criticalCorr (firstLoss β δ)
          ≤ (a * thermalLength β) ^ 3 * (B * cubeAverage criticalCorr ⌊thermalLength β⌋₊) := by gcongr
        _ = _ := by ring
  · filter_upwards [hev, hloss', hcomp] with β h1 h2 h3 x hx
    have hN0 : (0 : ℝ) < firstLoss β δ := by exact_mod_cast h2.2.1
    have hξ0 : 0 < thermalLength β := by linarith [h3.1]
    have hA0 : 0 ≤ cubeAverage criticalCorr ⌊thermalLength β⌋₊ := (avg_pos criticalCoupling_nonneg h3.2.1).le
    obtain ⟨-, -, e1, e2, e3, e4⟩ := h3
    have hx' : C * firstLoss β δ ≤ ‖x‖ := by
      refine le_trans ?_ hx
      calc C * firstLoss β δ ≤ C * (a * thermalLength β) := by gcongr
        _ = C * a * thermalLength β := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hξ0.le
    refine (h1.2.2 x hx').trans (mul_le_mul ?_ (Real.exp_le_exp.mpr (neg_le_neg ?_)) (Real.exp_pos _).le
      (mul_nonneg (le_max_of_le_left (by positivity)) hA0))
    · calc C * cubeAverage criticalCorr (firstLoss β δ)
          ≤ C * (B * cubeAverage criticalCorr ⌊thermalLength β⌋₊) := by gcongr
        _ = C * B * cubeAverage criticalCorr ⌊thermalLength β⌋₊ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hA0
    · rw [div_le_div_iff₀ hξ0 hN0]
      have h4 : min 1 (c / a) * firstLoss β δ ≤ c * thermalLength β := by
        calc min 1 (c / a) * firstLoss β δ ≤ c / a * (a * thermalLength β) :=
              mul_le_mul (min_le_right _ _) e1 hN0.le (by positivity)
          _ = c * thermalLength β := by field_simp
      nlinarith [norm_nonneg x]

end IsingMag
