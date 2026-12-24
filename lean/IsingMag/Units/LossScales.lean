-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.Lengths
public import IsingMag.Lattice.Objects
public import IsingMag.Lattice.Steps

/-!
# The susceptibility and both correlation lengths in units of the first loss

* `UnitsAt β c C N`: at the coupling `β` the susceptibility is comparable to `U_N`, both correlation lengths are
  comparable to `N`, and the pair function is at most `C A_N exp (- c |x| / N)` for `|x| ≥ C N`.
* `LossScales`: for every small tolerance this holds with the first loss `N` for all `β` close to `β_c`.
* `units_of_return`: it follows from the printed results on the model and the return to a bond.
* `lengthScales_of_units`: it implies the statement `LengthScales` of the theorem.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

/-- The susceptibility, the two correlation lengths and the tail in units of `N`. -/
structure UnitsAt (β c C : ℝ) (N : ℕ) : Prop where
  summable : Summable (thermalPair β)
  chi_ge : c * cubeSum N ≤ thermalChi β
  chi_le : thermalChi β ≤ C * cubeSum N
  mass_tendsto : Tendsto (fun n : ℕ => -Real.log (thermalPair β (axisPoint n)) / n) atTop
    (𝓝 (thermalMass β))
  mass_pos : 0 < thermalMass β
  mass_ge : c * N ≤ 1 / thermalMass β
  mass_le : 1 / thermalMass β ≤ C * N
  moment_summable : Summable fun x : Site => ‖scaled 1 x‖ ^ 2 * thermalPair β x
  length_ge : c * N ≤ thermalLength β
  length_le : thermalLength β ≤ C * N
  tail : ∀ x : Site, C * N ≤ ‖x‖ →
    thermalPair β x ≤ C * cubeAverage criticalCorr N * Real.exp (-(c * ‖x‖ / N))

/-- For every small tolerance `δ` and all small `t > 0` the first loss `N` at `β_c - t` exists, and at `β_c - t`
the susceptibility is comparable to `U_N` and both correlation lengths are comparable to `N`. -/
def LossScales : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ t₀ c C : ℝ, 0 < t₀ ∧ 0 < c ∧ 0 < C ∧
    ∀ t : ℝ, 0 < t → t < t₀ → t < criticalCoupling ∧
      ¬ IsStableThrough (criticalCoupling - t) δ (firstLoss (criticalCoupling - t) δ) ∧
      UnitsAt (criticalCoupling - t) c C (firstLoss (criticalCoupling - t) δ)

theorem lengthScales_of_units (h : LossScales) : LengthScales := by
  obtain ⟨δ₀, hδ₀, h⟩ := h
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' => ?_⟩
  obtain ⟨t₀, c, C, ht₀, hc, hC, h⟩ := h δ hδ hδ'
  refine ⟨criticalCoupling - t₀, c, C, by linarith, hc, hC, fun β h1 h2 => ?_⟩
  obtain ⟨-, h3, h4⟩ := h (criticalCoupling - β) (by linarith) (by linarith)
  rw [sub_sub_cancel] at h3 h4
  exact ⟨⟨_, h3⟩, ⟨h4.summable, h4.chi_ge, h4.chi_le⟩, ⟨h4.mass_tendsto, h4.mass_pos, h4.mass_ge, h4.mass_le⟩,
    h4.moment_summable, h4.length_ge, h4.length_le⟩

/-- The units from a decay setup. -/
theorem DecaySetup.units {β ε K c₀ C₀ b D : ℝ} {N : ℕ} (h : DecaySetup β ε K c₀ C₀ b N) (hc₀ : 0 < c₀)
    (hC₀ : 0 < C₀) (hD0 : 0 < D)
    (hD : Summable (fun z : Site => decay (scaled N z)) ∧ ∑' z : Site, decay (scaled N z) ≤ D * (N : ℝ) ^ 3)
    {c C : ℝ} (h1 : c ≤ 1 / c₀) (h2 : C₀ ≤ C) (h3 : c ≤ 1 / (8 * Real.log (8 * K ^ 3))) (h4 : 1 / b ≤ C)
    (h5 : c ≤ √(1 / (6 * (3888 * K ^ 3 * C₀)))) (h6 : √(DecaySetup.momentConst K c₀ b D / 6) ≤ C)
    (h7 : 3 ≤ C) (h8 : K ^ 2 * Real.exp (4 * b) ≤ C) (h9 : c ≤ b) : UnitsAt β c C N := by
  have hN := h.size_pos
  have hb := h.rate_pos
  have hK := h.avg.one_le
  have hN1 : 1 ≤ N := by have := h.large; omega
  have hU := unit71_cubeSum_pos hN1
  have hA := unit71_avg_pos hN1
  obtain ⟨hlim, hmass⟩ := h.mass
  have hmass' := h.mass_le
  have hm0 : 0 < thermalMass β := lt_of_lt_of_le (div_pos hb hN) hmass
  have hlog : 0 < Real.log (8 * K ^ 3) := Real.log_pos (by
    have : 1 ≤ K ^ 3 := one_le_pow₀ hK
    linarith)
  obtain ⟨hsum, hlow, hup⟩ := h.length_bounds hC₀ hD0 hD
  refine
    { summable := h.summable
      chi_ge := ?_
      chi_le := h.chi_le.trans (mul_le_mul_of_nonneg_right h2 hU.le)
      mass_tendsto := hlim
      mass_pos := hm0
      mass_ge := ?_
      mass_le := ?_
      moment_summable := hsum
      length_ge := (mul_le_mul_of_nonneg_right h5 hN.le).trans hlow
      length_le := hup.trans (mul_le_mul_of_nonneg_right h6 hN.le)
      tail := fun x hx => ?_ }
  · refine (mul_le_mul_of_nonneg_right h1 hU.le).trans ?_
    rw [one_div, inv_mul_le_iff₀ hc₀]
    exact h.chi_ge
  · refine (mul_le_mul_of_nonneg_right h3 hN.le).trans ?_
    rw [le_div_iff₀ hm0]
    calc 1 / (8 * Real.log (8 * K ^ 3)) * N * thermalMass β
        ≤ 1 / (8 * Real.log (8 * K ^ 3)) * N * (8 * Real.log (8 * K ^ 3) / N) := by gcongr
      _ = 1 := by field_simp
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h4 hN.le)
    rw [div_le_iff₀ hm0]
    calc (1 : ℝ) = 1 / b * N * (b / N) := by field_simp
      _ ≤ _ := by gcongr
  · have h10 : 3 * (N : ℝ) ≤ ‖x‖ := (mul_le_mul_of_nonneg_right h7 hN.le).trans hx
    refine (h.tail h10).trans ?_
    have h11 : Real.exp (-(b * ‖x‖ / N)) ≤ Real.exp (-(c * ‖x‖ / N)) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      gcongr
    have hC : 0 ≤ C := by linarith
    gcongr

/-- **The susceptibility and both correlation lengths in units of the first loss.** -/
theorem units_of_return {Δ E : ℝ} (hin : ThermalInputs Δ E) (hcit : SubcriticalInputs)
    (hret : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → ReturnToBond δ) : LossScales := by
  obtain ⟨δ₁, hδ₁, hret⟩ := hret
  obtain ⟨δ₂, t₂, C₂, hunit⟩ := exists_unitBounds hin
  obtain ⟨Cm, Cp, δ₃, t₃, r₃, hCm, hδ₃, ht₃, ht₃c, hr₃, hsetup⟩ :=
    unit71_exists_setup hin.critical hin.odds hcit
  obtain ⟨Ct, ct, δ₄, β₄, r₄, hct, hδ₄, hβ₄, htail⟩ := hcit.tail
  obtain ⟨ε, K, hA⟩ := exists_avgBounds criticalCoupling_nonneg hin.critical.pair hin.critical.ratio
  have hK := hA.one_le
  have hpos := criticalCoupling_pos hin.critical
  refine ⟨min (min δ₁ δ₂) (min (min δ₃ δ₄) (1 / (2 * K))),
    lt_min (lt_min hδ₁ hunit.delta_pos) (lt_min (lt_min hδ₃ hδ₄) (by positivity)), fun δ hδ hδle => ?_⟩
  have hd1 : δ ≤ δ₁ := hδle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hd2 : δ ≤ δ₂ := hδle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hd3 : δ ≤ δ₃ := hδle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hd4 : δ ≤ δ₄ := hδle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hdK : 2 * K * δ ≤ 1 := by
    have h1 := hδle.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨t₅, C₀, ht₅, hC₀, hupper⟩ := unit71_exists_chi_upper hin hcit hunit hδ hd2
    ⟨Cm, Cp, δ₃, t₃, r₃, hCm, hd3, ht₃, ht₃c, hr₃, hsetup⟩ (hret δ hδ hd1)
  obtain ⟨t₆, α, ht₆, hα, hloss⟩ := hunit.loss δ hδ hd2
  obtain ⟨M, hM⟩ := exists_nat_ge (8 * K)
  have hlarge := (hunit.tendsto δ hδ hd2).eventually (eventually_ge_atTop (2000 * r₄ + 2000 + M))
  obtain ⟨t₇, ht₇, hlarge'⟩ : ∃ t₇ > 0, ∀ t, 0 < t → t < t₇ →
      2000 * r₄ + 2000 + M ≤ firstLoss (criticalCoupling - t) δ := by
    obtain ⟨u, hu, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hlarge
    exact ⟨u, hu, fun t h1 h2 => h ⟨h1, h2⟩⟩
  obtain ⟨D, hD0, hD⟩ := exists_tsum_decay_le
  -- the rate of the decay on the scale `N`
  set H := max 1 (C₀ * (64000000000 * K)) with hH
  have hH1 : 1 ≤ H := le_max_left _ _
  set b := ct / H with hb
  have hb0 : 0 < b := by positivity
  have hlog : 0 < Real.log (8 * K ^ 3) := Real.log_pos (by
    have : 1 ≤ K ^ 3 := one_le_pow₀ hK
    linarith)
  set c := min (min (1 / (16 * K)) (1 / (8 * Real.log (8 * K ^ 3))))
    (min (√(1 / (6 * (3888 * K ^ 3 * C₀)))) b) with hc
  have hc0 : 0 < c := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (Real.sqrt_pos.mpr (by positivity)) hb0)
  set C := max (max C₀ (1 / b)) (max (√(DecaySetup.momentConst K (16 * K) b D / 6))
    (max 3 (K ^ 2 * Real.exp (4 * b)))) with hC
  have hC0 : 0 < C := lt_of_lt_of_le hC₀ ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨min (min t₅ t₆) (min t₇ (min criticalCoupling (criticalCoupling - β₄))), c, C,
    lt_min (lt_min ht₅ ht₆) (lt_min ht₇ (lt_min hpos (by linarith))), hc0, hC0, fun t ht0 ht => ?_⟩
  have ht5 : t < t₅ := ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht6 : t < t₆ := ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ht7 : t < t₇ := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htc : t < criticalCoupling :=
    ht.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht4 : t < criticalCoupling - β₄ :=
    ht.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hns, -, -, -⟩ := hloss t ht0 ht6.le
  have hχup := hupper t ht0 ht5
  have hNbig := hlarge' t ht0 ht7
  set β := criticalCoupling - t with hβ
  set N := firstLoss β δ with hN
  refine ⟨htc, hns, ?_⟩
  have hβ0 : 0 < β := by rw [hβ]; linarith
  have hβc : β < criticalCoupling := by rw [hβ]; linarith
  have hs := hcit.finite β hβ0.le hβc
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hbelow : ∀ m, m < N → IsStableThrough β δ m := (unit_firstLoss_spec ⟨N, hns⟩).2.2
  -- the decay on the scale `N`
  set r := N / 2000 with hr
  have hr1 : 1 ≤ r := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  have hrN : (r : ℝ) ≤ N := by exact_mod_cast (show r ≤ N by omega)
  have hdec := htail β (by linarith) hβc r (by omega) ((hbelow _ (by omega)).mono_tolerance hd4)
  have hUr := unit71_cubeSum_pos hr1
  have hexcess : max 1 (thermalChi β / cubeSum r) ≤ H := by
    refine max_le_max le_rfl ?_
    rw [div_le_iff₀ hUr]
    have h1 : cubeSum N ≤ 64000000000 * K * cubeSum r := by
      refine (unit71_cubeSum_mono (by omega) (show N ≤ 4000 * r by omega)).trans
        ((unit71_cubeSum_mul_le hA hr1 (l := 4000) (by norm_num)).trans (le_of_eq ?_))
      norm_num
    calc thermalChi β ≤ C₀ * cubeSum N := hχup
      _ ≤ C₀ * (64000000000 * K * cubeSum r) := by gcongr
      _ = _ := by ring
  have hdecay : ∃ a : ℝ, 0 < a ∧ ∀ z : Site, thermalPair β z ≤ a * Real.exp (-(b * ‖z‖ / N)) := by
    refine ⟨max Ct 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun z => (hdec z).trans ?_⟩
    have hden : (r : ℝ) * max 1 (thermalChi β / cubeSum r) ≤ N * H := by gcongr
    have hden0 : 0 < (r : ℝ) * max 1 (thermalChi β / cubeSum r) :=
      mul_pos hr0 (lt_of_lt_of_le one_pos (le_max_left _ _))
    have h1 : b * ‖z‖ / N ≤ ct * ‖z‖ / (r * max 1 (thermalChi β / cubeSum r)) := by
      calc b * ‖z‖ / N = ct * ‖z‖ / (N * H) := by rw [hb]; field_simp
        _ ≤ _ := by gcongr
    calc Ct * Real.exp (-(ct * ‖z‖ / (r * max 1 (thermalChi β / cubeSum r))))
        ≤ max Ct 1 * Real.exp (-(ct * ‖z‖ / (r * max 1 (thermalChi β / cubeSum r)))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h1))
          (zero_le_one.trans (le_max_right _ _))
  have hset : DecaySetup β ε K (16 * K) C₀ b N :=
    { avg := hA
      pos := hβ0
      le := hβc.le
      plus := gap_tendsto_plusMean hin.critical hβ0.le hβc.le
      summable := hs
      large := by omega
      large' := hM.trans (by exact_mod_cast (show M ≤ N by omega))
      half := fun x hx => by
        obtain ⟨n, hn⟩ := exists_norm_eq x
        rw [hn] at hx
        have hnN : n < N := by exact_mod_cast hx
        exact unit71_critical_le_two_mul hA hβ0.le hdK (hbelow n hnN) hn.le
      chi_ge := unit71_cubeSum_le_chi hA hβ0.le hs hdK (by omega) (hbelow _ (by omega))
      chi_le := hχup
      rate_pos := hb0
      rapid := hdecay }
  have hDN : Summable (fun z : Site => decay (scaled N z)) ∧
      ∑' z : Site, decay (scaled N z) ≤ D * (N : ℝ) ^ 3 := by
    have h1 := hD (N : ℝ) (by exact_mod_cast (show 1 ≤ N by omega)) 0
    simpa only [sub_zero] using h1
  exact hset.units (by positivity) hC₀ hD0 hDN
    ((min_le_left _ _).trans (min_le_left _ _)) ((le_max_left _ _).trans (le_max_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _)) ((le_max_right _ _).trans (le_max_left _ _))
    ((min_le_right _ _).trans (min_le_left _ _)) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    ((min_le_right _ _).trans (min_le_right _ _))

/-- Theorem 7.1 from the printed results and the return to a bond. -/
theorem lengthScales_of_return {Δ E : ℝ} (hin : ThermalInputs Δ E) (hcit : SubcriticalInputs)
    (hret : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → ReturnToBond δ) : LengthScales :=
  lengthScales_of_units (units_of_return hin hcit hret)

end IsingMag
