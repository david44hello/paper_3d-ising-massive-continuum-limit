-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.PairLower
public import IsingMag.Units.ResponseLower

/-!
# The response of a bond

Let `χ = g⁸¹ U_r`.  Under the return to a bond the response of a bond is at least a multiple of
`χ² (d_r / A_r) / g⁸⁰` for `g` large.  If `r ≤ g²`, this follows from the response of a pair at distance `r`,
which is at most `r²` times the one of a bond.  If `r > g²`, the norm of the response functional grows by at most
a power of `g` between the radii `r / (C g)` and `r / C`.  So at one radius `ρ` between them it grows by at
most a fixed factor from `ρ` to `64 ρ`, and there the return to a bond applies.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {β : ℝ}

theorem unit71_rpow_le_sq {x : ℝ} (hx : 1 ≤ x) : x ^ (3 / 2 : ℝ) ≤ x ^ 2 := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

theorem unit71_avg_growth {ε K : ℝ} (hA : AvgBounds criticalCoupling ε K) {u r : ℕ} (hu : 1 ≤ u)
    (hur : u ≤ r) : cubeAverage criticalCorr u ≤ K * ((r : ℝ) / u) ^ 2 * cubeAverage criticalCorr r := by
  have hu0 : (0 : ℝ) < u := by exact_mod_cast hu
  have h1 : (1 : ℝ) ≤ r / u := (one_le_div hu0).mpr (by exact_mod_cast hur)
  have hK := hA.one_le
  have hAr := unit71_avg_pos (hu.trans hur)
  have h2 := unit71_rpow_le_sq h1
  have h3 : cubeAverage criticalCorr u
      ≤ K * ((r : ℝ) / u) ^ (3 / 2 : ℝ) * cubeAverage criticalCorr r := hA.growth u r hu hur
  exact h3.trans (by gcongr)

theorem unit71_avg_one_le {ε K : ℝ} (hA : AvgBounds criticalCoupling ε K) {r : ℕ} (hr : 1 ≤ r) :
    1 ≤ K * (r : ℝ) ^ 2 * cubeAverage criticalCorr r := by
  have h1 := unit71_avg_growth hA (le_refl 1) hr
  have h2 : 1 ≤ cubeAverage criticalCorr 1 := by
    have h3 := one_le_chi criticalCoupling_nonneg 1
    rw [chi_eq criticalCoupling le_rfl, Nat.cast_one, one_pow, one_mul] at h3
    exact h3
  simpa using h2.trans h1

/-- The bound when the scale is at most a power of the excess. -/
theorem unit71_bond_small {Δ ε K C Cp : ℝ} (hin : CriticalInputs Δ) (hA : AvgBounds criticalCoupling ε K)
    {r : ℕ} (hr : 64 ≤ r) (h : ResponseSetup β C Cp r) {g : ℝ} (hg : 1 ≤ g)
    (hU : g ^ 81 * cubeSum r = thermalChi β) (hrg : (r : ℝ) ≤ g ^ 2) :
    critNorm r / cubeAverage criticalCorr r * thermalChi β ^ 2
      ≤ K * (4 * multipleConst Cp ^ 2) * (g ^ 80 * pairResponse β (axisPoint 1)) := by
  have hr1 : 1 ≤ r := h.one_le
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  have hAr := unit71_avg_pos hr1
  have hK := hA.one_le
  set k := pairResponse β (axisPoint 1) with hk
  have hk0 : 0 ≤ k := unit71_response_nonneg h.nonneg _
  have h1 := unit71_pair_lower hin (r' := r) h.nonneg h.le h.summable hr (by omega) h.pin
    (h := g ^ 9) (one_le_pow₀ hg) (by rw [show (g ^ 9) ^ 9 = g ^ 81 by ring]; exact hU)
  have h2 : pairResponse β (axisPoint r) ≤ (r : ℝ) ^ 2 * k := by
    have h3 := unit71_response_nsmul h.nonneg h.summable r (axisPoint 1)
    rwa [unit71_axisPoint_nsmul, mul_one] at h3
  have h4 : critNorm r / cubeAverage criticalCorr r ≤ K * (r : ℝ) ^ 2 := by
    rw [div_le_iff₀ hAr]
    exact (critNorm_le_one _).trans (unit71_avg_one_le hA hr1)
  have h5 : (r : ℝ) ^ 4 ≤ g ^ 8 := by
    calc (r : ℝ) ^ 4 ≤ (g ^ 2) ^ 4 := by gcongr
      _ = g ^ 8 := by ring
  calc critNorm r / cubeAverage criticalCorr r * thermalChi β ^ 2
      ≤ (K * (r : ℝ) ^ 2) * (4 * multipleConst Cp ^ 2 * ((g ^ 9) ^ 8 * ((r : ℝ) ^ 2 * k))) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = K * (4 * multipleConst Cp ^ 2) * ((r : ℝ) ^ 4 * g ^ 72 * k) := by ring
    _ ≤ K * (4 * multipleConst Cp ^ 2) * (g ^ 8 * g ^ 72 * k) := by gcongr
    _ = _ := by ring

/-- The constant in the lower bound of the norm at a small radius. -/
noncomputable def bottomConst (K Cp M : ℝ) : ℝ :=
  4 * M ^ 2 * K * (216 * K * (4 * multipleConst Cp ^ 2 * (4 * M) ^ 2))

/-- The norm at a small radius from below: `s` is comparable to `r / g`. -/
theorem unit71_bottom {Δ ε K C Cp M : ℝ} (hin : CriticalInputs Δ) (hA : AvgBounds criticalCoupling ε K)
    {r s : ℕ} (hr : 64 ≤ r) (h : ResponseSetup β C Cp r) (hs1 : 1 ≤ s) (hsr : 8 * s ≤ r) {g : ℝ} (hg : 1 ≤ g)
    (hU : g ^ 81 * cubeSum r = thermalChi β) (hM : 1 ≤ M) (hsg : (r : ℝ) ≤ 4 * M * g * s)
    (hgbig : 2 * (1062882 * K) * (4 * multipleConst Cp ^ 2 * (4 * M) ^ 2) ≤ g) :
    thermalChi β ^ 2 ≤ bottomConst K Cp M * g ^ 76
      * (cubeAverage criticalCorr r * responseNorm β r (2 * s)) := by
  have hr1 : 1 ≤ r := h.one_le
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hK := hA.one_le
  have hg0 : 0 < g := by linarith
  set χ := thermalChi β with hχ
  have hχ1 : 1 ≤ χ := unit71_one_le_chi h.nonneg h.summable
  have hUp : 0 ≤ cubeSum r := unit71_cubeSum_nonneg r
  set n := responseNorm β r (2 * s) with hn
  have hn0 : 0 ≤ n := unit71_norm_nonneg β r _
  have hAr := unit71_avg_pos hr1
  have hAs := unit71_avg_pos (show 1 ≤ 2 * s by omega)
  set k := pairResponse β (axisPoint s) with hk
  have hk0 : 0 ≤ k := unit71_response_nonneg h.nonneg _
  set Λ := 4 * multipleConst Cp ^ 2 with hΛ
  have hΛ0 : 0 < Λ := by
    have := unit71_one_le_multipleConst Cp
    positivity
  -- from the distance `s` to a distance comparable to `r`
  set l := r / s with hl
  have hls : l * s ≤ r := Nat.div_mul_le_self r s
  have hls2 : r ≤ 2 * (l * s) := by
    have h1 : r < s * (l + 1) := Nat.lt_mul_div_succ r (by omega)
    have h2 : s * (l + 1) = l * s + s := by ring
    omega
  have h1 := unit71_pair_lower hin (r' := l * s) h.nonneg h.le h.summable hr hls2 h.pin
    (h := g ^ 9) (one_le_pow₀ hg) (by rw [show (g ^ 9) ^ 9 = g ^ 81 by ring]; exact hU)
  have hlg : (l : ℝ) ≤ 4 * M * g := by
    have h2 : (l : ℝ) * s ≤ r := by exact_mod_cast hls
    exact le_of_mul_le_mul_right (h2.trans hsg) hs0
  have h3 : pairResponse β (axisPoint (l * s)) ≤ (4 * M * g) ^ 2 * k := by
    have h4 := unit71_response_nsmul h.nonneg h.summable l (axisPoint s)
    rw [unit71_axisPoint_nsmul] at h4
    exact h4.trans (by gcongr)
  have h5 : χ ^ 2 ≤ Λ * (4 * M) ^ 2 * g ^ 74 * k := by
    calc χ ^ 2 ≤ Λ * ((g ^ 9) ^ 8 * pairResponse β (axisPoint (l * s))) := h1
      _ ≤ Λ * ((g ^ 9) ^ 8 * ((4 * M * g) ^ 2 * k)) := by gcongr
      _ = _ := by ring
  -- the near pairs are negligible
  have h6 := unit71_norm_ge hA h hs1 hsr
  have h7 : 1062882 * K * χ * cubeSum r ≤ k / 2 := by
    have h8 : g ^ 74 * (g ^ 7 * (χ * cubeSum r)) = χ ^ 2 := by
      calc g ^ 74 * (g ^ 7 * (χ * cubeSum r)) = χ * (g ^ 81 * cubeSum r) := by ring
        _ = χ ^ 2 := by rw [hU]; ring
    have h9 : g ^ 7 * (χ * cubeSum r) ≤ Λ * (4 * M) ^ 2 * k := by
      have h10 : g ^ 74 * (g ^ 7 * (χ * cubeSum r)) ≤ g ^ 74 * (Λ * (4 * M) ^ 2 * k) := by
        rw [h8]; linarith
      exact le_of_mul_le_mul_left h10 (by positivity)
    have h11 : 2 * (1062882 * K) * (Λ * (4 * M) ^ 2) * (χ * cubeSum r) ≤ Λ * (4 * M) ^ 2 * k := by
      refine le_trans ?_ h9
      have h12 : g ≤ g ^ 7 := le_self_pow₀ hg (by norm_num)
      have h13 : 0 ≤ χ * cubeSum r := by positivity
      exact mul_le_mul_of_nonneg_right (hgbig.trans h12) h13
    have h14 : 0 < Λ * (4 * M) ^ 2 := by positivity
    have h15 : Λ * (4 * M) ^ 2 * (2 * (1062882 * K * χ * cubeSum r)) ≤ Λ * (4 * M) ^ 2 * k := by linarith
    linarith [le_of_mul_le_mul_left h15 h14]
  have h8 : k ≤ 216 * K * cubeAverage criticalCorr (2 * s) * n := by linarith
  -- the average at the small radius
  have h9 : cubeAverage criticalCorr (2 * s) ≤ 4 * M ^ 2 * K * g ^ 2 * cubeAverage criticalCorr r := by
    refine (unit71_avg_growth hA (show 1 ≤ 2 * s by omega) (show 2 * s ≤ r by omega)).trans ?_
    have h10 : (r : ℝ) / ((2 * s : ℕ) : ℝ) ≤ 2 * M * g := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      linarith
    calc K * ((r : ℝ) / ((2 * s : ℕ) : ℝ)) ^ 2 * cubeAverage criticalCorr r
        ≤ K * (2 * M * g) ^ 2 * cubeAverage criticalCorr r := by gcongr
      _ = _ := by ring
  calc χ ^ 2 ≤ Λ * (4 * M) ^ 2 * g ^ 74 * k := h5
    _ ≤ Λ * (4 * M) ^ 2 * g ^ 74
        * (216 * K * (4 * M ^ 2 * K * g ^ 2 * cubeAverage criticalCorr r) * n) := by
        gcongr
        exact h8.trans (by gcongr)
    _ = _ := by rw [bottomConst]; ring

/-- The choice of the scales. -/
theorem unit71_scales {M r : ℕ} (hM : 8 ≤ M) {g : ℝ} (hg : 64 ≤ g) (hrM : (4 * M * (M + 1)) ^ 2 ≤ r)
    (hr : g ^ 2 < r) : ∃ I s : ℕ, 1 ≤ I ∧ g < 64 ^ (I + 1) ∧ M + 1 ≤ s ∧ (r : ℝ) ≤ 4 * M * g * s ∧
      ∀ i ≤ I, M * (64 ^ i * (2 * s)) ≤ r := by
  have hg1 : 1 ≤ g := by linarith
  have hg0 : 0 < g := by linarith
  have hr0 : (0 : ℝ) < r := lt_trans (by positivity) hr
  obtain ⟨I, hI1, hI2⟩ := exists_nat_pow_near hg1 (by norm_num : (1 : ℝ) < 64)
  have hI : 1 ≤ I := by
    by_contra hI0
    have h0 : I = 0 := by omega
    rw [h0] at hI2
    norm_num at hI2
    linarith
  set q := 2 * M * 64 ^ I with hq
  have hq0 : 0 < q := by positivity
  set s := r / q with hs
  have hsq : s * q ≤ r := Nat.div_mul_le_self r q
  have hqr : (q : ℝ) ≤ 2 * M * g := by
    rw [hq]; push_cast
    gcongr
  set N : ℕ := 4 * M * (M + 1) with hN
  have hNg : (N : ℝ) * g ≤ r := by
    have h2 : (N : ℝ) ^ 2 ≤ r := by exact_mod_cast hrM
    refine le_of_sq_le_sq ?_ hr0.le
    calc ((N : ℝ) * g) ^ 2 = (N : ℝ) ^ 2 * g ^ 2 := by ring
      _ ≤ (r : ℝ) * (r : ℝ) := mul_le_mul h2 hr.le (by positivity) hr0.le
      _ = (r : ℝ) ^ 2 := by ring
  have hsbig : M + 1 ≤ s := by
    rw [hs, Nat.le_div_iff_mul_le hq0]
    have h1 : ((M + 1 : ℕ) : ℝ) * q ≤ r := by
      calc ((M + 1 : ℕ) : ℝ) * q ≤ ((M + 1 : ℕ) : ℝ) * (2 * M * g) := by gcongr
        _ ≤ (N : ℝ) * g := by
            rw [hN]
            push_cast
            have h4 : 0 ≤ (M : ℝ) * (M + 1) * g := by positivity
            nlinarith
        _ ≤ r := hNg
    exact_mod_cast h1
  refine ⟨I, s, hI, hI2, hsbig, ?_, fun i hi => ?_⟩
  · have h1 : r < q * (s + 1) := Nat.lt_mul_div_succ r hq0
    have h2 : r ≤ q * (2 * s) := h1.le.trans (Nat.mul_le_mul_left q (by omega))
    have h3 : (r : ℝ) ≤ q * (2 * s) := by exact_mod_cast h2
    refine h3.trans ?_
    have h4 : (0 : ℝ) ≤ 2 * s := by positivity
    have h5 := mul_le_mul_of_nonneg_right hqr h4
    linarith
  · refine le_trans ?_ hsq
    have h1 : 64 ^ i ≤ 64 ^ I := Nat.pow_le_pow_right (by norm_num) hi
    calc M * (64 ^ i * (2 * s)) ≤ M * (64 ^ I * (2 * s)) := by gcongr
      _ = s * q := by rw [hq]; ring

/-- **The response of a bond.** -/
theorem unit71_bond_response {Δ ε K C Cp δ : ℝ} (hin : CriticalInputs Δ)
    (hA : AvgBounds criticalCoupling ε K) (hC : 0 < C) (hret : ReturnToBond δ) :
    ∃ (g₁ D t₁ : ℝ) (r₁ : ℕ), 1 ≤ g₁ ∧ 0 < D ∧ 0 < t₁ ∧ 64 ≤ r₁ ∧ ∀ t β : ℝ, 0 < t → t < t₁ →
      criticalCoupling - t ≤ β → β < criticalCoupling → ∀ r : ℕ, r₁ ≤ r →
        2000 * r ≤ firstLoss (criticalCoupling - t) δ → ResponseSetup β C Cp r → ∀ g : ℝ, g₁ ≤ g →
          g ^ 81 * cubeSum r = thermalChi β →
            critNorm r / cubeAverage criticalCorr r * thermalChi β ^ 2
              ≤ D * (g ^ 80 * pairResponse β (axisPoint 1)) := by
  obtain ⟨M₀, t₀, c, hM₀, ht₀, hc, hret'⟩ := hret (64 ^ 77)
  set M₁ : ℕ := max M₀ 8 with hM₁
  have hM8 : 8 ≤ M₁ := le_max_right _ _
  have hM0 : M₀ ≤ M₁ := le_max_left _ _
  have hK := hA.one_le
  have hΛ1 := unit71_one_le_multipleConst Cp
  have hM1r : (1 : ℝ) ≤ M₁ := by exact_mod_cast (show 1 ≤ M₁ by omega)
  set B := bottomConst K Cp M₁ with hB
  have hB0 : 0 < B := by rw [hB, bottomConst]; positivity
  set a := (C + 1) * Cp ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  set g₀ := 2 * (1062882 * K) * (4 * multipleConst Cp ^ 2 * (4 * (M₁ : ℝ)) ^ 2) with hg₀
  have hg₀0 : 0 < g₀ := by positivity
  refine ⟨64 + g₀ + 64 ^ 77 * (a * B), K * (4 * multipleConst Cp ^ 2) + B / c, t₀,
    max 64 ((4 * M₁ * (M₁ + 1)) ^ 2), ?_, by positivity, ht₀, le_max_left _ _, ?_⟩
  · have : 0 ≤ (64 : ℝ) ^ 77 * (a * B) := by positivity
    linarith
  intro t β ht0 ht hβt hβc r hr hrN h g hg hU
  have hr64 : 64 ≤ r := (le_max_left _ _).trans hr
  have hrM : (4 * M₁ * (M₁ + 1)) ^ 2 ≤ r := (le_max_right _ _).trans hr
  have haB : 0 ≤ (64 : ℝ) ^ 77 * (a * B) := by positivity
  have hg64 : 64 ≤ g := by linarith
  have hgg₀ : g₀ ≤ g := by linarith
  have hgaB : 64 ^ 77 * (a * B) ≤ g := by linarith
  have hg1 : 1 ≤ g := by linarith
  have hg0 : 0 < g := by linarith
  set k := pairResponse β (axisPoint 1) with hk
  have hk0 : 0 ≤ k := unit71_response_nonneg h.nonneg _
  by_cases hcase : (r : ℝ) ≤ g ^ 2
  · refine (unit71_bond_small hin hA hr64 h hg1 hU hcase).trans ?_
    have h1 : 0 ≤ B / c := by positivity
    have h2 : 0 ≤ g ^ 80 * k := by positivity
    nlinarith
  push Not at hcase
  have hr0 : (0 : ℝ) < r := by exact_mod_cast h.one_le
  have hAr := unit71_avg_pos h.one_le
  obtain ⟨I, s, hI, hI2, hsM, hsg, hscale⟩ := unit71_scales hM8 hg64 hrM hcase
  have hs1 : 1 ≤ s := by omega
  have h4scale : ∀ i ≤ I, 4 * (64 ^ i * (2 * s)) ≤ r := fun i hi =>
    (Nat.mul_le_mul_right _ (by omega)).trans (hscale i hi)
  have h8s : 8 * s ≤ r := by
    have h1 := h4scale 0 (Nat.zero_le I)
    simp only [pow_zero, one_mul] at h1
    omega
  -- the norms at the scales
  let n : ℕ → ℝ := fun i => responseNorm β r (64 ^ i * (2 * s))
  have hbottom := unit71_bottom hin hA hr64 h hs1 h8s hg1 hU hM1r hsg hgg₀
  have hn0e : n 0 = responseNorm β r (2 * s) := by simp only [n, pow_zero, one_mul]
  rw [← hn0e, ← hB] at hbottom
  have hχ1 : 1 ≤ thermalChi β := unit71_one_le_chi h.nonneg h.summable
  have hn0 : 0 < n 0 := by
    have h1 : 0 < B * g ^ 76 * (cubeAverage criticalCorr r * n 0) :=
      lt_of_lt_of_le (by positivity) hbottom
    have h2 : 0 ≤ n 0 := unit71_norm_nonneg β r _
    rcases h2.eq_or_lt with h3 | h3
    · rw [← h3, mul_zero, mul_zero] at h1
      exact (lt_irrefl _ h1).elim
    · exact h3
  have hmono : ∀ i ≤ I, n 0 ≤ n i := fun i hi => by
    refine unit71_norm_mono h (Nat.mul_le_mul_right _ ?_) (h4scale i hi)
    exact Nat.pow_le_pow_right (by norm_num) (Nat.zero_le i)
  have htop : n I ≤ (64 ^ 77) ^ I * n 0 := by
    have h1 : n I ≤ a * (thermalChi β ^ 2 / cubeAverage criticalCorr r) := unit71_norm_le h (h4scale I le_rfl)
    have h2 : thermalChi β ^ 2 / cubeAverage criticalCorr r ≤ B * g ^ 76 * n 0 := by
      rw [div_le_iff₀ hAr]
      linarith
    have h3 : a * B * g ^ 76 ≤ (64 ^ 77 : ℝ) ^ I := by
      have h4 : (64 : ℝ) ^ 77 * (a * B * g ^ 76) ≤ (64 : ℝ) ^ 77 * (64 ^ 77 : ℝ) ^ I := by
        calc (64 : ℝ) ^ 77 * (a * B * g ^ 76) = 64 ^ 77 * (a * B) * g ^ 76 := by ring
          _ ≤ g * g ^ 76 := by gcongr
          _ = g ^ 77 := by ring
          _ ≤ (64 ^ (I + 1)) ^ 77 := by gcongr
          _ = (64 : ℝ) ^ 77 * (64 ^ 77 : ℝ) ^ I := by
              rw [← pow_mul, ← pow_mul, ← pow_add]
              congr 1
              ring
      exact le_of_mul_le_mul_left h4 (by positivity)
    calc n I ≤ a * (B * g ^ 76 * n 0) := h1.trans (mul_le_mul_of_nonneg_left h2 ha0)
      _ = a * B * g ^ 76 * n 0 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 hn0.le
  -- a scale without a large growth
  obtain ⟨i, hi, hstep⟩ := exists_small_ratio (n := fun i => n (I - i)) (K := 64 ^ 77) hI
    (fun i _ => hn0.trans_le (hmono _ (Nat.sub_le _ _))) (by positivity) (by simpa using htop)
  set j := I - (i + 1) with hj
  have hj1 : I - i = j + 1 := by omega
  have hjI : j ≤ I := by omega
  have hstep' : responseNorm β r (64 * (64 ^ j * (2 * s))) ≤ 64 ^ 77 * responseNorm β r (64 ^ j * (2 * s)) := by
    have h1 : n (I - i) ≤ 64 ^ 77 * n (I - (i + 1)) := hstep
    rw [hj1, ← hj] at h1
    have h2 : 64 * (64 ^ j * (2 * s)) = 64 ^ (j + 1) * (2 * s) := by ring
    rw [h2]
    exact h1
  have hρ1 : 2 * s ≤ 64 ^ j * (2 * s) := Nat.le_mul_of_pos_left _ (by positivity)
  have hfinal := hret' t β ht0 ht hβt hβc r (64 ^ j * (2 * s)) (by omega)
    ((Nat.mul_le_mul_right _ hM0).trans (hscale j hjI)) hrN hstep'
  have hρr : 64 ^ j * (2 * s) ≤ r := by
    have h1 := h4scale j hjI
    omega
  have hd : critNorm r ≤ critNorm ((64 ^ j * (2 * s) : ℕ) : ℝ) := critNorm_antitone (by exact_mod_cast hρr)
  have hd0 : 0 ≤ critNorm r := predNorm_nonneg _ _ _ _
  have hk1 : c * (critNorm r * n 0) ≤ k := by
    refine le_trans ?_ hfinal
    refine mul_le_mul_of_nonneg_left (mul_le_mul hd (hmono j hjI) hn0.le (hd0.trans hd)) hc.le
  calc critNorm r / cubeAverage criticalCorr r * thermalChi β ^ 2
      ≤ critNorm r / cubeAverage criticalCorr r
          * (B * g ^ 76 * (cubeAverage criticalCorr r * n 0)) := by gcongr
    _ = B / c * g ^ 76 * (c * (critNorm r * n 0)) := by field_simp
    _ ≤ B / c * g ^ 76 * k := by gcongr
    _ ≤ B / c * (g ^ 80 * k) := by
        have h1 : g ^ 76 ≤ g ^ 80 := pow_le_pow_right₀ hg1 (by norm_num)
        rw [mul_assoc]
        gcongr
    _ ≤ _ := by
        have h1 : 0 ≤ K * (4 * multipleConst Cp ^ 2) := by positivity
        have h2 : 0 ≤ g ^ 80 * k := by positivity
        nlinarith

end IsingMag
