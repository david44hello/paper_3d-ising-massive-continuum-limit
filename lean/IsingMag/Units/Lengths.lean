-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.ChiBounds
public import IsingMag.Limit.GapAxis

/-!
# Both correlation lengths in units of `N`

In a `DecaySetup` the susceptibility is comparable to `U_N`, the critical pair function is at most twice the
one at `β` up to the distance `N`, and the pair function decays exponentially on the scale `N`, with an
arbitrary factor in front.
* `unit71_ratio_le`: a log-convex sequence that is bounded by `a ρ^i` has all its ratios at most `ρ`.
* `DecaySetup.tail`: the factor in front is a multiple of `A_N` at distances at least `3 N`.
* `DecaySetup.mass`, `DecaySetup.mass_le`: the inverse exponential length lies between two multiples of `1 / N`.
* `DecaySetup.length_le`, `DecaySetup.length_ge`: the same for the second moment length.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

/-- In a log-convex sequence with an exponential bound all ratios are at most the rate of the bound. -/
theorem unit71_ratio_le {u : ℕ → ℝ} (hpos : ∀ i, 0 < u i) (hconv : ∀ i, u (i + 1) ^ 2 ≤ u i * u (i + 2))
    {a ρ : ℝ} (hρ : 0 < ρ) (h : ∀ᶠ i in atTop, u i ≤ a * ρ ^ i) (i : ℕ) : u (i + 1) ≤ ρ * u i := by
  by_contra hcon
  push Not at hcon
  set q := u (i + 1) / u i with hq
  have hqρ : ρ < q := by rw [hq, lt_div_iff₀ (hpos i)]; exact hcon
  have hq0 : 0 < q := hρ.trans hqρ
  have hstep : ∀ k, q * u (i + k) ≤ u (i + k + 1) := by
    intro k
    induction k with
    | zero => rw [add_zero, hq, div_mul_cancel₀ _ (hpos i).ne']
    | succ k ih =>
      have h1 := hconv (i + k)
      have h2 : u (i + k + 1) * (q * u (i + k)) ≤ u (i + k + 1) * u (i + k + 1) :=
        mul_le_mul_of_nonneg_left ih (hpos _).le
      have h3 : u (i + k) * (q * u (i + k + 1)) ≤ u (i + k) * u (i + k + 2) := by nlinarith
      exact le_of_mul_le_mul_left h3 (hpos _)
  have hgrow : ∀ k, q ^ k * u i ≤ u (i + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc q ^ (k + 1) * u i = q * (q ^ k * u i) := by ring
        _ ≤ q * u (i + k) := mul_le_mul_of_nonneg_left ih hq0.le
        _ ≤ _ := hstep k
  have h1 : Tendsto (fun k : ℕ => (q / ρ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hρ).mpr hqρ)
  have h2 : ∀ᶠ k : ℕ in atTop, u (i + k) ≤ a * ρ ^ (i + k) := by
    have h3 : Tendsto (fun k => i + k) atTop atTop := tendsto_atTop_mono (fun k => Nat.le_add_left k i) tendsto_id
    exact h3.eventually h
  obtain ⟨k, hk1, hk2⟩ := (h2.and (h1.eventually_gt_atTop (a * ρ ^ i / u i))).exists
  rw [div_lt_iff₀ (hpos i), div_pow, div_mul_eq_mul_div, lt_div_iff₀ (pow_pos hρ k)] at hk2
  have h4 := hgrow k
  rw [pow_add] at hk1
  linarith

theorem unit71_ratio_pow_le {u : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (h : ∀ i, u (i + 1) ≤ ρ * u i) (i k : ℕ) :
    u (i + k) ≤ ρ ^ k * u i := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc u (i + (k + 1)) ≤ ρ * u (i + k) := h (i + k)
      _ ≤ ρ * (ρ ^ k * u i) := mul_le_mul_of_nonneg_left ih hρ.le
      _ = _ := by ring

/-- The comparisons from which the lengths are computed. -/
structure DecaySetup (β ε K c₀ C₀ b : ℝ) (N : ℕ) : Prop where
  avg : AvgBounds criticalCoupling ε K
  pos : 0 < β
  le : β ≤ criticalCoupling
  plus : Tendsto (plusMean β) atTop (𝓝 0)
  summable : Summable (thermalPair β)
  large : 64 ≤ N
  large' : 8 * K ≤ N
  half : ∀ x : Site, ‖x‖ < N → criticalCorr 2 ![0, x] ≤ 2 * thermalPair β x
  chi_ge : cubeSum N ≤ c₀ * thermalChi β
  chi_le : thermalChi β ≤ C₀ * cubeSum N
  rate_pos : 0 < b
  rapid : ∃ a : ℝ, 0 < a ∧ ∀ z : Site, thermalPair β z ≤ a * Real.exp (-(b * ‖z‖ / N))

namespace DecaySetup

variable {β ε K c₀ C₀ b : ℝ} {N : ℕ}

theorem pair_eq (h : DecaySetup β ε K c₀ C₀ b N) (x : Site) : pairCov β 0 x = thermalPair β x :=
  gap_pairCov_eq h.pos.le h.le x

theorem axis_pos (h : DecaySetup β ε K c₀ C₀ b N) (j : ℕ) : 0 < thermalPair β (axisPoint j) := by
  rw [← h.pair_eq]
  refine pairCov_axis_pos h.pos h.plus ?_ j
  rw [h.pair_eq, gap_thermalPair_zero h.pos.le]
  exact one_pos

theorem convex (h : DecaySetup β ε K c₀ C₀ b N) (i : ℕ) :
    thermalPair β (axisPoint (2 * (i + 1))) ^ 2
      ≤ thermalPair β (axisPoint (2 * i)) * thermalPair β (axisPoint (2 * (i + 2))) := by
  have h1 := pairCov_axis_sq_le h.pos.le h.plus 0 i
  rwa [h.pair_eq, h.pair_eq, h.pair_eq] at h1

theorem size_pos (h : DecaySetup β ε K c₀ C₀ b N) : (0 : ℝ) < N := by
  have := h.large
  exact_mod_cast (show 0 < N by omega)

/-- **The tail.** -/
theorem tail (h : DecaySetup β ε K c₀ C₀ b N) {x : Site} (hx : 3 * (N : ℝ) ≤ ‖x‖) :
    thermalPair β x ≤ K ^ 2 * Real.exp (4 * b) * cubeAverage criticalCorr N
      * Real.exp (-(b * ‖x‖ / N)) := by
  have hN := h.size_pos
  have hN1 := h.large
  have hb := h.rate_pos
  obtain ⟨a, ha, hdec⟩ := h.rapid
  let u : ℕ → ℝ := fun i => thermalPair β (axisPoint (2 * i))
  set ρ := Real.exp (-(2 * b / N)) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρk : ∀ k : ℕ, ρ ^ k = Real.exp (-(b * (2 * k) / N)) := fun k => by
    rw [hρ, ← Real.exp_nat_mul]
    congr 1
    ring
  have hratio : ∀ i, u (i + 1) ≤ ρ * u i := by
    refine unit71_ratio_le (u := u) (fun i => h.axis_pos _) (fun i => h.convex i) (a := a) hρ0
      (Eventually.of_forall fun i => ?_)
    refine (hdec _).trans (le_of_eq ?_)
    rw [hρk, norm_axisPoint]
    push_cast
    rfl
  -- the site and the axis
  obtain ⟨M, hM⟩ := exists_norm_eq x
  rw [hM] at hx
  have hx' : 3 * N ≤ M := by exact_mod_cast hx
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, n / 2 = N + k := ⟨n / 2 - N, by omega⟩
  have h1 : thermalPair β x ≤ u (n / 2) := by
    have h2 := gap_pair_le_axis h.pos.le h.plus h.le (by omega) hM
    have h3 := gap_axis_antitone h.pos.le h.plus h.le (j := 2 * (n / 2)) (k := n) (by omega) (by omega)
    rw [h.pair_eq, h.pair_eq] at h2
    rw [h.pair_eq, h.pair_eq] at h3
    exact h2.trans h3
  have h4 : u (n / 2) ≤ ρ ^ k * u N := by
    rw [hk]
    exact unit71_ratio_pow_le hρ0 hratio N k
  have hK := h.avg.one_le
  have hA := unit71_avg_pos (show 1 ≤ N by omega)
  have h5 : u N ≤ K ^ 2 * cubeAverage criticalCorr N := by
    refine (gap_thermalPair_le h.pos.le h.le _).trans
      (h.avg.pair_far_le criticalCoupling_nonneg (by omega) ?_)
    rw [norm_axisPoint]
    push_cast
    linarith
  have h6 : ρ ^ k ≤ Real.exp (4 * b) * Real.exp (-(b * ((n + 1 : ℕ) : ℝ) / N)) := by
    rw [hρk, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h7 : ((n + 1 : ℕ) : ℝ) ≤ 2 * k + 2 * N + 2 := by
      have : n + 1 ≤ 2 * k + 2 * N + 2 := by omega
      exact_mod_cast this
    have hN2 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have h8 : b * ((n + 1 : ℕ) : ℝ) / N ≤ 4 * b + b * (2 * k) / N := by
      rw [div_le_iff₀ hN, add_mul, div_mul_cancel₀ _ hN.ne']
      nlinarith
    linarith
  rw [hM]
  calc thermalPair β x ≤ ρ ^ k * u N := h1.trans h4
    _ ≤ (Real.exp (4 * b) * Real.exp (-(b * ((n + 1 : ℕ) : ℝ) / N))) * (K ^ 2 * cubeAverage criticalCorr N) :=
        mul_le_mul h6 h5 (h.axis_pos _).le (by positivity)
    _ = _ := by ring

/-- **The inverse exponential length exists, and is at least a multiple of `1 / N`.** -/
theorem mass (h : DecaySetup β ε K c₀ C₀ b N) :
    Tendsto (fun n : ℕ => -Real.log (thermalPair β (axisPoint n)) / n) atTop (𝓝 (thermalMass β)) ∧
      b / N ≤ thermalMass β := by
  obtain ⟨a, ha, hdec⟩ := h.rapid
  obtain ⟨μ, hμ, hle⟩ := gap_axis_limit h.pos h.plus (by rw [h.pair_eq, gap_thermalPair_zero h.pos.le])
    h.size_pos ha (c := b) fun j => by
      rw [h.pair_eq]
      have h1 := hdec (axisPoint j)
      rwa [norm_axisPoint] at h1
  have h1 : Tendsto (fun n : ℕ => -Real.log (thermalPair β (axisPoint n)) / n) atTop (𝓝 μ) :=
    hμ.congr fun n => by rw [h.pair_eq]
  have h2 : thermalMass β = μ := h1.limUnder_eq
  rw [h2]
  exact ⟨h1, hle⟩

/-- The inverse exponential length is at most a multiple of `1 / N`. -/
theorem mass_le (h : DecaySetup β ε K c₀ C₀ b N) : thermalMass β ≤ 8 * Real.log (8 * K ^ 3) / N := by
  have hN := h.size_pos
  have hN1 := h.large
  have hK := h.avg.one_le
  obtain ⟨hlim, -⟩ := h.mass
  refine le_of_forall_lt fun μ hμ => ?_
  obtain ⟨μ', hμμ', hμ'⟩ := exists_between hμ
  refine hμμ'.trans_le ?_
  -- the pair function decays at least with the rate `μ'`
  have hev : ∀ᶠ n : ℕ in atTop, thermalPair β (axisPoint n) ≤ Real.exp (-(μ' * n)) := by
    filter_upwards [hlim.eventually (lt_mem_nhds hμ'), eventually_ge_atTop 1] with n h1 h2
    have hn : (0 : ℝ) < n := by exact_mod_cast h2
    rw [lt_div_iff₀ hn] at h1
    rw [← Real.log_le_iff_le_exp (h.axis_pos n)]
    linarith
  let u : ℕ → ℝ := fun i => thermalPair β (axisPoint (2 * i))
  set ρ := Real.exp (-(2 * μ')) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hratio : ∀ i, u (i + 1) ≤ ρ * u i := by
    refine unit71_ratio_le (u := u) (fun i => h.axis_pos _) (fun i => h.convex i) (a := 1) hρ0 ?_
    have h2 : Tendsto (fun i : ℕ => 2 * i) atTop atTop :=
      tendsto_atTop_mono (fun i => show i ≤ 2 * i by omega) tendsto_id
    filter_upwards [h2.eventually hev] with i hi
    refine hi.trans (le_of_eq ?_)
    rw [hρ, one_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  set j := N / 8 with hj
  have hj1 : 1 ≤ j := by omega
  have h1 : u (j + j) ≤ ρ ^ j * u j := unit71_ratio_pow_le hρ0 hratio j j
  -- up to the distance `N / 2` the pair function is comparable to the critical one
  have h2 : u j ≤ 8 * K ^ 3 * u (j + j) := by
    have e1 : ‖axisPoint (2 * j)‖ = ((2 * j : ℕ) : ℝ) := norm_axisPoint _
    have e2 : ‖axisPoint (2 * (j + j))‖ = ((2 * (j + j) : ℕ) : ℝ) := norm_axisPoint _
    have h3 : u j ≤ K * cubeAverage criticalCorr (2 * j) :=
      (gap_thermalPair_le h.pos.le h.le _).trans (h.avg.pair_le _ (2 * j) (by omega) e1)
    have h4 : cubeAverage criticalCorr (2 * j) ≤ K * 4 * cubeAverage criticalCorr (2 * (j + j)) := by
      refine (unit71_avg_growth h.avg (show 1 ≤ 2 * j by omega) (show 2 * j ≤ 2 * (j + j) by omega)).trans
        (le_of_eq ?_)
      have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
      have h5 : ((2 * (j + j) : ℕ) : ℝ) / ((2 * j : ℕ) : ℝ) = 2 := by
        push_cast
        field_simp
        norm_num
      rw [h5]
      ring
    have h5 : cubeAverage criticalCorr (2 * (j + j)) ≤ K * (2 * u (j + j)) := by
      have h6 : cubeAverage criticalCorr (2 * (j + j)) ≤ K * criticalCorr 2 ![0, axisPoint (2 * (j + j))] :=
        h.avg.le_pair _ _ (by omega) e2
      refine h6.trans (mul_le_mul_of_nonneg_left (h.half _ ?_) (by linarith))
      rw [e2]
      exact_mod_cast (show 2 * (j + j) < N by omega)
    calc u j ≤ K * (K * 4 * (K * (2 * u (j + j)))) := by
          refine h3.trans (mul_le_mul_of_nonneg_left (h4.trans ?_) (by linarith))
          exact mul_le_mul_of_nonneg_left h5 (by linarith)
      _ = _ := by ring
  have hu : 0 < u (j + j) := h.axis_pos _
  have h3 : 1 ≤ ρ ^ j * (8 * K ^ 3) := by
    have h4 : 1 * u (j + j) ≤ ρ ^ j * (8 * K ^ 3) * u (j + j) := by
      rw [one_mul, mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (pow_pos hρ0 j).le)
    exact le_of_mul_le_mul_right h4 hu
  have hK3 : 0 < 8 * K ^ 3 := by positivity
  have h4 : 2 * μ' * j ≤ Real.log (8 * K ^ 3) := by
    rw [Real.le_log_iff_exp_le hK3]
    have h5 : ρ ^ j = (Real.exp (2 * μ' * j))⁻¹ := by
      rw [hρ, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      ring
    rw [h5, inv_mul_eq_div, one_le_div (Real.exp_pos _)] at h3
    exact h3
  have hlog : 0 ≤ Real.log (8 * K ^ 3) := Real.log_nonneg (by
    have : 1 ≤ K ^ 3 := one_le_pow₀ hK
    linarith)
  rw [le_div_iff₀ hN]
  have hjN : (N : ℝ) ≤ 16 * j := by exact_mod_cast (show N ≤ 16 * j by omega)
  rcases le_total μ' 0 with h5 | h5
  · nlinarith
  · nlinarith

theorem norm_scaled_eq (hN : (0 : ℝ) < N) (x : Site) : ‖scaled N x‖ = ‖scaled 1 x‖ / N := by
  have hs : scaled N x = (N : ℝ)⁻¹ • scaled 1 x := by ext; simp [scaled, div_eq_inv_mul]
  rw [hs, norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]

/-- The constant in the bound of `y² exp (- b y)`. -/
noncomputable def expConst (b : ℝ) : ℝ := 720 * (2 / b) ^ 6 * Real.exp (b / 2)

theorem sq_mul_exp_le {b y : ℝ} (hb : 0 < b) (hy : 0 ≤ y) :
    y ^ 2 * Real.exp (-(b * y)) ≤ expConst b * ((1 + 2 * y) ^ 4)⁻¹ := by
  have h1 := Real.pow_div_factorial_le_exp (b / 2 * (1 + 2 * y)) (by positivity) 6
  have h2 : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [h2, div_le_iff₀ (by norm_num)] at h1
  have h3 : Real.exp (b / 2 * (1 + 2 * y)) = Real.exp (b / 2) * Real.exp (b * y) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h3] at h1
  have h4 : (1 + 2 * y) ^ 6 ≤ expConst b * Real.exp (b * y) := by
    calc (1 + 2 * y) ^ 6 = (2 / b) ^ 6 * (b / 2 * (1 + 2 * y)) ^ 6 := by field_simp
      _ ≤ (2 / b) ^ 6 * (Real.exp (b / 2) * Real.exp (b * y) * 720) := by gcongr
      _ = _ := by rw [expConst]; ring
  have h5 : y ^ 2 ≤ (1 + 2 * y) ^ 2 := by gcongr; linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  calc y ^ 2 * (1 + 2 * y) ^ 4 ≤ (1 + 2 * y) ^ 2 * (1 + 2 * y) ^ 4 := by gcongr
    _ = (1 + 2 * y) ^ 6 := by ring
    _ ≤ _ := h4

/-- The constant in the upper bound of the second moment. -/
noncomputable def momentConst (K c₀ b D : ℝ) : ℝ :=
  36 + 4 * (K ^ 2 * Real.exp (4 * b)) * expConst b * D * c₀

/-- **The second moment from above.** -/
theorem moment_le (h : DecaySetup β ε K c₀ C₀ b N) {D : ℝ} (hD0 : 0 < D)
    (hD : Summable (fun z : Site => decay (scaled N z)) ∧ ∑' z : Site, decay (scaled N z) ≤ D * (N : ℝ) ^ 3) :
    Summable (fun x : Site => ‖scaled 1 x‖ ^ 2 * thermalPair β x) ∧
      ∑' x : Site, ‖scaled 1 x‖ ^ 2 * thermalPair β x ≤ momentConst K c₀ b D * (N : ℝ) ^ 2 * thermalChi β := by
  have hN := h.size_pos
  have hb := h.rate_pos
  have hA := unit71_avg_pos (show 1 ≤ N by have := h.large; omega)
  have hG0 := gap_thermalPair_nonneg h.pos.le
  set Ct := K ^ 2 * Real.exp (4 * b) with hCt
  have hCt0 : 0 ≤ Ct := by positivity
  have hE0 : 0 < expConst b := by rw [expConst]; positivity
  set B := 4 * (N : ℝ) ^ 2 * Ct * expConst b * cubeAverage criticalCorr N with hB
  have hB0 : 0 ≤ B := by positivity
  have hterm : ∀ x : Site, ‖scaled 1 x‖ ^ 2 * thermalPair β x
      ≤ 36 * (N : ℝ) ^ 2 * thermalPair β x + B * decay (scaled N x) := fun x => by
    have h1 := norm_scaled_le_two_mul x
    have hd := (decay_pos (scaled N x)).le
    rcases le_total ‖x‖ (3 * N) with h2 | h2
    · have h3 : ‖scaled 1 x‖ ^ 2 ≤ 36 * (N : ℝ) ^ 2 := by
        calc ‖scaled 1 x‖ ^ 2 ≤ (2 * (3 * N)) ^ 2 := by gcongr; linarith
          _ = _ := by ring
      have h4 := mul_le_mul_of_nonneg_right h3 (hG0 x)
      have h5 := mul_nonneg hB0 hd
      linarith
    · have h3 := h.tail h2
      set y := ‖x‖ / N with hy
      have hy0 : 0 ≤ y := by positivity
      have h4 : b * ‖x‖ / N = b * y := by rw [hy]; ring
      have h5 : ((1 + 2 * y) ^ 4)⁻¹ ≤ decay (scaled N x) := by
        rw [decay, Real.rpow_neg (by positivity), norm_scaled_eq hN]
        have h6 : (1 + ‖scaled 1 x‖ / N) ^ (4 : ℝ) = (1 + ‖scaled 1 x‖ / N) ^ 4 := by norm_cast
        rw [h6]
        have h7 : ‖scaled 1 x‖ / N ≤ 2 * y := by
          rw [hy, mul_div_assoc']
          gcongr
        gcongr
      have h8 := sq_mul_exp_le hb hy0
      have h9 : ‖x‖ = y * N := (div_mul_cancel₀ _ hN.ne').symm
      rw [h4] at h3
      calc ‖scaled 1 x‖ ^ 2 * thermalPair β x
          ≤ (2 * (y * N)) ^ 2 * (Ct * cubeAverage criticalCorr N * Real.exp (-(b * y))) := by
            rw [← h9]
            exact mul_le_mul (by gcongr) h3 (hG0 x) (by positivity)
        _ = 4 * (N : ℝ) ^ 2 * Ct * cubeAverage criticalCorr N * (y ^ 2 * Real.exp (-(b * y))) := by ring
        _ ≤ 4 * (N : ℝ) ^ 2 * Ct * cubeAverage criticalCorr N * (expConst b * decay (scaled N x)) := by
            exact mul_le_mul_of_nonneg_left (h8.trans (mul_le_mul_of_nonneg_left h5 hE0.le)) (by positivity)
        _ = B * decay (scaled N x) := by rw [hB]; ring
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by positivity) (hG0 x))
  have hbig := (h.summable.mul_left (36 * (N : ℝ) ^ 2)).add (hD.1.mul_left B)
  have hsum : Summable (fun x : Site => ‖scaled 1 x‖ ^ 2 * thermalPair β x) :=
    .of_nonneg_of_le (fun x => mul_nonneg (sq_nonneg _) (hG0 x)) hterm hbig
  refine ⟨hsum, (hsum.tsum_le_tsum hterm hbig).trans ?_⟩
  rw [(h.summable.mul_left _).tsum_add (hD.1.mul_left B), tsum_mul_left, tsum_mul_left]
  have h1 : B * ∑' z : Site, decay (scaled N z) ≤ B * (D * (N : ℝ) ^ 3) := by gcongr; exact hD.2
  have h2 : B * (D * (N : ℝ) ^ 3) = 4 * Ct * expConst b * D * (N : ℝ) ^ 2 * cubeSum N := by
    rw [hB, cubeSum]; ring
  have h3 : 4 * Ct * expConst b * D * (N : ℝ) ^ 2 * cubeSum N
      ≤ 4 * Ct * expConst b * D * (N : ℝ) ^ 2 * (c₀ * thermalChi β) := by
    have := h.chi_ge
    gcongr
  change 36 * (N : ℝ) ^ 2 * thermalChi β + _ ≤ _
  calc 36 * (N : ℝ) ^ 2 * thermalChi β + B * ∑' z : Site, decay (scaled N z)
      ≤ 36 * (N : ℝ) ^ 2 * thermalChi β + 4 * Ct * expConst b * D * (N : ℝ) ^ 2 * (c₀ * thermalChi β) := by
        linarith
    _ = _ := by rw [momentConst]; ring

/-- **The second moment from below.** -/
theorem moment_ge (h : DecaySetup β ε K c₀ C₀ b N) (hC₀ : 0 < C₀)
    (hsum : Summable (fun x : Site => ‖scaled 1 x‖ ^ 2 * thermalPair β x)) :
    (N : ℝ) ^ 2 * thermalChi β ≤ 3888 * K ^ 3 * C₀ * ∑' x : Site, ‖scaled 1 x‖ ^ 2 * thermalPair β x := by
  classical
  have hN := h.size_pos
  have hN1 := h.large
  have hK := h.avg.one_le
  have hG0 := gap_thermalPair_nonneg h.pos.le
  have hterm0 : ∀ x : Site, 0 ≤ ‖scaled 1 x‖ ^ 2 * thermalPair β x := fun x =>
    mul_nonneg (sq_nonneg _) (hG0 x)
  set R := N / 2 with hR
  have hR1 : 1 ≤ R := by omega
  have hR3 : (N : ℝ) ≤ 3 * R := by exact_mod_cast (show N ≤ 3 * R by omega)
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR1
  set e := 1 / (2 * K) with he
  have he0 : 0 < e := by positivity
  have heK : K * e = 1 / 2 := by rw [he]; field_simp
  have he1 : e ≤ 1 := by rw [he, div_le_one (by positivity)]; linarith
  have heR : 1 ≤ e * R := by
    rw [he, one_div, inv_mul_eq_div, one_le_div (by positivity)]
    have := h.large'
    linarith
  set r := ⌊e * R⌋₊ with hr
  have hr1 : 1 ≤ r := Nat.le_floor (by simpa using heR)
  have hrR : r ≤ R := by
    have h1 : r ≤ ⌊(R : ℝ)⌋₊ := Nat.floor_mono (by nlinarith)
    rwa [Nat.floor_natCast] at h1
  -- the shell carries half of the critical sum
  have h1 : cubeSum r ≤ 1 / 2 * cubeSum R := by
    have h2 := gap_chi_le h.avg he0 he1 heR
    rw [heK, Nat.floor_natCast, chi_eq _ hr1] at h2
    exact h2
  have h2 : 1 / 2 * cubeSum R ≤ ∑ x ∈ cube R \ cube r, criticalCorr 2 ![0, x] := by
    have h3 := Finset.sum_sdiff (cube_mono hrR) (f := fun x => criticalCorr 2 ![0, x])
    rw [← unit71_cubeSum_eq hr1, ← unit71_cubeSum_eq hR1] at h3
    linarith
  have h3 : ∀ x ∈ cube R \ cube r, (e * R) ^ 2 / 2 * criticalCorr 2 ![0, x]
      ≤ ‖scaled 1 x‖ ^ 2 * thermalPair β x := fun x hx => by
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
    rw [mem_cube_iff_norm] at hx1 hx2
    push Not at hx2
    obtain ⟨n, hn⟩ := exists_norm_eq x
    have h4 : e * R ≤ ‖x‖ := by
      rw [hn] at hx2 ⊢
      have h5 : r + 1 ≤ n := by exact_mod_cast hx2
      have h6 := (Nat.lt_floor_add_one (e * R)).le
      rw [← hr] at h6
      have h7 : ((r + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h5
      push_cast at h7
      linarith
    have h5 : ‖x‖ ≤ ‖scaled 1 x‖ := by
      have h6 := dist_le_norm_scaled 0 x
      rwa [dist_zero_right, sub_zero] at h6
    have h6 := h.half x (by
      have : (R : ℝ) < N := by exact_mod_cast (show R < N by omega)
      linarith)
    have h7 : (e * R) ^ 2 ≤ ‖scaled 1 x‖ ^ 2 := by
      have : 0 ≤ e * R := by positivity
      gcongr
      exact h4.trans h5
    calc (e * R) ^ 2 / 2 * criticalCorr 2 ![0, x] ≤ (e * R) ^ 2 / 2 * (2 * thermalPair β x) := by gcongr
      _ = (e * R) ^ 2 * thermalPair β x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h7 (hG0 x)
  have h4 : (e * R) ^ 2 / 2 * (1 / 2 * cubeSum R) ≤ ∑' x : Site, ‖scaled 1 x‖ ^ 2 * thermalPair β x := by
    refine le_trans ?_ (hsum.sum_le_tsum (cube R \ cube r) fun x _ => hterm0 x)
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum h3
  have h5 : cubeSum N ≤ 27 * K * cubeSum R := by
    refine (unit71_cubeSum_mono (by omega) (show N ≤ 3 * R by omega)).trans
      ((unit71_cubeSum_mul_le h.avg hR1 (l := 3) (by norm_num)).trans (le_of_eq ?_))
    norm_num
  have hUR := unit71_cubeSum_pos hR1
  calc (N : ℝ) ^ 2 * thermalChi β ≤ (3 * R) ^ 2 * (C₀ * (27 * K * cubeSum R)) := by
        have h6 := h.chi_le
        have h7 := unit71_chi_nonneg h.pos.le h.summable
        gcongr
        exact h6.trans (by gcongr)
    _ = 3888 * K ^ 3 * C₀ * ((1 / (2 * K) * R) ^ 2 / 2 * (1 / 2 * cubeSum R)) := by
        field_simp
        ring
    _ ≤ _ := by gcongr

/-- **The second moment length.** -/
theorem length_bounds (h : DecaySetup β ε K c₀ C₀ b N) (hC₀ : 0 < C₀) {D : ℝ} (hD0 : 0 < D)
    (hD : Summable (fun z : Site => decay (scaled N z)) ∧ ∑' z : Site, decay (scaled N z) ≤ D * (N : ℝ) ^ 3) :
    Summable (fun x : Site => ‖scaled 1 x‖ ^ 2 * thermalPair β x) ∧
      √(1 / (6 * (3888 * K ^ 3 * C₀))) * N ≤ thermalLength β ∧
      thermalLength β ≤ √(momentConst K c₀ b D / 6) * N := by
  have hN := h.size_pos
  have hK := h.avg.one_le
  have hχ1 := unit71_one_le_chi h.pos.le h.summable
  have hχ0 : 0 < thermalChi β := by linarith
  obtain ⟨hsum, hup⟩ := h.moment_le hD0 hD
  have hlow := h.moment_ge hC₀ hsum
  refine ⟨hsum, ?_, ?_⟩
  · rw [thermalLength]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
    calc 1 / (6 * (3888 * K ^ 3 * C₀)) * (N : ℝ) ^ 2 * (6 * thermalChi β)
        = (N : ℝ) ^ 2 * thermalChi β / (3888 * K ^ 3 * C₀) := by field_simp
      _ ≤ _ := by
          rw [div_le_iff₀ (by positivity)]
          linarith
  · rw [thermalLength]
    have h1 : (∑' x : Site, ‖scaled 1 x‖ ^ 2 * thermalPair β x) / (6 * thermalChi β)
        ≤ momentConst K c₀ b D / 6 * (N : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ momentConst K c₀ b D * (N : ℝ) ^ 2 * thermalChi β := hup
        _ = _ := by ring
    refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
    rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hN.le]

end DecaySetup

end IsingMag
