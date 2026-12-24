-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.FieldDerivative
public import IsingMag.Lattice.SmearBounds
public import IsingMag.Limit.ResponseFamily

/-!
# Estimates for the model below the critical coupling in a nonnegative field

* `resp_exists_exp_le`: exponential moments of smears at zero field, uniformly for all couplings up to the
  critical one.
* `resp_tendsto_mul_exp`: if the mixed moments of `X` and `Y` converge and exponential moments are bounded,
  the means of `X exp Y` converge.
* `resp_rise`: raising a nonnegative field from `g` to `k` raises the mean of a spin by at most the sum of
  the zero-field pair function against `k - g`.
* `ThermalPoint.exists_tail`: the sum of the pair function over the sites at distance at least `K ξ` is at
  most `C χ exp (-c₀ K / 2)`.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingMag

variable {Δ β : ℝ}

/-! ### Exponential moments -/

/-- The magnetization in a nonnegative field increases with the coupling. -/
theorem resp_magnetization_le_critical (hin : CriticalInputs Δ) (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling)
    {h : ℝ} (hh : 0 ≤ h) : magnetization β h ≤ magnetization criticalCoupling h := by
  refine le_of_tendsto_of_tendsto'
    (tendsto_boxMean_const hβ (gap_tendsto_plusMean hin hβ hβc) h 0)
    (tendsto_boxMean_const criticalCoupling_nonneg hin.basic.1 h 0) fun n => ?_
  have h0 : (0 : Site) ∈ cube n := zero_mem_cube n
  have key := gibbsMean_spinProd_mono (V := (cube n : Finset Site))
    (fun u v => coupling β u v) (fun u v => coupling criticalCoupling u v)
    (fun u v => coupling_nonneg hβ _ _) (fun u v => gap_coupling_mono hβc _ _)
    (fun _ => h) (fun _ => h) (fun _ => hh) (fun _ => le_rfl) (Pi.single ⟨0, h0⟩ 1)
  have hspin : spinProd (Pi.single (⟨0, h0⟩ : (cube n : Finset Site)) 1)
      = fun σ => spin (σ ⟨0, h0⟩) := funext fun σ => spinProd_single _ σ
  rw [hspin] at key
  rw [boxMean_of_mem _ _ h0, boxMean_of_mem _ _ h0]
  exact key

/-- **Uniform exponential moments** at zero field, for all couplings up to the critical one. -/
theorem resp_exists_exp_le (hin : CriticalInputs Δ) {N : ℝ} (hN : 0 ≤ N) : ∃ C : ℝ, 0 < C ∧
    ∀ β R : ℝ, 0 ≤ β → β ≤ criticalCoupling → 1 ≤ R → ∀ d : Site → ℝ,
      (∀ z, |d z| ≤ N / criticalScale R * decay (scaled R z)) →
        ∫ σ, Real.exp |spinSum d σ| ∂(fieldState β 0 : Measure (Site → Bool)) ≤ C := by
  have h0 := criticalCoupling_nonneg
  obtain ⟨D, hD0, hD⟩ := exists_tsum_decay_le
  obtain ⟨M, hM0, hM⟩ := exists_magnetization_le h0 hin.limit.toZeroFieldMoments hin.plus
    (t₁ := 2 * N + 1) (by positivity)
  refine ⟨2 * Real.exp (M * (2 * (N * D))), by positivity, fun β R hβ hβc hR d hd => ?_⟩
  have hs : 0 < criticalScale R := criticalScale_pos hR
  have hR0 : (0 : ℝ) < R := by linarith
  obtain ⟨hD1, hD2⟩ := hD R hR 0
  simp only [sub_zero] at hD1 hD2
  set s := criticalScale R with hsdef
  have hw := hD1.mul_left (N / s)
  have h1 := integral_exp_abs_spinSum_le hβ (gap_tendsto_plusMean hin hβ hβc) (g := 0) (h := 2 * N / s) hw
    hd fun z => by
      have h2 : N / s * decay (scaled R z) ≤ N / s :=
        mul_le_of_le_one_right (by positivity) (decay_le_one _)
      calc |(0 : Site → ℝ) z| + 2 * (N / s * decay (scaled R z)) ≤ 0 + 2 * (N / s) := by
            rw [Pi.zero_apply, abs_zero]; linarith
        _ = 2 * N / s := by ring
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have h3 : ∑' z, N / s * decay (scaled R z) ≤ N / s * (D * R ^ 3) := by
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hD2 (by positivity)
  have h4 : magnetization β (2 * N / s) ≤ M * (s / R ^ 3) :=
    (resp_magnetization_le_critical hin hβ hβc (by positivity)).trans
      (hM R (2 * N) hR (by positivity) (by linarith))
  calc magnetization β (2 * N / s) * (2 * ∑' z, N / s * decay (scaled R z))
      ≤ M * (s / R ^ 3) * (2 * (N / s * (D * R ^ 3))) := by
        refine mul_le_mul h4 (mul_le_mul_of_nonneg_left h3 zero_le_two) ?_ (by positivity)
        exact mul_nonneg zero_le_two (tsum_nonneg fun z =>
          mul_nonneg (by positivity) (decay_pos _).le)
    _ = M * (2 * (N * D)) := by field_simp

/-- **Convergence of exponential means** from the convergence of the moments. -/
theorem resp_tendsto_mul_exp {ι : Type*} {l : Filter ι} {μ : ι → Measure (Site → Bool)}
    [∀ i, IsProbabilityMeasure (μ i)] {X Y : ι → (Site → Bool) → ℝ}
    (hXY : ∀ᶠ i in l, Continuous (X i) ∧ Continuous (Y i)) {a : ℕ → ℝ}
    (ha : ∀ n, Tendsto (fun i => ∫ σ, X i σ * Y i σ ^ n ∂μ i) l (𝓝 (a n))) {C : ℝ}
    (hC : ∀ᶠ i in l, ∫ σ, Real.exp (|X i σ| + 2 * |Y i σ|) ∂μ i ≤ C) :
    Tendsto (fun i => ∫ σ, X i σ * Real.exp (Y i σ) ∂μ i) l (𝓝 (∑' n, a n / n.factorial)) := by
  have hterm : ∀ (n : ℕ) (x y : ℝ), ‖x * y ^ n / n.factorial‖ ≤ (1 / 2) ^ n * Real.exp (|x| + 2 * |y|) := by
    intro n x y
    have h1 := Real.pow_div_factorial_le_exp (2 * |y|) (by positivity) n
    have h2 : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Real.exp_add]
    calc |x| * |y| ^ n / n.factorial = (1 / 2) ^ n * (|x| * ((2 * |y|) ^ n / n.factorial)) := by
          rw [mul_pow, one_div, inv_pow]; field_simp
      _ ≤ (1 / 2) ^ n * (Real.exp |x| * Real.exp (2 * |y|)) := by gcongr
  have hgeom : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n * C :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right C
  -- the bound for the terms of the series
  have hbound : ∀ᶠ i in l, ∀ n, Integrable (fun σ => X i σ * Y i σ ^ n / n.factorial) (μ i) ∧
      ∫ σ, ‖X i σ * Y i σ ^ n / n.factorial‖ ∂μ i ≤ (1 / 2) ^ n * C := by
    filter_upwards [hXY, hC] with i ⟨hX, hY⟩ hi n
    have hc : Continuous fun σ => X i σ * Y i σ ^ n / n.factorial := by fun_prop
    have he : Continuous fun σ => (1 / 2 : ℝ) ^ n * Real.exp (|X i σ| + 2 * |Y i σ|) := by fun_prop
    refine ⟨integrable_of_continuous hc _, ?_⟩
    calc _ ≤ ∫ σ, (1 / 2 : ℝ) ^ n * Real.exp (|X i σ| + 2 * |Y i σ|) ∂μ i :=
          integral_mono (integrable_of_continuous hc _).norm (integrable_of_continuous he _)
            fun σ => hterm n _ _
      _ = (1 / 2) ^ n * ∫ σ, Real.exp (|X i σ| + 2 * |Y i σ|) ∂μ i := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
  have hseries : ∀ᶠ i in l, ∑' n : ℕ, (∫ σ, X i σ * Y i σ ^ n ∂μ i) / n.factorial
      = ∫ σ, X i σ * Real.exp (Y i σ) ∂μ i := by
    filter_upwards [hbound] with i hi
    have h1 := hasSum_integral_of_summable_integral_norm (μ := μ i)
      (F := fun (n : ℕ) σ => X i σ * Y i σ ^ n / n.factorial) (fun n => (hi n).1)
      (hgeom.of_nonneg_of_le (fun n => integral_nonneg fun σ => norm_nonneg _) fun n => (hi n).2)
    simp only [integral_div] at h1
    rw [h1.tsum_eq]
    congr 1
    funext σ
    simp only [mul_div_assoc]
    rw [tsum_mul_left, Real.exp_eq_exp_ℝ, ← (NormedSpace.expSeries_div_hasSum_exp (Y i σ)).tsum_eq]
  refine Tendsto.congr' hseries ?_
  refine tendsto_tsum_of_dominated_convergence hgeom (fun n => (ha n).div_const _) ?_
  filter_upwards [hbound] with i hi n
  rw [← integral_div]
  exact (norm_integral_le_integral_norm _).trans (hi n).2

/-! ### Raising the field -/

/-- The rise of a spin mean in a box when a nonnegative field is raised. -/
theorem resp_box_rise_le (hβ : 0 ≤ β) {Λ : Finset Site} {g k : Site → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hgk : ∀ x, g x ≤ k x) {x : Site} (hx : x ∈ Λ) :
    boxMean β Λ k x - boxMean β Λ g x ≤ ∑ y ∈ Λ, (k y - g y) * stateCorr β 2 ![x, y] := by
  have h := GHS.rise_le_cov (fun u v : Λ => coupling β u v) (fun u v => coupling_nonneg hβ _ _)
    (g := fun u : Λ => g u) (φ := fun u : Λ => k u - g u) (fun v => hg v)
    (fun v => sub_nonneg.mpr (hgk v)) ⟨x, hx⟩
  simp only [add_sub_cancel] at h
  rw [boxMean_of_mem β _ hx, boxMean_of_mem β _ hx]
  refine h.trans ?_
  rw [GHS.lineCov, GHS.gibbsMean_mul_linearSpin, GHS.gibbsMean_linearSpin, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_coe_sort Λ]
  refine Finset.sum_le_sum fun y _ => ?_
  have h2 := boxCov_spin_le hβ Λ g x y
  have h3 : boxCov β Λ g (fun σ => spin (σ x)) (fun σ => spin (σ y))
      = gibbsMean (fun u v : Λ => coupling β u v) (fun u : Λ => g u)
          (fun σ => spin (σ ⟨x, hx⟩) * spin (σ y))
        - spinMean (fun u v : Λ => coupling β u v) (fun u : Λ => g u) ⟨x, hx⟩
          * spinMean (fun u v : Λ => coupling β u v) (fun u : Λ => g u) y := by
    simp only [boxCov, boxExpect, spinMean, extend, hx, y.2, dite_true]
  rw [h3] at h2
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr (hgk y))
  linarith

/-- **Raising a nonnegative field** raises the mean of a spin by at most the sum of the zero-field pair
function against the difference of the fields. -/
theorem resp_rise (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) {g k : Site → ℝ}
    (hg : ∀ x, 0 ≤ g x) (hgk : ∀ x, g x ≤ k x) (x : Site)
    (hs : Summable fun y => (k y - g y) * stateCorr β 2 ![x, y]) :
    0 ≤ stateExpect β k (fun σ => spin (σ x)) - stateExpect β g (fun σ => spin (σ x)) ∧
      stateExpect β k (fun σ => spin (σ x)) - stateExpect β g (fun σ => spin (σ x))
        ≤ ∑' y, (k y - g y) * stateCorr β 2 ![x, y] := by
  have hlim := (tendsto_boxExpect_cube hβ hplus k (continuous_spin_apply x)).sub
    (tendsto_boxExpect_cube hβ hplus g (continuous_spin_apply x))
  obtain ⟨N, hN⟩ := exists_cube_superset {x}
  have hx : ∀ n, N ≤ n → x ∈ cube n := fun n hn => hN n hn (Finset.mem_singleton_self x)
  constructor
  · refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact sub_nonneg.mpr (boxMean_mono hβ (cube n) (fun y _ => hgk y) (hx n hn))
  · refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (resp_box_rise_le hβ hg hgk (hx n hn)).trans (hs.sum_le_tsum _ fun y _ => ?_)
    exact mul_nonneg (sub_nonneg.mpr (hgk y)) (stateCorr_nonneg hβ _)

/-! ### Sums of the pair function -/

theorem resp_exists_sum_exp_le {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
    Summable (fun y : Site => Real.exp (-(c * (‖y‖ / R)))) ∧
      ∑' y : Site, Real.exp (-(c * (‖y‖ / R))) ≤ C * R ^ 3 := by
  obtain ⟨L, hL1, hL⟩ := gap_exists_exp_le hc one_pos
  obtain ⟨D, hD0, hD⟩ := exists_tsum_decay_le
  refine ⟨(1 + 2 * L) ^ 4 * D, by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨h1, h2⟩ := hD R hR 0
  simp only [sub_zero] at h1 h2
  have hle : ∀ y : Site, Real.exp (-(c * (‖y‖ / R))) ≤ (1 + 2 * L) ^ 4 * decay (scaled R y) := fun y => by
    set t := ‖y‖ / R with ht
    have ht0 : 0 ≤ t := by positivity
    have h3 : ((1 + 2 * t) ^ 4)⁻¹ ≤ decay (scaled R y) := by
      rw [decay_eq]
      have := norm_scaled_le hR0 y
      gcongr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by positivity))
    rcases le_or_gt L t with h4 | h4
    · refine (hL t h4).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact one_le_pow₀ (by linarith)
    · refine (Real.exp_le_one_iff.mpr (by have := mul_nonneg hc.le ht0; linarith)).trans ?_
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      gcongr
  have h3 := h1.mul_left ((1 + 2 * L) ^ 4)
  have h4 : Summable fun y : Site => Real.exp (-(c * (‖y‖ / R))) :=
    h3.of_nonneg_of_le (fun y => (Real.exp_pos _).le) hle
  refine ⟨h4, (h4.tsum_le_tsum hle h3).trans ?_⟩
  rw [tsum_mul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **The tail of the susceptibility.**  The weights `w` are between zero and one and vanish at distance
less than `K ξ` from `x`. -/
theorem ThermalPoint.exists_tail (hin : CriticalInputs Δ) {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ β, ThermalPoint c₀ C₀ β → ∀ K : ℝ, C₀ ≤ K → ∀ (x : Site) (w : Site → ℝ),
      (∀ y, 0 ≤ w y) → (∀ y, w y ≤ 1) → (∀ y, ‖y - x‖ < K * thermalLength β → w y = 0) →
        Summable (fun y => w y * stateCorr β 2 ![x, y]) ∧
          ∑' y, w y * stateCorr β 2 ![x, y] ≤ C * thermalChi β * Real.exp (-(c₀ * K / 2)) := by
  obtain ⟨ε, κ, hA⟩ := hin.basic.2
  obtain ⟨c, hc, hscale⟩ := hA.exists_le_blockScale_sq criticalCoupling_nonneg
  obtain ⟨D, hD, hsum⟩ := resp_exists_sum_exp_le (half_pos hc₀)
  refine ⟨C₀ * D * (C₀ ^ 2 / c), by positivity, fun β h K hK x w hw0 hw1 hw => ?_⟩
  have hβ := h.nonneg
  set R := thermalLength β with hR_def
  set A := cubeAverage criticalCorr ⌊R⌋₊ with hA_def
  have hR0 : 0 < R := h.length_pos
  have hA0 : 0 < A := h.avg_pos
  have hχ := h.chi_pos
  -- the size of the average
  have hAR : A * R ^ 3 ≤ C₀ ^ 2 / c * thermalChi β := by
    have h1 : c * (R ^ 6 * A) ≤ criticalScale R ^ 2 := hscale R h.one_le
    have h2 : criticalScale R ^ 2 ≤ (C₀ * thermalScale β) ^ 2 :=
      pow_le_pow_left₀ h.critical_pos.le h.scale 2
    rw [mul_pow, h.scale_sq] at h2
    have h3 : (c * (A * R ^ 3)) * R ^ 3 ≤ (C₀ ^ 2 * thermalChi β) * R ^ 3 := by
      calc _ = c * (R ^ 6 * A) := by ring
        _ ≤ C₀ ^ 2 * (thermalChi β * R ^ 3) := h1.trans h2
        _ = _ := by ring
    have h4 := le_of_mul_le_mul_right h3 (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  obtain ⟨hs1, hs2⟩ := hsum R h.one_le
  set E := Real.exp (-(c₀ * K / 2)) with hE
  have hle : ∀ y, w y * stateCorr β 2 ![x, y]
      ≤ C₀ * A * E * Real.exp (-(c₀ / 2 * (‖y - x‖ / R))) := fun y => by
    rcases lt_or_ge ‖y - x‖ (K * R) with hy | hy
    · rw [hw y hy, zero_mul]
      positivity
    · rw [pair_eq_sub hβ x y]
      have h1 : thermalPair β (y - x) ≤ C₀ * A * Real.exp (-(c₀ * ‖y - x‖ / R)) :=
        h.tail _ ((mul_le_mul_of_nonneg_right hK hR0.le).trans hy)
      refine (mul_le_of_le_one_left (stateCorr_nonneg hβ _) (hw1 y)).trans (h1.trans ?_)
      rw [mul_assoc (C₀ * A), hE, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h2 : K ≤ ‖y - x‖ / R := (le_div_iff₀ hR0).mpr hy
      have h3 : c₀ * ‖y - x‖ / R = c₀ * (‖y - x‖ / R) := mul_div_assoc _ _ _
      nlinarith
  have hs3 : Summable fun y => C₀ * A * E * Real.exp (-(c₀ / 2 * (‖y - x‖ / R))) :=
    ((Equiv.subRight x).summable_iff.mpr hs1).mul_left _
  have hs4 : Summable fun y => w y * stateCorr β 2 ![x, y] :=
    hs3.of_nonneg_of_le (fun y => mul_nonneg (hw0 y) (stateCorr_nonneg hβ _)) hle
  refine ⟨hs4, (hs4.tsum_le_tsum hle hs3).trans ?_⟩
  have hshift : ∑' y : Site, Real.exp (-(c₀ / 2 * (‖y - x‖ / R)))
      = ∑' y : Site, Real.exp (-(c₀ / 2 * (‖y‖ / R))) :=
    (Equiv.subRight x).tsum_eq fun y : Site => Real.exp (-(c₀ / 2 * (‖y‖ / R)))
  rw [tsum_mul_left, hshift]
  calc C₀ * A * E * ∑' y : Site, Real.exp (-(c₀ / 2 * (‖y‖ / R)))
      ≤ C₀ * A * E * (D * R ^ 3) := mul_le_mul_of_nonneg_left hs2 (by positivity)
    _ = C₀ * D * E * (A * R ^ 3) := by ring
    _ ≤ C₀ * D * E * (C₀ ^ 2 / c * thermalChi β) := mul_le_mul_of_nonneg_left hAR (by positivity)
    _ = _ := by ring

end IsingMag
