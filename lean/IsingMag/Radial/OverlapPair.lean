-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.OverlapShift
public import IsingMag.Radial.OverlapMoll

/-!
# The critical pair function at single points

`scaledPair R x y` is `b_R²` times the correlation of the critical spins at `⌊R x⌋` and `⌊R y⌋`.

* `exists_scaledPair_le`: it is at most `C (1 + |x - y| ^ (-q))` with an exponent `q < 3 / 2`, so its
  square is integrable near the diagonal, uniformly in `R`.
* `tendsto_scaledPair`: it converges to `c |x - y| ^ (-2 Δ)` at all points `x ≠ y`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ : ℝ}

/-- The scaled correlation of the critical spins at `⌊R x⌋` and `⌊R y⌋`. -/
noncomputable def scaledPair (R : ℝ) (x y : Space) : ℝ :=
  bScale criticalScale R ^ 2 * criticalCorr 2 ![latticePoint R x, latticePoint R y]

theorem scaledPair_nonneg (R : ℝ) (x y : Space) : 0 ≤ scaledPair R x y :=
  mul_nonneg (sq_nonneg _) (stateCorr_nonneg criticalCoupling_nonneg _)

/-! ### The bound near the diagonal -/

/-- `b_R² G(x)` is at most a constant times `1 + ((|x| + 1) / R) ^ (-q)` with `q < 3 / 2`. -/
theorem exists_pair_le_power (hin : CriticalInputs Δ) : ∃ q C : ℝ, 0 < q ∧ q < 3 / 2 ∧ 0 < C ∧
    ∀ R : ℝ, 1 ≤ R → ∀ x : Site, bScale criticalScale R ^ 2 * criticalCorr 2 ![0, x]
      ≤ C * (1 + ((‖x‖ + 1) / R) ^ (-q)) := by
  have hβ := criticalCoupling_nonneg
  obtain ⟨hplus, ε, K, hA⟩ := hin.basic
  obtain ⟨ε', ξ, c', C₀, -, hξ, -, hratio⟩ := hin.ratio
  have hK := hA.K_pos hβ
  obtain ⟨c, hc, hscale⟩ := hA.exists_le_blockScale_sq hβ
  set q : ℝ := 3 / 2 - min ξ 1 with hq
  have hq0 : 0 < q := by have := min_le_right ξ 1; rw [hq]; linarith
  have hq1 : q < 3 / 2 := by have : 0 < min ξ 1 := lt_min hξ one_pos; rw [hq]; linarith
  set M : ℝ := max C₀ 1 with hM
  have hM0 : 0 < M := lt_max_of_lt_right one_pos
  have hgrowth : ∀ r L : ℕ, 1 ≤ r → r ≤ L →
      avg criticalCoupling r ≤ M * ((L : ℝ) / r) ^ q * avg criticalCoupling L := by
    intro r L hr hL
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have hAL := avg_pos hβ (hr.trans hL)
    have h1 : avg criticalCoupling r / avg criticalCoupling L ≤ C₀ * ((L : ℝ) / r) ^ (3 / 2 - ξ) :=
      (hratio r L hr hL).2
    rw [div_le_iff₀ hAL] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hAL.le)
    have hone : (1 : ℝ) ≤ (L : ℝ) / r := by
      rw [le_div_iff₀ hr0, one_mul]; exact_mod_cast hL
    refine mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hone ?_)
      (by positivity) hM0.le
    have := min_le_left ξ 1
    rw [hq]; linarith
  refine ⟨q, 8 * K ^ 2 * (M * 4) / c, hq0, hq1, by positivity, fun R hR x => ?_⟩
  have hR0 : 0 < R := by linarith
  have hs : 0 < criticalScale R := blockScale_pos hβ hR
  set b := bScale criticalScale R with hb
  set L := ⌊R⌋₊ with hL
  have hL1 : 1 ≤ L := Nat.le_floor (by simpa using hR)
  have hLR : (L : ℝ) ≤ R := Nat.floor_le hR0.le
  obtain ⟨n, hn1, hn, hxn⟩ : ∃ n : ℕ, 1 ≤ n ∧ siteLength x = n ∧ ‖x‖ ≤ n := by
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨1, le_rfl, by simp [siteLength], by simp⟩
    · obtain ⟨n, h1, h2, h3⟩ := exists_siteLength_eq hx
      exact ⟨n, h1, h3, h2.le⟩
  have hw0 : 0 ≤ ((‖x‖ + 1) / R) ^ (-q) :=
    Real.rpow_nonneg (div_nonneg (by positivity) hR0.le) _
  have hr1 : 1 ≤ min n L := le_min hn1 hL1
  have h1 : criticalCorr 2 ![0, x] ≤ 8 * K ^ 2 * avg criticalCoupling (min n L) := by
    have h2 := hA.pair_le_ravg hβ hR x
    rw [hn] at h2
    have h3 : (1 : ℝ) ≤ min (n : ℝ) R := le_min (by exact_mod_cast hn1) hR
    have h4 := ravg_le_avg hβ h3
    have h5 : ⌊min (n : ℝ) R⌋₊ = min n L := by
      rcases le_total (n : ℝ) R with h | h
      · rw [min_eq_left h, Nat.floor_natCast, min_eq_left (Nat.le_floor h)]
      · rw [min_eq_right h, min_eq_right (by exact_mod_cast hLR.trans h)]
    rw [h5] at h4
    exact h2.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have hgrow := hgrowth (min n L) L hr1 (min_le_right _ _)
  have hratio' : ((L : ℝ) / (min n L : ℕ)) ^ q ≤ 4 * (1 + ((‖x‖ + 1) / R) ^ (-q)) := by
    rcases le_total L n with h | h
    · rw [min_eq_right h, div_self (by positivity), Real.one_rpow]
      linarith
    · rw [min_eq_left h]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have h6 : (L : ℝ) / n ≤ 2 * ((‖x‖ + 1) / R)⁻¹ := by
        rw [inv_div, mul_div_assoc', div_le_div_iff₀ hn0 (by positivity)]
        have h7 : ‖x‖ + 1 ≤ 2 * n := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          linarith
        calc (L : ℝ) * (‖x‖ + 1) ≤ R * (2 * n) :=
              mul_le_mul hLR h7 (by positivity) hR0.le
          _ = 2 * R * n := by ring
      have h8 : ((‖x‖ + 1) / R)⁻¹ ^ q = ((‖x‖ + 1) / R) ^ (-q) := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      have h9 : (2 : ℝ) ^ q ≤ 4 := by
        calc (2 : ℝ) ^ q ≤ 2 ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 4 := by norm_num
      calc ((L : ℝ) / n) ^ q ≤ (2 * ((‖x‖ + 1) / R)⁻¹) ^ q :=
            Real.rpow_le_rpow (by positivity) h6 hq0.le
        _ = 2 ^ q * ((‖x‖ + 1) / R) ^ (-q) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), h8]
        _ ≤ 4 * (1 + ((‖x‖ + 1) / R) ^ (-q)) := by
            nlinarith [mul_le_mul_of_nonneg_right h9 hw0]
  have hbL : b ^ 2 * avg criticalCoupling L ≤ 1 / c := by
    have h2 := hscale R hR
    change c * (R ^ 6 * avg criticalCoupling L) ≤ criticalScale R ^ 2 at h2
    rw [hb, bScale, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hc]
    nlinarith [h2]
  have hL0 : 0 < avg criticalCoupling L := avg_pos hβ hL1
  set w := 1 + ((‖x‖ + 1) / R) ^ (-q) with hw
  have hw1 : 0 ≤ w := by positivity
  calc b ^ 2 * criticalCorr 2 ![0, x]
      ≤ b ^ 2 * (8 * K ^ 2 * (M * (4 * w) * avg criticalCoupling L)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (sq_nonneg b)
        refine mul_le_mul_of_nonneg_left (hgrow.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio' hM0.le) hL0.le
    _ = 8 * K ^ 2 * (M * 4) * w * (b ^ 2 * avg criticalCoupling L) := by ring
    _ ≤ 8 * K ^ 2 * (M * 4) * w * (1 / c) := mul_le_mul_of_nonneg_left hbL (by positivity)
    _ = _ := by ring

/-- The distance of two points is controlled by the distance of their sites. -/
theorem radial_norm_sub_le_latticePoint {R : ℝ} (hR : 0 < R) (x y : Space) :
    ‖x - y‖ ≤ 2 * ((‖latticePoint R y - latticePoint R x‖ + 1) / R) := by
  set M := (‖latticePoint R y - latticePoint R x‖ + 1) / R with hM
  have hM0 : 0 ≤ M := by positivity
  have hcoord : ∀ i : Fin 3, |(x - y) i| ≤ M := fun i => by
    have h1 := norm_le_pi_norm (latticePoint R y - latticePoint R x) i
    rw [Int.norm_eq_abs, Pi.sub_apply] at h1
    push_cast at h1
    have h2 : ((latticePoint R x i : ℤ) : ℝ) ≤ R * x i := Int.floor_le _
    have h3 : R * x i < (latticePoint R x i : ℤ) + 1 := Int.lt_floor_add_one _
    have h4 : ((latticePoint R y i : ℤ) : ℝ) ≤ R * y i := Int.floor_le _
    have h5 : R * y i < (latticePoint R y i : ℤ) + 1 := Int.lt_floor_add_one _
    have h6 := abs_le.mp h1
    rw [hM, le_div_iff₀ hR, ← abs_of_pos hR, ← abs_mul, abs_of_pos hR, PiLp.sub_apply, abs_le]
    constructor <;> nlinarith [h6.1, h6.2]
  have hsq : ‖x - y‖ ^ 2 ≤ (2 * M) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h := fun i => sq_le_sq' (by linarith [(abs_le.mp (hcoord i)).1, (abs_le.mp (hcoord i)).2])
      (abs_le.mp (hcoord i)).2
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [h 0, h 1, h 2, sq_nonneg M]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

theorem exists_scaledPair_le (hin : CriticalInputs Δ) : ∃ q C : ℝ, 0 < q ∧ q < 3 / 2 ∧ 0 < C ∧
    ∀ R : ℝ, 1 ≤ R → ∀ x y : Space, x ≠ y → scaledPair R x y ≤ C * (1 + ‖x - y‖ ^ (-q)) := by
  obtain ⟨q, C, hq0, hq1, hC, h⟩ := exists_pair_le_power hin
  refine ⟨q, C * 2 ^ q, hq0, hq1, by positivity, fun R hR x y hxy => ?_⟩
  have hR0 : 0 < R := by linarith
  have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have h1 := h R hR (latticePoint R y - latticePoint R x)
  rw [scaledPair, criticalCorr, pair_eq_sub criticalCoupling_nonneg]
  refine h1.trans ?_
  have h2 := radial_norm_sub_le_latticePoint hR0 x y
  set M := (‖latticePoint R y - latticePoint R x‖ + 1) / R
  have h3 : M ^ (-q) ≤ 2 ^ q * ‖x - y‖ ^ (-q) := by
    have h4 : (‖x - y‖ / 2) ^ (-q) = 2 ^ q * ‖x - y‖ ^ (-q) := by
      rw [Real.div_rpow hd.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
    rw [← h4]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have h5 : (1 : ℝ) ≤ 2 ^ q := Real.one_le_rpow one_le_two hq0.le
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  rw [mul_add, mul_one]
  exact add_le_add h5 h3

/-! ### Convergence at single points -/

theorem scaledMoment_zero_two (hin : CriticalInputs Δ) (R : ℝ) (z : Fin 2 → Site) :
    scaledMoment R 0 z Finset.univ = bScale criticalScale R ^ 2 * criticalCorr 2 z := by
  rw [scaledMoment, Finset.card_univ, Fintype.card_fin, zero_div]
  congr 1
  exact integral_prod_spin criticalCoupling_nonneg hin.basic.1 z

/-- The moment of two smears is an average of the scaled pair function. -/
theorem latticeMoment_pair {R : ℝ} (hR : 1 ≤ R) (f g : Space → ℝ) :
    latticeMoment criticalCorr R ![f, g] = (∑' z : Site × Site, f (scaled R z.1) * g (scaled R z.2)
      * (bScale criticalScale R ^ 2 * criticalCorr 2 ![z.1, z.2])) / R ^ 6 := by
  have hR0 : 0 < R := by linarith
  have hs : 0 < criticalScale R := blockScale_pos criticalCoupling_nonneg hR
  rw [latticeMoment_two, ← tsum_mul_left, ← tsum_div_const]
  refine tsum_congr fun z => ?_
  rw [bScale]
  change (criticalScale R)⁻¹ ^ 2 * _ = _
  field_simp

theorem tendsto_scaledPair (hin : CriticalInputs Δ) {c : ℝ}
    (hc : ∀ f g : 𝓢(Space, ℝ), Tendsto (fun R => latticeMoment criticalCorr R ![⇑f, ⇑g]) atTop
      (𝓝 (c * ∫ x : Space × Space, f x.1 * g x.2 * ‖x.1 - x.2‖ ^ (-(2 * Δ)))))
    {x y : Space} (hxy : x ≠ y) :
    Tendsto (fun R => scaledPair R x y) atTop (𝓝 (c * ‖x - y‖ ^ (-(2 * Δ)))) := by
  have hΔ : 2 * Δ < 3 := by have := hin.limit.upper; linarith
  let w : Fin 2 → Fin 3 → ℝ := fun i a => (![x, y] : Fin 2 → Space) i a
  have hw : Function.Injective w := by
    intro i j hij
    have h1 : (![x, y] : Fin 2 → Space) i = (![x, y] : Fin 2 → Space) j := by
      ext a; exact congrFun hij a
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h1 hxy
    · exact absurd h1 hxy.symm
    · rfl
  obtain ⟨L, hL⟩ := exists_limit_near (moment_shiftFamily_of_nonneg hin le_rfl 2) hw
  have hpoint : Tendsto (fun R => scaledPair R x y) atTop (𝓝 L) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨η, R₀, hη, hR₀, h⟩ := hL (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop R₀, eventually_ge_atTop (1 / η)] with R h1 h2
    have h3 := h R h1 (fun i a => ⌊R * w i a⌋) (near_floor hη h2 w)
    rw [scaledMoment_zero_two hin] at h3
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (le_of_eq ?_) (h3.trans_lt (half_lt_self hε))
    rw [scaledPair]
    congr 4
    funext i
    fin_cases i <;> rfl
  -- the averages over small bumps are close to the limit at the point
  have hclose : ∀ ε, 0 < ε → ∀ᶠ n in atTop, |c * mollPair (2 * Δ) n n x y - L| ≤ ε := by
    intro ε hε
    obtain ⟨η, R₀, hη, hR₀, h⟩ := hL ε hε
    filter_upwards [tendsto_mollRadius.eventually_lt_const hη] with n hn
    have hval : ∫ p : Space × Space, moll n x p.1 * moll n y p.2 * ‖p.1 - p.2‖ ^ (-(2 * Δ))
        = mollPair (2 * Δ) n n x y :=
      integral_pair_kernel hΔ (moll n x).continuous (hasCompactSupport_moll n x)
        (moll n y).continuous (hasCompactSupport_moll n y)
    have hlim := hc (moll n x) (moll n y)
    rw [hval] at hlim
    have hA : ∀ z : Space, Tendsto (fun R : ℝ => (∑' u : Site, moll n z (scaled R u)) / R ^ 3) atTop
        (𝓝 1) := fun z => by
      have h1 := tendsto_riemann (test_schwartz (moll n z))
      rwa [integral_moll] at h1
    have hAA := (hA x).mul (hA y)
    rw [one_mul] at hAA
    have hdiff := (hlim.sub (hAA.const_mul L)).abs
    have hbound := hAA.const_mul ε
    rw [mul_one] at hdiff hbound
    refine le_of_tendsto_of_tendsto hdiff hbound ?_
    filter_upwards [eventually_ge_atTop R₀, eventually_ge_atTop 1] with R hR1 hR
    have hR0 : 0 < R := by linarith
    have hsx : Summable fun u : Site => moll n x (scaled R u) :=
      (hasSum_scaled (test_schwartz _) hR).summable
    have hsy : Summable fun u : Site => moll n y (scaled R u) :=
      (hasSum_scaled (test_schwartz _) hR).summable
    have hprod : Summable fun z : Site × Site => moll n x (scaled R z.1) * moll n y (scaled R z.2) :=
      hsx.mul_of_nonneg hsy (fun u => moll_nonneg _ _ _) fun u => moll_nonneg _ _ _
    have hnear : ∀ z : Site × Site, |moll n x (scaled R z.1) * moll n y (scaled R z.2)
        * (bScale criticalScale R ^ 2 * criticalCorr 2 ![z.1, z.2] - L)|
          ≤ ε * (moll n x (scaled R z.1) * moll n y (scaled R z.2)) := fun z => by
      have h0 : 0 ≤ moll n x (scaled R z.1) * moll n y (scaled R z.2) :=
        mul_nonneg (moll_nonneg _ _ _) (moll_nonneg _ _ _)
      rw [abs_mul, abs_of_nonneg h0, mul_comm]
      rcases eq_or_ne (moll n x (scaled R z.1) * moll n y (scaled R z.2)) 0 with h1 | h1
      · rw [h1, mul_zero, mul_zero]
      · refine mul_le_mul_of_nonneg_right ?_ h0
        have hdist : ∀ (a : Space) (u : Site), moll n a (scaled R u) ≠ 0 →
            ∀ i, |(u i : ℝ) - R * a i| ≤ η * R := fun a u ha i => by
          have h2 : ‖scaled R u - a‖ < mollRadius n := by
            by_contra h3
            exact ha (moll_eq_zero (not_lt.mp h3))
          have h4 : |(scaled R u - a) i| ≤ ‖scaled R u - a‖ := by
            simpa using PiLp.norm_apply_le (scaled R u - a) i
          have h5 : (u i : ℝ) - R * a i = R * (scaled R u - a) i := by
            rw [PiLp.sub_apply]
            change _ = R * ((u i : ℝ) / R - a i)
            field_simp
          rw [h5, abs_mul, abs_of_pos hR0, mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith) hR0.le
        have h2 := h R hR1 ![z.1, z.2] fun i a => by
          fin_cases i
          · exact hdist x z.1 (left_ne_zero_of_mul h1) a
          · exact hdist y z.2 (right_ne_zero_of_mul h1) a
        rwa [scaledMoment_zero_two hin] at h2
    have hT : (∑' u : Site, moll n x (scaled R u)) * (∑' u : Site, moll n y (scaled R u))
        = ∑' z : Site × Site, moll n x (scaled R z.1) * moll n y (scaled R z.2) :=
      hsx.tsum_mul_tsum hsy hprod
    have hR6 : R ^ 6 = R ^ 3 * R ^ 3 := by ring
    have hsumm : Summable fun z : Site × Site => moll n x (scaled R z.1) * moll n y (scaled R z.2)
        * (bScale criticalScale R ^ 2 * criticalCorr 2 ![z.1, z.2] - L) :=
      Summable.of_norm_bounded (hprod.mul_left ε) hnear
    have hsplit : ∀ z : Site × Site, moll n x (scaled R z.1) * moll n y (scaled R z.2)
        * (bScale criticalScale R ^ 2 * criticalCorr 2 ![z.1, z.2])
          = moll n x (scaled R z.1) * moll n y (scaled R z.2)
              * (bScale criticalScale R ^ 2 * criticalCorr 2 ![z.1, z.2] - L)
            + L * (moll n x (scaled R z.1) * moll n y (scaled R z.2)) := fun z => by ring
    rw [latticeMoment_pair hR, div_mul_div_comm, ← hR6, hT, tsum_congr hsplit,
      hsumm.tsum_add (hprod.mul_left L), tsum_mul_left, add_div, mul_div_assoc L,
      add_sub_cancel_right, abs_div, abs_of_pos (by positivity : 0 < R ^ 6), ← mul_div_assoc ε,
      ← tsum_mul_left]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded (hprod.mul_left ε).hasSum hnear
  have hmoll : Tendsto (fun n => c * mollPair (2 * Δ) n n x y) atTop
      (𝓝 (c * ‖x - y‖ ^ (-(2 * Δ)))) :=
    ((tendsto_mollPair hΔ hxy).comp (tendsto_id.prodMk tendsto_id)).const_mul c
  have hLeq : c * ‖x - y‖ ^ (-(2 * Δ)) = L := by
    refine tendsto_nhds_unique hmoll (Metric.tendsto_nhds.mpr fun ε hε => ?_)
    filter_upwards [hclose (ε / 2) (half_pos hε)] with n hn
    rw [Real.dist_eq]
    exact hn.trans_lt (half_lt_self hε)
  rw [hLeq]
  exact hpoint

end IsingMag
