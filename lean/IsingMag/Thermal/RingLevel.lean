-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.BondPart

/-!
# Predictions at real radii in terms of the main line

* `exists_ringData`: the printed transport gives valid choices for the chain of rings.
* `D.level r`: the last ring inside the ball of radius `r`.
* `D.Reaches`: the bounds of the chain hold about `x` through the radius `r`.
* `Reaches.le_predNorm`, `Reaches.predNorm_le`: the prediction of a bond at the radius `r` is comparable to
  the main line at the level of `r`.
* `Reaches.ratio_lower`, `Reaches.ratio_upper`, `Reaches.abs_pair_le`: the ratios of predictions, and the
  correlation of an even function near `x` with a function far from `x`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E : ℝ}

/-- The printed transport between rings gives valid choices. -/
theorem exists_ringData (hT : SimpleTransport E) : ∃ D : RingData, D.Valid E := by
  obtain ⟨L₀, hT⟩ := hT
  have hL8 : 8 ≤ max L₀ 8 := le_max_right _ _
  obtain ⟨η₀, hη₀, hT⟩ := hT (max L₀ 8) (le_max_left _ _)
  have hL : (1 : ℝ) < (max L₀ 8 : ℕ) := by exact_mod_cast (show 1 < max L₀ 8 by omega)
  have h1 : 1 < ((max L₀ 8 : ℕ) : ℝ) ^ (1 / 100 : ℝ) := Real.one_lt_rpow hL (by norm_num)
  have h2 : ((max L₀ 8 : ℕ) : ℝ) ^ (-(1 / 100) : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hL (by norm_num)
  obtain ⟨ε, hε0, hε1, hε2, hε3, hε4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2000 ∧ ε ≤ √η₀ ∧
      1 + 2 * ε ≤ ((max L₀ 8 : ℕ) : ℝ) ^ (1 / 100 : ℝ) ∧
      ((max L₀ 8 : ℕ) : ℝ) ^ (-(1 / 100) : ℝ) ≤ 1 - 2 * ε := by
    refine ⟨min (min (1 / 2000) √η₀) (min ((((max L₀ 8 : ℕ) : ℝ) ^ (1 / 100 : ℝ) - 1) / 2)
      ((1 - ((max L₀ 8 : ℕ) : ℝ) ^ (-(1 / 100) : ℝ)) / 2)), ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (by norm_num) (Real.sqrt_pos.mpr hη₀))
        (lt_min (by linarith) (by linarith))
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · have h := (min_le_right (min (1 / 2000) √η₀)
        (min ((((max L₀ 8 : ℕ) : ℝ) ^ (1 / 100 : ℝ) - 1) / 2)
          ((1 - ((max L₀ 8 : ℕ) : ℝ) ^ (-(1 / 100) : ℝ)) / 2))).trans (min_le_left _ _)
      linarith
    · have h := (min_le_right (min (1 / 2000) √η₀)
        (min ((((max L₀ 8 : ℕ) : ℝ) ^ (1 / 100 : ℝ) - 1) / 2)
          ((1 - ((max L₀ 8 : ℕ) : ℝ) ^ (-(1 / 100) : ℝ)) / 2))).trans (min_le_right _ _)
      linarith
  have hη : ε ^ 2 ≤ η₀ := by
    have h := pow_le_pow_left₀ hε0.le hε2 2
    rwa [Real.sq_sqrt hη₀.le] at h
  obtain ⟨a, ha0, ha1, n, f, P, s₀, δ₀, β₀, hδ, hβ, hf, hP, hT⟩ := hT (ε ^ 2) (by positivity) hη
  refine ⟨⟨ε, a, max s₀ (max 16 (1 / a)), δ₀, β₀, max L₀ 8, n, f, P⟩,
    ⟨hL8, hε0, hε1, ha0, ha1, ?_, ?_, fun i => (hf i).2, hP⟩, hε3, hε4, hδ, hβ,
    fun β h0 h3 h4 J hJ R hR => ⟨hJ.mono h0 le_rfl, fun z s hs hsR =>
      hT β h3 h4 J hJ R hR z s ((le_max_left _ _).trans hs) hsR⟩⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · have h : 1 / a ≤ max s₀ (max 16 (1 / a)) := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ ha0] at h
    change 1 ≤ a * max s₀ (max 16 (1 / a))
    linarith

namespace RingData

variable {D : RingData} {J : Site → Site → ℝ} {x x' : Site} {m₁ : ℕ} {c : ℝ}

/-- The last ring inside the ball of radius `r`, and `0` for small `r`. -/
noncomputable def level (D : RingData) (r : ℝ) : ℕ := Nat.log D.ratio ⌊r / (2 * D.base)⌋₊

/-- The smallest ratio of consecutive values on the main line. -/
noncomputable def rho (D : RingData) (E : ℝ) : ℝ := (1 - 2 * D.eps) * (D.ratio : ℝ) ^ (-E)

/-- The constant `2 L s₀` between powers of `L` and ratios of radii. -/
noncomputable def spread (D : RingData) : ℝ := 2 * D.ratio * D.base

namespace Shape

theorem rho_pos (h : D.Shape) : 0 < D.rho E :=
  mul_pos (by linarith [h.eps_le]) (Real.rpow_pos_of_pos (by linarith [h.ratio_ge']) _)

theorem rho_le_one (h : D.Shape) (hE : 0 < E) : D.rho E ≤ 1 := by
  have h1 : (D.ratio : ℝ) ^ (-E) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [h.ratio_ge']) (by linarith)
  have h2 := h.eps_pos
  have h3 := h.eps_le
  exact mul_le_one₀ (by linarith) (Real.rpow_nonneg (by linarith [h.ratio_ge']) _) h1

theorem one_le_spread (h : D.Shape) : 1 ≤ D.spread := by
  rw [spread]
  nlinarith [h.ratio_ge', h.base_ge]

theorem level_mono (h : D.Shape) {u r : ℝ} (hur : u ≤ r) : D.level u ≤ D.level r :=
  Nat.log_mono_right (Nat.floor_le_floor
    (div_le_div_of_nonneg_right hur (by linarith [h.base_ge])))

theorem lt_scale (h : D.Shape) {r : ℝ} (hr : 0 ≤ r) : r < 2 * D.scale (D.level r + 1) := by
  have hb := h.base_ge
  have h1 := Nat.lt_pow_succ_log_self (b := D.ratio) (by have := h.ratio_ge; omega)
    ⌊r / (2 * D.base)⌋₊
  rw [Nat.floor_lt (by positivity), div_lt_iff₀ (by linarith), Nat.succ_eq_add_one] at h1
  push_cast at h1
  rw [scale]
  change r < 2 * (D.base * (D.ratio : ℝ) ^ (Nat.log D.ratio ⌊r / (2 * D.base)⌋₊ + 1))
  linarith

theorem two_mul_scale_le (h : D.Shape) {r : ℝ} (hr : 0 ≤ r) (hl : D.level r ≠ 0) :
    2 * D.scale (D.level r) ≤ r := by
  have hb := h.base_ge
  have h0 : ⌊r / (2 * D.base)⌋₊ ≠ 0 := by
    intro h0
    exact hl (by rw [level, h0, Nat.log_zero_right])
  have h1 : ((D.ratio ^ Nat.log D.ratio ⌊r / (2 * D.base)⌋₊ : ℕ) : ℝ) ≤ r / (2 * D.base) :=
    (Nat.cast_le.mpr (Nat.pow_log_le_self D.ratio h0)).trans (Nat.floor_le (by positivity))
  rw [le_div_iff₀ (by linarith)] at h1
  push_cast at h1
  rw [scale]
  change 2 * (D.base * (D.ratio : ℝ) ^ (Nat.log D.ratio ⌊r / (2 * D.base)⌋₊)) ≤ r
  linarith

theorem scale_level_le (h : D.Shape) {r : ℝ} (hr : 1 ≤ r) : D.scale (D.level r) ≤ D.base * r := by
  have hb := h.base_ge
  by_cases hl : D.level r = 0
  · rw [hl, scale_zero]
    nlinarith
  · nlinarith [h.two_mul_scale_le (by linarith) hl]

theorem level_four (h : D.Shape) : D.level 4 = 0 := by
  by_contra hl
  linarith [h.two_mul_scale_le (by norm_num) hl, h.base_le_scale (D.level 4), h.base_ge]

theorem scale_add (_h : D.Shape) (k j : ℕ) : D.scale (k + j) = D.scale k * (D.ratio : ℝ) ^ j := by
  rw [scale, scale, pow_add, mul_assoc]

/-- The power of `L` between two levels is at most a constant times the ratio of the radii. -/
theorem pow_level_le (h : D.Shape) {u r : ℝ} (hu : 1 ≤ u) (hur : u ≤ r) :
    (D.ratio : ℝ) ^ (D.level r - D.level u) ≤ D.spread * (r / u) := by
  have h1 := h.lt_scale (show 0 ≤ u by linarith)
  have h2 := h.scale_level_le (hu.trans hur)
  have h3 := h.scale_add (D.level u) (D.level r - D.level u)
  rw [Nat.add_sub_cancel' (h.level_mono hur)] at h3
  rw [scale_succ] at h1
  have hs := h.scale_pos (D.level u)
  have hp : 0 < (D.ratio : ℝ) ^ (D.level r - D.level u) := pow_pos (by linarith [h.ratio_ge']) _
  rw [spread, mul_div_assoc', le_div_iff₀ (by linarith)]
  rw [h3] at h2
  have h4 : (D.ratio : ℝ) ^ (D.level r - D.level u) * u
      ≤ (D.ratio : ℝ) ^ (D.level r - D.level u) * (2 * (D.ratio * D.scale (D.level u))) :=
    mul_le_mul_of_nonneg_left h1.le hp.le
  have h5 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * D.ratio by linarith [h.ratio_ge'])
  linarith

/-- The ratio of the radii is at most a constant times the power of `L` between their levels. -/
theorem ratio_le_pow_level (h : D.Shape) {u r : ℝ} (hu : 1 ≤ u) (hur : u ≤ r) :
    r / u ≤ D.spread * (D.ratio : ℝ) ^ (D.level r - D.level u) := by
  have h1 := h.lt_scale (show 0 ≤ r by linarith)
  have h2 := h.scale_level_le hu
  have h3 := h.scale_add (D.level u) (D.level r - D.level u)
  rw [Nat.add_sub_cancel' (h.level_mono hur)] at h3
  rw [scale_succ, h3] at h1
  have hp : 0 < (D.ratio : ℝ) ^ (D.level r - D.level u) := pow_pos (by linarith [h.ratio_ge']) _
  rw [div_le_iff₀ (by linarith), spread]
  have h5 := mul_le_mul_of_nonneg_left h2
    (show 0 ≤ 2 * D.ratio * (D.ratio : ℝ) ^ (D.level r - D.level u) by
      have := h.ratio_ge'; positivity)
  linarith

theorem level_add_two (h : D.Shape) {r : ℝ} (hr : 0 ≤ r) : 4 * r ≤ D.scale (D.level r + 2) := by
  have h1 := h.lt_scale hr
  have h2 := h.eight_mul_scale_le (show D.level r + 1 < D.level r + 2 by omega)
  linarith

end Shape

/-- The bounds of the chain hold about `x` through the radius `r`. -/
def Reaches (D : RingData) (E : ℝ) (J : Site → Site → ℝ) (x : Site) (m₁ : ℕ) (c r : ℝ) : Prop :=
  ∃ m, D.level r + 2 ≤ m ∧ m₁ ≤ m ∧ D.Numbers E J x m ∧ D.BondNumbers J x m₁ m c

theorem Reaches.anti (h : D.Shape) {u r : ℝ} (hr : D.Reaches E J x m₁ c r) (hur : u ≤ r) :
    D.Reaches E J x m₁ c u := by
  obtain ⟨m, h1, h2⟩ := hr
  exact ⟨m, (Nat.add_le_add_right (h.level_mono hur) 2).trans h1, h2⟩

theorem Reaches.line_pos {r : ℝ} (hr : D.Reaches E J x m₁ c r) {k : ℕ} (hk : k ≤ D.level r + 2) :
    0 < D.line J x k := by
  obtain ⟨m, h1, -, hn, -⟩ := hr
  exact hn.line_pos k (hk.trans h1)

/-- The prediction of a bond is at most the main line at the level of the radius. -/
theorem Reaches.predNorm_le (h : D.Shape) (hJ : IsCoupling 0 criticalCoupling J) {r : ℝ} (hr4 : 4 ≤ r)
    (hr : D.Reaches E J x m₁ c r) (hx : Adjacent x x') :
    predNorm J x x' r ≤ 8 * D.line J x (D.level r) := by
  obtain ⟨m, h1, -, hn, hb⟩ := hr
  by_cases hl : D.level r = 0
  · rw [hl, hn.line_zero]
    linarith [predNorm_le_one hJ x x' r]
  · refine le_trans ?_ (hb.upper (D.level r) (by omega) x' hx)
    refine couplingNorm_predict_le_predict hJ (h.encloses _ x) (h.bond_mem J hx _).dep ?_
    refine Finset.disjoint_left.mpr fun y hy => h.notMem_core ?_
    rw [max_eq_left hr4] at hy
    exact (h.two_mul_scale_le (by linarith) hl).trans (mem_eRim.mp hy).1

/-- The prediction of a bond is at least a constant times the main line at the level of the radius. -/
theorem Reaches.le_predNorm (h : D.Shape) (hJ : IsCoupling 0 criticalCoupling J) (hc : 0 < c) {r : ℝ}
    (hr4 : 4 ≤ r) (hr : D.Reaches E J x m₁ c r) (hx : Adjacent x x') :
    c * D.rho E ^ 2 * D.line J x (D.level r) ≤ predNorm J x x' r := by
  obtain ⟨m, h1, -, hn, hb⟩ := hr
  have h2 := hn.pow_le_line h (k := D.level r) 2 h1
  have h3 := hb.lower (D.level r + 2) h1 x' hx
  have h4 : D.size J x (D.level r + 2) (centred J (bondSpin x x')) ≤ predNorm J x x' r := by
    refine couplingNorm_predict_bond_le hJ hx hr4 fun y hy => ?_
    linarith [h.lt_of_mem_ring hy, h.level_add_two (show 0 ≤ r by linarith)]
  have h5 := mul_le_mul_of_nonneg_left h2 hc.le
  rw [← mul_assoc] at h5
  exact h5.trans (h3.trans h4)

theorem Reaches.predNorm_pos (h : D.Shape) (hJ : IsCoupling 0 criticalCoupling J) (hc : 0 < c) {r : ℝ}
    (hr4 : 4 ≤ r) (hr : D.Reaches E J x m₁ c r) (hx : Adjacent x x') : 0 < predNorm J x x' r :=
  lt_of_lt_of_le (mul_pos (mul_pos hc (pow_pos h.rho_pos 2)) (hr.line_pos (by omega)))
    (hr.le_predNorm h hJ hc hr4 hx)

/-! ### The rates of the main line -/

theorem Valid.line_upper (h : D.Valid E) {m k l : ℕ} (hn : D.Numbers E J x m) (hkl : k ≤ l)
    (hl : l ≤ m) :
    D.line J x l ≤ ((D.ratio : ℝ) ^ (l - k)) ^ (-E + 1 / 100) * D.line J x k := by
  have hr := h.ratio_ge'
  have h1 := hn.line_le_pow h.toShape (k := k) (l - k) (by omega)
  rw [Nat.add_sub_cancel' hkl] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hn.line_pos k (hkl.trans hl)).le)
  rw [← Real.rpow_pow_comm (by linarith)]
  refine pow_le_pow_left₀ (mul_nonneg (by linarith [h.eps_pos]) (Real.rpow_nonneg (by linarith) _)) ?_ _
  rw [add_comm (-E), Real.rpow_add (by linarith)]
  exact mul_le_mul_of_nonneg_right h.up (Real.rpow_nonneg (by linarith) _)

theorem Valid.line_lower (h : D.Valid E) {m k l : ℕ} (hn : D.Numbers E J x m) (hkl : k ≤ l)
    (hl : l ≤ m) :
    D.line J x k ≤ ((D.ratio : ℝ) ^ (l - k)) ^ (E + 1 / 100) * D.line J x l := by
  have hr := h.ratio_ge'
  have h1 := hn.pow_le_line h.toShape (k := k) (l - k) (by omega)
  rw [Nat.add_sub_cancel' hkl] at h1
  have hp : 0 < (D.ratio : ℝ) ^ (l - k) := pow_pos (by linarith) _
  have h2 : ((D.ratio : ℝ) ^ (l - k)) ^ (-(E + 1 / 100))
      ≤ ((1 - 2 * D.eps) * (D.ratio : ℝ) ^ (-E)) ^ (l - k) := by
    rw [← Real.rpow_pow_comm (by linarith)]
    refine pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) ?_ _
    rw [neg_add, add_comm (-E), Real.rpow_add (by linarith)]
    exact mul_le_mul_of_nonneg_right h.down (Real.rpow_nonneg (by linarith) _)
  have h3 := (mul_le_mul_of_nonneg_right h2 (hn.line_pos k (hkl.trans hl)).le).trans h1
  rw [Real.rpow_neg hp.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hp _)] at h3
  exact h3

/-- The constant in the bounds for the ratios. -/
noncomputable def ratioConst (D : RingData) (E c : ℝ) : ℝ :=
  8 * D.spread ^ (E + 1 / 100) / (c * D.rho E ^ 2)

theorem Reaches.ratio_lower (h : D.Valid E) (hE : 0 < E) (hJ : IsCoupling 0 criticalCoupling J)
    (hc : 0 < c) {u r : ℝ} (hu4 : 4 ≤ u) (hur : u ≤ r) (hr : D.Reaches E J x m₁ c r)
    (hx : Adjacent x x') :
    predNorm J x x' u ≤ D.ratioConst E c * (r / u) ^ (E + 1 / 100) * predNorm J x x' r := by
  have hs := h.toShape
  have h1 := (hr.anti hs hur).predNorm_le hs hJ hu4 hx
  have h2 := hr.le_predNorm hs hJ hc (hu4.trans hur) hx
  have h5 := hs.one_le_spread
  have h6 : 0 < c * D.rho E ^ 2 := mul_pos hc (pow_pos hs.rho_pos 2)
  have h7 : 0 ≤ r / u := div_nonneg (by linarith) (by linarith)
  have h4 : (((D.ratio : ℝ) ^ (D.level r - D.level u)) ^ (E + 1 / 100))
      ≤ D.spread ^ (E + 1 / 100) * (r / u) ^ (E + 1 / 100) := by
    rw [← Real.mul_rpow (by linarith) h7]
    exact Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) _)
      (hs.pow_level_le (by linarith) hur) (by linarith)
  obtain ⟨m, hm, -, hn, -⟩ := hr
  have h3 := h.line_lower hn (hs.level_mono hur) (by omega)
  have h8 := hn.line_pos (D.level r) (by omega)
  have h9 : D.line J x (D.level r) ≤ predNorm J x x' r / (c * D.rho E ^ 2) := by
    rw [le_div_iff₀ h6]
    linarith
  calc predNorm J x x' u ≤ 8 * D.line J x (D.level u) := h1
    _ ≤ 8 * (D.spread ^ (E + 1 / 100) * (r / u) ^ (E + 1 / 100)
        * (predNorm J x x' r / (c * D.rho E ^ 2))) := by
      refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by norm_num)
      exact mul_le_mul h4 h9 h8.le (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg h7 _))
    _ = D.ratioConst E c * (r / u) ^ (E + 1 / 100) * predNorm J x x' r := by
      rw [ratioConst]
      ring

theorem Reaches.ratio_upper (h : D.Valid E) (hE : 1 < E) (hJ : IsCoupling 0 criticalCoupling J)
    (hc : 0 < c) {u r : ℝ} (hu4 : 4 ≤ u) (hur : u ≤ r) (hr : D.Reaches E J x m₁ c r)
    (hx : Adjacent x x') :
    predNorm J x x' r ≤ D.ratioConst E c * (r / u) ^ (-E + 1 / 100) * predNorm J x x' u := by
  have hs := h.toShape
  have h1 := hr.predNorm_le hs hJ (hu4.trans hur) hx
  have h2 := (hr.anti hs hur).le_predNorm hs hJ hc hu4 hx
  have h5 := hs.one_le_spread
  have h6 : 0 < c * D.rho E ^ 2 := mul_pos hc (pow_pos hs.rho_pos 2)
  have h7 : 0 < r / u := div_pos (by linarith) (by linarith)
  have hp : 0 < (D.ratio : ℝ) ^ (D.level r - D.level u) := pow_pos (by linarith [hs.ratio_ge']) _
  have h4 : (((D.ratio : ℝ) ^ (D.level r - D.level u)) ^ (-E + 1 / 100))
      ≤ D.spread ^ (E + 1 / 100) * (r / u) ^ (-E + 1 / 100) := by
    have g1 : (r / u) / D.spread ≤ (D.ratio : ℝ) ^ (D.level r - D.level u) := by
      rw [div_le_iff₀ (by linarith), mul_comm]
      exact hs.ratio_le_pow_level (by linarith) hur
    have g2 := Real.rpow_le_rpow_of_nonpos (div_pos h7 (by linarith)) g1
      (show -E + 1 / 100 ≤ 0 by linarith)
    refine g2.trans ?_
    rw [Real.div_rpow h7.le (by linarith), div_eq_mul_inv, ← Real.rpow_neg (by linarith), mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h5 (by linarith))
      (Real.rpow_nonneg h7.le _)
  obtain ⟨m, hm, -, hn, -⟩ := hr
  have hlev := hs.level_mono hur
  have h3 := h.line_upper hn hlev (by omega)
  have h8 := hn.line_pos (D.level u) (by omega)
  have h9 : D.line J x (D.level u) ≤ predNorm J x x' u / (c * D.rho E ^ 2) := by
    rw [le_div_iff₀ h6]
    linarith
  calc predNorm J x x' r ≤ 8 * D.line J x (D.level r) := h1
    _ ≤ 8 * (D.spread ^ (E + 1 / 100) * (r / u) ^ (-E + 1 / 100)
        * (predNorm J x x' u / (c * D.rho E ^ 2))) := by
      refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by norm_num)
      exact mul_le_mul h4 h9 h8.le (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg h7.le _))
    _ = D.ratioConst E c * (r / u) ^ (-E + 1 / 100) * predNorm J x x' u := by
      rw [ratioConst]
      ring

/-! ### Even functions near `x` and functions far from `x` -/

theorem Shape.ball_mem (h : D.Shape) {u : ℝ} (hu : 0 ≤ u) {k : ℕ} (hk : D.level u + 2 ≤ k)
    {f : (Site → Bool) → ℝ} (hf : IsCentredEven (couplingState J : Measure (Site → Bool))
      {y | ‖scaled 1 (y - x)‖ ≤ u} f) :
    IsCentredEven (couplingState J : Measure (Site → Bool))
      ((D.core k x ∪ D.ring k x : Finset Site) : Set Site) f := by
  refine hf.mono fun y hy => Finset.mem_coe.mpr (Finset.mem_union_left _ (h.mem_core ?_))
  have h1 := h.level_add_two hu
  have h2 := h.scale_mono hk
  have h3 : ‖scaled 1 (y - x)‖ ≤ u := hy
  linarith

theorem Shape.dependsOn_compl_core (h : D.Shape) {r : ℝ} (hr : 0 ≤ r) (hl : D.level r ≠ 0)
    {g : (Site → Bool) → ℝ} (hg : DependsOn g {y | r ≤ ‖scaled 1 (y - x)‖}) :
    DependsOn g ((D.core (D.level r) x : Set Site)ᶜ) :=
  fun _ _ hs => hg fun y hy => hs y fun hy' =>
    h.notMem_core ((h.two_mul_scale_le hr hl).trans hy) (Finset.mem_coe.mp hy')

/-- The constant in the bound for pairs of functions. -/
noncomputable def pairConst (D : RingData) (E c : ℝ) : ℝ := 32 / (D.rho E ^ 2 * (c * D.rho E ^ 2))

theorem Reaches.abs_pair_le (h : D.Valid E) (hE : 0 < E) (hJ : IsCoupling 0 criticalCoupling J)
    (hc : 0 < c) {u r : ℝ} (hu4 : 4 ≤ u) (hur : u ≤ r) (hr : D.Reaches E J x m₁ c r)
    (hx : Adjacent x x') {f g : (Site → Bool) → ℝ}
    (hf : IsCentredEven (couplingState J : Measure (Site → Bool)) {y | ‖scaled 1 (y - x)‖ ≤ u} f)
    (hg : IsLocal g) (hg' : DependsOn g {y | r ≤ ‖scaled 1 (y - x)‖}) :
    |couplingMean J fun σ => f σ * g σ|
      ≤ D.pairConst E c * (predNorm J x x' r / predNorm J x x' u) * couplingNorm J f
        * couplingNorm J g := by
  have hs := h.toShape
  have hρ := hs.rho_pos (E := E)
  have hρ1 := hs.rho_le_one hE
  have hu := hr.anti hs hur
  have hDu := hu.predNorm_pos hs hJ hc hu4 hx
  have h1 := hu.predNorm_le hs hJ hu4 hx
  have h2 := hr.le_predNorm hs hJ hc (hu4.trans hur) hx
  have hlev := hs.level_mono hur
  have hf2 := hs.ball_mem (by linarith) le_rfl hf
  have hfl := hf2.isLocal
  obtain ⟨m, hm, -, hn, -⟩ := hr
  have hlu := hn.line_pos (D.level u) (by omega)
  have hlr := hn.line_pos (D.level r) (by omega)
  have hnf := stateNorm_nonneg (couplingState J : Measure (Site → Bool)) f
  have hng := stateNorm_nonneg (couplingState J : Measure (Site → Bool)) g
  obtain ⟨c', hc'⟩ : ∃ c', c' = c * D.rho E ^ 2 := ⟨_, rfl⟩
  have hc0 : 0 < c' := by rw [hc']; positivity
  rw [← hc'] at h2
  -- the ratio of the main line is bounded by the ratio of the predictions
  have hquot : D.line J x (D.level r) / D.line J x (D.level u)
      ≤ 8 / c' * (predNorm J x x' r / predNorm J x x' u) := by
    rw [div_mul_div_comm, div_le_div_iff₀ hlu (mul_pos hc0 hDu)]
    have g1 := mul_le_mul h2 h1 hDu.le (le_trans (by positivity) h2)
    linarith
  have hkey : |couplingMean J fun σ => f σ * g σ|
      ≤ 4 / D.rho E ^ 2 * (D.line J x (D.level r) / D.line J x (D.level u)) * couplingNorm J f
        * couplingNorm J g := by
    rcases le_or_gt (D.level u + 2) (D.level r) with hcase | hcase
    · have g1 := hs.abs_couplingMean_mul_le hJ (hs.dependsOn hcase hf2.dep) hg
        (hs.dependsOn_compl_core (by linarith) (by omega) hg')
      refine g1.trans (mul_le_mul_of_nonneg_right ?_ hng)
      have g2 := hn.size_le (D.level u + 2) (D.level r) hcase (by omega) f hf2
      have g3 := hn.pow_le_line hs (k := D.level u) 2 (by omega)
      have g4 := size_le_norm (D := D) (x := x) hJ (D.level u + 2) hfl
      have g5 := hn.line_pos (D.level u + 2) (by omega)
      have g6 : D.line J x (D.level r) / D.line J x (D.level u + 2)
          ≤ D.line J x (D.level r) / (D.rho E ^ 2 * D.line J x (D.level u)) :=
        div_le_div_of_nonneg_left hlr.le (by positivity) g3
      calc D.size J x (D.level r) f
          ≤ 4 * (D.line J x (D.level r) / D.line J x (D.level u + 2)) * D.size J x (D.level u + 2) f := g2
        _ ≤ 4 * (D.line J x (D.level r) / (D.rho E ^ 2 * D.line J x (D.level u))) * couplingNorm J f :=
          mul_le_mul (mul_le_mul_of_nonneg_left g6 (by norm_num)) g4 (size_nonneg _ _ _ _ _)
            (by positivity)
        _ = 4 / D.rho E ^ 2 * (D.line J x (D.level r) / D.line J x (D.level u)) * couplingNorm J f := by
          field_simp
    · have g1 : |couplingMean J fun σ => f σ * g σ| ≤ couplingNorm J f * couplingNorm J g :=
        abs_integral_mul_le hfl hg
      refine g1.trans (mul_le_mul_of_nonneg_right ?_ hng)
      refine le_mul_of_one_le_left hnf ?_
      have g2 := hn.pow_le_line hs (k := D.level u) (D.level r - D.level u) (by omega)
      rw [Nat.add_sub_cancel' hlev] at g2
      have g3 : D.rho E ^ 2 ≤ D.rho E ^ (D.level r - D.level u) :=
        pow_le_pow_of_le_one hρ.le hρ1 (by omega)
      have g4 : D.rho E ^ 2 * D.line J x (D.level u) ≤ D.line J x (D.level r) :=
        (mul_le_mul_of_nonneg_right g3 hlu.le).trans g2
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
      linarith
  refine hkey.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hnf) hng)
  refine (mul_le_mul_of_nonneg_left hquot (by positivity)).trans (le_of_eq ?_)
  rw [pairConst, ← hc']
  field_simp
  ring

end RingData

end IsingMag
