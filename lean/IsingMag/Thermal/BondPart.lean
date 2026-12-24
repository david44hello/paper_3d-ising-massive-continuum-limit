-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.BondOnLine

/-!
# Every bond meets the line

* `RingData.Valid.exists_bond_part`: there is a ring `m₁` such that, for all couplings close to the critical
  one, the conditional mean of every bond has a part on the line on one of the first rings.
* `RingData.BondNumbers`: then the conditional means of all bonds are comparable to the main line on all
  rings.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {Δ E : ℝ} {J : Site → Site → ℝ} {R : ℕ} {x : Site}

/-- The elementary comparison of the three exponential rates. -/
theorem not_le_of_three_rates {κ lam e : ℝ} {m : ℕ} (hlam : 0 < lam) (he : 0 ≤ e) (he' : e ≤ 1 / 1000)
    (hm : 32 < κ * (3 / 2) ^ m) :
    ¬ κ / 2 * (lam ^ 2 * (4 / 5)) ^ m ≤ 2 * (lam / 2) ^ m * (8 * ((1 + e) * lam) ^ m) := by
  intro h
  have h1 : 2 * (lam / 2) ^ m * (8 * ((1 + e) * lam) ^ m)
      = (lam ^ 2) ^ m * (16 * ((1 + e) / 2) ^ m) := by
    rw [show lam / 2 = lam * (1 / 2) by ring, show (1 + e) / 2 = (1 + e) * (1 / 2) by ring,
      show lam ^ 2 = lam * lam by ring]
    simp only [mul_pow]
    ring
  have h2 : κ / 2 * (lam ^ 2 * (4 / 5)) ^ m = (lam ^ 2) ^ m * (κ / 2 * (4 / 5) ^ m) := by
    rw [mul_pow]
    ring
  rw [h1, h2] at h
  have h3 := le_of_mul_le_mul_left h (by positivity)
  have hκ : 0 < κ := by
    by_contra hc
    nlinarith [not_lt.mp hc, pow_pos (show (0 : ℝ) < 3 / 2 by norm_num) m]
  have h4 : (3 / 2 : ℝ) ^ m * ((1 + e) / 2) ^ m ≤ (4 / 5) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) m
  have h5 : 0 < ((1 + e) / 2) ^ m := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ κ / 2 by positivity),
    mul_lt_mul_of_pos_right hm h5]

/-- The printed power of the distance in terms of the rate of the main line. -/
theorem rate_le_rpow {L s₀ E ε' ν : ℝ} {m : ℕ} (hL : 1 < L) (hs : 1 ≤ s₀) (hE : 0 < E)
    (hε : ε' = Real.log (5 / 4) / Real.log L) (hν : 0 < ν) (hν' : ν ≤ 5 * (s₀ * L ^ m)) :
    (5 * s₀) ^ (-(2 * E) - ε') * ((L ^ (-E)) ^ 2 * (4 / 5)) ^ m ≤ ν ^ (-(2 * E) - ε') := by
  have hL0 : 0 < L := by linarith
  have hlog : 0 < Real.log L := Real.log_pos hL
  have hε0 : 0 < ε' := by rw [hε]; exact div_pos (Real.log_pos (by norm_num)) hlog
  have h1 : L ^ (-ε') = 4 / 5 := by
    rw [Real.rpow_neg hL0.le, Real.rpow_def_of_pos hL0, hε, mul_div_cancel₀ _ hlog.ne',
      Real.exp_log (by norm_num)]
    norm_num
  have h2 : (L ^ (-E)) ^ 2 * (4 / 5) = L ^ (-(2 * E) - ε') := by
    rw [← h1, sub_eq_add_neg, Real.rpow_add hL0, ← Real.rpow_natCast (L ^ (-E)) 2, ← Real.rpow_mul hL0.le]
    congr 2
    push_cast
    ring
  rw [h2, Real.rpow_pow_comm hL0.le, ← Real.mul_rpow (by positivity) (by positivity), mul_assoc]
  exact Real.rpow_le_rpow_of_nonpos hν hν' (by linarith)

namespace RingData

variable {D : RingData}

/-- If the conditional mean of a bond is large on the ring `m`, then it has a part on the line on an
earlier ring. -/
theorem Numbers.exists_part {m : ℕ} (hn : D.Numbers E J x m) (h : D.Shape)
    (hJ : IsCoupling 0 criticalCoupling J) {x' : Site} (hx : Adjacent x x')
    (hsize : 2 * ((D.ratio : ℝ) ^ (-E) / 2) ^ m < D.size J x m (centred J (bondSpin x x'))) :
    ∃ j ≤ m, D.size J x j (centred J (bondSpin x x')) / 20
      ≤ |D.part J x j (centred J (bondSpin x x'))| := by
  by_contra! hcon
  have hr : 0 < (D.ratio : ℝ) ^ (-E) := Real.rpow_pos_of_pos (by linarith [h.ratio_ge']) _
  have h1 : ∀ j ≤ m, D.size J x j (centred J (bondSpin x x')) ≤ ((D.ratio : ℝ) ^ (-E) / 2) ^ j * 2 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [pow_zero, one_mul]
      exact (size_le_norm hJ 0 (h.bond_mem J hx 0).isLocal).trans (couplingNorm_centred_bond_le J x x')
    | succ j ih =>
      intro hj
      refine (hn.shrinks j hj _ (h.bond_mem J hx j) (hcon j (by omega))).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
  linarith [h1 m le_rfl]

/-- There is a ring `m₁` such that for all couplings close to the critical one the conditional mean of
every bond has a part on the line on one of the rings through `m₁`, and is not small on the ring `m₁`. -/
theorem Valid.exists_bond_part (h : D.Valid E) (hin : CriticalInputs Δ) (hE : BondLower E) :
    ∃ (m₁ : ℕ) (t₁ c₁ : ℝ), 0 < t₁ ∧ t₁ ≤ criticalCoupling ∧ t₁ ≤ criticalCoupling - D.beta ∧ 0 < c₁ ∧
      ∀ t, 0 ≤ t → t ≤ t₁ → ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J →
        ∀ R : ℕ, D.Good E J R → 100 * D.ratio * D.scale m₁ ≤ R → ∀ x x', Adjacent x x' →
          c₁ ≤ D.size J x m₁ (centred J (bondSpin x x')) ∧
            ∃ j ≤ m₁, D.size J x j (centred J (bondSpin x x')) / 20
              ≤ |D.part J x j (centred J (bondSpin x x'))| := by
  have hs := h.toShape
  have hr := hs.ratio_ge'
  have hb := hs.base_ge
  have hE0 : 0 < E := by linarith [hE.one_lt]
  have hlog : 0 < Real.log (D.ratio : ℝ) := Real.log_pos (by linarith)
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = Real.log (5 / 4) / Real.log (D.ratio : ℝ) := ⟨_, rfl⟩
  have hε0 : 0 < ε' := by rw [hε']; exact div_pos (Real.log_pos (by norm_num)) hlog
  obtain ⟨n₀, hn₀⟩ := hE.bound ε' hε0
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (5 * D.base) ^ (-(2 * E) - ε') := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; exact Real.rpow_pos_of_pos (by linarith) _
  have hlam : 0 < (D.ratio : ℝ) ^ (-E) := Real.rpow_pos_of_pos (by linarith) _
  have htend := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 3 / 2 by norm_num)
  obtain ⟨m, hm1, hm2⟩ := ((htend.eventually_gt_atTop (32 / κ)).and (eventually_ge_atTop n₀)).exists
  have hm3 : 32 < κ * (3 / 2) ^ m := by
    rw [div_lt_iff₀ hκ0] at hm1
    linarith
  obtain ⟨n, hn⟩ : ∃ n, n = ⌈4 * D.scale m⌉₊ := ⟨_, rfl⟩
  have hsm := hs.base_le_scale m
  have hn1 : 4 * D.scale m ≤ n := by rw [hn]; exact Nat.le_ceil _
  have hn2 : (n : ℝ) ≤ 5 * (D.base * (D.ratio : ℝ) ^ m) := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 4 * D.scale m by linarith)
    rw [← hn] at h1
    change (n : ℝ) ≤ 5 * D.scale m
    linarith
  have hnn : n₀ ≤ n := by
    have h1 : (m : ℝ) < (D.ratio : ℝ) ^ m := by
      exact_mod_cast Nat.lt_pow_self (show 1 < D.ratio by have := hs.ratio_ge; omega)
    have h2 : (m : ℝ) ≤ n := by
      refine le_trans ?_ hn1
      rw [scale]
      nlinarith
    exact hm2.trans (by exact_mod_cast h2)
  have hn0 : 0 < (n : ℝ) := by linarith
  have hrate := rate_le_rpow (m := m) (show (1 : ℝ) < D.ratio by linarith)
    (show 1 ≤ D.base by linarith) hE0 hε' hn0 hn2
  rw [← hκ] at hrate
  obtain ⟨t', ht0, ht1, ht⟩ := exists_bond_covariance_lower hin n
    (show 0 < κ * (((D.ratio : ℝ) ^ (-E)) ^ 2 * (4 / 5)) ^ m by positivity)
    fun x x' y y' hxy hx hy => hrate.trans (hn₀ n x x' y y' hnn hxy hx hy)
  refine ⟨m, min t' (criticalCoupling - D.beta), 2 * ((D.ratio : ℝ) ^ (-E) / 2) ^ m,
    lt_min ht0 (sub_pos.mpr h.beta_lt), (min_le_left _ _).trans ht1, min_le_right _ _, by positivity,
    fun t h0 h1 J hJ R hg hR x x' hx => ?_⟩
  have hnum := hg.numbers hs hR
  suffices hsize : 2 * ((D.ratio : ℝ) ^ (-E) / 2) ^ m < D.size J x m (centred J (bondSpin x x')) from
    ⟨hsize.le, (hnum x).exists_part hs hg.coupling hx hsize⟩
  by_contra hcon
  have hy : Adjacent (x + axisPoint n) (x' + axisPoint n) := by
    rw [← adjacent_sub _ _ (axisPoint n), add_sub_cancel_right, add_sub_cancel_right]
    exact hx
  have hyx : ‖scaled 1 (x + axisPoint n - x)‖ = n := by
    rw [add_sub_cancel_left]
    exact siteNorm_axisPoint_nat n
  have hdist : dist x (x + axisPoint n) = n := by
    rw [dist_self_add_right, axisPoint, Pi.norm_single, Int.norm_natCast]
  have hlow := ht t h0 (h1.trans (min_le_left _ _)) J hJ x x' (x + axisPoint n) (x' + axisPoint n)
    hdist hx hy
  have hup := hs.covariance_le hg.coupling m hx hy (by rw [hyx]; exact hn1)
  have hfar : D.size J (x + axisPoint n) m
      (centred J (bondSpin (x + axisPoint n) (x' + axisPoint n)))
        ≤ 8 * ((1 + 2 * D.eps) * (D.ratio : ℝ) ^ (-E)) ^ m := by
    have g1 := (hnum (x + axisPoint n)).size_le 0 m (Nat.zero_le m) le_rfl _ (hs.bond_mem J hy 0)
    have g2 := (hnum (x + axisPoint n)).line_le_pow hs (k := 0) m (by omega)
    have g3 := (hnum (x + axisPoint n)).line_pos m le_rfl
    rw [zero_add, (hnum (x + axisPoint n)).line_zero, mul_one] at g2
    rw [(hnum (x + axisPoint n)).line_zero, div_one] at g1
    have g4 := (size_le_norm (D := D) (x := x + axisPoint n) hg.coupling 0
      (hs.bond_mem J hy 0).isLocal).trans (couplingNorm_centred_bond_le J _ _)
    nlinarith
  have hprod := mul_le_mul (not_lt.mp hcon) hfar (size_nonneg _ _ _ _ _) (by positivity)
  refine not_le_of_three_rates hlam (show 0 ≤ 2 * D.eps by linarith [hs.eps_pos])
    (by linarith [hs.eps_le]) hm3 ?_
  rw [div_mul_eq_mul_div]
  exact hlow.trans (hup.trans hprod)

/-- The conditional means of the bonds at `x` are comparable to the main line on all rings through `m`,
and have a part on the line from the ring `m₁` on. -/
structure BondNumbers (D : RingData) (J : Site → Site → ℝ) (x : Site) (m₁ m : ℕ) (c : ℝ) : Prop where
  lower : ∀ k ≤ m, ∀ x', Adjacent x x' → c * D.line J x k ≤ D.size J x k (centred J (bondSpin x x'))
  upper : ∀ k ≤ m, ∀ x', Adjacent x x' → D.size J x k (centred J (bondSpin x x')) ≤ 8 * D.line J x k
  part_lower : ∀ k, m₁ ≤ k → k ≤ m → ∀ x', Adjacent x x' →
    c * D.line J x k ≤ |D.part J x k (centred J (bondSpin x x'))|

theorem Numbers.bondNumbers {m₁ m : ℕ} {c₁ : ℝ} (hn : D.Numbers E J x m) (h : D.Shape)
    (hJ : IsCoupling 0 criticalCoupling J) (hm : m₁ ≤ m) (hc : 0 < c₁)
    (hpart : ∀ x', Adjacent x x' → c₁ ≤ D.size J x m₁ (centred J (bondSpin x x')) ∧
      ∃ j ≤ m₁, D.size J x j (centred J (bondSpin x x')) / 20
        ≤ |D.part J x j (centred J (bondSpin x x'))|) :
    D.BondNumbers J x m₁ m (c₁ / 40) := by
  have key : ∀ x', Adjacent x x' → ∃ j ≤ m₁, ∀ k, j ≤ k → k ≤ m →
      c₁ / 40 * D.line J x k ≤ |D.part J x k (centred J (bondSpin x x'))| := by
    intro x' hx
    obtain ⟨h1, j, hj, h2⟩ := hpart x' hx
    refine ⟨j, hj, fun k hjk hk => ?_⟩
    refine le_trans ?_ (hn.stays j k hjk hk _ (h.bond_mem J hx j) h2)
    have h3 := h1.trans (h.size_antitone hJ hj (h.bond_mem J hx j).dep)
    have h4 := hn.line_pos j (hj.trans hm)
    have h5 := hn.line_le_one j (hj.trans hm)
    have h6 := hn.line_pos k hk
    have h7 : D.line J x k ≤ D.line J x k / D.line J x j := by
      rw [le_div_iff₀ h4]
      nlinarith
    have h8 := mul_le_mul h7 h3 hc.le (h6.le.trans h7)
    linarith
  refine ⟨fun k hk x' hx => ?_, fun k hk x' hx => ?_, fun k hk hkm x' hx => ?_⟩
  · obtain ⟨j, hj, h1⟩ := key x' hx
    rcases le_or_gt j k with hjk | hjk
    · exact (h1 k hjk hk).trans (hn.abs_part_le 0 k hk _ (h.bond_mem J hx 0))
    · have h2 := (hpart x' hx).1.trans (h.size_antitone hJ (hjk.le.trans hj) (h.bond_mem J hx k).dep)
      have h3 := hn.line_le_one k hk
      have h4 := hn.line_pos k hk
      nlinarith
  · have g1 := hn.size_le 0 k (Nat.zero_le k) hk _ (h.bond_mem J hx 0)
    rw [hn.line_zero, div_one] at g1
    have g3 := hn.line_pos k hk
    have g4 := (size_le_norm (D := D) (x := x) hJ 0
      (h.bond_mem J hx 0).isLocal).trans (couplingNorm_centred_bond_le J _ _)
    nlinarith
  · obtain ⟨j, hj, h1⟩ := key x' hx
    exact h1 k (hj.trans hk) hkm

end RingData

end IsingMag
