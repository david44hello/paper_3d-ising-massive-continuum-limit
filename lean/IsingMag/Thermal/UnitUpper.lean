-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.UnitDrop
public import IsingMag.Thermal.UnitScale
public import IsingMag.Thermal.ResponseBounds

/-!
# The unit of the temperature

* `exists_unit_upper`: if the pair function at `β_c - t` is stable through `n`, then `t W(n)` is bounded.  At
  the time `a / W(r)` the bonds near a cube of radius of order `r` lower the second moment of the sum of its
  spins by a fixed fraction.  Stability at a small tolerance excludes this.
* `exists_unitBounds`: all statements on the first loss with one choice of the constants.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {Δ E : ℝ}

/-- If the pair function is stable at a small tolerance through a multiple of `r`, then `t W(r)` is at most the
constant `a₁` of the comparison of prediction norms. -/
theorem RingData.Setup.exists_critWeight_bound {D : RingData} {t₁ c C₁ a₁ C₂ : ℝ} {R₁ m₁ : ℕ}
    (h : D.Setup E t₁ R₁ m₁ c) (hin : CriticalInputs Δ) (hb : ResponseBounds E D.delta t₁ R₁ C₁)
    (ha₁ : 0 < a₁) (hC₂ : 1 ≤ C₂)
    (hcomp : ∀ (t : ℝ) (R : ℕ), Admissible D.delta t₁ R₁ t R → ∀ r : ℝ, 1 ≤ r → C₂ * r ≤ R →
      t * critWeight r ≤ a₁ → ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J →
        ∀ x x' : Site, Adjacent x x' →
          critNorm r ≤ C₂ * predNorm J x x' r ∧ predNorm J x x' r ≤ C₂ * critNorm r) :
    ∃ (δ₁ : ℝ) (L r₀ : ℕ), 0 < δ₁ ∧ δ₁ ≤ D.delta ∧ 1 ≤ L ∧ 1 ≤ r₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₁ →
      ∀ t, 0 ≤ t → t ≤ t₁ → D.beta ≤ criticalCoupling - t → ∀ n r : ℕ, r₀ ≤ r → L * r ≤ n → R₁ ≤ n →
        IsStableThrough (criticalCoupling - t) δ n → t * critWeight r ≤ a₁ := by
  obtain ⟨ε, K, hA⟩ := exists_avgBounds criticalCoupling_nonneg hin.pair hin.ratio
  have hK := hA.one_le
  obtain ⟨c₇, K₇, r₀, hc₇, hK₇, hr₀, hresp⟩ := h.exists_unit_response hin
  set g : ℝ := 1 / 16 * (c₇ / C₂) * a₁ with hg
  have hg0 : 0 < g := by positivity
  set q : ℝ := 216 * 64 * K ^ 3 with hq
  have hq0 : 0 < q := by positivity
  set L : ℕ := max 4 (max ⌈C₂⌉₊ ⌈K₇⌉₊) with hL
  have hL4 : 4 ≤ L := le_max_left _ _
  have hLC : C₂ ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _))
  have hLK : K₇ ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
  refine ⟨min D.delta (g / (2 * q)), L, r₀, lt_min h.valid.delta_pos (by positivity), min_le_left _ _,
    by omega, by omega, ?_⟩
  intro δ hδ hδ₁ t ht ht₁ hβ n r hr hrn hRn hs
  by_contra hgt
  rw [not_le] at hgt
  have hr4 : 4 ≤ r := hr₀.trans hr
  have hr4' : (4 : ℝ) ≤ r := by exact_mod_cast hr4
  have hLn : (L : ℝ) * r ≤ n := by exact_mod_cast hrn
  have hW : 0 < critWeight r := critWeight_pos hb (by linarith)
  -- the smaller time
  set t' : ℝ := a₁ / critWeight r with ht'
  have ht'0 : 0 < t' := div_pos ha₁ hW
  have ht't : t' ≤ t := by rw [ht', div_le_iff₀ hW]; exact hgt.le
  have ht'c : t' ≤ criticalCoupling := (ht't.trans ht₁).trans h.time_le
  have hs' : IsStableThrough (criticalCoupling - t') δ n :=
    IsStableThrough.mono_time (by linarith [h.time_le]) ht't hs
  have hadm : Admissible D.delta t₁ R₁ t' n :=
    ⟨ht'0.le, ht't.trans ht₁, hRn, hs'.mono_tolerance (hδ₁.trans (min_le_left _ _))⟩
  have htW : t' * critWeight r = a₁ := by rw [ht']; field_simp
  -- the response of the bonds
  set A := cubeAverage criticalCorr r with hAdef
  have hA0 : 0 < A := avg_pos criticalCoupling_nonneg (by omega)
  set d : ℝ := c₇ * ((r : ℝ) ^ 6 * A) * (critNorm r / C₂) with hd
  have hd0 : 0 < d := by have := critNorm_pos hb r; positivity
  have hdrop := unit_sq_drop_ge ht'0.le ht'c (r : ℝ) (closedCube 0 (2 * r)) (d := d)
    (fun J hJ u hu => by
      have h1 := hresp t' n hadm (by linarith) J hJ r hr
        ((mul_le_mul_of_nonneg_right hLK (by linarith)).trans hLn) u (u + axisPoint 1)
        (adjacent_add_axisPoint u) (by have := mem_eBall.mp hu; rw [sub_zero] at this; exact this.le)
      refine le_trans ?_ h1
      have h2 := (hcomp t' n hadm r (by linarith)
        ((mul_le_mul_of_nonneg_right hLC (by linarith)).trans hLn) htW.le J hJ u _
        (adjacent_add_axisPoint u)).1
      rw [hd]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_iff₀ (by linarith), mul_comm]
      exact h2)
  have hlow := unit_coupling_sq_le_lowered ht'0.le ht'c (eBall 0 (r : ℝ)) (closedCube 0 (2 * r))
  have hup := unit_sq_drop_le hA hδ.le (by linarith : 0 ≤ criticalCoupling - t')
    (show 1 ≤ 2 * r by omega) (show 2 * (2 * r) ≤ n by nlinarith) hs'
  have hcard := unit_card_eBall_ge (show 2 ≤ r by omega)
  have hA2 : cubeAverage criticalCorr (2 * r) ≤ K * A :=
    hA.avg_le criticalCoupling_nonneg (by omega) (by omega)
  have h1 : g * ((r : ℝ) ^ 6 * A) ≤ 1 / 2 * (t' * ((eBall 0 (r : ℝ)).card * d)) := by
    calc g * ((r : ℝ) ^ 6 * A)
        = 1 / 16 * (c₇ / C₂) * (t' * critWeight r) * ((r : ℝ) ^ 6 * A) := by rw [hg, htW]
      _ = 1 / 2 * (t' * ((r : ℝ) ^ 3 / 8 * d)) := by rw [critWeight, hd]; ring
      _ ≤ _ := by gcongr
  have h2 : δ * K * (216 * K * (((2 * r : ℕ) : ℝ) ^ 6 * cubeAverage criticalCorr (2 * r)))
      ≤ δ * q * ((r : ℝ) ^ 6 * A) := by
    calc δ * K * (216 * K * (((2 * r : ℕ) : ℝ) ^ 6 * cubeAverage criticalCorr (2 * r)))
        ≤ δ * K * (216 * K * (((2 * r : ℕ) : ℝ) ^ 6 * (K * A))) := by gcongr
      _ = _ := by rw [hq]; push_cast; ring
  have h3 : δ * q ≤ g / 2 := by
    calc δ * q ≤ g / (2 * q) * q := by gcongr; exact hδ₁.trans (min_le_right _ _)
      _ = g / 2 := by field_simp
  have h4 : 0 < (r : ℝ) ^ 6 * A := by positivity
  have h5 : δ * q * ((r : ℝ) ^ 6 * A) ≤ g / 2 * ((r : ℝ) ^ 6 * A) := mul_le_mul_of_nonneg_right h3 h4.le
  nlinarith

/-- Stability at a small tolerance through `n` bounds `t W(n)`. -/
theorem exists_unit_upper (hin : ThermalInputs Δ E) :
    ∃ (δ₀ t₁ : ℝ) (R₁ : ℕ) (C₁ δ₁ t₂ C : ℝ), ResponseBounds E δ₀ t₁ R₁ C₁ ∧ 0 < δ₁ ∧ δ₁ ≤ δ₀ ∧ 0 < t₂ ∧
      t₂ ≤ t₁ ∧ 1 ≤ C ∧ ∀ δ, 0 < δ → δ ≤ δ₁ → ∀ t, 0 ≤ t → t ≤ t₂ → ∀ n : ℕ, 1 ≤ n →
        IsStableThrough (criticalCoupling - t) δ n → t * critWeight n ≤ C := by
  obtain ⟨D, t₁, R₁, m₁, c, h⟩ := exists_setup hin
  obtain ⟨C₁, hC₁⟩ := h.responseBounds hin.bond.one_lt hin.odds
  have hb := hC₁ C₁ le_rfl
  obtain ⟨a₁, C₂, ha₁, hC₂, _, hcomp⟩ := exists_predNorm_comparable hin.odds hin.bond hb
  obtain ⟨δ₁, L, r₀, hδ₁, hδ₁₀, hL, hr₀, hmain⟩ :=
    h.exists_critWeight_bound hin.critical hb ha₁ hC₂ hcomp
  obtain ⟨Cg, hCg, hgrow⟩ := critWeight_growth hin.bond hb
  have hbeta := h.valid.beta_lt
  set n₁ : ℕ := max R₁ (L * r₀) with hn₁
  set Cb : ℝ := Cg * (2 * L) ^ (201 / 100 : ℝ) * a₁ with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  have hβc := criticalCoupling_nonneg
  refine ⟨D.delta, t₁, R₁, C₁, δ₁, min t₁ (criticalCoupling - D.beta),
    1 + Cb + criticalCoupling * (n₁ : ℝ) ^ 3, hb, hδ₁, hδ₁₀, lt_min h.time_pos (by linarith),
    min_le_left _ _, by have : 0 ≤ criticalCoupling * (n₁ : ℝ) ^ 3 := by positivity
                        linarith, ?_⟩
  intro δ hδ hδ' t ht htt n hn hs
  have htt₁ := htt.trans (min_le_left _ _)
  have htb : D.beta ≤ criticalCoupling - t := by linarith [htt.trans (min_le_right _ _)]
  have h0 : 0 ≤ criticalCoupling * (n₁ : ℝ) ^ 3 := by positivity
  rcases Nat.lt_or_ge n n₁ with hlt | hge
  · have h1 : critWeight n ≤ (n₁ : ℝ) ^ 3 := by
      rw [critWeight]
      have h2 : (n : ℝ) ≤ n₁ := by exact_mod_cast hlt.le
      calc (n : ℝ) ^ 3 * critNorm n ≤ (n₁ : ℝ) ^ 3 * 1 := by
            have h3 := (critNorm_pos hb n).le
            gcongr
            exact critNorm_le_one n
        _ = _ := mul_one _
    have h2 := critWeight_nonneg hb (Nat.cast_nonneg n)
    calc t * critWeight n ≤ criticalCoupling * (n₁ : ℝ) ^ 3 := by
          gcongr
          exact htt₁.trans h.time_le
      _ ≤ _ := by linarith
  · set r := n / L with hr
    have hrn : L * r ≤ n := Nat.mul_div_le n L
    have hr0 : r₀ ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr
      (by rw [mul_comm]; exact (le_max_right _ _).trans hge)
    have hr1 : 1 ≤ r := hr₀.trans hr0
    have hnr : n ≤ 2 * L * r := by
      have h1 : n < L * (r + 1) := by
        rw [mul_comm]; exact Nat.lt_mul_of_div_lt (by omega) (by omega)
      nlinarith
    have h1 := hmain δ hδ hδ' t ht htt₁ htb n r hr0 hrn ((le_max_left _ _).trans hge) hs
    have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have h2 : (r : ℝ) ≤ n := by exact_mod_cast (Nat.le_mul_of_pos_left r (by omega)).trans hrn
    have h3 := (hgrow r n hr1' h2).2
    have h4 : (n : ℝ) / r ≤ 2 * L := by
      rw [div_le_iff₀ (by linarith)]; exact_mod_cast hnr
    have h5 : ((n : ℝ) / r) ^ (201 / 100 : ℝ) ≤ (2 * (L : ℝ)) ^ (201 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h4 (by norm_num)
    have h6 := critWeight_nonneg hb (Nat.cast_nonneg r)
    have h7 : 0 ≤ (2 * (L : ℝ)) ^ (201 / 100 : ℝ) := by positivity
    calc t * critWeight n ≤ t * (Cg * (2 * (L : ℝ)) ^ (201 / 100 : ℝ) * critWeight r) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) ht
          gcongr
      _ = Cg * (2 * (L : ℝ)) ^ (201 / 100 : ℝ) * (t * critWeight r) := by ring
      _ ≤ Cb := by rw [hCb]; gcongr
      _ ≤ _ := by linarith

/-- All statements on the first loss, with one choice of the tolerance, the time and the constant.
Some constants inside depend on `δ`. -/
theorem exists_unitBounds (hin : ThermalInputs Δ E) : ∃ δ₁ t₁ C : ℝ, UnitBounds δ₁ t₁ C := by
  obtain ⟨δ₀, t₁, R₁, C₁, δ₁, t₂, C, hb, h1, h2, h3, h4, h5, h6⟩ := exists_unit_upper hin
  obtain ⟨C', hC'⟩ := unitBounds_of_upper hin hb h1 h2 h3 h4 h5 h6
  exact ⟨δ₁, t₂, C', hC'⟩

end IsingMag
