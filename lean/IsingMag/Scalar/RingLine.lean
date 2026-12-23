-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.BondFactor
public import IsingMag.Limit.SeparatedLimit

/-!
# The prediction of a critical bond on a ring, in square mean

* `exists_ringData_small`: ring data with a tolerance as small as wanted.
* `RingData.Good.close_to_unit`: after `n` steps the conditional mean of a function is close to a multiple of the
  unit polynomial of the ring.
* `BondRule.exists_ring_poly`: the prediction of a bond from the ring outside the ball of radius `r` is, in square
  mean and in units of `D(r)`, close to one polynomial in smears with tests outside the unit ball.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace

namespace IsingMag

variable {Δ E : ℝ}

/-- Ring data with a small tolerance. -/
theorem exists_ringData_small (hT : SimpleTransport E) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ D : RingData, D.Valid E ∧ D.eps ≤ ε₀ := by
  obtain ⟨L₀, hT⟩ := hT
  have hL8 : 8 ≤ max L₀ 8 := le_max_right _ _
  obtain ⟨η₀, hη₀, hT⟩ := hT (max L₀ 8) (le_max_left _ _)
  have hL : (1 : ℝ) < (max L₀ 8 : ℕ) := by exact_mod_cast (show 1 < max L₀ 8 by omega)
  have h1 : 1 < ((max L₀ 8 : ℕ) : ℝ) ^ (1 / 100 : ℝ) := Real.one_lt_rpow hL (by norm_num)
  have h2 : ((max L₀ 8 : ℕ) : ℝ) ^ (-(1 / 100) : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hL (by norm_num)
  set u := (((max L₀ 8 : ℕ) : ℝ) ^ (1 / 100 : ℝ) - 1) / 2 with hu
  set v := (1 - ((max L₀ 8 : ℕ) : ℝ) ^ (-(1 / 100) : ℝ)) / 2 with hv
  have hu0 : 0 < u := by rw [hu]; linarith
  have hv0 : 0 < v := by rw [hv]; linarith
  obtain ⟨ε, hε0, hε1, hε2, hε3, hε4, hε5⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2000 ∧ ε ≤ √η₀ ∧ ε ≤ u ∧ ε ≤ v ∧ ε ≤ ε₀ := by
    have h3 := Real.sqrt_pos.mpr hη₀
    refine ⟨min (min (min (1 / 2000) √η₀) (min u v)) ε₀, by positivity, ?_, ?_, ?_, ?_, min_le_right _ _⟩
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη : ε ^ 2 ≤ η₀ := by
    have h := pow_le_pow_left₀ hε0.le hε2 2
    rwa [Real.sq_sqrt hη₀.le] at h
  obtain ⟨a, ha0, ha1, n, f, P, s₀, δ₀, β₀, hδ, hβ, hf, hP, hT⟩ := hT (ε ^ 2) (by positivity) hη
  refine ⟨⟨ε, a, max s₀ (max 16 (1 / a)), δ₀, β₀, max L₀ 8, n, f, P⟩,
    ⟨⟨hL8, hε0, hε1, ha0, ha1, ?_, ?_, fun i => (hf i).2, hP⟩, by change 1 + 2 * ε ≤ _; linarith,
      by change _ ≤ 1 - 2 * ε; linarith, hδ, hβ,
      fun β h0 h3 h4 J hJ R hR => ⟨hJ.mono h0 le_rfl, fun z s hs hsR =>
        hT β h3 h4 J hJ R hR z s ((le_max_left _ _).trans hs) hsR⟩⟩, hε5⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · have h : 1 / a ≤ max s₀ (max 16 (1 / a)) := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ ha0] at h
    change 1 ≤ a * max s₀ (max 16 (1 / a))
    linarith

namespace RingData

variable {D : RingData}

/-- The same choices with another first scale. -/
def rebase (D : RingData) (s : ℝ) : RingData := { D with base := s }

theorem Valid.rebase (h : D.Valid E) {s : ℝ} (hs : D.base ≤ s) : (D.rebase s).Valid E where
  ratio_ge := h.ratio_ge
  eps_pos := h.eps_pos
  eps_le := h.eps_le
  width_pos := h.width_pos
  width_le := h.width_le
  base_ge := h.base_ge.trans hs
  base_width := h.base_width.trans (mul_le_mul_of_nonneg_left hs h.width_pos.le)
  supp := h.supp
  even := h.even
  up := h.up
  down := h.down
  delta_pos := h.delta_pos
  beta_lt := h.beta_lt
  good β h0 h1 h2 J hJ R hR := ⟨(h.good β h0 h1 h2 J hJ R hR).coupling,
    fun z s' hs' => (h.good β h0 h1 h2 J hJ R hR).step z s' (hs.trans hs')⟩

/-- At the critical coupling the steps hold through every distance. -/
theorem Valid.good_critical (h : D.Valid E) (R : ℕ) : D.Good E (coupling criticalCoupling) R :=
  h.good criticalCoupling criticalCoupling_nonneg h.beta_lt.le le_rfl _
    (isCoupling_coupling le_rfl le_rfl) R (isStableThrough_critical _ h.delta_pos.le _)

/-- After `n` steps the conditional mean is close to a multiple of the unit polynomial. -/
theorem Valid.close_to_unit (h : D.Valid E) (n : ℕ) {f : (Site → Bool) → ℝ}
    (hf : IsCentredEven (couplingState (coupling criticalCoupling) : Measure (Site → Bool))
      ((D.core 0 0 ∪ D.ring 0 0 : Finset Site) : Set Site) f) :
    couplingNorm (coupling criticalCoupling) (fun σ => predict (coupling criticalCoupling) (D.ring n 0) f σ
        - D.part (coupling criticalCoupling) 0 n f * D.unit (coupling criticalCoupling) 0 n σ)
      ≤ 2 * ((2 / 3) * ((1 + 2 * D.eps) * (D.ratio : ℝ) ^ (-E))) ^ n * D.size (coupling criticalCoupling) 0 0 f
        + 14 * D.eps * |D.part (coupling criticalCoupling) 0 n f| := by
  set J := coupling criticalCoupling with hJdef
  have hs := h.toShape
  have hJ : IsCoupling 0 criticalCoupling J := isCoupling_critical'
  obtain ⟨R, hR⟩ := exists_nat_ge (100 * D.ratio * D.scale n)
  have hg : D.Good E J R := h.good_critical R
  have hchain := hg.lineChain hs (x := 0) hR
  have hnum := hg.numbers hs hR 0
  have hu := hs.unit_mem J 0
  have hy := hs.isTransported (m := n) hJ hu
  have hx := hs.isTransported (m := n) hJ hf
  have h0 : predict J (D.ring 0 0) (D.unit J 0 0) = D.unit J 0 0 :=
    predict_of_dependsOn hJ (hs.isCentredEven_unit J 0 0).dep
  have hy0 : localClass (couplingState J : Measure (Site → Bool)) (predict J (D.ring 0 0) (D.unit J 0 0))
      = localClass (couplingState J : Measure (Site → Bool)) (D.unit J 0 0) := by rw [h0]
  have h1 := (hchain.close_to_line hy hy0 hx (Nat.zero_le n) le_rfl).1
  have h2 := hchain.main_line hy hy0 (le_refl n)
  simp only [inner_part hs hJ _ hu, inner_part hs hJ _ hf, norm_size hJ _ hf] at h1 h2
  change _ ≤ 2 * (2 / 3) ^ (n - 0) * (D.line J 0 n / D.line J 0 0) * D.size J 0 0 f at h1
  change 0 < D.line J 0 n ∧ _ ≤ 14 * D.eps * D.line J 0 n at h2
  rw [hnum.line_zero, div_one, Nat.sub_zero] at h1
  obtain ⟨hpos, h2⟩ := h2
  set X := localClass (couplingState J : Measure (Site → Bool)) (predict J (D.ring n 0) f) with hX
  set Y := localClass (couplingState J : Measure (Site → Bool)) (predict J (D.ring n 0) (D.unit J 0 0)) with hY
  set Z := localClass (couplingState J : Measure (Site → Bool)) (D.unit J 0 n) with hZ
  have hlocX : IsLocal (predict J (D.ring n 0) f) := isLocal_predict _ _ _
  have hlocZ : IsLocal (D.unit J 0 n) := (hs.isCentredEven_unit J 0 n).isLocal
  have h3 : couplingNorm J (fun σ => predict J (D.ring n 0) f σ - D.part J 0 n f * D.unit J 0 n σ)
      = ‖X - D.part J 0 n f • Z‖ := by
    have h4 : (fun σ => predict J (D.ring n 0) f σ - D.part J 0 n f * D.unit J 0 n σ)
        = fun σ => predict J (D.ring n 0) f σ + (-D.part J 0 n f) * D.unit J 0 n σ := funext fun σ => by ring
    rw [h4, couplingNorm, ← norm_localClass (hlocX.add (hlocZ.const_mul _)), localClass_add hlocX (hlocZ.const_mul _),
      localClass_const_mul hlocZ, neg_smul, ← sub_eq_add_neg]
  have h5 : X - D.part J 0 n f • Z = (X - (D.part J 0 n f / D.line J 0 n) • Y)
      + (D.part J 0 n f / D.line J 0 n) • (Y - D.line J 0 n • Z) := by
    rw [smul_sub, smul_smul, div_mul_cancel₀ _ hpos.ne']
    abel
  rw [h3, h5]
  refine (norm_add_le _ _).trans (add_le_add (h1.trans ?_) ?_)
  · have h6 := hnum.line_le_pow hs (k := 0) n (by omega)
    rw [Nat.zero_add, hnum.line_zero, mul_one] at h6
    refine mul_le_mul_of_nonneg_right ?_ (size_nonneg _ _ _ _ _)
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left h6 (by positivity)
  · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    calc |D.part J 0 n f| / D.line J 0 n * ‖Y - D.line J 0 n • Z‖
        ≤ |D.part J 0 n f| / D.line J 0 n * (14 * D.eps * D.line J 0 n) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 14 * D.eps * |D.part J 0 n f| := by field_simp

end RingData

end IsingMag
