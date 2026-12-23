-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.CriticalLine
public import IsingMag.Thermal.ResponseLine
public import IsingMag.Thermal.UnitUpper

/-!
# The top polynomial responds like a multiple of a bond

At every scale `s` the normalized polynomial `q` of the transport responds, far away, like `b` times a
bond.  The multiple `b` is at least a constant divided by the prediction norm of the bond at the scale `s`,
with a constant that does not depend on `s`.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingMag

namespace RingData

variable {E t₁ c C C₁ ω : ℝ} {R₁ m₁ : ℕ} {D : RingData}

/-- The same data with a larger smallest scale. -/
def withBase (D : RingData) (s : ℝ) : RingData := { D with base := s }

theorem Valid.withBase (h : D.Valid E) {s : ℝ} (hs : D.base ≤ s) : (D.withBase s).Valid E where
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
  good β hβ hβ' hβ'' J hJ R hR := by
    have hg := h.good β hβ hβ' hβ'' J hJ R hR
    exact ⟨hg.coupling, fun z s' hs' => hg.step z s' (hs.trans hs')⟩

/-- The numbers of the chain of rings that starts at the smallest scale, for the polynomials at the steps
`0` and `k` and for a bond. -/
theorem Valid.top_numbers (hv : D.Valid E) (hE : BondLower E) {δ : ℝ} (hrb : ResponseBounds E δ t₁ R₁ C₁)
    {t : ℝ} {N : ℕ} (ht : Admissible δ t₁ R₁ t N) {J : Site → Site → ℝ}
    (hJ : IsCoupling (criticalCoupling - t) criticalCoupling J) (hgood : D.Good E J N) {k : ℕ}
    (hkN : 100 * D.ratio * D.scale k ≤ N) (hCN : C₁ * (2 * D.scale k) ≤ N) {x x' : Site} (hx : Adjacent x x') :
    0 < D.line J x k ∧ couplingNorm J (D.unit J x 0) = 1 ∧ couplingNorm J (D.unit J x k) = 1 ∧
      (couplingMean J fun σ => D.unit J x 0 σ * D.unit J x k σ) = D.line J x k ∧
      predNorm J x x' (D.scale k / 2) ≤ 16384 * C₁ ^ 2 * D.line J x k * predNorm J x x' (2 * D.base) := by
  have hJ0 := hrb.isCoupling ht hJ
  have hs := hv.toShape
  have hC₁ := hrb.one_le
  have hbase := hs.base_ge
  have hbk := hs.base_le_scale k
  have hnum : D.Numbers E J x k := hgood.numbers hs hkN x
  have hunit : ∀ j ≤ k, couplingNorm J (D.unit J x j) = 1 := fun j hj => by
    have h1 := (hgood.step x (D.scale j) (hs.base_le_scale j) ((mul_le_mul_of_nonneg_left (hs.scale_mono hj)
      (by positivity)).trans hkN)).2
    have h2 := dependsOn_smearPoly (P := D.poly) (f := D.test) (hs.scale_pos j) hs.supp x
    rw [← coe_ringSites] at h2
    exact stateNorm_unitFunction h2 (by linarith)
  have hq0 := hs.isCentredEven_unit J x 0
  have hqk := hs.isCentredEven_unit J x k
  refine ⟨hnum.line_pos k le_rfl, hunit 0 (Nat.zero_le k), hunit k le_rfl, ?_, ?_⟩
  · refine couplingMean_mul_eq hJ0 (hs.encloses k x) ?_ hqk.isLocal ?_
    · exact hs.dependsOn (Nat.zero_le k) (dependsOn_mono_set (Finset.coe_subset.mpr Finset.subset_union_right) hq0.dep)
    · refine dependsOn_mono_set (fun y hy hy' => ?_) hqk.dep
      exact Finset.disjoint_left.mp (hs.disjoint le_rfl) (Finset.mem_coe.mp hy) (Finset.mem_coe.mp hy')
  · have hCN' : C₁ * (2 * D.base) ≤ N := (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans hCN
    have hp1 : predNorm J x x' (D.scale k / 2) ≤ C₁ * 4 ^ 3 * predNorm J x x' (2 * D.scale k) :=
      hrb.predNorm_le hE ht hJ hx (by linarith) (by linarith) hCN (by norm_num) (by linarith)
    have hp2 : predNorm J x x' (D.base / 2) ≤ C₁ * 4 ^ 3 * predNorm J x x' (2 * D.base) :=
      hrb.predNorm_le hE ht hJ hx (by linarith) (by linarith) hCN' (by norm_num) (by linarith)
    have hbmem := hs.bond_mem J hx
    have hp3 : predNorm J x x' (2 * D.scale k) ≤ D.size J x k (centred J (bondSpin x x')) :=
      couplingNorm_predict_le_predict hJ0 (hs.encloses k x) (hbmem k).dep
        (S' := eRim x (max (2 * D.scale k) 4)) (Finset.disjoint_left.mpr fun y hy => hs.notMem_core
          ((le_max_left _ _).trans (mem_eRim.mp hy).1))
    have hlk := hnum.line_pos k le_rfl
    have hp4 : D.size J x k (centred J (bondSpin x x')) ≤ 4 * D.line J x k * predNorm J x x' (D.base / 2) := by
      refine (hnum.size_le 0 k (Nat.zero_le k) le_rfl _ (hbmem 0)).trans ?_
      rw [hnum.line_zero, div_one]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact couplingNorm_predict_bond_le hJ0 hx (by linarith) fun y hy => by
        have h1 := hs.lt_of_mem_ring hy
        rw [scale_zero] at h1
        exact h1.le
    calc _ ≤ C₁ * 4 ^ 3 * (4 * D.line J x k * (C₁ * 4 ^ 3 * predNorm J x x' (2 * D.base))) := by
          refine hp1.trans (mul_le_mul_of_nonneg_left (hp3.trans (hp4.trans ?_)) (by positivity))
          exact mul_le_mul_of_nonneg_left hp2 (by positivity)
      _ = _ := by ring

theorem top_algebra {lk d C₂ P b Y A : ℝ} (hlk : 0 < lk) (hd : 0 < d) (hC₂ : 0 < C₂)
    (h1 : |lk - b * Y| ≤ A * (P / d)) (hP : P ≤ C₂ * lk * d) (hY : |Y| ≤ P) (hA0 : 0 ≤ A) (hA : A * C₂ ≤ 1 / 2) :
    1 / (2 * C₂) ≤ |b| * d := by
  have h4 : A * (P / d) ≤ lk / 2 := by
    calc _ ≤ A * (C₂ * lk) := by
          refine mul_le_mul_of_nonneg_left ?_ hA0
          rw [div_le_iff₀ hd]
          exact hP
      _ = A * C₂ * lk := by ring
      _ ≤ 1 / 2 * lk := by gcongr
      _ = _ := by ring
  have h6 := (abs_le.mp (h1.trans h4)).2
  have h7 : b * Y ≤ |b| * (C₂ * lk * d) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hY.trans hP) (abs_nonneg _)
  have h8 : 1 / 2 * lk ≤ C₂ * (|b| * d) * lk := by nlinarith
  have h9 := le_of_mul_le_mul_right h8 hlk
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The number of steps after which the error of the line is small. -/
theorem Shape.exists_steps (hs : D.Shape) (hC : 1 ≤ C) (hω : 0 < ω) {C₂ : ℝ} (hC₂ : 0 < C₂) :
    ∃ k : ℕ, 8 ≤ (D.ratio : ℝ) ^ k ∧ 3 * C * (4 / (D.ratio : ℝ) ^ k) ^ ω * C₂ ≤ 1 / 2 := by
  have hq8 := hs.ratio_ge'
  have h1 : Tendsto (fun k : ℕ => 4 / (D.ratio : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by linarith))
  have h2 := ((h1.rpow_const (p := ω) (Or.inr hω.le)).const_mul (3 * C)).mul_const C₂
  rw [Real.zero_rpow hω.ne', mul_zero, zero_mul] at h2
  obtain ⟨k, h3, h4⟩ := ((h2.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)).and
    (eventually_ge_atTop 1)).exists
  exact ⟨k, hq8.trans (le_self_pow₀ (by linarith) (by omega)), h3.le⟩

/-- **The multiple of a bond in the top polynomial.** -/
theorem Setup.exists_top_multiple (h : D.Setup E t₁ R₁ m₁ c) (hE : BondLower E)
    (hrb : ResponseBounds E D.delta t₁ R₁ C₁) (hrl : ResponseLine D.delta t₁ R₁ C ω) :
    ∃ c₀ K : ℝ, 0 < c₀ ∧ 1 ≤ K ∧ ∀ t N, Admissible D.delta t₁ R₁ t N → D.beta ≤ criticalCoupling - t →
      ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J → ∀ s ρ : ℝ, D.base ≤ s → K * s ≤ ρ → K * ρ ≤ N →
        ∀ x x', Adjacent x x' → ∃ b : ℝ, c₀ ≤ |b| * predNorm J x x' (2 * s) ∧
          ∀ r : ℝ, 2 * s ≤ r → r ≤ ρ → ∀ g : (Site → Bool) → ℝ, IsLocal g →
            DependsOn g {y | r ≤ ‖scaled 1 (y - x)‖} →
              |couplingMean J fun σ => ((D.withBase s).unit J x 0 σ - b * centred J (bondSpin x x') σ) * g σ|
                ≤ 3 * C * (2 * s / r) ^ ω * (predNorm J x x' r / predNorm J x x' (2 * s)) * couplingNorm J g := by
  have hC := hrl.one_le
  have hC₁ := hrb.one_le
  have hs := h.valid.toShape
  have hbase := hs.base_ge
  have hq80 := hs.ratio_ge'
  have hC₂0 : 0 < 16384 * C₁ ^ 2 := by positivity
  obtain ⟨k, hq8, hk⟩ := hs.exists_steps hC hrl.rate_pos hC₂0
  set q : ℝ := (D.ratio : ℝ) ^ k with hq
  set K : ℝ := 100 * D.ratio * q + 4 * (C + C₁) * q with hK
  have hKq : 4 * (C + C₁) * q ≤ K := le_add_of_nonneg_left (by positivity)
  have hKq' : 100 * D.ratio * q ≤ K := le_add_of_nonneg_right (by positivity)
  have hq0 : 0 < q := by linarith
  have hsplit : 4 * (C + C₁) * q = 4 * q * C + 4 * q * C₁ := by ring
  have hq4C : 4 * q * C ≤ K := by
    have : 0 ≤ 4 * q * C₁ := by positivity
    linarith
  have hq4C₁ : 4 * q * C₁ ≤ K := by
    have : 0 ≤ 4 * q * C := by positivity
    linarith
  have h4K : 4 * q ≤ K := (le_mul_of_one_le_right (by positivity) hC).trans hq4C
  have hK1 : 1 ≤ K := by linarith
  refine ⟨1 / (2 * (16384 * C₁ ^ 2)), K, by positivity, hK1, ?_⟩
  intro t N ht hβ J hJ s ρ hsb hsρ hρN x x' hx
  have hJ0 := h.coupling ht hJ
  have hs16 : 16 ≤ s := hbase.trans hsb
  have hs0 : 0 < s := by linarith
  have hρs : 4 * q * s ≤ ρ := (mul_le_mul_of_nonneg_right h4K hs0.le).trans hsρ
  have hsq0 : 0 < s * q := mul_pos hs0 hq0
  have h4sq : 4 * q * s = 4 * (s * q) := by ring
  have hsq : s * q ≤ ρ := by linarith
  have h128 : 16 * 8 ≤ s * q := mul_le_mul hs16 hq8 (by norm_num) hs0.le
  have h8s : 8 * s ≤ s * q := by rw [mul_comm 8 s]; exact mul_le_mul_of_nonneg_left hq8 hs0.le
  have h2sρ : 2 * s ≤ ρ := by linarith
  have hCle : C ≤ K := (le_mul_of_one_le_left (by linarith) (show 1 ≤ 4 * q by linarith)).trans hq4C
  have hC₁le : C₁ ≤ K := (le_mul_of_one_le_left (by linarith) (show 1 ≤ 4 * q by linarith)).trans hq4C₁
  have hρ0 : 0 < ρ := by linarith
  have hρN' : ρ ≤ N := (le_mul_of_one_le_left hρ0.le hK1).trans hρN
  have hsN : K * s ≤ N := hsρ.trans hρN'
  have hv' := h.valid.withBase hsb
  have hs' := hv'.toShape
  have hgood : (D.withBase s).Good E J N := hv'.good (criticalCoupling - t) (by linarith [ht.le, h.time_le]) hβ
    (by linarith [ht.nonneg]) J hJ N ht.stable
  have hsck : (D.withBase s).scale k = s * q := rfl
  have hkN : 100 * ((D.withBase s).ratio : ℝ) * (D.withBase s).scale k ≤ N := by
    rw [hsck]
    calc 100 * (D.ratio : ℝ) * (s * q) = 100 * D.ratio * q * s := by ring
      _ ≤ K * s := by gcongr
      _ ≤ N := hsN
  have hCN : C₁ * (2 * (D.withBase s).scale k) ≤ N := by
    rw [hsck]
    calc C₁ * (2 * (s * q)) ≤ C₁ * (4 * (s * q)) := by gcongr; norm_num
      _ = 4 * q * C₁ * s := by ring
      _ ≤ K * s := by gcongr
      _ ≤ N := hsN
  obtain ⟨hlk, hu0, huk, hline, hpk⟩ := hv'.top_numbers hE hrb ht hJ hgood hkN hCN hx
  rw [hsck] at hpk
  have hDs : 0 < predNorm J x x' (2 * s) := hrb.predNorm_pos ht hJ hx (by
    calc C₁ * (2 * s) ≤ C₁ * (4 * (s * q)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 4 * q * C₁ * s := by ring
      _ ≤ K * s := by gcongr
      _ ≤ N := hsN)
  have hDρ : 0 < predNorm J x x' ρ := hrb.predNorm_pos ht hJ hx (by
    exact (mul_le_mul_of_nonneg_right hC₁le hρ0.le).trans hρN)
  have hq0mem := hs'.isCentredEven_unit J x 0
  have hf : IsCentredEven (couplingState J : Measure (Site → Bool)) {y | ‖scaled 1 (y - x)‖ ≤ 2 * s}
      ((D.withBase s).unit J x 0) := hq0mem.mono fun y hy => by
    have h1 := hs'.lt_of_mem (Finset.mem_union_right ((D.withBase s).core 0 x) (Finset.mem_coe.mp hy))
    rw [scale_zero] at h1
    exact h1.le
  obtain ⟨b, -, hb⟩ := hrl.multiple_below ht hJ hJ0 hx (u := 2 * s) (ρ := ρ) (by linarith) h2sρ (by
    exact (mul_le_mul_of_nonneg_right hCle hρ0.le).trans hρN) hDs hDρ hf hq0mem.isLocal
  simp only [hu0, mul_one] at hb
  refine ⟨b, ?_, hb⟩
  have hgmem := hs'.isCentredEven_unit J x k
  have hgdep : DependsOn ((D.withBase s).unit J x k) {y | s * q / 2 ≤ ‖scaled 1 (y - x)‖} :=
    dependsOn_mono_set (fun y hy => by
      have h1 := hs'.lt_of_mem_ring (Finset.mem_coe.mp hy)
      rw [hsck] at h1
      exact h1.le) hgmem.dep
  have h1 := hb (s * q / 2) (by linarith) (by linarith) _ hgmem.isLocal hgdep
  rw [huk, mul_one, couplingMean_sub_mul J hq0mem.isLocal (isLocal_centred_bondSpin J x x') hgmem.isLocal, hline] at h1
  have h2 := abs_bond_pair_le hJ0 hx (show 4 ≤ s * q / 2 by linarith) hgmem.isLocal hgdep
  rw [huk, mul_one] at h2
  have h3 : 2 * s / (s * q / 2) = 4 / q := by field_simp; ring
  rw [h3] at h1
  exact top_algebra hlk hDs hC₂0 h1 hpk h2 (by positivity) hk

end RingData

end IsingMag
