-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.Readings

/-!
# Readings as limits of polynomials

Along a family close to the critical state every reading is close in mean square to a polynomial in smears
with tests in the collar, about every site, and its mean is bounded below by a positive constant.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E : ℝ} {m I : ℕ} {a b : Fin m → Fin 3 → ℝ} {p : Fin I → (Fin m → ℝ) → ℝ}

theorem IsReading.le_one (h : IsReading a b p) (c : Fin I) (y : Fin m → ℝ) : p c y ≤ 1 := by
  rw [← h.sum y]
  exact Finset.single_le_sum (fun c _ => (h.pos c y).le) (Finset.mem_univ c)

theorem boxReading_shift (a b : Fin 3 → ℝ) (r : ℕ) (x : Site) (σ : Site → Bool) :
    boxReading a b r x (fun y => σ (y - x)) = boxReading a b r 0 σ := by
  simp only [boxReading, spinSum, sub_zero]
  exact (Equiv.subRight x).tsum_eq fun y => (criticalScale r)⁻¹ * cellWeight a b r y * spin (σ y)

theorem readingAt_shift (a b : Fin m → Fin 3 → ℝ) (p : Fin I → (Fin m → ℝ) → ℝ) (r : ℕ) (x : Site) (c : Fin I)
    (σ : Site → Bool) : readingAt a b p r x c (fun y => σ (y - x)) = readingAt a b p r 0 c σ := by
  simp only [readingAt, boxReading_shift]

/-- A uniformly continuous function with values in the unit interval has a quadratic modulus. -/
theorem IsReading.modulus (h : IsReading a b p) (c : Fin I) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℝ, 0 < D ∧ ∀ y y', (p c y - p c y') ^ 2 ≤ η + D * ∑ k, (y k - y' k) ^ 2 := by
  obtain ⟨κ, hκ, hmod⟩ := Metric.uniformContinuous_iff.mp (h.uniform c) (min η 1) (lt_min hη one_pos)
  refine ⟨(κ ^ 2)⁻¹, by positivity, fun y y' => ?_⟩
  have hS : 0 ≤ ∑ k, (y k - y' k) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have h1 : |p c y - p c y'| ≤ 1 := by
    have h2 := h.le_one c y
    have h3 := h.le_one c y'
    have h4 := h.pos c y
    have h5 := h.pos c y'
    rw [abs_le]
    constructor <;> linarith
  rcases lt_or_ge (dist y y') κ with hd | hd
  · have h2 := hmod hd
    rw [Real.dist_eq] at h2
    have h3 : (p c y - p c y') ^ 2 ≤ η := by
      rw [← sq_abs]
      have h4 := h2.trans_le (min_le_left _ _)
      nlinarith [abs_nonneg (p c y - p c y')]
    have : 0 ≤ (κ ^ 2)⁻¹ * ∑ k, (y k - y' k) ^ 2 := by positivity
    linarith
  · have h2 : κ ^ 2 ≤ ∑ k, (y k - y' k) ^ 2 := by
      by_contra hlt
      rw [not_le] at hlt
      refine absurd hd (not_le.mpr ((dist_pi_lt_iff hκ).mpr fun k => ?_))
      rw [Real.dist_eq]
      refine abs_lt_of_sq_lt_sq ?_ hκ.le
      exact (Finset.single_le_sum (f := fun k => (y k - y' k) ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ k)).trans_lt hlt
    have h3 : 1 ≤ (κ ^ 2)⁻¹ * ∑ k, (y k - y' k) ^ 2 := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]
      exact h2
    have h4 : (p c y - p c y') ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (p c y - p c y')]
    linarith

/-- A sum over a finite set of functions, squared. -/
theorem add_sq_le' (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x - y)]

/-- **Readings are limits of polynomials.** -/
theorem exists_reading_poly (hin : ThermalInputs Δ E) (hread : IsReading a b p) (c : Fin I) {η : ℝ}
    (hη : 0 < η) : ∃ q : FieldPoly (Fin 1), InRegion collarRegion q ∧
      ∀ {ι : Type} {l : Filter ι} {β : ι → ℝ} {r : ι → ℕ} [l.NeBot], ColdFamily l β (fun i => (r i : ℝ)) →
        ∀ᶠ i in l, ∀ x : Site, IsLocal (readingAt a b p (r i) x c) ∧
          (couplingMean (coupling (β i)) fun σ => (readingAt a b p (r i) x c σ
            - polyAt (r i) x (toTest q) σ) ^ 2) ≤ η := by
  classical
  obtain ⟨D, hD, hmod⟩ := hread.modulus c (show 0 < η / 8 by positivity)
  choose f hf n₀ hn₀ using fun k => exists_test_near_box hin.critical (hread.ordered k) (hread.collar k)
    (show 0 < η / (8 * D * (m + 1)) by positivity)
  obtain ⟨s, hs⟩ := exists_poly_near_smears hin f (hread.uniform c).continuous
    (fun y => by rw [abs_of_pos (hread.pos c y)]; exact hread.le_one c y) (show 0 < η / 4 by positivity)
  refine ⟨MvPolynomial.rename (fun j => ((0 : Fin 1), f j)) s, ?_, fun {ι l β r} _ h => ?_⟩
  · rw [InRegion, MvPolynomial.mem_supported]
    intro w hw
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ (Finset.mem_coe.mp hw))
    exact hf j
  have hr : Tendsto r l atTop := tendsto_natCast_atTop_iff.mp h.scale
  filter_upwards [hs h, h.nonneg, h.le, hr.eventually_ge_atTop (∑ k, n₀ k), h.scale.eventually_ge_atTop 1]
    with i hi h0 h1 hn hr1 x
  have hJ : IsCoupling 0 criticalCoupling (coupling (β i)) := isCoupling_coupling h0 h1
  have hbox := fun k => hn₀ k (r i) ((Finset.single_le_sum (fun k _ => Nat.zero_le _)
    (Finset.mem_univ k)).trans hn) _ hJ
  have hloc0 : IsLocal (readingAt a b p (r i) 0 c) := isLocal_family (fun k => (hbox k).1) (p c)
  have hsl : ∀ k, IsLocal (smearAt (r i) 0 (f k).1) := fun k =>
    smearAt_eq_sum (by linarith) 0 (OffTest.toC (f k))
  set P : TestPoly := toTest (MvPolynomial.rename (fun j => ((0 : Fin 1), f j)) s) with hP
  have hPl : IsLocal (polyAt (r i) 0 P) := isLocal_polyAt (by linarith) 0 P
  -- the statement about the origin
  have hzero : (couplingMean (coupling (β i)) fun σ => (readingAt a b p (r i) 0 c σ - polyAt (r i) 0 P σ) ^ 2)
      ≤ η := by
    have hΘl : IsLocal fun σ => p c fun k => smearAt (r i) 0 (f k).1 σ := isLocal_family hsl (p c)
    have hpt : ∀ σ, (readingAt a b p (r i) 0 c σ - polyAt (r i) 0 P σ) ^ 2
        ≤ (η / 4 + ∑ k, 2 * D * (boxReading (a k) (b k) (r i) 0 σ - smearAt (r i) 0 (f k).1 σ) ^ 2)
          + 2 * (p c (fun k => smearAt (r i) 0 (f k).1 σ) - polyAt (r i) 0 P σ) ^ 2 := fun σ => by
      have h2 := add_sq_le' (readingAt a b p (r i) 0 c σ - p c fun k => smearAt (r i) 0 (f k).1 σ)
        (p c (fun k => smearAt (r i) 0 (f k).1 σ) - polyAt (r i) 0 P σ)
      have h3 := hmod (fun k => boxReading (a k) (b k) (r i) 0 σ) fun k => smearAt (r i) 0 (f k).1 σ
      rw [sub_add_sub_cancel] at h2
      rw [← Finset.mul_sum]
      change (readingAt a b p (r i) 0 c σ - _) ^ 2 ≤ _ at h3
      linarith
    have hl1 : ∀ k, IsLocal fun σ => 2 * D * (boxReading (a k) (b k) (r i) 0 σ
        - smearAt (r i) 0 (f k).1 σ) ^ 2 := fun k => by
      have h2 := (((hbox k).1.add' ((hsl k).const_mul' (-1))).comp_real fun z => 2 * D * z ^ 2)
      refine (congrArg IsLocal ?_).mp h2
      funext σ
      ring
    have hl2 : IsLocal fun σ => 2 * (p c (fun k => smearAt (r i) 0 (f k).1 σ) - polyAt (r i) 0 P σ) ^ 2 := by
      have h2 := ((hΘl.add' (hPl.const_mul' (-1))).comp_real fun z => 2 * z ^ 2)
      refine (congrArg IsLocal ?_).mp h2
      funext σ
      ring
    have hl3 : IsLocal fun σ => (readingAt a b p (r i) 0 c σ - polyAt (r i) 0 P σ) ^ 2 := by
      have h2 := ((hloc0.add' (hPl.const_mul' (-1))).comp_real fun z => z ^ 2)
      refine (congrArg IsLocal ?_).mp h2
      funext σ
      ring
    have hl4 := (isLocal_const (η / 4)).add' (isLocal_finsetSum' Finset.univ fun k _ => hl1 k)
    refine (couplingMean_mono _ hl3 (hl4.add' hl2) hpt).trans ?_
    rw [couplingMean_add _ hl4 hl2, couplingMean_add _ (isLocal_const _)
      (isLocal_finsetSum' Finset.univ fun k _ => hl1 k), couplingMean_const,
      couplingMean_sum _ _ (fun k σ => 2 * D * (boxReading (a k) (b k) (r i) 0 σ
        - smearAt (r i) 0 (f k).1 σ) ^ 2) fun k _ => hl1 k, couplingMean_const_mul]
    have h4 : ∑ k, (couplingMean (coupling (β i)) fun σ => 2 * D * (boxReading (a k) (b k) (r i) 0 σ
        - smearAt (r i) 0 (f k).1 σ) ^ 2) ≤ η / 4 := by
      calc _ ≤ ∑ _k : Fin m, 2 * D * (η / (8 * D * (m + 1))) := Finset.sum_le_sum fun k _ => by
            rw [couplingMean_const_mul]
            exact mul_le_mul_of_nonneg_left (hbox k).2 (by positivity)
        _ = m / (m + 1) * (η / 4) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
            ring
        _ ≤ 1 * (η / 4) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_one (by positivity)]
            linarith
        _ = η / 4 := one_mul _
    linarith
  have hl3 : IsLocal fun σ => readingAt a b p (r i) 0 c σ := hloc0
  have hback : ∀ {F : (Site → Bool) → ℝ}, IsLocal (fun σ => F fun y => σ (y - x)) → IsLocal F := fun {F} hF => by
    have h2 := isLocal_shift hF (-x)
    refine (congrArg IsLocal ?_).mp h2
    funext σ
    congr 1
    funext y
    change σ (y - x - -x) = σ y
    rw [sub_neg_eq_add, sub_add_cancel]
  have hlx : IsLocal (readingAt a b p (r i) x c) := hback (by simpa only [readingAt_shift] using hl3)
  refine ⟨hlx, ?_⟩
  have hl4 : IsLocal fun σ => (readingAt a b p (r i) x c σ - polyAt (r i) x P σ) ^ 2 := by
    have h2 := ((hlx.add' ((isLocal_polyAt (by linarith : (0 : ℝ) < r i) x P).const_mul' (-1))).comp_real
      fun z => z ^ 2)
    refine (congrArg IsLocal ?_).mp h2
    funext σ
    ring
  rw [couplingMean_shift h0 x hl4]
  simp only [readingAt_shift, polyAt_shift]
  exact hzero

/-- The means of the readings are bounded below. -/
theorem exists_reading_lower (hin : CriticalInputs Δ) (hread : IsReading a b p) :
    ∃ (κ : ℝ) (n₀ : ℕ), 0 < κ ∧ ∀ β : ℝ, 0 ≤ β → β ≤ criticalCoupling → ∀ r : ℕ, n₀ ≤ r → ∀ (x : Site) (c : Fin I),
      κ ≤ couplingMean (coupling β) (readingAt a b p r x c) := by
  classical
  obtain ⟨C, hC, hsq⟩ := exists_sum_sq_le hin
  choose f hf n₀ hn₀ using fun k => exists_test_near_box hin (hread.ordered k) (hread.collar k) one_pos
  -- the smears have bounded second moments
  have hB : ∀ k, ∃ B : ℝ, 0 < B ∧ ∀ J, IsCoupling 0 criticalCoupling J → ∀ n : ℕ, 1 ≤ n →
      (couplingMean J fun σ => smearAt n 0 (f k).1 σ ^ 2) ≤ B := fun k => by
    obtain ⟨L, N, hL, hN, hz, hle⟩ := (OffTest.toC (f k)).exists_bound
    obtain ⟨B, hB, hmom⟩ := exists_smear_moment_le hin L 2
    refine ⟨B * N ^ 2, by positivity, fun J hJ n hn => ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hs := criticalScale_pos hn1
    have h1 := hmom J hJ n N (fun y => (criticalScale n)⁻¹ * (f k).1 (scaled n (y - 0))) hn1 hN
      ⟨fun z hz' => by rw [sub_zero]; exact mul_eq_zero_of_right _ (hz _ hz'), fun z => by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hs), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hle _) (by positivity)⟩
    rw [← smearAt_eq_spinSum] at h1
    simpa only [sq_abs] using h1
  choose B hB0 hB using hB
  -- a compact set that carries half of the mass
  let S : ℝ := ∑ k, (2 + 2 * B k)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => by have := hB0 k; positivity
  let K : ℝ := √(2 * S + 1)
  have hK0 : 0 < K := Real.sqrt_pos.mpr (by linarith)
  have hKsq : K ^ 2 = 2 * S + 1 := Real.sq_sqrt (by linarith)
  have hmin : ∀ c, ∃ κ : ℝ, 0 < κ ∧ ∀ y : Fin m → ℝ, κ * (1 - (∑ k, y k ^ 2) / K ^ 2) ≤ p c y := fun c => by
    obtain ⟨y₀, -, hy₀⟩ := (isCompact_closedBall (0 : Fin m → ℝ) K).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hK0.le⟩ (hread.uniform c).continuous.continuousOn
    refine ⟨p c y₀, hread.pos c y₀, fun y => ?_⟩
    have hsum : 0 ≤ (∑ k, y k ^ 2) / K ^ 2 := div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) (by positivity)
    by_cases hy : y ∈ Metric.closedBall (0 : Fin m → ℝ) K
    · have h1 : p c y₀ ≤ p c y := hy₀ hy
      have h2 := hread.pos c y₀
      nlinarith
    · have h1 : 1 ≤ (∑ k, y k ^ 2) / K ^ 2 := by
        rw [one_le_div (by positivity)]
        by_contra hlt
        rw [not_le] at hlt
        refine hy ?_
        rw [Metric.mem_closedBall, dist_zero_right]
        refine (pi_norm_le_iff_of_nonneg hK0.le).mpr fun k => ?_
        rw [Real.norm_eq_abs]
        refine abs_le_of_sq_le_sq ?_ hK0.le
        exact (Finset.single_le_sum (f := fun k => y k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ k)).trans hlt.le
      have h2 := hread.pos c y₀
      have h3 := hread.pos c y
      nlinarith
  choose κ hκ0 hκ using hmin
  rcases Nat.eq_zero_or_pos I with hI | hI
  · subst hI
    exact ⟨1, 0, one_pos, fun _ _ _ _ _ _ c => c.elim0⟩
  have hne : (Finset.univ : Finset (Fin I)).Nonempty := ⟨⟨0, hI⟩, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hne κ / 2, ∑ k, n₀ k + 1, half_pos ((Finset.lt_inf'_iff _).mpr fun c _ => hκ0 c),
    fun β h0 h1 r hr x c => ?_⟩
  have hJ : IsCoupling 0 criticalCoupling (coupling β) := isCoupling_coupling h0 h1
  have hr1 : 1 ≤ r := by omega
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hbox := fun k => hn₀ k r ((Finset.single_le_sum (fun k _ => Nat.zero_le _)
    (Finset.mem_univ k)).trans (by omega : ∑ k, n₀ k ≤ r)) _ hJ
  have hsl : ∀ k, IsLocal (smearAt r 0 (f k).1) := fun k =>
    smearAt_eq_sum (by linarith) 0 (OffTest.toC (f k))
  have hloc0 : IsLocal (readingAt a b p r 0 c) := isLocal_family (fun k => (hbox k).1) (p c)
  have hsqm : ∀ k, (couplingMean (coupling β) fun σ => boxReading (a k) (b k) r 0 σ ^ 2) ≤ 2 + 2 * B k := by
    intro k
    have hla : IsLocal fun σ => 2 * (boxReading (a k) (b k) r 0 σ - smearAt r 0 (f k).1 σ) ^ 2 := by
      have h2 := (((hbox k).1.add' ((hsl k).const_mul' (-1))).comp_real fun z => 2 * z ^ 2)
      refine (congrArg IsLocal ?_).mp h2
      funext σ
      ring
    have hlb : IsLocal fun σ => 2 * smearAt r 0 (f k).1 σ ^ 2 := (hsl k).comp_real fun z => 2 * z ^ 2
    refine (couplingMean_mono _ ((hbox k).1.comp_real fun z => z ^ 2) (hla.add' hlb) fun σ => ?_).trans ?_
    · have h2 := add_sq_le' (boxReading (a k) (b k) r 0 σ - smearAt r 0 (f k).1 σ) (smearAt r 0 (f k).1 σ)
      rwa [sub_add_cancel] at h2
    · rw [couplingMean_add _ hla hlb, couplingMean_const_mul, couplingMean_const_mul]
      have h2 := (hbox k).2
      have h3 := hB k _ hJ r hr1
      linarith
  have hlx : couplingMean (coupling β) (readingAt a b p r x c) = couplingMean (coupling β) (readingAt a b p r 0 c) := by
    have hlx : IsLocal (readingAt a b p r x c) := by
      have h2 := isLocal_shift hloc0 (-x)
      refine (congrArg IsLocal ?_).mp h2
      funext σ
      rw [← readingAt_shift a b p r x c]
      congr 1
      funext y
      rw [sub_neg_eq_add, sub_add_cancel]
    rw [couplingMean_shift h0 x hlx]
    simp only [readingAt_shift]
  rw [hlx]
  have hsuml : IsLocal fun σ => ∑ k, boxReading (a k) (b k) r 0 σ ^ 2 :=
    isLocal_finsetSum' _ fun k _ => (hbox k).1.comp_real fun z => z ^ 2
  have hlow : IsLocal fun σ => κ c * (1 - (∑ k, boxReading (a k) (b k) r 0 σ ^ 2) / K ^ 2) :=
    hsuml.comp_real fun z => κ c * (1 - z / K ^ 2)
  refine le_trans ?_ (couplingMean_mono _ hlow hloc0 fun σ => hκ c _)
  have hval : (couplingMean (coupling β) fun σ => κ c * (1 - (∑ k, boxReading (a k) (b k) r 0 σ ^ 2) / K ^ 2))
      = κ c * (1 - (∑ k, couplingMean (coupling β) fun σ => boxReading (a k) (b k) r 0 σ ^ 2) / K ^ 2) := by
    rw [couplingMean_const_mul]
    congr 1
    have h2 : (fun σ => 1 - (∑ k, boxReading (a k) (b k) r 0 σ ^ 2) / K ^ 2)
        = fun σ => 1 + (-(K ^ 2)⁻¹) * ∑ k, boxReading (a k) (b k) r 0 σ ^ 2 := by
      funext σ
      ring
    rw [h2, couplingMean_add _ (isLocal_const _) (hsuml.const_mul' _), couplingMean_const, couplingMean_const_mul,
      couplingMean_sum _ _ (fun k σ => boxReading (a k) (b k) r 0 σ ^ 2) fun k _ => (hbox k).1.comp_real fun z => z ^ 2]
    ring
  rw [hval]
  have hle : (∑ k, couplingMean (coupling β) fun σ => boxReading (a k) (b k) r 0 σ ^ 2) / K ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity), hKsq]
    have h2 : (∑ k, couplingMean (coupling β) fun σ => boxReading (a k) (b k) r 0 σ ^ 2) ≤ S :=
      Finset.sum_le_sum fun k _ => hsqm k
    linarith
  have h2 : Finset.univ.inf' hne κ ≤ κ c := Finset.inf'_le _ (Finset.mem_univ c)
  have h3 := hκ0 c
  nlinarith

end IsingMag
