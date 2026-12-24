-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.OddsBounds
public import IsingMag.Thermal.CouplingChange
public import IsingMag.Thermal.RingGeometry

/-!
# Calculus for the predictions of bonds

Norms of products, the ratios of `predNorm` at two radii, the growth of the scale function of a bond, the
invariance of the critical predictions under translations, a sum over a cube, and Gronwall's inequality on
the unit interval.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {Δ E δ₀ t₁ C₁ : ℝ} {R₁ : ℕ} {J : Site → Site → ℝ} {f g : (Site → Bool) → ℝ}

/-! ### Norms -/

theorem couplingNorm_le_of_abs_le (hf : IsLocal f) (hg : IsLocal g) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ σ, |f σ| ≤ M * |g σ|) : couplingNorm J f ≤ M * couplingNorm J g := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hM (couplingNorm_nonneg _ _))
  rw [mul_pow, couplingNorm_sq, couplingNorm_sq, ← couplingMean_const_mul]
  refine couplingMean_mono J (isLocal_sq hf) ((isLocal_sq hg).const_mul' _) fun σ => ?_
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (h σ) 2
  rwa [mul_pow, sq_abs, sq_abs] at h1

theorem couplingNorm_le_const (hf : IsLocal f) {M : ℝ} (hM : 0 ≤ M) (h : ∀ σ, |f σ| ≤ M) :
    couplingNorm J f ≤ M := by
  have h1 := couplingNorm_le_of_abs_le (J := J) hf (isLocal_const 1) hM fun σ => by
    rw [abs_one, mul_one]; exact h σ
  have h2 : couplingNorm J (fun _ => (1 : ℝ)) = 1 := by
    have h3 := couplingNorm_sq J fun _ => (1 : ℝ)
    simp only [one_pow, couplingMean_const] at h3
    exact (pow_eq_one_iff_of_nonneg (couplingNorm_nonneg _ _) two_ne_zero).mp h3
  rwa [h2, mul_one] at h1

theorem couplingNorm_mul_le (hf : IsLocal f) (hg : IsLocal g) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ σ, |f σ| ≤ M) : couplingNorm J (fun σ => f σ * g σ) ≤ M * couplingNorm J g := by
  refine couplingNorm_le_of_abs_le (hf.mul' hg) hg hM fun σ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h σ) (abs_nonneg _)

theorem isLocal_centred (J : Site → Site → ℝ) (hf : IsLocal f) : IsLocal (centred J f) := by
  have h : centred J f = fun σ => f σ + -couplingMean J f := funext fun σ => by
    rw [centred, sub_eq_add_neg]
  rw [h]
  exact hf.add' (isLocal_const _)

theorem couplingMean_centred (J : Site → Site → ℝ) (hf : IsLocal f) :
    couplingMean J (centred J f) = 0 := by
  have h : centred J f = fun σ => f σ - couplingMean J f := rfl
  rw [h, couplingMean_sub J hf (isLocal_const _), couplingMean_const, sub_self]

theorem couplingNorm_centred_le (J : Site → Site → ℝ) (hf : IsLocal f) :
    couplingNorm J (centred J f) ≤ couplingNorm J f := by
  refine le_of_sq_le_sq ?_ (couplingNorm_nonneg _ _)
  rw [couplingNorm_sq, couplingNorm_sq]
  set m := couplingMean J f with hm
  have h : (fun σ => centred J f σ ^ 2) = fun σ => f σ ^ 2 + ((-(2 * m)) * f σ + m ^ 2) :=
    funext fun σ => by rw [centred, ← hm]; ring
  rw [h, couplingMean_add J (isLocal_sq hf) ((hf.const_mul' _).add' (isLocal_const _)),
    couplingMean_add J (hf.const_mul' _) (isLocal_const _), couplingMean_const_mul, couplingMean_const,
    ← hm]
  nlinarith [sq_nonneg m]

theorem isCentredEven_centred (J : Site → Site → ℝ) {A : Set Site} (hf : IsLocal f) (hd : DependsOn f A)
    (he : ∀ σ, (f fun x => !σ x) = f σ) :
    IsCentredEven (couplingState J : Measure (Site → Bool)) A (centred J f) :=
  ⟨fun σ τ h => by rw [centred, centred, hd h], fun σ => by rw [centred, centred, he],
    couplingMean_centred J hf⟩

theorem dependsOn_mul {A : Set Site} (hf : DependsOn f A) (hg : DependsOn g A) :
    DependsOn (fun σ => f σ * g σ) A := fun σ τ h => by
  change f σ * g σ = f τ * g τ
  rw [hf h, hg h]

theorem bondSpin_comm (x x' : Site) : bondSpin x x' = bondSpin x' x :=
  funext fun σ => by rw [bondSpin, bondSpin, mul_comm]

theorem abs_centred_bond_le (J : Site → Site → ℝ) (x x' : Site) (σ : Site → Bool) :
    |centred J (bondSpin x x') σ| ≤ 2 := by
  have h1 : |couplingMean J (bondSpin x x')| ≤ 1 := by
    refine (abs_couplingMean_le J _).trans (le_of_eq ?_)
    simp only [abs_bondSpin, couplingMean_const]
  rw [centred]
  refine (abs_sub _ _).trans ?_
  rw [abs_bondSpin]; linarith

theorem centred_bond_flip (J : Site → Site → ℝ) (x x' : Site) (σ : Site → Bool) :
    centred J (bondSpin x x') (fun y => !σ y) = centred J (bondSpin x x') σ := by
  rw [centred, centred, bondSpin_flip]

theorem predNorm_max (J : Site → Site → ℝ) (x x' : Site) (r : ℝ) :
    predNorm J x x' (max r 4) = predNorm J x x' r := by
  rw [predNorm, predNorm, max_eq_left (le_max_right r 4)]

/-! ### Admissible couplings and the ratios of predictions -/

theorem ResponseBounds.isCoupling (h : ResponseBounds E δ₀ t₁ R₁ C₁) {t : ℝ} {R : ℕ}
    (ht : Admissible δ₀ t₁ R₁ t R) (hJ : IsCoupling (criticalCoupling - t) criticalCoupling J) :
    IsCoupling 0 criticalCoupling J := hJ.mono (by linarith [h.time_le, ht.le]) le_rfl

theorem ResponseBounds.admissible_zero (h : ResponseBounds E δ₀ t₁ R₁ C₁) {R : ℕ} (hR : R₁ ≤ R) :
    Admissible δ₀ t₁ R₁ 0 R :=
  ⟨le_rfl, h.time_pos.le, hR, by rw [sub_zero]; exact isStableThrough_critical _ h.delta_pos.le _⟩

theorem ResponseBounds.exists_critical (h : ResponseBounds E δ₀ t₁ R₁ C₁) (r : ℝ) :
    ∃ R : ℕ, Admissible δ₀ t₁ R₁ 0 R ∧ C₁ * r ≤ R :=
  ⟨max R₁ ⌈C₁ * r⌉₊, h.admissible_zero (le_max_left _ _),
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)⟩

theorem isCoupling_critical {t : ℝ} (ht : 0 ≤ t) :
    IsCoupling (criticalCoupling - t) criticalCoupling (coupling criticalCoupling) :=
  isCoupling_coupling (by linarith) le_rfl

theorem isCoupling_critical' : IsCoupling 0 criticalCoupling (coupling criticalCoupling) :=
  isCoupling_coupling criticalCoupling_nonneg le_rfl

theorem adjacent_zero_axisPoint : Adjacent 0 (axisPoint 1) := by
  simp [Adjacent, axisPoint, Fin.sum_univ_three]

theorem ResponseBounds.predNorm_pos (h : ResponseBounds E δ₀ t₁ R₁ C₁) {t : ℝ} {R : ℕ}
    (ht : Admissible δ₀ t₁ R₁ t R)
    (hJ : IsCoupling (criticalCoupling - t) criticalCoupling J) {x x' : Site} (hx : Adjacent x x')
    {r : ℝ} (hr : C₁ * r ≤ R) : 0 < predNorm J x x' r := by
  have hb := h.base t R ht J hJ x x' hx
  have hC : 0 < C₁ := by linarith [h.one_le]
  have h4 : 0 < predNorm J x x' 4 := by
    by_contra h0
    nlinarith [not_lt.mp h0]
  rcases le_total r 4 with h1 | h1
  · rwa [← predNorm_max, max_eq_right h1]
  · have h2 := h.ratio_lower t R ht J hJ x x' hx 4 r le_rfl h1 hr
    refine (predNorm_nonneg _ _ _ _).lt_of_ne fun h0 => ?_
    rw [← h0, mul_zero] at h2
    linarith

theorem critNorm_pos (h : ResponseBounds E δ₀ t₁ R₁ C₁) (r : ℝ) : 0 < critNorm r := by
  obtain ⟨R, hR, hr⟩ := h.exists_critical r
  exact h.predNorm_pos hR (isCoupling_critical le_rfl) adjacent_zero_axisPoint hr

theorem critNorm_antitone : Antitone critNorm :=
  predNorm_antitone isCoupling_critical' adjacent_zero_axisPoint

theorem critNorm_le_one (r : ℝ) : critNorm r ≤ 1 := predNorm_le_one isCoupling_critical' _ _ _

/-- Radii of bounded ratio. -/
theorem ResponseBounds.predNorm_le (hE : BondLower E) (h : ResponseBounds E δ₀ t₁ R₁ C₁) {t : ℝ} {R : ℕ}
    (ht : Admissible δ₀ t₁ R₁ t R) (hJ : IsCoupling (criticalCoupling - t) criticalCoupling J)
    {x x' : Site} (hx : Adjacent x x') {u r k : ℝ} (hu : 4 ≤ u) (hr : 4 ≤ r) (hR : C₁ * r ≤ R)
    (hk : 1 ≤ k) (hkr : r ≤ k * u) : predNorm J x x' u ≤ C₁ * k ^ 3 * predNorm J x x' r := by
  have hC := h.one_le
  have hJ0 := h.isCoupling ht hJ
  have hD := predNorm_nonneg J x x' r
  have hk3 : 1 ≤ k ^ 3 := one_le_pow₀ hk
  rcases le_total r u with h1 | h1
  · refine (predNorm_antitone hJ0 hx h1).trans (le_mul_of_one_le_left hD ?_)
    nlinarith
  · refine (h.ratio_lower t R ht J hJ x x' hx u r hu h1 hR).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) hD
    have hu0 : 0 < u := by linarith
    have hq : r / u ≤ k := by rwa [div_le_iff₀ hu0]
    have hq1 : 1 ≤ r / u := by rwa [one_le_div hu0]
    calc (r / u) ^ (E + 1 / 100) ≤ (r / u) ^ ((3 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hq1 (by have := hE.lt; push_cast; linarith)
      _ = (r / u) ^ 3 := Real.rpow_natCast _ _
      _ ≤ k ^ 3 := pow_le_pow_left₀ (by linarith) hq 3

theorem critNorm_ratio (h : ResponseBounds E δ₀ t₁ R₁ C₁) (hE : BondLower E) {u r : ℝ} (hu : 1 ≤ u)
    (hr : u ≤ r) :
    critNorm u ≤ C₁ * (r / u) ^ (E + 1 / 100) * critNorm r ∧
      critNorm r ≤ 64 * C₁ * (r / u) ^ (-E + 1 / 100) * critNorm u := by
  obtain ⟨R, hR, hrR⟩ := h.exists_critical (max r 4)
  have hJ := isCoupling_critical (t := 0) le_rfl
  have hle : max u 4 ≤ max r 4 := max_le_max_right 4 hr
  have h1 := h.ratio_lower 0 R hR _ hJ 0 _ adjacent_zero_axisPoint (max u 4) (max r 4)
    (le_max_right _ _) hle hrR
  have h2 := h.ratio_upper 0 R hR _ hJ 0 _ adjacent_zero_axisPoint (max u 4) (max r 4)
    (le_max_right _ _) hle hrR
  rw [predNorm_max, predNorm_max] at h1 h2
  have hC := h.one_le
  have hE1 := hE.one_lt
  have hE2 := hE.lt
  have hu0 : 0 < u := by linarith
  have hU0 : 0 < max u 4 := by positivity
  have hq0 : 0 < max r 4 / max u 4 := by positivity
  have hq1 : max r 4 / max u 4 ≤ r / u := by
    rw [div_le_div_iff₀ hU0 hu0]
    rcases le_total u 4 with ha | ha <;> rcases le_total r 4 with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]; linarith
    · rw [max_eq_right ha, max_eq_left hb]; nlinarith
    · rw [max_eq_left ha, max_eq_right hb]; nlinarith
    · rw [max_eq_left ha, max_eq_left hb]
  have hq2 : r / u / 4 ≤ max r 4 / max u 4 := by
    rw [div_div, div_le_div_iff₀ (by positivity) hU0]
    have h3 : max u 4 ≤ u * 4 := max_le (by linarith) (by linarith)
    have h4 : r ≤ max r 4 := le_max_left _ _
    have hr0 : 0 ≤ r := by linarith
    exact mul_le_mul h4 h3 hU0.le (by linarith)
  constructor
  · refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith))
      (predNorm_nonneg _ _ _ _))
    exact Real.rpow_le_rpow hq0.le hq1 (by linarith)
  · refine h2.trans (mul_le_mul_of_nonneg_right ?_ (predNorm_nonneg _ _ _ _))
    have hru : 0 < r / u := div_pos (by linarith) hu0
    have h3 : (max r 4 / max u 4) ^ (-E + 1 / 100) ≤ (r / u / 4) ^ (-E + 1 / 100) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hq2 (by linarith)
    have h4 : (r / u / 4) ^ (-E + 1 / 100) ≤ 64 * (r / u) ^ (-E + 1 / 100) := by
      rw [Real.div_rpow hru.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hru.le _)
      calc (4 : ℝ) ^ (-(-E + 1 / 100)) ≤ (4 : ℝ) ^ ((3 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
        _ = 64 := by rw [Real.rpow_natCast]; norm_num
    nlinarith [h3.trans h4]

/-- The growth of the scale function of a bond, for real radii. -/
theorem critWeight_growth (hE : BondLower E) (h : ResponseBounds E δ₀ t₁ R₁ C₁) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u r : ℝ, 1 ≤ u → u ≤ r →
      critWeight u ≤ C * (u / r) ^ (28 / 100 : ℝ) * critWeight r ∧
        critWeight r ≤ C * (r / u) ^ (201 / 100 : ℝ) * critWeight u := by
  have hC := h.one_le
  have hE1 := hE.one_lt
  have hE2 := hE.lt
  refine ⟨64 * C₁, by linarith, fun u r hu hr => ?_⟩
  obtain ⟨h1, h2⟩ := critNorm_ratio h hE hu hr
  have hu0 : 0 < u := by linarith
  have hr0 : 0 < r := by linarith
  set q := r / u with hq
  have hq1 : 1 ≤ q := (one_le_div hu0).mpr hr
  have hq0 : 0 < q := by linarith
  have hrq : r = u * q := by rw [hq]; field_simp
  have hd := (critNorm_pos h r).le
  have hd' := (critNorm_pos h u).le
  have hinv : u / r = q⁻¹ := by rw [hq, inv_div]
  constructor
  · have h3 : u ^ 3 * q ^ (E + 1 / 100) ≤ (u / r) ^ (28 / 100 : ℝ) * r ^ 3 := by
      have h4 : q ^ (E + 1 / 100) ≤ q ^ (3 - 28 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
      have h5 : q ^ (3 - 28 / 100 : ℝ) = q ^ 3 * (q⁻¹) ^ (28 / 100 : ℝ) := by
        rw [Real.rpow_sub hq0, Real.inv_rpow hq0.le, div_eq_mul_inv]
        congr 1
        exact_mod_cast Real.rpow_natCast q 3
      rw [hinv, hrq, mul_pow]
      calc u ^ 3 * q ^ (E + 1 / 100) ≤ u ^ 3 * (q ^ 3 * (q⁻¹) ^ (28 / 100 : ℝ)) := by
            rw [← h5]; gcongr
        _ = _ := by ring
    calc critWeight u = u ^ 3 * critNorm u := rfl
      _ ≤ u ^ 3 * (C₁ * q ^ (E + 1 / 100) * critNorm r) := by gcongr
      _ = C₁ * critNorm r * (u ^ 3 * q ^ (E + 1 / 100)) := by ring
      _ ≤ C₁ * critNorm r * ((u / r) ^ (28 / 100 : ℝ) * r ^ 3) := by gcongr
      _ ≤ 64 * C₁ * critNorm r * ((u / r) ^ (28 / 100 : ℝ) * r ^ 3) := by gcongr; linarith
      _ = 64 * C₁ * (u / r) ^ (28 / 100 : ℝ) * critWeight r := by rw [critWeight]; ring
  · have h3 : r ^ 3 * q ^ (-E + 1 / 100) ≤ q ^ (201 / 100 : ℝ) * u ^ 3 := by
      have h5 : q ^ 3 * q ^ (-E + 1 / 100) = q ^ (3 + (-E + 1 / 100) : ℝ) := by
        rw [Real.rpow_add hq0 3 (-E + 1 / 100)]
        have h6 : q ^ (3 : ℝ) = q ^ 3 := by exact_mod_cast Real.rpow_natCast q 3
        rw [h6]
      have h4 : q ^ (3 + (-E + 1 / 100) : ℝ) ≤ q ^ (201 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
      rw [hrq, mul_pow]
      calc u ^ 3 * q ^ 3 * q ^ (-E + 1 / 100) = u ^ 3 * (q ^ 3 * q ^ (-E + 1 / 100)) := by ring
        _ ≤ u ^ 3 * q ^ (201 / 100 : ℝ) := by rw [h5]; gcongr
        _ = _ := by ring
    calc critWeight r = r ^ 3 * critNorm r := rfl
      _ ≤ r ^ 3 * (64 * C₁ * q ^ (-E + 1 / 100) * critNorm u) := by gcongr
      _ = 64 * C₁ * critNorm u * (r ^ 3 * q ^ (-E + 1 / 100)) := by ring
      _ ≤ 64 * C₁ * critNorm u * (q ^ (201 / 100 : ℝ) * u ^ 3) := by gcongr
      _ = 64 * C₁ * q ^ (201 / 100 : ℝ) * critWeight u := by rw [critWeight]; ring

/-! ### Translations -/

theorem couplingMean_critical_translate (a : Site) (hf : IsLocal f) :
    couplingMean (coupling criticalCoupling) f
      = couplingMean (coupling criticalCoupling) fun σ => f fun y => σ (y - a) := by
  have h := couplingMean_translate isCoupling_critical' a hf
  have hJ : (fun u v => coupling criticalCoupling (u - a) (v - a)) = coupling criticalCoupling := by
    funext u v
    have : Adjacent (u - a) (v - a) ↔ Adjacent u v := by simp [Adjacent]
    simp only [coupling, this]
  rwa [hJ] at h

theorem predNorm_critical_translate (x x' : Site) (r : ℝ) :
    predNorm (coupling criticalCoupling) x x' r
      = predNorm (coupling criticalCoupling) 0 (x' - x) r := by
  set J := coupling criticalCoupling with hJ
  set ρ := max r 4 with hρ
  have hmean : couplingMean J (bondSpin x x') = couplingMean J (bondSpin 0 (x' - x)) := by
    rw [hJ, couplingMean_critical_translate x (isLocal_bondSpin x x')]
    congr 1
    funext σ
    simp only [bondSpin, sub_self]
  have hc : ∀ ω : Site → Bool, centred J (bondSpin x x') (fun y => ω (y - x))
      = centred J (bondSpin 0 (x' - x)) ω := fun ω => by
    rw [centred, centred, hmean]
    simp only [bondSpin, sub_self]
  have hag : ∀ σ ω : Site → Bool, agreeOn (eRim x ρ : Set Site) (fun y => σ (y - x)) (fun y => ω (y - x))
      = agreeOn (eRim 0 ρ : Set Site) σ ω := fun σ ω => by
    have hiff : (∀ y ∈ (eRim x ρ : Set Site), ω (y - x) = σ (y - x))
        ↔ ∀ y ∈ (eRim 0 ρ : Set Site), ω y = σ y := by
      constructor
      · intro h y hy
        have h1 := h (y + x) (by
          rw [Finset.mem_coe, mem_eRim] at hy ⊢
          simpa using hy)
        simpa using h1
      · intro h y hy
        refine h (y - x) ?_
        rw [Finset.mem_coe, mem_eRim] at hy ⊢
        simpa using hy
    by_cases h0 : ∀ y ∈ (eRim 0 ρ : Set Site), ω y = σ y
    · rw [agreeOn_of_agree h0, agreeOn_of_agree (hiff.mpr h0)]
    · rw [agreeOn_of_not h0, agreeOn_of_not fun h1 => h0 (hiff.mp h1)]
  have hX : ∀ σ : Site → Bool, predict J (eRim x ρ) (centred J (bondSpin x x')) (fun y => σ (y - x))
      = predict J (eRim 0 ρ) (centred J (bondSpin 0 (x' - x))) σ := fun σ => by
    rw [predict_eq, predict_eq, hJ,
      couplingMean_critical_translate x (isLocal_agreeOn (eRim x ρ) _),
      couplingMean_critical_translate x ((isLocal_agreeOn (eRim x ρ) _).mul'
        (isLocal_centred_bondSpin _ x x'))]
    simp only [← hJ, hag, hc]
  refine (sq_eq_sq₀ (predNorm_nonneg _ _ _ _) (predNorm_nonneg _ _ _ _)).mp ?_
  rw [predNorm, predNorm, couplingNorm_sq, couplingNorm_sq, ← hρ, hJ,
    couplingMean_critical_translate x (isLocal_sq (isLocal_predict _ _ _))]
  simp only [← hJ, hX]

/-- The predictions of all critical bonds are comparable. -/
theorem exists_critical_comparable (h : ResponseBounds E δ₀ t₁ R₁ C₁) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x x' : Site, Adjacent x x' → ∀ r : ℝ,
      critNorm r ≤ C * predNorm (coupling criticalCoupling) x x' r ∧
        predNorm (coupling criticalCoupling) x x' r ≤ C * critNorm r := by
  refine ⟨C₁, h.one_le, fun x x' hx r => ?_⟩
  obtain ⟨R, hR, hrR⟩ := h.exists_critical (max r 4)
  have hx' : Adjacent 0 (x' - x) := by
    have : Adjacent 0 (x' - x) ↔ Adjacent x x' := by
      simp only [Adjacent, Pi.zero_apply, Pi.sub_apply, zero_sub, neg_sub]
    exact this.mpr hx
  have hJ := isCoupling_critical (t := 0) le_rfl
  rw [predNorm_critical_translate x x', critNorm, ← predNorm_max _ _ (axisPoint 1),
    ← predNorm_max _ _ (x' - x)]
  exact ⟨h.compare 0 R hR _ hJ 0 _ _ adjacent_zero_axisPoint hx' _ (le_max_right _ _) hrR,
    h.compare 0 R hR _ hJ 0 _ _ hx' adjacent_zero_axisPoint _ (le_max_right _ _) hrR⟩

/-! ### A sum over a cube -/

theorem sum_rpow_closedCube_le (x : Site) {n : ℕ} (hn : 1 ≤ n) :
    ∑ z ∈ closedCube x n, (max (dist z x) 1) ^ (-(272 / 100) : ℝ) ≤ 750 * (n : ℝ) ^ (28 / 100 : ℝ) := by
  have hle1 : ∀ z, (max (dist z x) 1) ^ (-(272 / 100) : ℝ) ≤ 1 := fun z =>
    Real.rpow_le_one_of_one_le_of_nonpos (le_max_right _ _) (by norm_num)
  induction n, hn using Nat.le_induction with
  | base =>
    refine (Finset.sum_le_sum fun z _ => hle1 z).trans ?_
    rw [Finset.sum_const, card_closedCube]
    norm_num
  | succ n hn ih =>
    have hsub : closedCube x n ⊆ closedCube x (n + 1) := fun z hz => by
      rw [mem_closedCube] at hz ⊢
      push_cast; linarith
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set m : ℝ := n + 1 with hm
    have hm0 : 0 < m := by linarith
    set y : ℝ := m ^ (28 / 100 : ℝ) with hy
    have hy0 : 0 < y := Real.rpow_pos_of_pos hm0 _
    have hf : ∀ z ∈ closedCube x (n + 1) \ closedCube x n,
        (max (dist z x) 1) ^ (-(272 / 100) : ℝ) ≤ 8 * y / m ^ 3 := by
      intro z hz
      rw [Finset.mem_sdiff, mem_closedCube, mem_closedCube, not_le] at hz
      have h1 : m / 2 ≤ max (dist z x) 1 := by
        refine le_trans ?_ (le_max_left _ _)
        linarith [hz.2]
      calc (max (dist z x) 1) ^ (-(272 / 100) : ℝ) ≤ (m / 2) ^ (-(272 / 100) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
        _ = (m / 2) ^ (28 / 100 : ℝ) / (m / 2) ^ 3 := by
            rw [← Real.rpow_sub_natCast (by positivity)]
            congr 1
            norm_num
        _ ≤ y / (m / 2) ^ 3 := by
            gcongr
            exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        _ = 8 * y / m ^ 3 := by field_simp; norm_num
    have hcard : ((closedCube x (n + 1) \ closedCube x n).card : ℝ) ≤ 26 * m ^ 2 := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), card_closedCube,
        card_closedCube]
      push_cast
      rw [hm]
      nlinarith
    have hstep : (n : ℝ) ^ (28 / 100 : ℝ) ≤ y * (1 - 28 / 100 / m) := by
      have h1 := rpow_one_add_le_one_add_mul_self (s := -(1 / m))
        (by rw [neg_le_neg_iff, div_le_one hm0]; linarith) (p := 28 / 100) (by norm_num) (by norm_num)
      have h2 : (n : ℝ) = m * (1 + -(1 / m)) := by field_simp; rw [hm]; ring
      have h3 : 0 ≤ 1 + -(1 / m) := by
        have : 1 / m ≤ 1 := by rw [div_le_one hm0]; linarith
        linarith
      calc (n : ℝ) ^ (28 / 100 : ℝ) = y * (1 + -(1 / m)) ^ (28 / 100 : ℝ) := by
            conv_lhs => rw [h2]
            rw [Real.mul_rpow hm0.le h3]
        _ ≤ y * (1 + 28 / 100 * -(1 / m)) := by gcongr
        _ = _ := by ring
    rw [← Finset.sum_sdiff hsub]
    have h1 : ∑ z ∈ closedCube x (n + 1) \ closedCube x n, (max (dist z x) 1) ^ (-(272 / 100) : ℝ)
        ≤ 208 * y / m := by
      refine (Finset.sum_le_card_nsmul _ _ _ hf).trans ?_
      rw [nsmul_eq_mul]
      calc _ ≤ 26 * m ^ 2 * (8 * y / m ^ 3) := by gcongr
        _ = 208 * y / m := by field_simp; norm_num
    have h2 : (((n + 1 : ℕ) : ℝ)) ^ (28 / 100 : ℝ) = y := by rw [hy, hm]; push_cast; rfl
    rw [h2]
    have h3 : 750 * (y * (1 - 28 / 100 / m)) = 750 * y - 210 * (y / m) := by ring
    have h4 : 208 * y / m = 208 * (y / m) := by ring
    have h5 : 0 < y / m := by positivity
    linarith

/-- The sum of `(r / max |z - x| 4) ^ p` over the ball of radius `r / 4`, for `p ≤ 2.72`. -/
theorem sum_ratio_le {p r : ℝ} (hp : p ≤ 272 / 100) (hr : 4 ≤ r) (x : Site) :
    ∑ z ∈ eBall x (r / 4), (r / max ‖scaled 1 (z - x)‖ 4) ^ p ≤ 750 * r ^ 3 := by
  have hr0 : 0 < r := by linarith
  set n := ⌈r / 4⌉₊ with hn
  have hn1 : 1 ≤ n := Nat.one_le_ceil_iff.mpr (by linarith)
  have hnr : (n : ℝ) ≤ r := by
    have := Nat.ceil_lt_add_one (show 0 ≤ r / 4 by linarith)
    rw [← hn] at this
    linarith
  have hsub : eBall x (r / 4) ⊆ closedCube x n := fun z hz => by
    rw [mem_eBall] at hz
    rw [mem_closedCube]
    exact (dist_le_norm_scaled x z).trans (hz.le.trans (Nat.le_ceil _))
  calc ∑ z ∈ eBall x (r / 4), (r / max ‖scaled 1 (z - x)‖ 4) ^ p
      ≤ ∑ z ∈ eBall x (r / 4), r ^ (272 / 100 : ℝ) * (max (dist z x) 1) ^ (-(272 / 100) : ℝ) := by
        refine Finset.sum_le_sum fun z hz => ?_
        rw [mem_eBall] at hz
        have hM : 0 < max ‖scaled 1 (z - x)‖ 4 := by positivity
        have hD : (0 : ℝ) < max (dist z x) 1 := by positivity
        have h1 : 1 ≤ r / max ‖scaled 1 (z - x)‖ 4 := by
          rw [one_le_div hM]; exact max_le (by linarith) hr
        have h2 : r / max ‖scaled 1 (z - x)‖ 4 ≤ r / max (dist z x) 1 := by
          refine div_le_div_of_nonneg_left hr0.le hD ?_
          exact max_le_max (dist_le_norm_scaled x z) (by norm_num)
        calc (r / max ‖scaled 1 (z - x)‖ 4) ^ p ≤ (r / max ‖scaled 1 (z - x)‖ 4) ^ (272 / 100 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1 hp
          _ ≤ (r / max (dist z x) 1) ^ (272 / 100 : ℝ) :=
              Real.rpow_le_rpow (by positivity) h2 (by norm_num)
          _ = _ := by rw [Real.div_rpow hr0.le hD.le, Real.rpow_neg hD.le, div_eq_mul_inv]
    _ ≤ ∑ z ∈ closedCube x n, r ^ (272 / 100 : ℝ) * (max (dist z x) 1) ^ (-(272 / 100) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => by positivity
    _ ≤ r ^ (272 / 100 : ℝ) * (750 * (n : ℝ) ^ (28 / 100 : ℝ)) := by
        rw [← Finset.mul_sum]
        gcongr
        exact sum_rpow_closedCube_le x hn1
    _ ≤ r ^ (272 / 100 : ℝ) * (750 * r ^ (28 / 100 : ℝ)) := by gcongr
    _ = 750 * r ^ 3 := by
        rw [mul_left_comm, ← Real.rpow_add hr0]
        norm_num

/-! ### Gronwall's inequality on the unit interval -/

theorem gronwall_unit {V V' : ℝ → ℝ} {κ : ℝ}
    (hV : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt V (V' θ) (Icc 0 1) θ)
    (hb : ∀ θ ∈ Icc (0 : ℝ) 1, |V' θ| ≤ κ * V θ) :
    V 1 ≤ Real.exp κ * V 0 ∧ V 0 ≤ Real.exp κ * V 1 := by
  have hexp : ∀ c θ : ℝ, HasDerivWithinAt (fun s => Real.exp (c * s)) (Real.exp (c * θ) * c) (Icc 0 1) θ :=
    fun c θ => by
      have h1 : HasDerivAt (fun s : ℝ => c * s) c θ := by simpa using (hasDerivAt_id θ).const_mul c
      exact h1.exp.hasDerivWithinAt
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hgen : ∀ c : ℝ, ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => V s * Real.exp (c * s))
      ((V' θ + c * V θ) * Real.exp (c * θ)) (Icc 0 1) θ := fun c θ hθ => by
    have := (hV θ hθ).mul (hexp c θ)
    refine this.congr_deriv ?_
    ring
  constructor
  · have hanti : AntitoneOn (fun s => V s * Real.exp (-κ * s)) (Icc 0 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
        (fun θ hθ => (hgen (-κ) θ hθ).continuousWithinAt)
        (fun θ hθ => (hgen (-κ) θ (interior_subset hθ)).mono interior_subset) fun θ hθ => ?_
      have h2 := (abs_le.mp (hb θ (interior_subset hθ))).2
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    have h2 := hanti h0 h1 zero_le_one
    simp only [mul_one, mul_zero, Real.exp_zero] at h2
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h2
    linarith
  · have hmono : MonotoneOn (fun s => V s * Real.exp (κ * s)) (Icc 0 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        (fun θ hθ => (hgen κ θ hθ).continuousWithinAt)
        (fun θ hθ => (hgen κ θ (interior_subset hθ)).mono interior_subset) fun θ hθ => ?_
      have h2 := (abs_le.mp (hb θ (interior_subset hθ))).1
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
    have h2 := hmono h0 h1 zero_le_one
    simp only [mul_one, mul_zero, Real.exp_zero] at h2
    linarith

/-! ### The centred energy of a change of the couplings -/

theorem couplingMean_mul_centred_pairEnergy (J : Site → Site → ℝ) (Λ : Finset Site)
    (w : Site → Site → ℝ) (hg : IsLocal g) :
    (couplingMean J fun σ => g σ * centred J (pairEnergy Λ w) σ)
      = (1 / 2) * ∑ u ∈ Λ, ∑ v ∈ Λ, w u v * couplingMean J fun σ => g σ * centred J (bondSpin u v) σ := by
  have hloc : ∀ u v, IsLocal fun σ => w u v * bondSpin u v σ := fun u v =>
    (isLocal_bondSpin u v).const_mul' _
  have hsum : ∀ (s : Finset Site) (F : Site → (Site → Bool) → ℝ), (∀ i, IsLocal (F i)) →
      IsLocal fun σ => ∑ i ∈ s, F i σ := by
    classical
    intro s F hF
    induction s using Finset.induction_on with
    | empty => simpa using isLocal_const 0
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hF a).add' ih
  have hmean : couplingMean J (pairEnergy Λ w)
      = (1 / 2) * ∑ u ∈ Λ, ∑ v ∈ Λ, w u v * couplingMean J (bondSpin u v) := by
    change (couplingMean J fun σ => (1 / 2) * ∑ u ∈ Λ, ∑ v ∈ Λ, w u v * bondSpin u v σ) = _
    rw [couplingMean_const_mul, couplingMean_sum J Λ _ fun u _ => hsum Λ _ (hloc u)]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [couplingMean_sum J Λ _ fun v _ => hloc u v]
    exact Finset.sum_congr rfl fun v _ => couplingMean_const_mul _ _ _
  have hpt : (fun σ => g σ * centred J (pairEnergy Λ w) σ)
      = fun σ => (1 / 2) * ∑ u ∈ Λ, ∑ v ∈ Λ, w u v * (g σ * centred J (bondSpin u v) σ) := by
    funext σ
    rw [centred, hmean, pairEnergy, ← mul_sub, ← Finset.sum_sub_distrib, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [centred]; ring
  have hloc' : ∀ u v, IsLocal fun σ => w u v * (g σ * centred J (bondSpin u v) σ) := fun u v =>
    (hg.mul' (isLocal_centred_bondSpin J u v)).const_mul' _
  rw [hpt, couplingMean_const_mul, couplingMean_sum J Λ _ fun u _ => hsum Λ _ (hloc' u)]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [couplingMean_sum J Λ _ fun v _ => hloc' u v]
  exact Finset.sum_congr rfl fun v _ => couplingMean_const_mul _ _ _

end IsingMag
