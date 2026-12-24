-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.ThreeBodies

/-!
# The prediction of a bond stays comparable to the critical one

* `ResponseBounds.exists_path_bound`: two ordered couplings that differ by at most `s` have comparable
  predictions at the radius `r`, as long as `s r³ M` is small, where `M` bounds all predictions between.
* `exists_predNorm_comparable`: as long as `t W(r)` is small, all predictions at the radius `r` are
  comparable to `d_r`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {Δ E δ₀ t₁ C₁ : ℝ} {R₁ : ℕ} {J : Site → Site → ℝ}

/-- A double sum over bonds that meet a ball. -/
theorem sum_bonds_le {Λ : Finset Site} {φ : Site → ℝ} (hφ : ∀ u, 0 ≤ φ u) :
    ∑ u ∈ Λ, ∑ v ∈ Λ, ((if Adjacent u v then φ u else 0) + if Adjacent u v then φ v else 0)
      ≤ 12 * ∑ u ∈ Λ, φ u := by
  have h1 : ∀ u, ∑ v ∈ Λ, (if Adjacent u v then φ u else 0) ≤ 6 * φ u := fun u => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hφ u)
    have h2 : (Λ.filter fun v => Adjacent u v).card ≤ (neighbours u).card :=
      Finset.card_le_card fun v hv => mem_neighbours.mpr (Finset.mem_filter.mp hv).2
    rw [card_neighbours] at h2
    exact_mod_cast h2
  have h2 : ∑ u ∈ Λ, ∑ v ∈ Λ, (if Adjacent u v then φ v else 0)
      = ∑ u ∈ Λ, ∑ v ∈ Λ, (if Adjacent u v then φ u else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [adjacent_comm v u]
  simp only [Finset.sum_add_distrib]
  rw [h2]
  have h3 := Finset.sum_le_sum fun u (_ : u ∈ Λ) => h1 u
  rw [← Finset.mul_sum] at h3
  linarith

/-- The bound for the logarithmic derivative along a path of couplings. -/
theorem ResponseBounds.abs_deriv_le (hE : BondLower E) (h : ResponseBounds E δ₀ t₁ R₁ C₁) {C₃ : ℝ}
    (hC₃ : 0 ≤ C₃) {t : ℝ} {R : ℕ} (ht : Admissible δ₀ t₁ R₁ t R)
    (hJ : IsCoupling (criticalCoupling - t) criticalCoupling J) {x x' : Site} {r : ℝ} (hr : 64 ≤ r)
    (hrR : C₁ * r ≤ R)
    (h3 : ∀ z z', Adjacent z z' → ‖scaled 1 (z - x)‖ ≤ r / 4 →
      |couplingMean J fun σ => predict J (eRim x r) (centred J (bondSpin x x')) σ ^ 2
          * centred J (bondSpin z z') σ|
        + 2 * |couplingMean J fun σ => predict J (eRim x r) (centred J (bondSpin x x')) σ
          * centred J (bondSpin x x') σ * centred J (bondSpin z z') σ|
        ≤ C₃ * (predNorm J x x' r ^ 2 * predNorm J z z' (max ‖scaled 1 (z - x)‖ 4)))
    {s M : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M) (hbound : ∀ z z', Adjacent z z' → predNorm J z z' r ≤ M)
    {Λ : Finset Site} {w : Site → Site → ℝ} (hw0 : ∀ u v, 0 ≤ w u v) (hws : ∀ u v, w u v ≤ s)
    (hwz : ∀ u v, ¬ Adjacent u v → w u v = 0)
    (hwB : ∀ u v, w u v ≠ 0 → u ∈ eBall x (r / 4) ∨ v ∈ eBall x (r / 4)) :
    |(couplingMean J fun σ => predict J (eRim x r) (centred J (bondSpin x x')) σ ^ 2
          * centred J (pairEnergy Λ w) σ)
        - 2 * couplingMean J fun σ => predict J (eRim x r) (centred J (bondSpin x x')) σ
          * centred J (bondSpin x x') σ * centred J (pairEnergy Λ w) σ|
      ≤ 4500 * (C₃ * C₁) * (s * r ^ 3 * M) * predNorm J x x' r ^ 2 := by
  classical
  have hC := h.one_le
  set X := predict J (eRim x r) (centred J (bondSpin x x')) with hX
  set b := centred J (bondSpin x x') with hb
  set D := predNorm J x x' r with hD
  have hXl : IsLocal X := isLocal_predict _ _ _
  have hbl : IsLocal b := isLocal_centred_bondSpin _ _ _
  set T₁ : Site → Site → ℝ := fun u v => couplingMean J fun σ => X σ ^ 2 * centred J (bondSpin u v) σ
    with hT₁
  set T₂ : Site → Site → ℝ := fun u v => couplingMean J fun σ => X σ * b σ * centred J (bondSpin u v) σ
    with hT₂
  set T : Site → Site → ℝ := fun u v => |T₁ u v| + 2 * |T₂ u v| with hT
  have hT0 : ∀ u v, 0 ≤ T u v := fun u v => by positivity
  have hTc : ∀ u v, T u v = T v u := fun u v => by simp only [hT, hT₁, hT₂, bondSpin_comm u v]
  set p : ℝ := E + 1 / 100 with hp
  set φ : Site → ℝ := fun u => if u ∈ eBall x (r / 4) then (r / max ‖scaled 1 (u - x)‖ 4) ^ p else 0
    with hφ
  have hφ0 : ∀ u, 0 ≤ φ u := fun u => by
    simp only [hφ]; split_ifs
    · positivity
    · exact le_rfl
  set K : ℝ := s * (C₃ * (D ^ 2 * (C₁ * M))) with hK
  have hK0 : 0 ≤ K := by positivity
  have hball : ∀ u v, Adjacent u v → u ∈ eBall x (r / 4) → w u v * T u v ≤ K * φ u := by
    intro u v huv hu
    have hu' := (mem_eBall.mp hu).le
    have hmax : max ‖scaled 1 (u - x)‖ 4 ≤ r := max_le (by linarith) (by linarith)
    have h4 := h.ratio_lower t R ht J hJ u v huv (max ‖scaled 1 (u - x)‖ 4) r (le_max_right _ _) hmax hrR
    have h5 : predNorm J u v (max ‖scaled 1 (u - x)‖ 4) ≤ C₁ * φ u * M := by
      refine h4.trans ?_
      have h6 : φ u = (r / max ‖scaled 1 (u - x)‖ 4) ^ p := by simp only [hφ, if_pos hu]
      rw [h6]
      exact mul_le_mul_of_nonneg_left (hbound u v huv)
        (mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _))
    calc w u v * T u v ≤ s * (C₃ * (D ^ 2 * (C₁ * φ u * M))) := by
          refine mul_le_mul (hws u v) ((h3 u v huv hu').trans ?_) (hT0 u v) hs
          gcongr
      _ = K * φ u := by rw [hK]; ring
  have hterm : ∀ u v, w u v * T u v
      ≤ K * ((if Adjacent u v then φ u else 0) + if Adjacent u v then φ v else 0) := by
    intro u v
    by_cases huv : Adjacent u v
    · rw [if_pos huv, if_pos huv, mul_add]
      have hKu := mul_nonneg hK0 (hφ0 u)
      have hKv := mul_nonneg hK0 (hφ0 v)
      by_cases hw : w u v = 0
      · rw [hw, zero_mul]; linarith
      rcases hwB u v hw with hu | hv
      · linarith [hball u v huv hu]
      · have h6 : ∀ hv : v ∈ eBall x (r / 4), w u v * T u v ≤ K * φ v := fun hv => by
          have hv' := (mem_eBall.mp hv).le
          have hvu := (adjacent_comm u v).mp huv
          have hmax : max ‖scaled 1 (v - x)‖ 4 ≤ r := max_le (by linarith) (by linarith)
          have h4 := h.ratio_lower t R ht J hJ v u hvu (max ‖scaled 1 (v - x)‖ 4) r (le_max_right _ _)
            hmax hrR
          have h5 : predNorm J v u (max ‖scaled 1 (v - x)‖ 4) ≤ C₁ * φ v * M := by
            refine h4.trans ?_
            have h6 : φ v = (r / max ‖scaled 1 (v - x)‖ 4) ^ p := by simp only [hφ, if_pos hv]
            rw [h6]
            exact mul_le_mul_of_nonneg_left (hbound v u hvu)
              (mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _))
          calc w u v * T u v = w u v * T v u := by rw [hTc]
            _ ≤ s * (C₃ * (D ^ 2 * (C₁ * φ v * M))) := by
                refine mul_le_mul (hws u v) ((h3 v u hvu hv').trans ?_) (hT0 v u) hs
                gcongr
            _ = K * φ v := by rw [hK]; ring
        linarith [h6 hv]
    · rw [hwz u v huv, if_neg huv, if_neg huv]; simp
  have hsum : ∑ u ∈ Λ, φ u ≤ 750 * r ^ 3 := by
    simp only [hφ]
    rw [Finset.sum_ite_mem]
    refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun u _ _ => ?_).trans
      (sum_ratio_le (p := p) (by have := hE.lt; rw [hp]; linarith) (by linarith) x)
    positivity
  rw [couplingMean_mul_centred_pairEnergy J Λ w (isLocal_sq hXl),
    couplingMean_mul_centred_pairEnergy J Λ w (hXl.mul' hbl)]
  change |1 / 2 * ∑ u ∈ Λ, ∑ v ∈ Λ, w u v * T₁ u v - 2 * (1 / 2 * ∑ u ∈ Λ, ∑ v ∈ Λ, w u v * T₂ u v)| ≤ _
  have e1 : 1 / 2 * ∑ u ∈ Λ, ∑ v ∈ Λ, w u v * T₁ u v - 2 * (1 / 2 * ∑ u ∈ Λ, ∑ v ∈ Λ, w u v * T₂ u v)
      = 1 / 2 * ∑ u ∈ Λ, ∑ v ∈ Λ, w u v * (T₁ u v - 2 * T₂ u v) := by
    have : ∑ u ∈ Λ, ∑ v ∈ Λ, w u v * (T₁ u v - 2 * T₂ u v)
        = ∑ u ∈ Λ, ∑ v ∈ Λ, w u v * T₁ u v - 2 * ∑ u ∈ Λ, ∑ v ∈ Λ, w u v * T₂ u v := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [this]; ring
  rw [e1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have e2 : |∑ u ∈ Λ, ∑ v ∈ Λ, w u v * (T₁ u v - 2 * T₂ u v)|
      ≤ ∑ u ∈ Λ, ∑ v ∈ Λ, K * ((if Adjacent u v then φ u else 0) + if Adjacent u v then φ v else 0) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    refine le_trans ?_ (hterm u v)
    rw [abs_mul, abs_of_nonneg (hw0 u v)]
    refine mul_le_mul_of_nonneg_left ?_ (hw0 u v)
    refine (abs_sub _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have e3 : ∑ u ∈ Λ, ∑ v ∈ Λ, K * ((if Adjacent u v then φ u else 0) + if Adjacent u v then φ v else 0)
      ≤ K * (12 * (750 * r ^ 3)) := by
    simp only [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_bonds_le hφ0).trans (by linarith)) hK0
  calc 1 / 2 * |∑ u ∈ Λ, ∑ v ∈ Λ, w u v * (T₁ u v - 2 * T₂ u v)| ≤ 1 / 2 * (K * (12 * (750 * r ^ 3))) := by
        linarith [e2.trans e3]
    _ = _ := by rw [hK]; ring

/-- Two ordered couplings that differ by at most `s` have comparable predictions at the radius `r`. -/
theorem exists_path_bound (hodds : WeakOdds) (hE : BondLower E) (h : ResponseBounds E δ₀ t₁ R₁ C₁) :
    ∃ a A r₂ : ℝ, 0 < a ∧ 1 ≤ A ∧ C₁ ≤ A ∧ 64 ≤ r₂ ∧ ∀ (t : ℝ) (R : ℕ), Admissible δ₀ t₁ R₁ t R →
      ∀ r : ℝ, r₂ ≤ r → A * r ≤ R → ∀ b s M : ℝ, criticalCoupling - t ≤ b → 0 ≤ s → 0 ≤ M →
        s * r ^ 3 * M ≤ a →
        (∀ J, IsCoupling b criticalCoupling J → ∀ z z', Adjacent z z' → predNorm J z z' r ≤ M) →
        ∀ J₀ J₁, IsCoupling b criticalCoupling J₀ → IsCoupling b criticalCoupling J₁ →
          (∀ u v, J₁ u v ≤ J₀ u v) → (∀ u v, J₀ u v ≤ J₁ u v + s) → ∀ x x', Adjacent x x' →
            predNorm J₁ x x' r ≤ A * predNorm J₀ x x' r ∧ predNorm J₀ x x' r ≤ A * predNorm J₁ x x' r := by
  classical
  obtain ⟨C₃, r₂, hC₃, hC₁₃, hr₂, h3⟩ := exists_three_bodies h hE
  obtain ⟨Ca, hCa, hagree⟩ := exists_predNorm_le_of_agree hodds
  have hC := h.one_le
  have hA1 : 1 ≤ Ca * C₁ := by nlinarith
  have hA2 : C₃ ≤ Ca * C₁ * C₃ := le_mul_of_one_le_left (by linarith) hA1
  have hA3 : Ca * C₁ ≤ Ca * C₁ * C₃ := le_mul_of_one_le_right (by linarith) hC₃
  refine ⟨1 / (4500 * (C₃ * C₁)), 1024 * (Ca * C₁ * C₃), max r₂ 64, by positivity, by linarith,
    by linarith, le_max_right _ _, fun t R ht r hr hrR b s M hb hs hM hsM hbound J₀ J₁ hJ₀ hJ₁ hle hle'
      x x' hx => ?_⟩
  have hr₂' : r₂ ≤ r := (le_max_left _ _).trans hr
  have hr64 : 64 ≤ r := (le_max_right _ _).trans hr
  have hr0 : 0 < r := by linarith
  have hrad : ∀ c : ℝ, c ≤ 1024 * (Ca * C₁ * C₃) → c * r ≤ R := fun c hc =>
    (mul_le_mul_of_nonneg_right hc hr0.le).trans hrR
  have hrC : C₁ * r ≤ R := hrad _ (by linarith)
  have hwide : ∀ {J}, IsCoupling b criticalCoupling J → IsCoupling (criticalCoupling - t) criticalCoupling J :=
    fun hJ => hJ.mono hb le_rfl
  have hzero : ∀ {J}, IsCoupling b criticalCoupling J → IsCoupling 0 criticalCoupling J :=
    fun hJ => h.isCoupling ht (hwide hJ)
  set B := eBall x (r / 4) with hB
  set J₂ : Site → Site → ℝ := fun u v => if u ∈ B ∨ v ∈ B then J₁ u v else J₀ u v with hJ₂def
  set w : Site → Site → ℝ := fun u v => J₀ u v - J₂ u v with hw
  have hw0 : ∀ u v, 0 ≤ w u v := fun u v => by
    simp only [hw, hJ₂def]; split_ifs
    · linarith [hle u v]
    · linarith
  have hws : ∀ u v, w u v ≤ s := fun u v => by
    simp only [hw, hJ₂def]; split_ifs
    · linarith [hle' u v]
    · linarith
  have hwz : ∀ u v, ¬ Adjacent u v → w u v = 0 := fun u v huv => by
    simp only [hw, hJ₂def, hJ₀.zero u v huv, hJ₁.zero u v huv, ite_self, sub_self]
  have hwB : ∀ u v, w u v ≠ 0 → u ∈ B ∨ v ∈ B := fun u v hne => by
    by_contra h0
    exact hne (by simp only [hw, hJ₂def, if_neg h0, sub_self])
  have hwsymm : ∀ u v, w u v = w v u := fun u v => by
    simp only [hw, hJ₂def, hJ₀.symm u v, hJ₁.symm u v, or_comm]
  have hJθ : ∀ θ ∈ Icc (0 : ℝ) 1, IsCoupling b criticalCoupling fun u v => J₀ u v - θ * w u v := by
    intro θ hθ
    refine ⟨fun u v => ?_, fun u v huv => ?_, fun u v huv => ?_⟩
    · change J₀ u v - θ * w u v = J₀ v u - θ * w v u
      rw [hJ₀.symm u v, hwsymm u v]
    · change J₀ u v - θ * w u v = 0
      rw [hJ₀.zero u v huv, hwz u v huv, mul_zero, sub_zero]
    · have h1 : θ * w u v ≤ w u v := mul_le_of_le_one_left (hw0 u v) hθ.2
      have h2 : 0 ≤ θ * w u v := mul_nonneg hθ.1 (hw0 u v)
      have h4 : b ≤ J₂ u v := by
        simp only [hJ₂def]; split_ifs
        · exact (hJ₁.mem u v huv).1
        · exact (hJ₀.mem u v huv).1
      have h5 : w u v = J₀ u v - J₂ u v := rfl
      constructor
      · linarith
      · linarith [(hJ₀.mem u v huv).2]
  have h0e : (fun u v => J₀ u v - 0 * w u v) = J₀ := by funext u v; ring
  have h1e : (fun u v => J₀ u v - 1 * w u v) = J₂ := by funext u v; simp only [hw]; ring
  have hJ₂ : IsCoupling b criticalCoupling J₂ := h1e ▸ hJθ 1 ⟨zero_le_one, le_rfl⟩
  set Λ := eBall x (r / 4 + 1) with hΛ
  have hwΛ : ∀ u v, ¬(u ∈ Λ ∧ v ∈ Λ) → w u v = 0 := by
    intro u v huv
    by_contra h0
    have hadj : Adjacent u v := by
      by_contra h1; exact h0 (hwz u v h1)
    have hd1 : ‖scaled 1 (v - u)‖ = 1 := norm_scaled_sub_of_adjacent hadj
    have hd2 : ‖scaled 1 (u - v)‖ = 1 := by rw [norm_scaled_sub_comm]; exact hd1
    refine huv ?_
    rw [hΛ, mem_eBall, mem_eBall]
    rcases hwB u v h0 with hu | hv
    · have h1 := mem_eBall.mp hu
      have h2 := norm_scaled_sub_le x v u
      constructor <;> linarith
    · have h1 := mem_eBall.mp hv
      have h2 := norm_scaled_sub_le x u v
      constructor <;> linarith
  -- Gronwall along the path
  have hV : ∀ J : Site → Site → ℝ, couplingNorm J (predict J (eRim x r) (centred J (bondSpin x x')))
      = predNorm J x x' r := fun J => by rw [predNorm, max_eq_left (by linarith)]
  have hG := gronwall_unit (κ := 1)
    (fun θ hθ => hasDerivWithinAt_couplingNorm_predict (J := J₀) (Λ := Λ) (w := w) hwΛ
      (fun θ hθ => hzero (hJθ θ hθ)) (eRim x r) (isLocal_bondSpin x x') hθ) fun θ hθ => by
    have h4 := h.abs_deriv_le hE (by linarith) ht (hwide (hJθ θ hθ)) (x := x) (x' := x') hr64 hrC
      (fun z z' hz hzr => h3 t R ht _ (hwide (hJθ θ hθ)) x x' z z' hx hz r hr₂' (hrad _ (by linarith)) hzr)
      hs hM (hbound _ (hJθ θ hθ)) (Λ := Λ) hw0 hws hwz hwB
    refine h4.trans ?_
    rw [hV]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc 4500 * (C₃ * C₁) * (s * r ^ 3 * M) ≤ 4500 * (C₃ * C₁) * (1 / (4500 * (C₃ * C₁))) := by gcongr
      _ = 1 := by field_simp
  simp only [hV, h0e, h1e] at hG
  have hexp : Real.exp 1 ≤ 2 ^ 2 := by linarith [Real.exp_one_lt_d9]
  have hroot : ∀ {y y' : ℝ}, 0 ≤ y' → y ^ 2 ≤ Real.exp 1 * y' ^ 2 → y ≤ 2 * y' := fun {y y'} hy h4 => by
    refine le_of_sq_le_sq (h4.trans ?_) (by positivity)
    rw [mul_pow]; gcongr
  have hg1 := hroot (predNorm_nonneg J₀ x x' r) hG.1
  have hg2 := hroot (predNorm_nonneg J₂ x x' r) hG.2
  -- only the bonds in the ball matter
  have hloc : ∀ J J', IsCoupling b criticalCoupling J → IsCoupling b criticalCoupling J' →
      (∀ u ∈ B, ∀ v, J u v = J' u v) → predNorm J x x' r ≤ Ca * (C₁ * 8 ^ 3 * predNorm J' x x' r) := by
    intro J J' hJ hJ' hJJ
    refine (predNorm_antitone (hzero hJ) hx (by linarith : r / 8 ≤ r)).trans ?_
    refine (hagree J J' (hzero hJ) (hzero hJ') x x' hx (r / 8) (by linarith) ?_).trans ?_
    · have h4 : 2 * (r / 8) = r / 4 := by ring
      rw [h4]; exact hJJ
    · refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      exact h.predNorm_le hE ht (hwide hJ') hx (by linarith) (by linarith) hrC (by norm_num) (by linarith)
  have hsame : ∀ u ∈ B, ∀ v, J₁ u v = J₂ u v := fun u hu v => by
    simp only [hJ₂def, if_pos (Or.inl hu)]
  have hl1 := hloc J₁ J₂ hJ₁ hJ₂ hsame
  have hl2 := hloc J₂ J₁ hJ₂ hJ₁ fun u hu v => (hsame u hu v).symm
  have hP0 := predNorm_nonneg J₀ x x' r
  have hP1 := predNorm_nonneg J₁ x x' r
  constructor
  · calc predNorm J₁ x x' r ≤ Ca * (C₁ * 8 ^ 3 * (2 * predNorm J₀ x x' r)) := hl1.trans (by gcongr)
      _ = 1024 * (Ca * C₁) * predNorm J₀ x x' r := by ring
      _ ≤ 1024 * (Ca * C₁ * C₃) * predNorm J₀ x x' r := by gcongr
  · calc predNorm J₀ x x' r ≤ 2 * (Ca * (C₁ * 8 ^ 3 * predNorm J₁ x x' r)) := hg2.trans (by gcongr)
      _ = 1024 * (Ca * C₁) * predNorm J₁ x x' r := by ring
      _ ≤ 1024 * (Ca * C₁ * C₃) * predNorm J₁ x x' r := by gcongr

/-- The bootstrap: the predictions of all bonds at the radius `r ≥ r₂`. -/
theorem exists_predNorm_comparable_large (hodds : WeakOdds) (hE : BondLower E)
    (h : ResponseBounds E δ₀ t₁ R₁ C₁) :
    ∃ a₁ C r₂ : ℝ, 0 < a₁ ∧ 1 ≤ C ∧ C₁ ≤ C ∧ 64 ≤ r₂ ∧ ∀ (t : ℝ) (R : ℕ), Admissible δ₀ t₁ R₁ t R →
      ∀ r : ℝ, r₂ ≤ r → C * r ≤ R → t * critWeight r ≤ a₁ →
        ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J → ∀ x x' : Site, Adjacent x x' →
          critNorm r ≤ C * predNorm J x x' r ∧ predNorm J x x' r ≤ C * critNorm r := by
  obtain ⟨a, A, r₂, ha, hA, hCA, hr₂, hpath⟩ := exists_path_bound hodds hE h
  obtain ⟨Cc, hCc, hcrit⟩ := exists_critical_comparable h
  have hAA : A ≤ A ^ 2 * Cc := by nlinarith
  have hAC : A * Cc ≤ A ^ 2 * Cc := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ A) (by linarith : (0:ℝ) ≤ Cc)]
  have hCc2 : Cc ≤ A ^ 2 * Cc := le_mul_of_one_le_left (by linarith) (one_le_pow₀ hA)
  set G := A ^ 2 * Cc with hG
  have hG1 : 1 ≤ G := hA.trans hAA
  refine ⟨a / G, G, r₂, by positivity, hG1, hCA.trans hAA, hr₂, fun t R ht r hr hrR hsmall => ?_⟩
  have hr0 : 0 < r := by linarith
  have hAr : A * r ≤ R := (mul_le_mul_of_nonneg_right hAA hr0.le).trans hrR
  have hd : 0 < critNorm r := critNorm_pos h r
  have ht0 := ht.nonneg
  set β := criticalCoupling with hβ
  -- the bound for all couplings in `[β - v, β]`
  let P : ℝ → Prop := fun v => ∀ J, IsCoupling (β - v) β J → ∀ z z', Adjacent z z' →
    predNorm J z z' r ≤ G * critNorm r
  have himp : ∀ v, 0 ≤ v → v ≤ t → P v → ∀ J, IsCoupling (β - v) β J → ∀ z z', Adjacent z z' →
      predNorm J z z' r ≤ A * Cc * critNorm r ∧ critNorm r ≤ A * Cc * predNorm J z z' r := by
    intro v hv hvt hP J hJ z z' hz
    have h1 := hpath t R ht r hr hAr (β - v) v (G * critNorm r) (by linarith) hv (by positivity)
      (by
        have h2 : v * critWeight r ≤ a / G :=
          (mul_le_mul_of_nonneg_right hvt (by rw [critWeight]; positivity)).trans hsmall
        rw [le_div_iff₀ (by positivity)] at h2
        calc v * r ^ 3 * (G * critNorm r) = v * critWeight r * G := by rw [critWeight]; ring
          _ ≤ a := h2) hP (coupling β) J (isCoupling_critical hv) hJ
      (fun u w => by
        by_cases huw : Adjacent u w
        · rw [coupling, if_pos huw]; exact (hJ.mem u w huw).2
        · rw [coupling, if_neg huw, hJ.zero u w huw])
      (fun u w => by
        by_cases huw : Adjacent u w
        · rw [coupling, if_pos huw]; linarith [(hJ.mem u w huw).1]
        · rw [coupling, if_neg huw, hJ.zero u w huw]; linarith) z z' hz
    obtain ⟨h2, h3⟩ := hcrit z z' hz r
    have hN := predNorm_nonneg J z z' r
    constructor
    · calc predNorm J z z' r ≤ A * (Cc * critNorm r) := h1.1.trans (by gcongr)
        _ = _ := by ring
    · calc critNorm r ≤ Cc * (A * predNorm J z z' r) := h2.trans (by gcongr; exact h1.2)
        _ = _ := by ring
  set st := a / r ^ 3 with hst
  have hst0 : 0 < st := by positivity
  have hP : ∀ n : ℕ, P (min (n * st) t) := by
    intro n
    induction n with
    | zero =>
      intro J hJ z z' hz
      have hJe : J = coupling β := by
        funext u w
        by_cases huw : Adjacent u w
        · have h1 := hJ.mem u w huw
          rw [Nat.cast_zero, zero_mul, min_eq_left ht0, sub_zero] at h1
          rw [coupling, if_pos huw]; exact le_antisymm h1.2 h1.1
        · rw [coupling, if_neg huw, hJ.zero u w huw]
      rw [hJe]
      exact (hcrit z z' hz r).2.trans (by gcongr)
    | succ n ih =>
      set v := min ((n : ℝ) * st) t with hv
      set v' := min (((n + 1 : ℕ) : ℝ) * st) t with hv'
      have hv0 : 0 ≤ v := le_min (by positivity) ht0
      have hvt : v ≤ t := min_le_right _ _
      have hvt' : v' ≤ t := min_le_right _ _
      have hvv : v ≤ v' := min_le_min_right _ (by push_cast; nlinarith)
      have hvs : v' ≤ v + st := by
        rcases le_total ((n : ℝ) * st) t with h1 | h1
        · rw [hv, min_eq_left h1]
          refine (min_le_left _ _).trans ?_
          push_cast; linarith
        · rw [hv, min_eq_right h1]; linarith
      intro J hJ z z' hz
      set J₀ : Site → Site → ℝ := fun u w => if Adjacent u w then max (J u w) (β - v) else 0 with hJ₀
      have hJ₀c : IsCoupling (β - v) β J₀ := by
        refine ⟨fun u w => ?_, fun u w huw => ?_, fun u w huw => ?_⟩
        · simp only [hJ₀, hJ.symm u w, adjacent_comm u w]
        · simp only [hJ₀, if_neg huw]
        · simp only [hJ₀, if_pos huw]
          exact ⟨le_max_right _ _, max_le (hJ.mem u w huw).2 (by linarith)⟩
      have h1 := hpath t R ht r hr hAr (β - v') st 1 (by linarith) hst0.le zero_le_one
        (by rw [hst, mul_one, div_mul_cancel₀ _ (by positivity)])
        (fun J' hJ' z z' _ => predNorm_le_one
          (h.isCoupling ht (hJ'.mono (by linarith) le_rfl)) z z' r) J₀ J
        (hJ₀c.mono (by linarith) le_rfl) hJ
        (fun u w => by
          simp only [hJ₀]
          by_cases huw : Adjacent u w
          · rw [if_pos huw]; exact le_max_left _ _
          · rw [if_neg huw, hJ.zero u w huw])
        (fun u w => by
          simp only [hJ₀]
          by_cases huw : Adjacent u w
          · rw [if_pos huw]
            exact max_le (by linarith) (by linarith [(hJ.mem u w huw).1])
          · rw [if_neg huw, hJ.zero u w huw]; linarith) z z' hz
      have h2 := (himp v hv0 hvt ih J₀ hJ₀c z z' hz).1
      calc predNorm J z z' r ≤ A * (A * Cc * critNorm r) := h1.1.trans (by gcongr)
        _ = G * critNorm r := by rw [hG]; ring
  obtain ⟨n, hn⟩ := exists_nat_ge (t / st)
  have hfin : P t := by
    have h1 := hP n
    rwa [min_eq_right ((div_le_iff₀ hst0).mp hn)] at h1
  intro J hJ x x' hx
  have h1 := himp t ht0 le_rfl hfin J hJ x x' hx
  have hN := predNorm_nonneg J x x' r
  exact ⟨h1.2.trans (by gcongr), h1.1.trans (by gcongr)⟩

/-- As long as `t W(r)` is small, the predictions of all bonds at the radius `r` are comparable to the
critical one, for all couplings in `[β_c - t, β_c]`. -/
theorem exists_predNorm_comparable (hodds : WeakOdds) (hE : BondLower E)
    (h : ResponseBounds E δ₀ t₁ R₁ C₁) :
    ∃ a₁ C : ℝ, 0 < a₁ ∧ 1 ≤ C ∧ C₁ ≤ C ∧ ∀ (t : ℝ) (R : ℕ), Admissible δ₀ t₁ R₁ t R → ∀ r : ℝ, 1 ≤ r →
      C * r ≤ R → t * critWeight r ≤ a₁ →
        ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J → ∀ x x' : Site, Adjacent x x' →
          critNorm r ≤ C * predNorm J x x' r ∧ predNorm J x x' r ≤ C * critNorm r := by
  obtain ⟨a₁, C, r₂, ha₁, hC, hCC, hr₂, hlarge⟩ := exists_predNorm_comparable_large hodds hE h
  have hC₁ := h.one_le
  set K := C₁ * (C₁ * r₂ ^ 3) with hK
  have hr1 : 1 ≤ r₂ ^ 3 := one_le_pow₀ (by linarith)
  have hK1 : C₁ ≤ K := by
    have : 1 ≤ C₁ * r₂ ^ 3 := by nlinarith
    exact le_mul_of_one_le_right (by linarith) this
  refine ⟨a₁, 4 * (C + K), ha₁, by linarith, by linarith, fun t R ht r hr hrR hsmall J hJ x x' hx => ?_⟩
  have hr0 : 0 < r := by linarith
  have hd := (critNorm_pos h r).le
  have hN := predNorm_nonneg J x x' r
  rcases le_total r₂ r with h1 | h1
  · have h2 := hlarge t R ht r h1
      ((mul_le_mul_of_nonneg_right (by linarith) hr0.le).trans hrR) hsmall J hJ x x' hx
    constructor
    · exact h2.1.trans (by gcongr; linarith)
    · exact h2.2.trans (by gcongr; linarith)
  · -- both numbers lie between a constant and one
    have hrad : C₁ * max r 4 ≤ R := by
      refine le_trans ?_ hrR
      have h3 : max r 4 ≤ 4 * r := max_le (by linarith) (by linarith)
      calc C₁ * max r 4 ≤ C₁ * (4 * r) := by gcongr
        _ = 4 * C₁ * r := by ring
        _ ≤ 4 * (C + K) * r := by gcongr; linarith
    have hmin : ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J → ∀ z z' : Site, Adjacent z z' →
        1 ≤ K * predNorm J z z' r := by
      intro J hJ z z' hz
      have h3 := h.predNorm_le hE ht hJ hz (u := 4) (r := max r 4) (k := r₂) le_rfl (le_max_right _ _) hrad
        (by linarith) (max_le (by linarith) (by linarith))
      rw [predNorm_max] at h3
      calc 1 ≤ C₁ * predNorm J z z' 4 := h.base t R ht J hJ z z' hz
        _ ≤ C₁ * (C₁ * r₂ ^ 3 * predNorm J z z' r) := by gcongr
        _ = _ := by rw [hK]; ring
    have h4 := hmin J hJ x x' hx
    have h5 : 1 ≤ K * critNorm r := hmin _ (isCoupling_critical ht.nonneg) 0 _ adjacent_zero_axisPoint
    constructor
    · refine (critNorm_le_one r).trans (h4.trans ?_)
      gcongr; linarith
    · refine (predNorm_le_one (h.isCoupling ht hJ) x x' r).trans (h5.trans ?_)
      gcongr; linarith

end IsingMag
