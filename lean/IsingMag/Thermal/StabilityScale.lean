-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.BondPair

/-!
# Stability as long as `t W(n)` is small

* `exists_inside_bound`: lowering the couplings of all bonds near two sites from `β_c` to `β_c - t`.
* `exists_outside_bound`: changing the couplings far from two sites.
* `exists_stable_of_critWeight_le`: if `t W(n)` is small then the pair function at `β_c - t` is stable
  through `n`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {Δ E δ₀ t₁ C₁ : ℝ} {R₁ : ℕ}

theorem tendsto_critWeight_atTop (hE : BondLower E) (h : ResponseBounds E δ₀ t₁ R₁ C₁) :
    Tendsto critWeight atTop atTop := by
  obtain ⟨C, hC, hg⟩ := critWeight_growth hE h
  have h1 : 0 < critWeight 1 := by rw [critWeight]; have := critNorm_pos h 1; positivity
  have h2 : Tendsto (fun r : ℝ => critWeight 1 / C * r ^ (28 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' _ ((eventually_ge_atTop 1).mono fun r hr => ?_) h2
  have hr0 : 0 < r := by linarith
  have h3 := (hg 1 r le_rfl hr).1
  have h4 : 0 < r ^ (28 / 100 : ℝ) := Real.rpow_pos_of_pos hr0 _
  rw [one_div, Real.inv_rpow hr0.le] at h3
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  calc critWeight 1 * r ^ (28 / 100 : ℝ)
      ≤ C * (r ^ (28 / 100 : ℝ))⁻¹ * critWeight r * r ^ (28 / 100 : ℝ) := by gcongr
    _ = critWeight r * C := by field_simp

theorem critWeight_nonneg (h : ResponseBounds E δ₀ t₁ R₁ C₁) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ critWeight r := by
  rw [critWeight]; have := critNorm_pos h r; positivity

theorem critWeight_pos (h : ResponseBounds E δ₀ t₁ R₁ C₁) {r : ℝ} (hr : 0 < r) : 0 < critWeight r := by
  rw [critWeight]; have := critNorm_pos h r; positivity

/-- The scale function is almost increasing. -/
theorem exists_critWeight_le (hE : BondLower E) (h : ResponseBounds E δ₀ t₁ R₁ C₁) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u r : ℝ, 1 ≤ u → u ≤ r →
      critWeight u ≤ C * (u / r) ^ (28 / 100 : ℝ) * critWeight r ∧ critWeight u ≤ C * critWeight r := by
  obtain ⟨C, hC, hg⟩ := critWeight_growth hE h
  refine ⟨C, hC, fun u r hu hr => ⟨(hg u r hu hr).1, (hg u r hu hr).1.trans ?_⟩⟩
  have hr0 : 0 < r := by linarith
  have h1 : (u / r) ^ (28 / 100 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) (by rwa [div_le_one hr0]) (by norm_num)
  have h2 := critWeight_nonneg h hr0.le
  calc C * (u / r) ^ (28 / 100 : ℝ) * critWeight r ≤ C * 1 * critWeight r := by gcongr
    _ = _ := by ring

/-- The sum of the ratios for the distance to the closer one of two sites. -/
theorem sum_two_ratio_le {p r : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 272 / 100) (hr : 4 ≤ r) (z : Site)
    (Λ : Finset Site) :
    ∑ u ∈ Λ, (r / min (max (min ‖scaled 1 u‖ ‖scaled 1 (u - z)‖) 4) r) ^ p
      ≤ Λ.card + 96000 * r ^ 3 := by
  classical
  have hr0 : 0 < r := by linarith
  set ψ : Site → Site → ℝ := fun x u =>
    if u ∈ eBall x r then (4 * r / max ‖scaled 1 (u - x)‖ 4) ^ p else 0 with hψ
  have hψ0 : ∀ x u, 0 ≤ ψ x u := fun x u => by
    simp only [hψ]; split_ifs
    · positivity
    · exact le_rfl
  have hsum : ∀ x, ∑ u ∈ Λ, ψ x u ≤ 48000 * r ^ 3 := fun x => by
    simp only [hψ]
    rw [Finset.sum_ite_mem]
    have h1 := sum_ratio_le hp (by linarith : 4 ≤ 4 * r) x
    rw [mul_div_cancel_left₀ r (by norm_num : (4 : ℝ) ≠ 0)] at h1
    refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun u _ _ => ?_).trans
      (h1.trans (le_of_eq (by ring)))
    positivity
  have hterm : ∀ u, (r / min (max (min ‖scaled 1 u‖ ‖scaled 1 (u - z)‖) 4) r) ^ p
      ≤ 1 + (ψ 0 u + ψ z u) := by
    intro u
    have h0 := hψ0 0 u
    have hz := hψ0 z u
    rcases le_or_gt r (max (min ‖scaled 1 u‖ ‖scaled 1 (u - z)‖) 4) with h1 | h1
    · rw [min_eq_right h1, div_self hr0.ne', Real.one_rpow]; linarith
    · rw [min_eq_left h1.le]
      have key : ∀ a : ℝ, 0 ≤ a → (r / max a 4) ^ p ≤ (4 * r / max a 4) ^ p := fun a ha =>
        Real.rpow_le_rpow (by positivity) (by gcongr; linarith) hp0
      rcases le_total ‖scaled 1 u‖ ‖scaled 1 (u - z)‖ with h2 | h2
      · rw [min_eq_left h2] at h1 ⊢
        have h3 : ψ 0 u = (4 * r / max ‖scaled 1 u‖ 4) ^ p := by
          have h4 : u ∈ eBall 0 r := mem_eBall.mpr (by
            rw [sub_zero]; exact (le_max_left _ _).trans_lt h1)
          simp only [hψ, if_pos h4, sub_zero]
        linarith [key _ (norm_nonneg (scaled 1 u))]
      · rw [min_eq_right h2] at h1 ⊢
        have h3 : ψ z u = (4 * r / max ‖scaled 1 (u - z)‖ 4) ^ p := by
          have h4 : u ∈ eBall z r := mem_eBall.mpr ((le_max_left _ _).trans_lt h1)
          simp only [hψ, if_pos h4]
        linarith [key _ (norm_nonneg (scaled 1 (u - z)))]
  refine (Finset.sum_le_sum fun u _ => hterm u).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith [hsum 0, hsum z]

open scoped Classical in
/-- The couplings `β_c - t` for the bonds that meet `I`, and `β_c` for the others. -/
noncomputable def lowered (I : Finset Site) (t : ℝ) (u v : Site) : ℝ :=
  coupling criticalCoupling u v - if (u ∈ I ∨ v ∈ I) ∧ Adjacent u v then t else 0

theorem isCoupling_lowered (I : Finset Site) {t : ℝ} (ht : 0 ≤ t) :
    IsCoupling (criticalCoupling - t) criticalCoupling (lowered I t) := by
  classical
  refine ⟨fun u v => ?_, fun u v huv => ?_, fun u v huv => ?_⟩
  · rw [lowered, lowered, (isCoupling_critical le_rfl).symm u v]
    simp only [adjacent_comm u v, or_comm]
  · rw [lowered, coupling, if_neg huv, if_neg fun h => huv h.2, sub_zero]
  · rw [lowered, coupling, if_pos huv]
    split_ifs <;> constructor <;> linarith

theorem lowered_of_mem {I : Finset Site} (t : ℝ) {u : Site} (hu : u ∈ I) (v : Site) :
    lowered I t u v = coupling (criticalCoupling - t) u v := by
  classical
  rw [lowered, coupling, coupling]
  by_cases huv : Adjacent u v
  · rw [if_pos huv, if_pos huv, if_pos ⟨Or.inl hu, huv⟩]
  · rw [if_neg huv, if_neg huv, if_neg fun h => huv h.2, sub_zero]

/-- Lowering all bonds near the two sites. -/
theorem exists_inside_bound (hin : CriticalInputs Δ) (hodds : WeakOdds) (hE : BondLower E)
    (h : ResponseBounds E δ₀ t₁ R₁ C₁) :
    ∃ C₇ a₂ : ℝ, ∃ n₀ : ℕ, 0 < C₇ ∧ 0 < a₂ ∧ ∀ (t : ℝ) (R : ℕ), Admissible δ₀ t₁ R₁ t R →
      ∀ (z : Site) (n : ℕ), ‖z‖ = n → n ≤ R + 1 → n₀ ≤ n → t * critWeight n ≤ a₂ → ∀ L : ℕ, 1 ≤ L →
        |couplingMean (coupling criticalCoupling) (bondSpin 0 z)
            - couplingMean (lowered (eBall 0 (2 * L * n)) t) (bondSpin 0 z)|
          ≤ C₇ * (L : ℝ) ^ 3 * (t * critWeight n) * cubeAverage criticalCorr n := by
  classical
  obtain ⟨C, ϱ₀, hC, hϱ₀, hCϱ₀, hpair⟩ := exists_bond_pair hin hodds hE h
  obtain ⟨a₁, C₂, ha₁, hC₂, hC₁₂, hcomp⟩ := exists_predNorm_comparable hodds hE h
  obtain ⟨Cg, hCg, hgrow⟩ := exists_critWeight_le hE h
  have hC₁ := h.one_le
  set ϱ : ℝ := min ϱ₀ (1 / (4 * C₂)) with hϱ
  have hϱ0 : 0 < ϱ := lt_min hϱ₀ (by positivity)
  have hϱC : C₂ * ϱ ≤ 1 / 4 := by
    calc C₂ * ϱ ≤ C₂ * (1 / (4 * C₂)) := by gcongr; exact min_le_right _ _
      _ = 1 / 4 := by field_simp
  have hϱ1 : ϱ ≤ 1 := by nlinarith
  set C₇ : ℝ := 600000 * (C * C₁ * C₂ * Cg / ϱ ^ 3) with hC₇
  refine ⟨C₇, a₁ / Cg, max ⌈C⌉₊ ⌈4 / ϱ⌉₊, by positivity, by positivity,
    fun t R ht z n hz hnR hn hsmall L hL => ?_⟩
  have hnC : C ≤ n := (Nat.le_ceil C).trans (by exact_mod_cast (le_max_left _ _).trans hn)
  have hnϱ : 4 / ϱ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn1' : 1 ≤ n := by exact_mod_cast hn1
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have ht0 := ht.nonneg
  have hAn : 0 < cubeAverage criticalCorr n := avg_pos criticalCoupling_nonneg hn1'
  have hnR' : (n : ℝ) ≤ R + 1 := by exact_mod_cast hnR
  set r : ℝ := ϱ * n with hr
  have hr4 : 4 ≤ r := by rw [div_le_iff₀ hϱ0] at hnϱ; rw [hr]; linarith
  have hrn : r ≤ n := mul_le_of_le_one_left (by linarith) hϱ1
  have hrR : C₂ * r ≤ R := by
    calc C₂ * r = C₂ * ϱ * n := by rw [hr]; ring
      _ ≤ 1 / 4 * n := by gcongr
      _ ≤ R := by linarith
  have hrR1 : C₁ * r ≤ R := (mul_le_mul_of_nonneg_right hC₁₂ (by linarith)).trans hrR
  have hWn := critWeight_nonneg h (show (0 : ℝ) ≤ n by linarith)
  have hWr := (hgrow r n (by linarith) hrn).2
  have htr : t * critWeight r ≤ a₁ := by
    rw [le_div_iff₀ (by linarith)] at hsmall
    calc t * critWeight r ≤ t * (Cg * critWeight n) := by gcongr
      _ = t * critWeight n * Cg := by ring
      _ ≤ a₁ := hsmall
  have hd := critNorm_pos h r
  set β := criticalCoupling with hβ
  set I := eBall 0 (2 * L * n) with hI
  set w : Site → Site → ℝ := fun u v => if (u ∈ I ∨ v ∈ I) ∧ Adjacent u v then t else 0 with hw
  set Λ := eBall 0 (2 * L * n + 1) with hΛ
  have hw0 : ∀ u v, 0 ≤ w u v := fun u v => by simp only [hw]; split_ifs <;> linarith
  have hwt : ∀ u v, w u v ≤ t := fun u v => by simp only [hw]; split_ifs <;> linarith
  have hwz : ∀ u v, ¬ Adjacent u v → w u v = 0 := fun u v huv => by
    simp only [hw]; exact if_neg fun hh => huv hh.2
  have hwΛ : ∀ u v, ¬(u ∈ Λ ∧ v ∈ Λ) → w u v = 0 := by
    intro u v huv
    simp only [hw]
    refine if_neg fun hh => huv ?_
    obtain ⟨huI, hadj⟩ := hh
    have hd1 : ‖scaled 1 (v - u)‖ = 1 := norm_scaled_sub_of_adjacent hadj
    have hd2 : ‖scaled 1 (u - v)‖ = 1 := by rw [norm_scaled_sub_comm]; exact hd1
    rw [hΛ, mem_eBall, mem_eBall]
    rcases huI with hu | hv
    · have h1 := mem_eBall.mp hu
      have h2 := norm_scaled_sub_le 0 v u
      constructor <;> linarith
    · have h1 := mem_eBall.mp hv
      have h2 := norm_scaled_sub_le 0 u v
      constructor <;> linarith
  have hJθ : ∀ θ ∈ Icc (0 : ℝ) 1, IsCoupling (β - t) β fun u v => coupling β u v - θ * w u v := by
    intro θ hθ
    have h1 := isCoupling_lowered I (t := θ * t) (mul_nonneg hθ.1 ht0)
    have h2 : (fun u v => coupling β u v - θ * w u v) = lowered I (θ * t) := by
      funext u v
      simp only [hw, lowered, hβ]
      split_ifs <;> ring
    rw [h2]
    exact h1.mono (by nlinarith [hθ.2]) le_rfl
  -- the derivative along the path
  set D : ℝ := 600000 * (t * (C * (cubeAverage criticalCorr n * (C₁ * (C₂ * critNorm r))))) * (L : ℝ) ^ 3
    * (n : ℝ) ^ 3 with hD
  set p : ℝ := E + 1 / 100 with hp
  have hp0 : 0 ≤ p := by have := hE.one_lt; rw [hp]; linarith
  have hp1 : p ≤ 272 / 100 := by have := hE.lt; rw [hp]; linarith
  have hderiv : ∀ θ ∈ Icc (0 : ℝ) 1,
      ‖(-(couplingMean (fun u v => coupling β u v - θ * w u v) (fun σ => bondSpin 0 z σ * pairEnergy Λ w σ)
        - couplingMean (fun u v => coupling β u v - θ * w u v) (bondSpin 0 z)
          * couplingMean (fun u v => coupling β u v - θ * w u v) (pairEnergy Λ w)))‖ ≤ D := by
    intro θ hθ
    have hJ := hJθ θ hθ
    set J : Site → Site → ℝ := fun u v => coupling β u v - θ * w u v with hJdef
    have hJ0 := h.isCoupling ht hJ
    have e1 : couplingMean J (fun σ => bondSpin 0 z σ * pairEnergy Λ w σ)
        - couplingMean J (bondSpin 0 z) * couplingMean J (pairEnergy Λ w)
        = couplingMean J fun σ => bondSpin 0 z σ * centred J (pairEnergy Λ w) σ := by
      have e2 : (fun σ => bondSpin 0 z σ * centred J (pairEnergy Λ w) σ)
          = fun σ => bondSpin 0 z σ * pairEnergy Λ w σ
            - couplingMean J (pairEnergy Λ w) * bondSpin 0 z σ := funext fun σ => by rw [centred]; ring
      rw [e2, couplingMean_sub J ((isLocal_bondSpin 0 z).mul' (pairEnergy_isLocal Λ w))
        ((isLocal_bondSpin 0 z).const_mul' _), couplingMean_const_mul]
      ring
    rw [norm_neg, Real.norm_eq_abs, e1, couplingMean_mul_centred_pairEnergy J Λ w (isLocal_bondSpin 0 z),
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    set φ : Site → ℝ := fun u => (r / min (max (min ‖scaled 1 u‖ ‖scaled 1 (u - z)‖) 4) r) ^ p with hφ
    have hφ0 : ∀ u, 0 ≤ φ u := fun u => by
      have : 0 < min (max (min ‖scaled 1 u‖ ‖scaled 1 (u - z)‖) 4) r := lt_min (by positivity) (by linarith)
      simp only [hφ]; positivity
    set K : ℝ := t * (C * (cubeAverage criticalCorr n * (C₁ * (C₂ * critNorm r)))) with hK
    have hK0 : 0 ≤ K := by positivity
    have hterm : ∀ u v, |w u v * couplingMean J fun σ => bondSpin 0 z σ * centred J (bondSpin u v) σ|
        ≤ K * ((if Adjacent u v then φ u else 0) + if Adjacent u v then φ v else 0) := by
      intro u v
      by_cases huv : Adjacent u v
      · rw [if_pos huv, if_pos huv, abs_mul, abs_of_nonneg (hw0 u v)]
        set ρ := min (max (min ‖scaled 1 u‖ ‖scaled 1 (u - z)‖) 4) r with hρ
        have hρ4 : 4 ≤ ρ := le_min (le_max_right _ _) hr4
        have hρr : ρ ≤ r := min_le_right _ _
        have h1 := hpair t R ht J hJ z n hz hnR hnC u v huv
        have h2 : predNorm J u v (min (max (min ‖scaled 1 u‖ ‖scaled 1 (u - z)‖) 4) (ϱ₀ * n))
            ≤ predNorm J u v ρ := by
          refine predNorm_antitone hJ0 huv (min_le_min_left _ ?_)
          rw [hr]; gcongr; exact min_le_left _ _
        have h3 := h.ratio_lower t R ht J hJ u v huv ρ r hρ4 hρr hrR1
        have h4 := (hcomp t R ht r (by linarith) hrR htr J hJ u v huv).2
        have h5 : predNorm J u v ρ ≤ C₁ * φ u * (C₂ * critNorm r) := by
          refine h3.trans ?_
          have h6 := hφ0 u
          exact mul_le_mul_of_nonneg_left h4 (mul_nonneg (by linarith) h6)
        have h6 := mul_nonneg hK0 (hφ0 v)
        calc w u v * |couplingMean J fun σ => bondSpin 0 z σ * centred J (bondSpin u v) σ|
            ≤ t * (C * (cubeAverage criticalCorr n * (C₁ * φ u * (C₂ * critNorm r)))) := by
              refine mul_le_mul (hwt u v) (h1.trans ?_) (abs_nonneg _) ht0
              have := h2.trans h5
              gcongr
          _ = K * φ u := by rw [hK]; ring
          _ ≤ K * (φ u + φ v) := by rw [mul_add]; linarith
      · rw [hwz u v huv, if_neg huv, if_neg huv]; simp
    have hcard : (Λ.card : ℝ) ≤ 343 * ((L : ℝ) ^ 3 * (n : ℝ) ^ 3) := by
      have hsub : Λ ⊆ closedCube 0 (2 * L * n + 1) := fun y hy => by
        rw [mem_closedCube]
        refine (dist_le_norm_scaled 0 y).trans ((mem_eBall.mp hy).le.trans (le_of_eq ?_))
        push_cast; ring
      have h1 : (Λ.card : ℝ) ≤ ((closedCube 0 (2 * L * n + 1)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      rw [card_closedCube] at h1
      push_cast at h1
      have hLn : 1 ≤ (L : ℝ) * n := by nlinarith
      refine h1.trans ?_
      calc (2 * (2 * (L : ℝ) * n + 1) + 1) ^ 3 ≤ (7 * ((L : ℝ) * n)) ^ 3 := by gcongr; linarith
        _ = _ := by ring
    have hsumφ : ∑ u ∈ Λ, φ u ≤ 96343 * ((L : ℝ) ^ 3 * (n : ℝ) ^ 3) := by
      have h1 := sum_two_ratio_le hp0 hp1 hr4 z Λ
      have h2 : r ^ 3 ≤ (L : ℝ) ^ 3 * (n : ℝ) ^ 3 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by linarith) (hrn.trans (le_mul_of_one_le_left (by linarith) hL1)) 3
      refine h1.trans ?_
      linarith
    have hS : |∑ u ∈ Λ, ∑ v ∈ Λ, w u v * couplingMean J fun σ => bondSpin 0 z σ * centred J (bondSpin u v) σ|
        ≤ K * (12 * (96343 * ((L : ℝ) ^ 3 * (n : ℝ) ^ 3))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun u _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun v _ => hterm u v)).trans ?_
      simp only [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((sum_bonds_le hφ0).trans (by linarith)) hK0
    have hKL : 0 ≤ K * ((L : ℝ) ^ 3 * (n : ℝ) ^ 3) := by positivity
    calc 1 / 2 * |∑ u ∈ Λ, ∑ v ∈ Λ, w u v * couplingMean J fun σ =>
          bondSpin 0 z σ * centred J (bondSpin u v) σ|
        ≤ 1 / 2 * (K * (12 * (96343 * ((L : ℝ) ^ 3 * (n : ℝ) ^ 3)))) := by gcongr
      _ ≤ 600000 * (K * ((L : ℝ) ^ 3 * (n : ℝ) ^ 3)) := by linarith
      _ = D := by rw [hD]; ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun θ hθ => hasDerivWithinAt_couplingMean (J := coupling β) (Λ := Λ) (w := w) hwΛ
      (fun θ hθ => h.isCoupling ht (hJθ θ hθ)) (isLocal_bondSpin 0 z) hθ) hderiv (convex_Icc 0 1)
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  have e0 : (fun u v => coupling β u v - 0 * w u v) = coupling β := by funext u v; ring
  have e1 : (fun u v => coupling β u v - 1 * w u v) = lowered I t := by
    funext u v
    simp only [hw, lowered, hβ, one_mul]
  rw [e0, e1, Real.norm_eq_abs] at hmv
  refine hmv.trans ?_
  have hnorm : ‖(0 : ℝ) - 1‖ = 1 := by norm_num
  rw [hnorm, mul_one]
  have hWr3 : (n : ℝ) ^ 3 * critNorm r = critWeight r / ϱ ^ 3 := by
    rw [critWeight, hr, mul_pow]; field_simp
  calc D = 600000 * (C * C₁ * C₂) * (L : ℝ) ^ 3 * t * cubeAverage criticalCorr n
        * ((n : ℝ) ^ 3 * critNorm r) := by rw [hD]; ring
    _ = 600000 * (C * C₁ * C₂) * (L : ℝ) ^ 3 * t * cubeAverage criticalCorr n
        * (critWeight r / ϱ ^ 3) := by rw [hWr3]
    _ ≤ 600000 * (C * C₁ * C₂) * (L : ℝ) ^ 3 * t * cubeAverage criticalCorr n
        * (Cg * critWeight n / ϱ ^ 3) := by gcongr
    _ = _ := by rw [hC₇]; ring

/-- Two laws whose couplings agree near the two sites. -/
theorem exists_outside_bound (hin : CriticalInputs Δ) (hodds : WeakOdds) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L n₀ : ℕ, 1 ≤ L ∧ ∀ J J', IsCoupling 0 criticalCoupling J → IsCoupling 0 criticalCoupling J' →
      ∀ (z : Site) (n : ℕ), ‖z‖ = n → n₀ ≤ n →
        (∀ u ∈ eBall 0 (2 * L * n), ∀ v, J u v = J' u v) →
          |couplingMean J (bondSpin 0 z) - couplingMean J' (bondSpin 0 z)|
            ≤ δ * cubeAverage criticalCorr n := by
  obtain ⟨ε, K, hA⟩ := exists_avgBounds criticalCoupling_nonneg hin.pair hin.ratio
  obtain ⟨C₅, hC₅, hspin⟩ := exists_predict_spin_rim hin hodds
  obtain ⟨Ko, Co, hodd⟩ := exists_oddsLe_exterior hodds
  have hK := hA.one_le
  set C₈ : ℝ := C₅ ^ 2 * (K * 16 ^ 2) with hC₈
  have hC₈0 : 0 < C₈ := by positivity
  set η : ℝ := Real.log (1 + δ / C₈) / 2 with hη
  have hη0 : 0 < η := by
    have : 0 < δ / C₈ := by positivity
    have := Real.log_pos (show 1 < 1 + δ / C₈ by linarith)
    positivity
  have hηe : Real.exp (2 * η) - 1 = δ / C₈ := by
    rw [hη, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.exp_log (by positivity)]
    ring
  set L : ℕ := max 3 (max (⌈2 * Ko⌉₊ + 1) ⌈2 * K * Co ^ 2 / η ^ 2⌉₊) with hL
  have hL3 : 3 ≤ L := le_max_left _ _
  have hL3' : (3 : ℝ) ≤ L := by exact_mod_cast hL3
  have hLK : 2 * Ko < L := by
    have h1 : ⌈2 * Ko⌉₊ + 1 ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : ((⌈2 * Ko⌉₊ : ℕ) : ℝ) + 1 ≤ L := by exact_mod_cast h1
    linarith [Nat.le_ceil (2 * Ko)]
  have hLη : 2 * K * Co ^ 2 / η ^ 2 ≤ L :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
  refine ⟨L, 16, by omega, fun J J' hJ hJ' z n hz hn hagree => ?_⟩
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : 1 ≤ n := by omega
  have hAn : 0 < cubeAverage criticalCorr n := avg_pos criticalCoupling_nonneg hn1
  set I := eBall 0 (2 * L * n) with hI
  set ρ : ℝ := (n : ℝ) / 4 with hρ
  have hLn : 3 * (n : ℝ) ≤ L * n := by gcongr
  have hzlow : (n : ℝ) ≤ ‖scaled 1 (z - 0)‖ := by
    have h1 := dist_le_norm_scaled 0 z
    rwa [dist_zero_right, hz] at h1
  have hzup : ‖scaled 1 (z - 0)‖ ≤ 2 * n := by
    have h1 := norm_scaled_le_two_mul z
    rw [hz] at h1
    rwa [sub_zero]
  have hI0 : ∀ u ∈ eBall 0 ρ, ∀ v, J u v = J' u v := fun u hu v =>
    hagree u (mem_eBall.mpr ((mem_eBall.mp hu).trans_le (by rw [hρ]; nlinarith))) v
  have hIz : ∀ u ∈ eBall z ρ, ∀ v, J u v = J' u v := fun u hu v => by
    refine hagree u (mem_eBall.mpr ?_) v
    have h1 := norm_scaled_sub_le 0 u z
    have h2 := mem_eBall.mp hu
    rw [hρ] at h2
    nlinarith
  set f₀ := predict J (eRim 0 ρ) (fun σ => spin (σ 0)) with hf₀
  set f₁ := predict J (eRim z ρ) (fun σ => spin (σ z)) with hf₁
  have hρ0 : 0 < ρ := by positivity
  have hf₀' : f₀ = predict J' (eRim 0 ρ) (fun σ => spin (σ 0)) :=
    predict_congr_coupling hJ hJ' hI0 (encloses_eRim 0 hρ0.le) (dependsOn_spin_ball 0 hρ0 _)
  have hf₁' : f₁ = predict J' (eRim z ρ) (fun σ => spin (σ z)) :=
    predict_congr_coupling hJ hJ' hIz (encloses_eRim z hρ0.le) (dependsOn_spin_ball z hρ0 _)
  have hfl₀ : IsLocal f₀ := isLocal_predict _ _ _
  have hfl₁ : IsLocal f₁ := isLocal_predict _ _ _
  have hrep : ∀ J₂, IsCoupling 0 criticalCoupling J₂ → f₀ = predict J₂ (eRim 0 ρ) (fun σ => spin (σ 0)) →
      f₁ = predict J₂ (eRim z ρ) (fun σ => spin (σ z)) →
        couplingMean J₂ (bondSpin 0 z) = couplingMean J₂ fun σ => f₀ σ * f₁ σ := by
    intro J₂ hJ₂ h0 h1
    have h2 : (couplingMean J₂ fun σ => spin (σ 0) * spin (σ z))
        = couplingMean J₂ fun σ => f₀ σ * spin (σ z) := by
      rw [h0]
      exact couplingMean_mul_eq hJ₂ (encloses_eRim 0 hρ0.le) (dependsOn_spin_ball 0 hρ0 _) (isLocal_spin z)
        (dependsOn_spin_off (by rw [hρ]; linarith))
    have h3 : (couplingMean J₂ fun σ => spin (σ z) * f₀ σ) = couplingMean J₂ fun σ => f₁ σ * f₀ σ := by
      rw [h1]
      refine couplingMean_mul_eq hJ₂ (encloses_eRim z hρ0.le) (dependsOn_spin_ball z hρ0 _) hfl₀ ?_
      exact dependsOn_predict_off J _ (by rw [norm_scaled_sub_comm z 0, hρ]; linarith)
    have e1 : bondSpin 0 z = fun σ => spin (σ 0) * spin (σ z) := rfl
    have e2 : (fun σ : Site → Bool => f₀ σ * spin (σ z)) = fun σ => spin (σ z) * f₀ σ :=
      funext fun σ => mul_comm _ _
    have e3 : (fun σ : Site → Bool => f₁ σ * f₀ σ) = fun σ => f₀ σ * f₁ σ :=
      funext fun σ => mul_comm _ _
    rw [e1, h2, e2, h3, e3]
  rw [hrep J hJ rfl rfl, hrep J' hJ' hf₀' hf₁']
  set l := n / 8 with hl
  have hl1 : 1 ≤ l := by omega
  have hln : 8 * l ≤ n := Nat.mul_div_le n 8
  have hnl : n ≤ 16 * l := by omega
  have hlR : 8 * (l : ℝ) ≤ n := by exact_mod_cast hln
  have hAl : 0 < cubeAverage criticalCorr l := avg_pos criticalCoupling_nonneg hl1
  have hAln : cubeAverage criticalCorr l ≤ K * 16 ^ 2 * cubeAverage criticalCorr n :=
    avg_comparable hA hl1 hn1 (by norm_num) (by exact_mod_cast hnl)
  have hsup : ∀ σ, |f₀ σ * f₁ σ| ≤ C₈ * cubeAverage criticalCorr n := fun σ => by
    have h5 := hspin J hJ 0 ρ l hl1 (by rw [hρ]; linarith) σ
    have h6 := hspin J hJ z ρ l hl1 (by rw [hρ]; linarith) σ
    rw [abs_mul]
    calc |f₀ σ| * |f₁ σ| ≤ (C₅ * √(cubeAverage criticalCorr l)) * (C₅ * √(cubeAverage criticalCorr l)) :=
          mul_le_mul h5 h6 (abs_nonneg _) (by positivity)
      _ = C₅ ^ 2 * (√(cubeAverage criticalCorr l) * √(cubeAverage criticalCorr l)) := by ring
      _ = C₅ ^ 2 * cubeAverage criticalCorr l := by rw [Real.mul_self_sqrt hAl.le]
      _ ≤ C₅ ^ 2 * (K * 16 ^ 2 * cubeAverage criticalCorr n) := by gcongr
      _ = _ := by rw [hC₈]; ring
  set B := closedCube 0 (2 * n) with hB
  have hdep : DependsOn (fun σ => f₀ σ * f₁ σ) (B : Set Site) := by
    refine dependsOn_mul (dependsOn_mono_set (fun y hy => ?_) (dependsOn_predict J (eRim 0 ρ) _))
      (dependsOn_mono_set (fun y hy => ?_) (dependsOn_predict J (eRim z ρ) _))
    · have h4 := (mem_eRim.mp (Finset.mem_coe.mp hy)).2
      refine Finset.mem_coe.mpr (mem_closedCube.mpr ((dist_le_norm_scaled 0 y).trans ?_))
      rw [hρ] at h4; push_cast; linarith
    · have h4 := (mem_eRim.mp (Finset.mem_coe.mp hy)).2
      have h5 := dist_le_norm_scaled z y
      have h6 := dist_triangle y z 0
      rw [dist_zero_right z, hz] at h6
      refine Finset.mem_coe.mpr (mem_closedCube.mpr ?_)
      rw [hρ] at h4; push_cast; linarith
  have hBI : B ⊆ I := fun y hy => by
    have h1 := mem_closedCube.mp hy
    have h2 := norm_scaled_le_two_mul (y - 0)
    rw [← dist_eq_norm] at h2
    push_cast at h1
    refine mem_eBall.mpr (h2.trans_lt ?_)
    nlinarith
  set S := eRim 0 (2 * L * n) with hS
  have henc : Encloses S I := encloses_eRim 0 (by positivity)
  have hBS : Disjoint B S := Finset.disjoint_of_subset_left hBI henc.disjoint
  have hratio : Co * √(cubeAverage criticalCorr (L * n) / cubeAverage criticalCorr (2 * n)) ≤ η := by
    have hA2 : 0 < cubeAverage criticalCorr (2 * n) := avg_pos criticalCoupling_nonneg (by omega)
    have h1 : cubeAverage criticalCorr (L * n) / cubeAverage criticalCorr (2 * n) ≤ K * (2 / L) := by
      rw [div_le_iff₀ hA2]
      refine (hA.decay (2 * n) (L * n) (by omega) (by nlinarith)).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) hA2.le
      have h2 : ((2 * n : ℕ) : ℝ) / ((L * n : ℕ) : ℝ) = 2 / L := by push_cast; field_simp
      rw [h2]
      have h3 : (2 : ℝ) / L ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      calc (2 / (L : ℝ)) ^ (1 + ε) ≤ (2 / (L : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by positivity) h3 (by linarith [hA.eps_pos])
        _ = 2 / L := Real.rpow_one _
    have hA3 : 0 < cubeAverage criticalCorr (L * n) := avg_pos criticalCoupling_nonneg (by nlinarith)
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ hη0.le)
    rw [mul_pow, Real.sq_sqrt (div_nonneg hA3.le hA2.le)]
    calc Co ^ 2 * (cubeAverage criticalCorr (L * n) / cubeAverage criticalCorr (2 * n))
        ≤ Co ^ 2 * (K * (2 / L)) := by gcongr
      _ = 2 * K * Co ^ 2 / L := by ring
      _ ≤ η ^ 2 := by
          rw [div_le_iff₀ (by positivity)] at hLη ⊢
          linarith
  have hfarS : ∀ d ∈ S, ((L * n : ℕ) : ℝ) ≤ dist d 0 := fun d hd => by
    have h1 := (mem_eRim.mp hd).1
    have h2 := norm_scaled_le_two_mul (d - 0)
    rw [← dist_eq_norm] at h2
    push_cast; linarith
  have hKu : Ko * ((2 * n : ℕ) : ℝ) < ((L * n : ℕ) : ℝ) := by push_cast; nlinarith
  have hθ : ∀ J₂, IsCoupling 0 criticalCoupling J₂ → OddsLe J₂ B S η := fun J₂ hJ₂ =>
    (hodd J₂ hJ₂ B S hBS 0 (2 * n) (L * n) (by omega) hKu (fun b hb => mem_closedCube.mp hb) hfarS).mono
      hratio
  have hmain := abs_couplingMean_sub_le_of_agree hJ hJ' hagree henc hBI (hθ J hJ) (hθ J' hJ') hdep
  refine hmain.trans ?_
  have hI1 : (couplingMean J' fun σ => |f₀ σ * f₁ σ|) ≤ C₈ * cubeAverage criticalCorr n := by
    have h4 := couplingMean_mono J' ((hfl₀.mul' hfl₁).comp_real fun y => |y|) (isLocal_const _) hsup
    rwa [couplingMean_const] at h4
  rw [hηe]
  calc δ / C₈ * couplingMean J' (fun σ => |f₀ σ * f₁ σ|) ≤ δ / C₈ * (C₈ * cubeAverage criticalCorr n) := by
        gcongr
    _ = _ := by field_simp

theorem IsStableThrough.mono_tolerance {β δ δ' : ℝ} {n : ℕ} (h : δ ≤ δ') (hs : IsStableThrough β δ n) :
    IsStableThrough β δ' n := fun x r hr hrn hx =>
  (hs x r hr hrn hx).trans (mul_le_mul_of_nonneg_right h (avg_pos criticalCoupling_nonneg hr).le)

/-- If `t W(n)` is small, the pair function at `β_c - t` is stable through `n`. -/
theorem exists_stable_of_critWeight_le (hin : CriticalInputs Δ) (hodds : WeakOdds) (hE : BondLower E)
    (h : ResponseBounds E δ₀ t₁ R₁ C₁) {δ : ℝ} (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀) :
    ∃ α t' : ℝ, 0 < α ∧ 0 < t' ∧ t' ≤ t₁ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ t' → ∀ n : ℕ, 1 ≤ n →
      t * critWeight n ≤ α → IsStableThrough (criticalCoupling - t) δ n := by
  obtain ⟨C₇, a₂, n₀, hC₇, ha₂, hinside⟩ := exists_inside_bound hin hodds hE h
  obtain ⟨L, n₀', hL, houtside⟩ := exists_outside_bound hin hodds (half_pos hδ)
  obtain ⟨Cg, hCg, hgrow⟩ := exists_critWeight_le hE h
  set n₁ := max (max n₀ n₀') (R₁ + 1) with hn₁
  obtain ⟨t₂, ht₂, _, hstart⟩ := exists_isStableThrough hin n₁ hδ
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set α : ℝ := min (a₂ / Cg) (δ / 2 / (C₇ * (L : ℝ) ^ 3 * Cg)) with hα
  have hα0 : 0 < α := lt_min (by positivity) (by positivity)
  refine ⟨α, min t₁ t₂, hα0, lt_min h.time_pos ht₂, min_le_left _ _, fun t ht ht' n hn hsmall => ?_⟩
  have htt₁ : t ≤ t₁ := ht'.trans (min_le_left _ _)
  have hβ : 0 ≤ criticalCoupling - t := by linarith [h.time_le]
  have key : ∀ m : ℕ, m ≤ n → IsStableThrough (criticalCoupling - t) δ m := by
    intro m
    induction m with
    | zero => exact fun _ x r hr hr' _ => by omega
    | succ m ih =>
      intro hmn x r hr hrm hx
      have hstab := ih (by omega)
      rcases Nat.lt_or_ge r (m + 1) with h1 | h1
      · exact hstab x r hr (by omega) hx
      have hrm' : r = m + 1 := le_antisymm hrm h1
      rcases Nat.lt_or_ge n₁ r with h2 | h2
      swap
      · exact hstart t ht (ht'.trans (min_le_right _ _)) x r hr h2 hx
      have hR₁ : R₁ ≤ m := by
        have : R₁ + 1 ≤ n₁ := le_max_right _ _
        omega
      have hadm : Admissible δ₀ t₁ R₁ t m := ⟨ht, htt₁, hR₁, hstab.mono_tolerance hδ₀⟩
      have hAr : 0 < cubeAverage criticalCorr r := avg_pos criticalCoupling_nonneg hr
      have hW : t * critWeight r ≤ Cg * α := by
        have h3 := (hgrow r n (by exact_mod_cast hr) (by exact_mod_cast (hrm.trans hmn))).2
        calc t * critWeight r ≤ t * (Cg * critWeight n) := by gcongr
          _ = Cg * (t * critWeight n) := by ring
          _ ≤ Cg * α := by gcongr
      have hW1 : t * critWeight r ≤ a₂ := by
        refine hW.trans ?_
        calc Cg * α ≤ Cg * (a₂ / Cg) := by gcongr; exact min_le_left _ _
          _ = a₂ := by field_simp
      have hW2 : C₇ * (L : ℝ) ^ 3 * (t * critWeight r) ≤ δ / 2 := by
        calc C₇ * (L : ℝ) ^ 3 * (t * critWeight r)
            ≤ C₇ * (L : ℝ) ^ 3 * (Cg * (δ / 2 / (C₇ * (L : ℝ) ^ 3 * Cg))) :=
              mul_le_mul_of_nonneg_left (hW.trans (mul_le_mul_of_nonneg_left (min_le_right _ _)
                (by linarith))) (by positivity)
          _ = δ / 2 := by field_simp
      have hn₀ : n₀ ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans h2.le
      have hn₀' : n₀' ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans h2.le
      have h3 := hinside t m hadm x r hx (by omega) hn₀ hW1 L hL
      have h4 := houtside (lowered (eBall 0 (2 * L * r)) t) (coupling (criticalCoupling - t))
        (h.isCoupling hadm (isCoupling_lowered _ ht)) (isCoupling_coupling hβ (by linarith)) x r hx hn₀'
        fun u hu v => lowered_of_mem t hu v
      rw [criticalCorr_pair_eq, thermalPair_eq hβ]
      have h5 := (abs_le.mp h3).2
      have h6 := (abs_le.mp h4).2
      have h7 : C₇ * (L : ℝ) ^ 3 * (t * critWeight r) * cubeAverage criticalCorr r
          ≤ δ / 2 * cubeAverage criticalCorr r := mul_le_mul_of_nonneg_right hW2 hAr.le
      linarith
  exact key n le_rfl

end IsingMag
