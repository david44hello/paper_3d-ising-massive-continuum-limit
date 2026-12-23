-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.StabilityScale

/-!
# The bounds for the recursion over the cells

* `exists_predictionBounds`: at the coupling `β_c - S / W(r)` all conditional means of even functions are
  bounded by the critical ratios up to the radius `c₀ r`, for every exterior assignment.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {Δ E δ₀ t₁ C₁ : ℝ} {R₁ : ℕ}

/-- The bounds for the recursion over the cells. -/
structure PredictionBounds (S c₀ C : ℝ) (r₀ : ℕ) : Prop where
  c_pos : 0 < c₀
  c_lt : c₀ < 1
  one_le : 1 ≤ C
  coupling_nonneg : ∀ r : ℕ, r₀ ≤ r → 0 ≤ criticalCoupling - S / critWeight r
  comparable : ∀ r : ℕ, r₀ ≤ r → ∀ J, IsCoupling (criticalCoupling - S / critWeight r) criticalCoupling J →
    ∀ x x', Adjacent x x' → ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ c₀ * r →
      critNorm ρ ≤ C * predNorm J x x' ρ ∧ predNorm J x x' ρ ≤ C * critNorm ρ
  even : ∀ r : ℕ, r₀ ≤ r → ∀ J, IsCoupling (criticalCoupling - S / critWeight r) criticalCoupling J →
    ∀ (x : Site) (u ρ : ℕ), 1 ≤ u → 2 * u ≤ ρ → (ρ : ℝ) ≤ c₀ * r → ∀ f : (Site → Bool) → ℝ,
      IsCentredEven (couplingState J : Measure (Site → Bool)) (closedCube x u : Set Site) f →
        ∀ T : Finset Site, Disjoint T (openCube x ρ) → ∀ τ,
          |predict J T f τ| ≤ C * (critNorm ρ / critNorm u) * couplingNorm J f

theorem le_dist_of_notMem_openCube {x y : Site} {r : ℕ} (hr : 1 ≤ r) (h : y ∉ openCube x r) :
    (r : ℝ) ≤ dist y x := by
  by_contra h0
  refine h (mem_openCube.mpr fun i => ?_)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 := (dist_pi_lt_iff hr0).mp (not_le.mp h0) i
  rw [Int.dist_eq, abs_lt] at h1
  have h2 : (-(r : ℤ) : ℝ) < ((y i - x i : ℤ) : ℝ) := by push_cast; linarith [h1.1]
  have h3 : ((y i - x i : ℤ) : ℝ) < ((r : ℤ) : ℝ) := by push_cast; linarith [h1.2]
  have h4 : -(r : ℤ) < y i - x i := by exact_mod_cast h2
  have h5 : y i - x i < r := by exact_mod_cast h3
  constructor <;> linarith

theorem adjacent_add_axisPoint (x : Site) : Adjacent x (x + axisPoint 1) := by
  have h : Adjacent x (x + axisPoint 1) ↔ Adjacent 0 (axisPoint 1) := by
    simp only [Adjacent, Pi.add_apply, Pi.zero_apply, zero_sub, sub_add_cancel_left]
  exact h.mpr adjacent_zero_axisPoint

/-- The bound for even functions, for one admissible pair `(t, R)`. -/
theorem ResponseBounds.even_bound (hE : BondLower E) (h : ResponseBounds E δ₀ t₁ R₁ C₁) {Kb C₂ : ℝ}
    (hKb : 0 < Kb) (hC₂ : 1 ≤ C₂)
    (hb : ∀ J, IsCoupling 0 criticalCoupling J → ∀ B S : Finset Site, ∀ l : ℕ, 1 ≤ l →
      (∀ b ∈ B, ∀ b' ∈ B, dist b b' ≤ 2 * l) → (∀ b ∈ B, ∀ d ∈ S, 1 * l ≤ dist b d) →
        ∀ f : (Site → Bool) → ℝ, DependsOn f (B : Set Site) → ∀ τ,
          |predict J S f τ| ≤ Kb * couplingMean J fun σ => |f σ|)
    {t : ℝ} {R : ℕ} (ht : Admissible δ₀ t₁ R₁ t R) {J : Site → Site → ℝ}
    (hJ : IsCoupling (criticalCoupling - t) criticalCoupling J) (x : Site) {u ρ : ℕ} (hu : 1 ≤ u)
    (huρ : 2 * u ≤ ρ) (hR : C₁ * ρ ≤ R)
    (hcomp : ∀ s : ℝ, 1 ≤ s → s ≤ ρ → critNorm s ≤ C₂ * predNorm J x (x + axisPoint 1) s ∧
      predNorm J x (x + axisPoint 1) s ≤ C₂ * critNorm s)
    {f : (Site → Bool) → ℝ}
    (hf : IsCentredEven (couplingState J : Measure (Site → Bool)) (closedCube x u : Set Site) f)
    {T : Finset Site} (hT : Disjoint T (openCube x ρ)) (τ : Site → Bool) :
    |predict J T f τ| ≤ (Kb * (512 * C₁) + C₁ * C₂ ^ 2 * (64 * C₁)) * (critNorm ρ / critNorm u)
      * couplingNorm J f := by
  have hJ0 := h.isCoupling ht hJ
  have hC := h.one_le
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have huρ' : 2 * (u : ℝ) ≤ ρ := by exact_mod_cast huρ
  have hρ1 : 1 ≤ ρ := by omega
  have hfl : IsLocal f := isLocal_of_dependsOn hf.dep
  have hfn := couplingNorm_nonneg J f
  have hdu := critNorm_pos h u
  have hdρ := critNorm_pos h ρ
  have hdT : ∀ d ∈ T, (ρ : ℝ) ≤ dist d x := fun d hd =>
    le_dist_of_notMem_openCube hρ1 (Finset.disjoint_left.mp hT hd)
  -- two radii of bounded ratio
  have hbounded : ∀ (k : ℝ) (s : ℝ), 1 ≤ k → (u : ℝ) ≤ s → s ≤ k * u →
      critNorm u ≤ C₁ * k ^ 3 * critNorm s := by
    intro k s hk hus hsk
    refine (critNorm_ratio h hE hu1 hus).1.trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) (critNorm_pos h s).le
    have hu0 : (0 : ℝ) < u := by linarith
    have hq1 : 1 ≤ s / u := by rwa [one_le_div hu0]
    calc (s / u) ^ (E + 1 / 100) ≤ (s / u) ^ ((3 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hq1 (by have := hE.lt; push_cast; linarith)
      _ = (s / u) ^ 3 := Real.rpow_natCast _ _
      _ ≤ k ^ 3 := pow_le_pow_left₀ (by linarith) (by rwa [div_le_iff₀ hu0]) 3
  have hq0 : 0 ≤ critNorm ρ / critNorm u * couplingNorm J f := by positivity
  rcases lt_or_ge ρ (8 * u) with h8 | h8
  · have h8' : (ρ : ℝ) ≤ 8 * u := by exact_mod_cast h8.le
    have h1 := hb J hJ0 (closedCube x u) T u hu (fun b hb b' hb' => by
        have h2 := mem_closedCube.mp hb
        have h3 := mem_closedCube.mp hb'
        have h4 := dist_triangle_right b b' x
        linarith) (fun b hb d hd => by
        have h2 := mem_closedCube.mp hb
        have h3 := hdT d hd
        have h4 := dist_triangle_left d x b
        linarith) f hf.dep τ
    have h2 := hbounded 8 ρ (by norm_num) (by linarith) h8'
    have h3 : 1 ≤ 512 * C₁ * (critNorm ρ / critNorm u) := by
      rw [← mul_div_assoc, le_div_iff₀ hdu]; linarith
    have h4 : 0 ≤ C₁ * C₂ ^ 2 * (64 * C₁) * (critNorm ρ / critNorm u * couplingNorm J f) := by positivity
    calc |predict J T f τ| ≤ Kb * couplingNorm J f :=
          h1.trans (mul_le_mul_of_nonneg_left (couplingMean_abs_le_norm J hfl) hKb.le)
      _ = Kb * 1 * couplingNorm J f := by ring
      _ ≤ Kb * (512 * C₁ * (critNorm ρ / critNorm u)) * couplingNorm J f := by gcongr
      _ ≤ _ := by linarith
  · have h8' : 8 * (u : ℝ) ≤ ρ := by exact_mod_cast h8
    have hx := adjacent_add_axisPoint x
    have h1 := h.exterior t R ht J hJ x _ hx (4 * u) ρ (by linarith) (by linarith) hR f
      ⟨dependsOn_mono_set (fun y hy => by
        have h2 := mem_closedCube.mp (Finset.mem_coe.mp hy)
        have h3 := norm_scaled_le_two_mul (y - x)
        rw [← dist_eq_norm] at h3
        change ‖scaled 1 (y - x)‖ ≤ 4 * u
        linarith) hf.dep, hf.even, hf.mean⟩ T
      (fun y hy => (hdT y hy).trans (dist_le_norm_scaled x y)) τ
    have h2 := (hcomp ρ (by linarith) le_rfl).2
    have h3 := (hcomp (4 * u) (by linarith) (by linarith)).1
    have h4 := hbounded 4 (4 * u) (by norm_num) (by linarith) le_rfl
    have hP := h.predNorm_pos ht hJ hx (r := 4 * u)
      ((mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans hR)
    have h5 : predNorm J x (x + axisPoint 1) ρ / predNorm J x (x + axisPoint 1) (4 * u)
        ≤ C₂ ^ 2 * (64 * C₁) * (critNorm ρ / critNorm u) := by
      rw [div_le_iff₀ hP]
      have h6 : critNorm u ≤ 64 * C₁ * (C₂ * predNorm J x (x + axisPoint 1) (4 * u)) := by
        calc critNorm u ≤ C₁ * 4 ^ 3 * critNorm (4 * u) := h4
          _ = 64 * C₁ * critNorm (4 * u) := by ring
          _ ≤ _ := by gcongr
      calc predNorm J x (x + axisPoint 1) ρ ≤ C₂ * critNorm ρ * (critNorm u / critNorm u) := by
            rw [div_self hdu.ne', mul_one]; exact h2
        _ = C₂ * (critNorm ρ / critNorm u) * critNorm u := by ring
        _ ≤ C₂ * (critNorm ρ / critNorm u)
            * (64 * C₁ * (C₂ * predNorm J x (x + axisPoint 1) (4 * u))) := by gcongr
        _ = _ := by ring
    have h7 : 0 ≤ Kb * (512 * C₁) * (critNorm ρ / critNorm u * couplingNorm J f) := by positivity
    calc |predict J T f τ| ≤ C₁ * (predNorm J x (x + axisPoint 1) ρ
          / predNorm J x (x + axisPoint 1) (4 * u)) * couplingNorm J f := h1
      _ ≤ C₁ * (C₂ ^ 2 * (64 * C₁) * (critNorm ρ / critNorm u)) * couplingNorm J f := by gcongr
      _ ≤ _ := by linarith

theorem exists_predictionBounds (hin : CriticalInputs Δ) (hodds : WeakOdds) (hE : BondLower E)
    (h : ResponseBounds E δ₀ t₁ R₁ C₁) {S : ℝ} (hS : 0 ≤ S) :
    ∃ (c₀ C : ℝ) (r₀ : ℕ), PredictionBounds S c₀ C r₀ := by
  obtain ⟨α, t', hα, ht', ht₁, hstable⟩ := exists_stable_of_critWeight_le hin hodds hE h h.delta_pos le_rfl
  obtain ⟨a₁, C₂, ha₁, hC₂, hC₁₂, hcomp⟩ := exists_predNorm_comparable hodds hE h
  obtain ⟨Cg, hCg, hgrow⟩ := exists_critWeight_le hE h
  obtain ⟨Kb, hKb, hb⟩ := exists_predict_le_bounded hodds (c₁ := 1) (C₁ := 2) one_pos two_pos
  have hC := h.one_le
  set m : ℝ := min α (a₁ / Cg) with hm
  have hm0 : 0 < m := lt_min hα (by positivity)
  set y : ℝ := min 1 (m / (Cg * (S + 1))) with hy
  have hy0 : 0 < y := lt_min one_pos (by positivity)
  set c : ℝ := y ^ ((28 / 100 : ℝ)⁻¹) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hy0 _
  have hc1 : c ≤ 1 := Real.rpow_le_one hy0.le (min_le_left _ _) (by positivity)
  have hcy : c ^ (28 / 100 : ℝ) = y := Real.rpow_inv_rpow hy0.le (by norm_num)
  have hW := tendsto_critWeight_atTop hE h
  obtain ⟨r₁, hr₁⟩ := (tendsto_atTop.mp hW (S / t')).exists_forall_of_atTop
  set r₀ : ℕ := max ⌈r₁⌉₊ (max 1 ⌈2 * ((R₁ : ℝ) + 1) / c⌉₊) with hr₀
  -- one pair `(t, N)` for every `r ≥ r₀`
  have hmain : ∀ r : ℕ, r₀ ≤ r → ∃ N : ℕ, Admissible δ₀ t₁ R₁ (S / critWeight r) N ∧ c * r / 2 ≤ N ∧
      ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ N → S / critWeight r * critWeight ρ ≤ a₁ := by
    intro r hr
    have hr1 : r₁ ≤ r := (Nat.le_ceil r₁).trans (by exact_mod_cast (le_max_left _ _).trans hr)
    have hr2 : 1 ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
    have hr3 : 2 * ((R₁ : ℝ) + 1) / c ≤ r :=
      (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hr)
    have hr2' : (1 : ℝ) ≤ r := by exact_mod_cast hr2
    rw [div_le_iff₀ hc0] at hr3
    have hWr : 0 < critWeight r := critWeight_pos h (by linarith)
    set t := S / critWeight r with ht
    have ht0 : 0 ≤ t := by positivity
    have htt : t ≤ t' := by
      have h1 := hr₁ r hr1
      rw [ht, div_le_iff₀ hWr]
      rw [div_le_iff₀ ht'] at h1
      linarith
    set N := ⌊c * r⌋₊ with hN
    have hN1 : (N : ℝ) ≤ c * r := Nat.floor_le (by positivity)
    have hN2 : c * r < N + 1 := Nat.lt_floor_add_one _
    have hR0 : (0 : ℝ) ≤ R₁ := Nat.cast_nonneg _
    have hN3 : (R₁ : ℝ) < N := by linarith
    have hN4 : R₁ < N := by exact_mod_cast hN3
    have hN5 : 1 ≤ N := by omega
    have hN6 : (1 : ℝ) ≤ N := by exact_mod_cast hN5
    have hNr : (N : ℝ) ≤ r := hN1.trans (mul_le_of_le_one_left (by linarith) hc1)
    have hWN : t * critWeight N ≤ m := by
      have h1 := (hgrow N r hN6 hNr).1
      have h2 : ((N : ℝ) / r) ^ (28 / 100 : ℝ) ≤ y := by
        rw [← hcy]
        exact Real.rpow_le_rpow (by positivity) (by rwa [div_le_iff₀ (by linarith)]) (by norm_num)
      calc t * critWeight N ≤ t * (Cg * y * critWeight r) := by
            refine mul_le_mul_of_nonneg_left (h1.trans ?_) ht0
            gcongr
        _ = S * Cg * y := by rw [ht]; field_simp
        _ ≤ S * Cg * (m / (Cg * (S + 1))) := by gcongr; exact min_le_right _ _
        _ = S / (S + 1) * m := by field_simp
        _ ≤ 1 * m := by
            gcongr
            rw [div_le_one (by linarith)]; linarith
        _ = m := one_mul m
    refine ⟨N, ⟨ht0, htt.trans ht₁, hN4.le, hstable t ht0 htt N hN5 (hWN.trans (min_le_left _ _))⟩,
      by linarith, fun ρ hρ hρN => ?_⟩
    calc t * critWeight ρ ≤ t * (Cg * critWeight N) := by
          gcongr
          exact (hgrow ρ N hρ hρN).2
      _ = Cg * (t * critWeight N) := by ring
      _ ≤ Cg * (a₁ / Cg) := by gcongr; exact hWN.trans (min_le_right _ _)
      _ = a₁ := by field_simp
  have hrad : ∀ (r N : ℕ) (ρ : ℝ), c * r / 2 ≤ N → ρ ≤ c / (2 * C₂) * r → C₂ * ρ ≤ N := by
    intro r N ρ hN hρ
    calc C₂ * ρ ≤ C₂ * (c / (2 * C₂) * r) := by gcongr
      _ = c * r / 2 := by field_simp
      _ ≤ N := hN
  set C := Kb * (512 * C₁) + C₁ * C₂ ^ 2 * (64 * C₁) + C₂ with hCdef
  have hCC₂ : C₂ ≤ C := by
    have : 0 ≤ Kb * (512 * C₁) + C₁ * C₂ ^ 2 * (64 * C₁) := by positivity
    linarith
  have hcompare : ∀ r : ℕ, r₀ ≤ r → ∀ J, IsCoupling (criticalCoupling - S / critWeight r) criticalCoupling J →
      ∀ x x', Adjacent x x' → ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ c / (2 * C₂) * r →
        critNorm ρ ≤ C₂ * predNorm J x x' ρ ∧ predNorm J x x' ρ ≤ C₂ * critNorm ρ := by
    intro r hr J hJ x x' hx ρ hρ hρr
    obtain ⟨N, hadm, hN, hWρ⟩ := hmain r hr
    have h1 := hrad r N ρ hN hρr
    have h2 : ρ ≤ N := (le_mul_of_one_le_left (by linarith) hC₂).trans h1
    exact hcomp _ N hadm ρ hρ h1 (hWρ ρ hρ h2) J hJ x x' hx
  refine ⟨c / (2 * C₂), C, r₀, by positivity, ?_, hC₂.trans hCC₂, fun r hr => ?_, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]; linarith
  · obtain ⟨N, hadm, _, _⟩ := hmain r hr
    linarith [hadm.le, h.time_le]
  · intro r hr J hJ x x' hx ρ hρ hρr
    obtain ⟨h1, h2⟩ := hcompare r hr J hJ x x' hx ρ hρ hρr
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right hCC₂ (predNorm_nonneg _ _ _ _)),
      h2.trans (mul_le_mul_of_nonneg_right hCC₂ (critNorm_pos h ρ).le)⟩
  · intro r hr J hJ x u ρ hu huρ hρr f hf T hT τ
    obtain ⟨N, hadm, hN, _⟩ := hmain r hr
    have h1 := hrad r N ρ hN hρr
    have h2 := h.even_bound hE hKb hC₂ hb hadm hJ x hu huρ
      ((mul_le_mul_of_nonneg_right hC₁₂ (Nat.cast_nonneg _)).trans h1)
      (fun s hs hsρ => hcompare r hr J hJ x _ (adjacent_add_axisPoint x) s hs (hsρ.trans hρr)) hf hT τ
    refine h2.trans ?_
    have h3 : 0 ≤ critNorm ρ / critNorm u :=
      div_nonneg (critNorm_pos h ρ).le (critNorm_pos h u).le
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ h3) (couplingNorm_nonneg _ _)
    linarith

end IsingMag
