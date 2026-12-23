-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.RingLevel
public import IsingMag.Thermal.OddsBounds

/-!
# The common choices for the response of bonds

* `RingData.Setup`: the choices of the chain together with the range of the coupling, the first radius, the
  ring from which on all bonds have a part on the line, and the constant for this part.
* `exists_setup`: the printed results give such choices.
* `Reaches.exterior_le`: the conditional mean of an even function near `x` for every assignment of a finite
  set far from `x`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {Δ E : ℝ}

namespace RingData

variable {D : RingData} {J : Site → Site → ℝ} {x x' : Site} {m₁ : ℕ} {c : ℝ}

/-- The chain reaches the radius `r` if this constant times `r` is at most `R`. -/
noncomputable def reachConst (D : RingData) : ℝ := 100 * D.ratio * (D.base * (D.ratio : ℝ) ^ 2)

/-- The common choices: for all admissible `(t, R)` and all couplings in `[β_c - t, β_c]` the bounds of the
chain hold about every site, through every radius up to a constant times `R`. -/
structure Setup (D : RingData) (E t₁ : ℝ) (R₁ m₁ : ℕ) (c : ℝ) : Prop where
  valid : D.Valid E
  time_pos : 0 < t₁
  time_le : t₁ ≤ criticalCoupling
  const_pos : 0 < c
  reaches : ∀ t R, Admissible D.delta t₁ R₁ t R →
    ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J → ∀ (x : Site) (r : ℝ), 1 ≤ r →
      D.reachConst * r ≤ R → D.Reaches E J x m₁ c r
  reaches_four : ∀ t R, Admissible D.delta t₁ R₁ t R →
    ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J → ∀ x : Site, D.Reaches E J x m₁ c 4

theorem Setup.coupling {t₁ : ℝ} {R₁ : ℕ} (h : D.Setup E t₁ R₁ m₁ c) {t : ℝ} {R : ℕ}
    (ht : Admissible D.delta t₁ R₁ t R) (hJ : IsCoupling (criticalCoupling - t) criticalCoupling J) :
    IsCoupling 0 criticalCoupling J :=
  hJ.mono (by linarith [ht.le, h.time_le]) le_rfl

theorem Shape.reachConst_nonneg (h : D.Shape) : 0 ≤ D.reachConst := by
  have h1 := h.ratio_ge'
  have h2 := h.base_ge
  rw [reachConst]
  positivity

end RingData

/-- The printed results give common choices. -/
theorem exists_setup (hin : ThermalInputs Δ E) :
    ∃ (D : RingData) (t₁ : ℝ) (R₁ m₁ : ℕ) (c : ℝ), D.Setup E t₁ R₁ m₁ c := by
  obtain ⟨D, hD⟩ := exists_ringData hin.transport
  have hs := hD.toShape
  obtain ⟨m₁, t₁, c₁, ht0, ht1, ht2, hc, hpart⟩ := hD.exists_bond_part hin.critical hin.bond
  have key : ∀ t R, Admissible D.delta t₁
      (⌈100 * D.ratio * D.scale m₁⌉₊ + ⌈D.reachConst * 4⌉₊) t R →
      ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J → ∀ (x : Site) (r : ℝ), 1 ≤ r →
        D.reachConst * r ≤ R → D.Reaches E J x m₁ (c₁ / 40) r := by
    intro t R ht J hJ x r hr hrR
    have hJ0 : IsCoupling 0 criticalCoupling J := hJ.mono (by linarith [ht.le]) le_rfl
    have hg := hD.good (criticalCoupling - t) (by linarith [ht.le]) (by linarith [ht.le])
      (by linarith [ht.nonneg]) J hJ R ht.stable
    have hR₁ : 100 * D.ratio * D.scale m₁ ≤ R := by
      refine (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans ht.large))
    have hm : 100 * D.ratio * D.scale (max m₁ (D.level r + 2)) ≤ R := by
      rcases max_cases m₁ (D.level r + 2) with h | h
      · rw [h.1]
        exact hR₁
      · rw [h.1, hs.scale_add]
        refine le_trans ?_ hrR
        have h1 := hs.scale_level_le hr
        have h2 : 0 ≤ 100 * (D.ratio : ℝ) * (D.ratio : ℝ) ^ 2 := by positivity
        rw [RingData.reachConst]
        nlinarith [mul_le_mul_of_nonneg_left h1 h2]
    have hn := hg.numbers hs hm x
    exact ⟨_, le_max_right _ _, le_max_left _ _, hn, hn.bondNumbers hs hJ0 (le_max_left _ _) hc
      fun x' hx => hpart t ht.nonneg ht.le J hJ R hg hR₁ x x' hx⟩
  refine ⟨D, t₁, _, m₁, c₁ / 40, hD, ht0, ht1, by positivity, key, fun t R ht J hJ x => ?_⟩
  refine key t R ht J hJ x 4 (by norm_num) ?_
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_add_left _ _).trans ht.large))

/-- The conditional mean of a function on a rim, for every assignment of a set at twice the radius. -/
theorem exists_rim_bound (hodds : WeakOdds) : ∃ K : ℝ, 0 < K ∧
    ∀ J, IsCoupling 0 criticalCoupling J → ∀ (x : Site) (r : ℝ), 8 ≤ r → ∀ S : Finset Site,
      (∀ y ∈ S, r ≤ ‖scaled 1 (y - x)‖) → ∀ f : (Site → Bool) → ℝ,
        DependsOn f (eRim x (r / 2) : Set Site) → ∀ τ, |predict J S f τ| ≤ K * couplingNorm J f := by
  obtain ⟨K, hK, h⟩ := exists_predict_le_bounded hodds (show (0 : ℝ) < 1 / 16 by norm_num)
    (show (0 : ℝ) < 2 by norm_num)
  refine ⟨K, hK, fun J hJ x r hr S hS f hf τ => ?_⟩
  have hl1 : r ≤ ⌈r⌉₊ := Nat.le_ceil r
  have hl2 : (⌈r⌉₊ : ℝ) < r + 1 := Nat.ceil_lt_add_one (by linarith)
  refine (h J hJ (eRim x (r / 2)) S ⌈r⌉₊ (Nat.one_le_iff_ne_zero.mpr ?_) (fun b hb b' hb' => ?_)
    (fun b hb d hd => ?_) f hf τ).trans
      (mul_le_mul_of_nonneg_left (integral_abs_le_stateNorm (isLocal_of_dependsOn hf)) hK.le)
  · exact (Nat.ceil_pos.mpr (by linarith)).ne'
  · have h1 := (mem_eRim.mp hb).2
    have h2 := (mem_eRim.mp hb').2
    have h3 := dist_le_norm_scaled b' b
    have h4 := norm_scaled_sub_le b' b x
    rw [norm_scaled_sub_comm b' x] at h4
    linarith
  · have h1 := (mem_eRim.mp hb).2
    have h2 := hS d hd
    have h3 : ‖scaled 1 (d - b)‖ ≤ 2 * ‖d - b‖ := siteNorm_le_two_mul (d - b)
    rw [← dist_eq_norm, dist_comm] at h3
    have h4 := norm_scaled_sub_le x d b
    linarith

namespace RingData

variable {D : RingData} {J : Site → Site → ℝ} {x x' : Site} {m₁ : ℕ} {c : ℝ}

/-- The constant in the bound for every exterior assignment. -/
noncomputable def exteriorConst (D : RingData) (E c K : ℝ) : ℝ :=
  K * D.pairConst E c * (D.ratioConst E c * 2 ^ (E + 1 / 100))

theorem Shape.ratioConst_nonneg (h : D.Shape) (hc : 0 < c) : 0 ≤ D.ratioConst E c :=
  div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [h.one_le_spread]) _))
    (mul_nonneg hc.le (sq_nonneg _))

theorem Shape.pairConst_nonneg (_h : D.Shape) (hc : 0 < c) : 0 ≤ D.pairConst E c :=
  div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (mul_nonneg hc.le (sq_nonneg _)))

theorem Shape.exteriorConst_nonneg (h : D.Shape) (hc : 0 < c) {K : ℝ} (hK : 0 < K) :
    0 ≤ D.exteriorConst E c K :=
  mul_nonneg (mul_nonneg hK.le (h.pairConst_nonneg hc))
    (mul_nonneg (h.ratioConst_nonneg hc) (Real.rpow_nonneg zero_le_two _))

/-- The conditional mean of an even function near `x` for every assignment of a finite set far from
`x`. -/
theorem Reaches.exterior_le (h : D.Valid E) (hE : 0 < E) (hJ : IsCoupling 0 criticalCoupling J)
    (hc : 0 < c) {K : ℝ} (hK : 0 < K)
    (hrim : ∀ J, IsCoupling 0 criticalCoupling J → ∀ (x : Site) (r : ℝ), 8 ≤ r → ∀ S : Finset Site,
      (∀ y ∈ S, r ≤ ‖scaled 1 (y - x)‖) → ∀ f : (Site → Bool) → ℝ,
        DependsOn f (eRim x (r / 2) : Set Site) → ∀ τ, |predict J S f τ| ≤ K * couplingNorm J f)
    {u r : ℝ} (hu4 : 4 ≤ u) (hur : 2 * u ≤ r) (hr : D.Reaches E J x m₁ c r) (hx : Adjacent x x')
    {f : (Site → Bool) → ℝ}
    (hf : IsCentredEven (couplingState J : Measure (Site → Bool)) {y | ‖scaled 1 (y - x)‖ ≤ u} f)
    {S : Finset Site} (hS : ∀ y ∈ S, r ≤ ‖scaled 1 (y - x)‖) (τ : Site → Bool) :
    |predict J S f τ| ≤ D.exteriorConst E c K * (predNorm J x x' r / predNorm J x x' u)
      * couplingNorm J f := by
  have hs := h.toShape
  have hr2 : u ≤ r / 2 := by linarith
  have hrr : r / 2 ≤ r := by linarith
  have hDu := (hr.anti hs (hr2.trans hrr)).predNorm_pos hs hJ hc hu4 hx
  have hfl : IsLocal f := (hs.ball_mem (by linarith) le_rfl hf).isLocal
  have hdep : DependsOn f ((eBall x (r / 2) ∪ eRim x (r / 2) : Finset Site) : Set Site) :=
    fun σ σ' hσ => hf.dep fun y hy => hσ y (Finset.mem_coe.mpr (by
      have hy' : ‖scaled 1 (y - x)‖ ≤ u := hy
      rw [Finset.mem_union, mem_eBall, mem_eRim]
      rcases lt_or_ge ‖scaled 1 (y - x)‖ (r / 2) with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by linarith⟩))
  have hgl : DependsOn (predict J (eRim x (r / 2)) f) (eRim x (r / 2) : Set Site) :=
    dependsOn_predict J _ f
  have hnf := stateNorm_nonneg (couplingState J : Measure (Site → Bool)) f
  have hng := stateNorm_nonneg (couplingState J : Measure (Site → Bool))
    (predict J (eRim x (r / 2)) f)
  have h1 := (hr.anti hs hrr).abs_pair_le h hE hJ hc hu4 hr2 hx hf (isLocal_of_dependsOn hgl)
    (fun σ σ' hσ => hgl fun y hy => hσ y (mem_eRim.mp (Finset.mem_coe.mp hy)).1)
  rw [← couplingNorm_predict_sq hJ _ hfl, abs_of_nonneg (sq_nonneg _), sq] at h1
  have hP := hs.pairConst_nonneg (E := E) hc
  have hq : 0 ≤ predNorm J x x' (r / 2) / predNorm J x x' u :=
    div_nonneg (predNorm_nonneg _ _ _ _) hDu.le
  have h2 : couplingNorm J (predict J (eRim x (r / 2)) f)
      ≤ D.pairConst E c * (predNorm J x x' (r / 2) / predNorm J x x' u) * couplingNorm J f := by
    rcases hng.eq_or_lt with h0 | h0
    · change couplingNorm J (predict J (eRim x (r / 2)) f) ≤ _
      rw [couplingNorm, ← h0]
      exact mul_nonneg (mul_nonneg hP hq) hnf
    · exact le_of_mul_le_mul_right h1 h0
  have h3 := hr.ratio_lower h hE hJ hc (hu4.trans hr2) hrr hx
  rw [div_div_cancel₀ (show 0 < r by linarith).ne'] at h3
  have h4 : predict J S f = predict J S (predict J (eRim x (r / 2)) f) :=
    predict_eq_predict_predict hJ (encloses_eRim x (by linarith)) hdep
      (Finset.disjoint_left.mpr fun y hy hy' => by linarith [hS y hy, mem_eBall.mp hy'])
  rw [h4]
  refine (hrim J hJ x r (by linarith) S hS _ hgl τ).trans ?_
  have h5 : predNorm J x x' (r / 2) / predNorm J x x' u
      ≤ D.ratioConst E c * 2 ^ (E + 1 / 100) * (predNorm J x x' r / predNorm J x x' u) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right h3 hDu.le
  calc K * couplingNorm J (predict J (eRim x (r / 2)) f)
      ≤ K * (D.pairConst E c * (D.ratioConst E c * 2 ^ (E + 1 / 100)
          * (predNorm J x x' r / predNorm J x x' u)) * couplingNorm J f) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h5 hP) hnf)) hK.le
    _ = D.exteriorConst E c K * (predNorm J x x' r / predNorm J x x' u) * couplingNorm J f := by
        rw [exteriorConst]
        ring

end RingData

end IsingMag
