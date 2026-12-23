-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.PairLowerBound
public import IsingMag.Thermal.UnitResponse

/-!
# The response functional and its norm

`L = responseFunctional β r` sums the covariances of a function `F` of the spins in the cube of radius `ρ`,
`4 ρ ≤ r`, with the pairs of spins off the cube of radius `8 r`.  The pin estimate holds at the radius `r`.
* `unit71_cov_far_le`: `|Cov(F, σ_a σ_b)| ≤ C E|F| p_a p_b`, with `p_a` the mean of the spin at `a` given plus
  spins on the cube of radius `r`.
* `unit71_functional_le`: `|L F| ≤ C (χ² / A_r) E|F|`.
* `unit71_functional_add`, `unit71_functional_smul`: `L` is linear.
* `unit71_functional_le_norm`, `unit71_exists_norm_half`, `unit71_norm_mono`, `unit71_norm_le`: the norm.
* `unit71_norm_ge`: the norm at the radius `2 s` is at least a multiple of `pairResponse β (s e₁) / A_{2 s}`,
  up to a multiple of `χ U_r`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {β : ℝ}

theorem unit71_isLocal {F : (Site → Bool) → ℝ} {ρ : ℕ} (hF : DependsOn F (closedCube 0 ρ : Set Site)) :
    IsLocal F := isLocal_of_dependsOn hF

/-- The constant of the mixing estimate from a cube to a sphere of comparable distance. -/
theorem unit71_exists_mixing (hodds : WeakOdds) : ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 ≤ β → β ≤ criticalCoupling →
    ∀ r ρ : ℕ, 1 ≤ r → 4 * ρ ≤ r → ∀ F : (Site → Bool) → ℝ, DependsOn F (closedCube 0 ρ : Set Site) →
      ∀ τ, |predict (coupling β) (eRim 0 r) F τ| ≤ C * couplingMean (coupling β) fun σ => |F σ| := by
  obtain ⟨C, hC, h⟩ := exists_predict_le_bounded hodds (c₁ := 1 / 4) (C₁ := 1) (by norm_num) one_pos
  refine ⟨C, hC, fun β hβ hβc r ρ hr hρ F hF τ => ?_⟩
  have hρr : 4 * (ρ : ℝ) ≤ r := by exact_mod_cast hρ
  refine h (coupling β) (gap_isCoupling hβ hβc) (closedCube 0 ρ) (eRim 0 r) r hr (fun b hb b' hb' => ?_)
    (fun b hb d hd => ?_) F hF τ
  · have h1 := mem_closedCube.mp hb
    have h2 := mem_closedCube.mp hb'
    have h3 := dist_triangle_right b b' 0
    linarith
  · have h1 := mem_closedCube.mp hb
    have h2 := (mem_eRim.mp hd).1
    rw [sub_zero] at h2
    have h3 := norm_scaled_le_two_mul d
    have h4 := dist_triangle d b 0
    rw [dist_zero_right] at h4
    rw [dist_comm d b] at h4
    linarith

/-- **The covariance with a far pair.** -/
theorem unit71_cov_far_le {C : ℝ} (hC : 0 < C) (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) {r ρ : ℕ}
    (hr : 1 ≤ r) (hρ : 4 * ρ ≤ r) {F : (Site → Bool) → ℝ} (hF : DependsOn F (closedCube 0 ρ : Set Site))
    (hmix : ∀ τ, |predict (coupling β) (eRim 0 r) F τ| ≤ C * couplingMean (coupling β) fun σ => |F σ|)
    {a b : Site} (ha : a ∉ closedCube 0 (8 * r)) (hb : b ∉ closedCube 0 (8 * r)) :
    |pairCovariance β F (a, b)| ≤ (C + 1) * (couplingMean (coupling β) fun σ => |F σ|)
      * (plusPin β (closedCube 0 r) a * plusPin β (closedCube 0 r) b) := by
  have hJ := gap_isCoupling hβ hβc
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hρr : 4 * (ρ : ℝ) ≤ r := by exact_mod_cast hρ
  set m := couplingMean (coupling β) fun σ => |F σ| with hm
  have hm0 : 0 ≤ m := couplingMean_nonneg _ fun _ => abs_nonneg _
  set φ := predict (coupling β) (eRim 0 r) F with hφ
  have hFl : IsLocal F := unit71_isLocal hF
  have hφl : IsLocal φ := isLocal_predict _ _ _
  have hBl := isLocal_bondSpin a b
  have hfar : ∀ c : Site, c ∉ closedCube 0 (8 * r) → 8 * (r : ℝ) < ‖c‖ := fun c hc => by
    rw [mem_closedCube, dist_zero_right, not_le] at hc
    exact_mod_cast hc
  have hoff : ∀ c : Site, c ∉ closedCube 0 (8 * r) → c ∉ eBall 0 (r : ℝ) := fun c hc h => by
    have h1 := hfar c hc
    have h2 := mem_eBall.mp h
    have h3 := dist_le_norm_scaled 0 c
    rw [dist_zero_right] at h3
    linarith
  have hin : ∀ c : Site, c ∉ closedCube 0 (8 * r) → c ∉ closedCube 0 r := fun c hc h =>
    hc (closedCube_mono 0 (by omega) h)
  -- the function is replaced by its prediction on the sphere
  have h1 : (couplingMean (coupling β) fun σ => F σ * bondSpin a b σ)
      = couplingMean (coupling β) fun σ => φ σ * bondSpin a b σ := by
    refine couplingMean_mul_eq hJ (encloses_eRim 0 (by linarith)) (hF.mono fun x hx => ?_) hBl
      fun σ τ hστ => ?_
    · have h2 := mem_closedCube.mp (show x ∈ closedCube 0 ρ from hx)
      rw [dist_zero_right] at h2
      have h3 := norm_scaled_le_two_mul x
      refine Finset.mem_coe.mpr (Finset.mem_union_left _ (mem_eBall.mpr ?_))
      rw [sub_zero]
      linarith
    · rw [bondSpin, bondSpin, hστ a fun h => hoff a ha h, hστ b fun h => hoff b hb h]
  have h2 : couplingMean (coupling β) φ = couplingMean (coupling β) F := couplingMean_predict hJ _ hFl
  have hrim : (eRim 0 (r : ℝ) : Set Site) ⊆ closedCube 0 r := fun x hx => by
    have h3 := (mem_eRim.mp (show x ∈ eRim 0 (r : ℝ) from hx)).2
    have h4 := dist_le_norm_scaled 0 x
    rw [dist_zero_right] at h4
    obtain ⟨n, hn⟩ := exists_norm_eq x
    refine Finset.mem_coe.mpr (mem_closedCube.mpr ?_)
    rw [dist_zero_right, hn]
    have h5 : (n : ℝ) < r + 1 := by rw [← hn]; linarith
    have h6 : n < r + 1 := by exact_mod_cast h5
    exact_mod_cast Nat.lt_succ_iff.mp h6
  have hφd : DependsOn φ (closedCube 0 r : Set Site) := (dependsOn_predict _ _ _).mono hrim
  set P := plusPin β (closedCube 0 r) a * plusPin β (closedCube 0 r) b with hP
  have hP0 : 0 ≤ P := mul_nonneg (unit71_plusPin_nonneg hβ hβc _ _) (unit71_plusPin_nonneg hβ hβc _ _)
  -- both signs
  have hsign : ∀ s : ℝ, |s| = 1 → s * pairCovariance β F (a, b) ≤ (C + 1) * m * P := fun s hs => by
    have hψ0 : ∀ σ, 0 ≤ C * m + s * φ σ := fun σ => by
      have h3 : |s * φ σ| ≤ C * m := by rw [abs_mul, hs, one_mul]; exact hmix σ
      linarith [(abs_le.mp h3).1]
    have hψd : DependsOn (fun σ => C * m + s * φ σ) (closedCube 0 r : Set Site) := fun σ τ hστ => by
      simp only [hφd hστ]
    have h3 := unit71_mean_pair_le hβ hβc (hin a ha) (hin b hb) hψd hψ0
    have h4 : (couplingMean (coupling β) fun σ => (C * m + s * φ σ) * bondSpin a b σ)
        = C * m * couplingMean (coupling β) (bondSpin a b)
          + s * couplingMean (coupling β) fun σ => φ σ * bondSpin a b σ := by
      have h5 : (fun σ => (C * m + s * φ σ) * bondSpin a b σ)
          = fun σ => C * m * bondSpin a b σ + s * (φ σ * bondSpin a b σ) := by funext σ; ring
      rw [h5, couplingMean_add _ (hBl.const_mul' _) ((hφl.mul' hBl).const_mul' _), couplingMean_const_mul,
        couplingMean_const_mul]
    have h6 : (couplingMean (coupling β) fun σ => C * m + s * φ σ)
        = C * m + s * couplingMean (coupling β) F := by
      rw [couplingMean_add _ (isLocal_const _) (hφl.const_mul' _), couplingMean_const,
        couplingMean_const_mul, h2]
    have h7 : s * couplingMean (coupling β) F ≤ m := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hs, one_mul]
      exact abs_couplingMean_le _ _
    rw [h4, h6, unit71_pair_eq hβ, ← h1] at h3
    rw [pairCovariance, unit71_pair_eq hβ]
    have h8 : (C * m + s * couplingMean (coupling β) F) * P ≤ (C + 1) * m * P := by
      refine mul_le_mul_of_nonneg_right ?_ hP0
      linarith
    nlinarith
  rw [abs_le]
  have h3 := hsign 1 (by norm_num)
  have h4 := hsign (-1) (by norm_num)
  constructor <;> linarith

/-- The pinned means off the cube of radius `8 r`. -/
noncomputable def farPin (β : ℝ) (r : ℕ) (a : Site) : ℝ :=
  if a ∈ closedCube 0 (8 * r) then 0 else plusPin β (closedCube 0 r) a

theorem unit71_farPin_nonneg (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) (r : ℕ) (a : Site) :
    0 ≤ farPin β r a := by
  rw [farPin]
  split_ifs
  · exact le_rfl
  · exact unit71_plusPin_nonneg hβ hβc _ _

theorem unit71_farPin_sum {Cp : ℝ} (hCp : 0 ≤ Cp) (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling)
    (hs : Summable (thermalPair β)) {r : ℕ} (hr : 1 ≤ r) (hpin : PinnedAt β Cp r) :
    Summable (farPin β r) ∧ ∑' a, farPin β r a ≤ Cp * thermalChi β / √(cubeAverage criticalCorr r) := by
  have hsA : 0 < √(cubeAverage criticalCorr r) := Real.sqrt_pos.mpr (unit71_avg_pos hr)
  have hle : ∀ a, farPin β r a ≤ Cp / √(cubeAverage criticalCorr r) * bandPair β r 0 a := fun a => by
    have hb := unit71_band_nonneg hβ r 0 a
    rw [farPin]
    split_ifs with h
    · positivity
    · rw [mem_closedCube, dist_zero_right, not_le] at h
      push_cast at h
      refine (hpin 0 a (by rw [sub_zero]; exact h.le)).trans (le_of_eq ?_)
      ring
  have hfin : ∀ B : Finset Site, ∑ a ∈ B, farPin β r a
      ≤ Cp * thermalChi β / √(cubeAverage criticalCorr r) := fun B => by
    refine (Finset.sum_le_sum fun a _ => hle a).trans ?_
    rw [← Finset.mul_sum]
    calc Cp / √(cubeAverage criticalCorr r) * ∑ a ∈ B, bandPair β r 0 a
        ≤ Cp / √(cubeAverage criticalCorr r) * thermalChi β := by
          have := unit71_sum_band_le hβ hs hr 0 B
          gcongr
      _ = _ := by ring
  exact ⟨summable_of_sum_le (unit71_farPin_nonneg hβ hβc r) hfin,
    Real.tsum_le_of_sum_le (unit71_farPin_nonneg hβ hβc r) hfin⟩

/-- The terms of the response functional. -/
noncomputable def farTerm (β : ℝ) (r : ℕ) (F : (Site → Bool) → ℝ) (p : Site × Site) : ℝ :=
  if p.1 ∈ closedCube 0 (8 * r) ∨ p.2 ∈ closedCube 0 (8 * r) then 0 else pairCovariance β F p

theorem unit71_functional_eq (β : ℝ) (r : ℕ) (F : (Site → Bool) → ℝ) :
    responseFunctional β r F = ∑' p, farTerm β r F p := rfl

/-- The data under which the functional is bounded: `r` is a radius at which the pin estimate holds with the
constant `Cp`, and functions in the cube of radius `r / 4` mix with the constant `C`. -/
structure ResponseSetup (β C Cp : ℝ) (r : ℕ) : Prop where
  nonneg : 0 ≤ β
  le : β ≤ criticalCoupling
  summable : Summable (thermalPair β)
  one_le : 1 ≤ r
  mix_pos : 0 < C
  mix : ∀ ρ : ℕ, 4 * ρ ≤ r → ∀ F : (Site → Bool) → ℝ, DependsOn F (closedCube 0 ρ : Set Site) →
    ∀ τ, |predict (coupling β) (eRim 0 r) F τ| ≤ C * couplingMean (coupling β) fun σ => |F σ|
  pin_nonneg : 0 ≤ Cp
  pin : PinnedAt β Cp r

section Functional

variable {C Cp : ℝ} {r ρ : ℕ} {F G : (Site → Bool) → ℝ}

theorem unit71_farTerm_le (h : ResponseSetup β C Cp r) (hρ : 4 * ρ ≤ r)
    (hF : DependsOn F (closedCube 0 ρ : Set Site)) (p : Site × Site) :
    |farTerm β r F p| ≤ (C + 1) * (couplingMean (coupling β) fun σ => |F σ|)
      * (farPin β r p.1 * farPin β r p.2) := by
  have hm0 : 0 ≤ couplingMean (coupling β) fun σ => |F σ| := couplingMean_nonneg _ fun _ => abs_nonneg _
  have hC := h.mix_pos
  rw [farTerm]
  split_ifs with hp
  · rw [abs_zero]
    have h1 := unit71_farPin_nonneg h.nonneg h.le r p.1
    have h2 := unit71_farPin_nonneg h.nonneg h.le r p.2
    positivity
  · push Not at hp
    rw [farPin, farPin, if_neg hp.1, if_neg hp.2]
    exact unit71_cov_far_le hC h.nonneg h.le h.one_le hρ hF (h.mix ρ hρ F hF) hp.1 hp.2

theorem unit71_farTerm_summable (h : ResponseSetup β C Cp r) (hρ : 4 * ρ ≤ r)
    (hF : DependsOn F (closedCube 0 ρ : Set Site)) : Summable (farTerm β r F) := by
  obtain ⟨hs, -⟩ := unit71_farPin_sum h.pin_nonneg h.nonneg h.le h.summable h.one_le h.pin
  have h0 := unit71_farPin_nonneg h.nonneg h.le r
  exact .of_norm_bounded ((unit71_summable_two hs hs h0 h0).mul_left _) (unit71_farTerm_le h hρ hF)

/-- **The functional is bounded for the norm of `L¹`.** -/
theorem unit71_functional_le (h : ResponseSetup β C Cp r) (hρ : 4 * ρ ≤ r)
    (hF : DependsOn F (closedCube 0 ρ : Set Site)) :
    |responseFunctional β r F| ≤ (C + 1) * Cp ^ 2 * (thermalChi β ^ 2 / cubeAverage criticalCorr r)
      * couplingMean (coupling β) fun σ => |F σ| := by
  obtain ⟨hs, hle⟩ := unit71_farPin_sum h.pin_nonneg h.nonneg h.le h.summable h.one_le h.pin
  have h0 := unit71_farPin_nonneg h.nonneg h.le r
  have hA := unit71_avg_pos h.one_le
  have hm0 : 0 ≤ couplingMean (coupling β) fun σ => |F σ| := couplingMean_nonneg _ fun _ => abs_nonneg _
  have hC := h.mix_pos
  have hs2 := unit71_summable_two hs hs h0 h0
  have h1 : |responseFunctional β r F| ≤ ∑' p : Site × Site, (C + 1)
      * (couplingMean (coupling β) fun σ => |F σ|) * (farPin β r p.1 * farPin β r p.2) := by
    rw [unit71_functional_eq, ← Real.norm_eq_abs]
    exact tsum_of_norm_bounded (hs2.mul_left _).hasSum (unit71_farTerm_le h hρ hF)
  rw [tsum_mul_left, ← hs.tsum_mul_tsum hs hs2] at h1
  have h2 : 0 ≤ ∑' a, farPin β r a := tsum_nonneg h0
  refine h1.trans ?_
  calc (C + 1) * (couplingMean (coupling β) fun σ => |F σ|)
        * ((∑' a, farPin β r a) * ∑' a, farPin β r a)
      ≤ (C + 1) * (couplingMean (coupling β) fun σ => |F σ|)
        * ((Cp * thermalChi β / √(cubeAverage criticalCorr r))
          * (Cp * thermalChi β / √(cubeAverage criticalCorr r))) := by
        gcongr
        exact h2.trans hle
    _ = _ := by
        rw [div_mul_div_comm, Real.mul_self_sqrt hA.le]
        ring

theorem unit71_cov_add (hF : IsLocal F) (hG : IsLocal G) (p : Site × Site) :
    pairCovariance β (fun σ => F σ + G σ) p = pairCovariance β F p + pairCovariance β G p := by
  have hB := isLocal_bondSpin p.1 p.2
  have h1 : (fun σ => (F σ + G σ) * bondSpin p.1 p.2 σ)
      = fun σ => F σ * bondSpin p.1 p.2 σ + G σ * bondSpin p.1 p.2 σ := by funext σ; ring
  rw [pairCovariance, h1, couplingMean_add _ (hF.mul' hB) (hG.mul' hB), couplingMean_add _ hF hG,
    pairCovariance, pairCovariance]
  ring

theorem unit71_cov_smul (c : ℝ) (F : (Site → Bool) → ℝ) (p : Site × Site) :
    pairCovariance β (fun σ => c * F σ) p = c * pairCovariance β F p := by
  have h1 : (fun σ => c * F σ * bondSpin p.1 p.2 σ) = fun σ => c * (F σ * bondSpin p.1 p.2 σ) := by
    funext σ; ring
  rw [pairCovariance, h1, couplingMean_const_mul, couplingMean_const_mul, pairCovariance]
  ring

theorem unit71_functional_add (h : ResponseSetup β C Cp r) (hρ : 4 * ρ ≤ r)
    (hF : DependsOn F (closedCube 0 ρ : Set Site)) (hG : DependsOn G (closedCube 0 ρ : Set Site)) :
    responseFunctional β r (fun σ => F σ + G σ) = responseFunctional β r F + responseFunctional β r G := by
  rw [unit71_functional_eq, unit71_functional_eq, unit71_functional_eq,
    ← (unit71_farTerm_summable h hρ hF).tsum_add (unit71_farTerm_summable h hρ hG)]
  refine tsum_congr fun p => ?_
  rw [farTerm, farTerm, farTerm]
  split_ifs
  · rw [add_zero]
  · exact unit71_cov_add (unit71_isLocal hF) (unit71_isLocal hG) p

theorem unit71_functional_smul (β : ℝ) (r : ℕ) (c : ℝ) (F : (Site → Bool) → ℝ) :
    responseFunctional β r (fun σ => c * F σ) = c * responseFunctional β r F := by
  rw [unit71_functional_eq, unit71_functional_eq, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [farTerm, farTerm]
  split_ifs
  · rw [mul_zero]
  · exact unit71_cov_smul c F p

theorem unit71_dependsOn_sum {ι : Type*} (s : Finset ι) {f : ι → (Site → Bool) → ℝ} {S : Set Site}
    (hf : ∀ i ∈ s, DependsOn (f i) S) : DependsOn (fun σ => ∑ i ∈ s, f i σ) S :=
  fun _ _ hστ => Finset.sum_congr rfl fun i hi => hf i hi hστ

theorem unit71_functional_sum (h : ResponseSetup β C Cp r) (hρ : 4 * ρ ≤ r) {ι : Type*} (s : Finset ι)
    {f : ι → (Site → Bool) → ℝ} (hf : ∀ i ∈ s, DependsOn (f i) (closedCube 0 ρ : Set Site)) :
    responseFunctional β r (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, responseFunctional β r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h1 := unit71_functional_smul β r 0 fun _ => 0
    simpa using h1
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [unit71_functional_add h hρ (hf i (Finset.mem_insert_self i s))
      (unit71_dependsOn_sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-! ### The norm -/

theorem unit71_norm_bddAbove (h : ResponseSetup β C Cp r) (hρ : 4 * ρ ≤ r) :
    BddAbove {y | ∃ F : (Site → Bool) → ℝ, DependsOn F (closedCube 0 ρ : Set Site) ∧
      (couplingMean (coupling β) fun σ => |F σ|) ≤ 1 ∧ y = |responseFunctional β r F|} := by
  have hA := unit71_avg_pos h.one_le
  have hC := h.mix_pos
  refine ⟨(C + 1) * Cp ^ 2 * (thermalChi β ^ 2 / cubeAverage criticalCorr r), ?_⟩
  rintro y ⟨F, hF, hF1, rfl⟩
  exact (unit71_functional_le h hρ hF).trans (mul_le_of_le_one_right (by positivity) hF1)

theorem unit71_norm_le (h : ResponseSetup β C Cp r) (hρ : 4 * ρ ≤ r) :
    responseNorm β r ρ ≤ (C + 1) * Cp ^ 2 * (thermalChi β ^ 2 / cubeAverage criticalCorr r) := by
  have hA := unit71_avg_pos h.one_le
  have hC := h.mix_pos
  refine Real.sSup_le ?_ (by positivity)
  rintro y ⟨F, hF, hF1, rfl⟩
  exact (unit71_functional_le h hρ hF).trans (mul_le_of_le_one_right (by positivity) hF1)

theorem unit71_norm_nonneg (β : ℝ) (r ρ : ℕ) : 0 ≤ responseNorm β r ρ := by
  refine Real.sSup_nonneg ?_
  rintro y ⟨F, -, -, rfl⟩
  exact abs_nonneg _

/-- The functional is bounded by its norm. -/
theorem unit71_functional_le_norm (h : ResponseSetup β C Cp r) (hρ : 4 * ρ ≤ r)
    (hF : DependsOn F (closedCube 0 ρ : Set Site)) :
    |responseFunctional β r F| ≤ responseNorm β r ρ * couplingMean (coupling β) fun σ => |F σ| := by
  set m := couplingMean (coupling β) fun σ => |F σ| with hm
  have hm0 : 0 ≤ m := couplingMean_nonneg _ fun _ => abs_nonneg _
  rcases hm0.eq_or_lt with h0 | h0
  · have h1 := unit71_functional_le h hρ hF
    rw [← hm, ← h0, mul_zero] at h1
    rw [← h0, mul_zero]
    exact h1
  · have h1 : |responseFunctional β r fun σ => m⁻¹ * F σ| ≤ responseNorm β r ρ := by
      refine le_csSup (unit71_norm_bddAbove h hρ) ⟨fun σ => m⁻¹ * F σ, fun σ τ hστ => ?_, ?_, rfl⟩
      · simp only [hF hστ]
      · have h2 : (fun σ => |m⁻¹ * F σ|) = fun σ => m⁻¹ * |F σ| := by
          funext σ
          rw [abs_mul, abs_of_pos (inv_pos.mpr h0)]
        rw [h2, couplingMean_const_mul, ← hm, inv_mul_cancel₀ h0.ne']
    rw [unit71_functional_smul, abs_mul, abs_of_pos (inv_pos.mpr h0), inv_mul_le_iff₀ h0] at h1
    rwa [mul_comm]

/-- A function at which the functional takes at least half of its norm. -/
theorem unit71_exists_norm_half (hpos : 0 < responseNorm β r ρ) :
    ∃ F : (Site → Bool) → ℝ, DependsOn F (closedCube 0 ρ : Set Site) ∧
      (couplingMean (coupling β) fun σ => |F σ|) ≤ 1 ∧ responseNorm β r ρ / 2 ≤ responseFunctional β r F := by
  have hne : {y | ∃ F : (Site → Bool) → ℝ, DependsOn F (closedCube 0 ρ : Set Site) ∧
      (couplingMean (coupling β) fun σ => |F σ|) ≤ 1 ∧ y = |responseFunctional β r F|}.Nonempty := by
    refine ⟨_, fun _ => 0, fun _ _ _ => rfl, ?_, rfl⟩
    simp only [abs_zero, couplingMean_const]
    norm_num
  obtain ⟨y, ⟨F, hF, hF1, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne (half_lt_self hpos)
  rcases le_total 0 (responseFunctional β r F) with h | h
  · rw [abs_of_nonneg h] at hy
    exact ⟨F, hF, hF1, hy.le⟩
  · rw [abs_of_nonpos h] at hy
    refine ⟨fun σ => -1 * F σ, fun σ τ hστ => by simp only [hF hστ], ?_, ?_⟩
    · simpa only [neg_mul, one_mul, abs_neg] using hF1
    · rw [unit71_functional_smul]
      change responseNorm β r ρ / 2 ≤ _
      have h1 : responseNorm β r ρ / 2 < -responseFunctional β r F := hy
      linarith

theorem unit71_norm_mono (h : ResponseSetup β C Cp r) {ρ' : ℕ} (hρ : ρ ≤ ρ') (hρ' : 4 * ρ' ≤ r) :
    responseNorm β r ρ ≤ responseNorm β r ρ' := by
  refine Real.sSup_le ?_ (unit71_norm_nonneg β r ρ')
  rintro y ⟨F, hF, hF1, rfl⟩
  exact le_csSup (unit71_norm_bddAbove h hρ')
    ⟨F, hF.mono (Finset.coe_subset.mpr (closedCube_mono 0 hρ)), hF1, rfl⟩

end Functional

/-- **The setting of the response functional near the critical coupling.**  The constants do not depend on
the coupling and on the radius. -/
theorem unit71_exists_setup {Δ : ℝ} (hin : CriticalInputs Δ) (hodds : WeakOdds) (hcit : SubcriticalInputs) :
    ∃ (C Cp δ₁ t₁ : ℝ) (r₁ : ℕ), 0 < C ∧ 0 < δ₁ ∧ 0 < t₁ ∧ t₁ ≤ criticalCoupling ∧ 1 ≤ r₁ ∧ ∀ t β : ℝ,
      0 < t → t < t₁ → criticalCoupling - t ≤ β → β < criticalCoupling → ∀ r : ℕ, r₁ ≤ r →
        IsStableThrough (criticalCoupling - t) δ₁ (1000 * r) → ResponseSetup β C Cp r := by
  obtain ⟨C, hC, hmix⟩ := unit71_exists_mixing hodds
  obtain ⟨Cp, δ₁, β₁, r₁, hδ₁, hβ₁, hpin⟩ := hcit.pin
  have hpos := criticalCoupling_pos hin
  refine ⟨C, max Cp 0, δ₁, min criticalCoupling (criticalCoupling - β₁), max r₁ 1, hC, hδ₁,
    lt_min hpos (by linarith), min_le_left _ _, le_max_right _ _, fun t β ht0 ht hβt hβc r hr hst => ?_⟩
  have h1 : t < criticalCoupling := ht.trans_le (min_le_left _ _)
  have h2 : t < criticalCoupling - β₁ := ht.trans_le (min_le_right _ _)
  have hr1 : 1 ≤ r := (le_max_right _ _).trans hr
  have hβ0 : 0 ≤ β := by linarith
  have hst' : IsStableThrough β δ₁ (1000 * r) := by
    have h3 := hst.mono_time (t := criticalCoupling - β) (by linarith) (by linarith)
    rwa [sub_sub_cancel] at h3
  refine { nonneg := hβ0, le := hβc.le, summable := hcit.finite β hβ0 hβc, one_le := hr1, mix_pos := hC,
           mix := fun ρ hρ F hF => hmix β hβ0 hβc.le r ρ hr1 hρ F hF, pin_nonneg := le_max_right _ _,
           pin := fun z i hzi => ?_ }
  refine (hpin β (by linarith) hβc r ((le_max_left _ _).trans hr) hst' z i hzi).trans ?_
  have h4 := unit71_band_nonneg hβ0 r z i
  gcongr
  exact le_max_left _ _

end IsingMag
