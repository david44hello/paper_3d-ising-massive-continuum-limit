-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.ResponseNorm

/-!
# The response functional on pairs, and a lower bound for its norm

* `unit71_functional_pair_le`, `unit71_functional_pair_ge`: for `x`, `y` in the cube of radius `r` the value of
  the functional at `σ_x σ_y` lies between `pairResponse β (y - x) - 2916 K χ U_r` and `pairResponse β (y - x)`.
* `unit71_norm_ge`: `pairResponse β (s e₁) ≤ 108 K A_{2 s} n(2 s) + C χ U_r` for the norm `n(ρ)` of the
  functional at the radius `ρ`.  The test function is the square of the sum of the spins in the cube of
  radius `2 s`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {β : ℝ}

theorem unit71_cubeSum_mul_le {ε K : ℝ} (hA : AvgBounds criticalCoupling ε K) {r l : ℕ} (hr : 1 ≤ r)
    (hl : 1 ≤ l) : cubeSum (l * r) ≤ l ^ 3 * K * cubeSum r := by
  have h := hA.avg_le criticalCoupling_nonneg hr (Nat.le_mul_of_pos_left r hl)
  change ((l * r : ℕ) : ℝ) ^ 3 * avg criticalCoupling (l * r) ≤ l ^ 3 * K * ((r : ℝ) ^ 3 * avg criticalCoupling r)
  push_cast
  calc ((l : ℝ) * r) ^ 3 * avg criticalCoupling (l * r)
      ≤ ((l : ℝ) * r) ^ 3 * (K * avg criticalCoupling r) := by gcongr
    _ = _ := by ring

/-- The pair function sums to at most a multiple of `U_r` over the cube of radius `8 r`. -/
theorem unit71_near_sum_le {ε K : ℝ} (hA : AvgBounds criticalCoupling ε K) (hβ : 0 ≤ β)
    (hβc : β ≤ criticalCoupling) {r : ℕ} (hr : 1 ≤ r) {x : Site} (hx : x ∈ closedCube 0 r) :
    ∑ a ∈ closedCube 0 (8 * r), thermalPair β (a - x) ≤ 729 * K * cubeSum r := by
  have h1 : ∑ a ∈ closedCube 0 (8 * r), thermalPair β (a - x) ≤ ∑ z ∈ cube (9 * r), criticalCorr 2 ![0, z] := by
    rw [← Finset.sum_image (f := fun z => thermalPair β z) (g := fun a => a - x)
      fun a _ b _ hab => sub_left_injective hab]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
      fun z _ _ => gap_thermalPair_nonneg hβ z).trans
      (Finset.sum_le_sum fun z _ => gap_thermalPair_le hβ hβc z)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    have h2 := mem_closedCube.mp ha
    have h3 := mem_closedCube.mp hx
    rw [dist_zero_right] at h2 h3
    rw [mem_cube_iff_norm]
    have h4 := norm_sub_le a x
    push_cast at h2 ⊢
    linarith
  have h5 : ∑ z ∈ cube (9 * r), criticalCorr 2 ![0, z] = cubeSum (9 * r) :=
    chi_eq criticalCoupling (by omega)
  rw [h5] at h1
  refine h1.trans ((unit71_cubeSum_mul_le hA hr (by norm_num)).trans (le_of_eq ?_))
  norm_num

section Pairs

variable (hβ : 0 ≤ β) (hs : Summable (thermalPair β))

include hβ hs

theorem unit71_farTerm_pair_summable (r : ℕ) (x y : Site) : Summable (farTerm β r (bondSpin x y)) := by
  refine .of_nonneg_of_le (fun p => ?_) (fun p => ?_) (unit71_summable_cov hβ hs x y)
  · rw [farTerm]; split_ifs
    · exact le_rfl
    · exact unit71_pairCovariance_nonneg hβ x y p
  · rw [farTerm]; split_ifs
    · exact unit71_pairCovariance_nonneg hβ x y p
    · exact le_rfl

theorem unit71_functional_pair_le (r : ℕ) (x y : Site) :
    0 ≤ responseFunctional β r (bondSpin x y) ∧
      responseFunctional β r (bondSpin x y) ≤ pairResponse β (y - x) := by
  constructor
  · refine tsum_nonneg fun p => ?_
    split_ifs
    · exact le_rfl
    · exact unit71_pairCovariance_nonneg hβ x y p
  · rw [← unit71_sum_pairCovariance hβ]
    refine (unit71_farTerm_pair_summable hβ hs r x y).tsum_le_tsum (fun p => ?_)
      (unit71_summable_cov hβ hs x y)
    change (if _ then _ else _) ≤ _
    split_ifs
    · exact unit71_pairCovariance_nonneg hβ x y p
    · exact le_rfl

theorem unit71_functional_pair_ge {ε K : ℝ} (hA : AvgBounds criticalCoupling ε K) (hβc : β ≤ criticalCoupling)
    {r : ℕ} (hr : 1 ≤ r) {x y : Site} (hx : x ∈ closedCube 0 r) (hy : y ∈ closedCube 0 r) :
    pairResponse β (y - x) - 2916 * K * thermalChi β * cubeSum r ≤ responseFunctional β r (bondSpin x y) := by
  classical
  have hG0 := gap_thermalPair_nonneg hβ
  have hχ0 := unit71_chi_nonneg hβ hs
  let g : Site → Site → ℝ := fun z a => if a ∈ closedCube 0 (8 * r) then thermalPair β (a - z) else 0
  have hg0 : ∀ z a, 0 ≤ g z a := fun z a => by
    simp only [g]; split_ifs
    · exact hG0 _
    · exact le_rfl
  have hgs : ∀ z, Summable (g z) := fun z =>
    summable_of_ne_finset_zero (s := closedCube 0 (8 * r)) fun a ha => if_neg ha
  have hgt : ∀ z ∈ closedCube 0 r, ∑' a, g z a ≤ 729 * K * cubeSum r := fun z hz => by
    rw [tsum_eq_sum (s := closedCube 0 (8 * r)) fun a ha => if_neg ha]
    refine (le_of_eq (Finset.sum_congr rfl fun a ha => if_pos ha)).trans (unit71_near_sum_le hA hβ hβc hr hz)
  let G : Site → Site → ℝ := fun z a => thermalPair β (a - z)
  have hGs : ∀ z, Summable (G z) := fun z => unit71_summable_shift hs z
  have hGt : ∀ z, ∑' a, G z a = thermalChi β := fun z => unit71_tsum_shift z
  -- the four products that bound the terms with a site in the cube
  have h1 := unit71_summable_two (hgs x) (hGs y) (hg0 x) fun _ => hG0 _
  have h2 := unit71_summable_two (hgs y) (hGs x) (hg0 y) fun _ => hG0 _
  have h3 := unit71_summable_two (hGs x) (hgs y) (fun _ => hG0 _) (hg0 y)
  have h4 := unit71_summable_two (hGs y) (hgs x) (fun _ => hG0 _) (hg0 x)
  have hterm : ∀ p : Site × Site, pairCovariance β (bondSpin x y) p - farTerm β r (bondSpin x y) p
      ≤ g x p.1 * G y p.2 + g y p.1 * G x p.2 + (G x p.1 * g y p.2 + G y p.1 * g x p.2) := fun p => by
    have hc := unit71_pairCovariance_le hβ x y p.1 p.2
    have q1 := mul_nonneg (hg0 x p.1) (hG0 (p.2 - y))
    have q2 := mul_nonneg (hg0 y p.1) (hG0 (p.2 - x))
    have q3 := mul_nonneg (hG0 (p.1 - x)) (hg0 y p.2)
    have q4 := mul_nonneg (hG0 (p.1 - y)) (hg0 x p.2)
    rw [farTerm]
    by_cases hp1 : p.1 ∈ closedCube 0 (8 * r)
    · have e1 : g x p.1 = thermalPair β (p.1 - x) := if_pos hp1
      have e2 : g y p.1 = thermalPair β (p.1 - y) := if_pos hp1
      rw [if_pos (Or.inl hp1), sub_zero]
      change pairCovariance β (bondSpin x y) (p.1, p.2) ≤ g x p.1 * thermalPair β (p.2 - y)
        + g y p.1 * thermalPair β (p.2 - x) + (thermalPair β (p.1 - x) * g y p.2
          + thermalPair β (p.1 - y) * g x p.2)
      rw [e1, e2] at *
      linarith
    · by_cases hp2 : p.2 ∈ closedCube 0 (8 * r)
      · have e1 : g x p.2 = thermalPair β (p.2 - x) := if_pos hp2
        have e2 : g y p.2 = thermalPair β (p.2 - y) := if_pos hp2
        rw [if_pos (Or.inr hp2), sub_zero]
        change pairCovariance β (bondSpin x y) (p.1, p.2) ≤ g x p.1 * thermalPair β (p.2 - y)
          + g y p.1 * thermalPair β (p.2 - x) + (thermalPair β (p.1 - x) * g y p.2
            + thermalPair β (p.1 - y) * g x p.2)
        rw [e1, e2] at *
        linarith
      · rw [if_neg (not_or.mpr ⟨hp1, hp2⟩), sub_self]
        change 0 ≤ g x p.1 * thermalPair β (p.2 - y)
          + g y p.1 * thermalPair β (p.2 - x) + (thermalPair β (p.1 - x) * g y p.2
            + thermalPair β (p.1 - y) * g x p.2)
        linarith
  have hcov := unit71_summable_cov hβ hs x y
  have hfar := unit71_farTerm_pair_summable hβ hs r x y
  have h5 := (hcov.sub hfar).tsum_le_tsum hterm ((h1.add h2).add (h3.add h4))
  rw [hcov.tsum_sub hfar, unit71_sum_pairCovariance hβ, (h1.add h2).tsum_add (h3.add h4), h1.tsum_add h2,
    h3.tsum_add h4, ← (hgs x).tsum_mul_tsum (hGs y) h1, ← (hgs y).tsum_mul_tsum (hGs x) h2,
    ← (hGs x).tsum_mul_tsum (hgs y) h3, ← (hGs y).tsum_mul_tsum (hgs x) h4, hGt, hGt,
    ← unit71_functional_eq] at h5
  have h6 := mul_le_mul_of_nonneg_right (hgt x hx) hχ0
  have h7 := mul_le_mul_of_nonneg_right (hgt y hy) hχ0
  linarith

/-- The mean of the responses of the pairs in the cube of radius `2 s` controls a pair at distance `s`. -/
theorem unit71_response_le_sum (s : ℕ) :
    ((closedCube 0 s).card : ℝ) * (closedCube 0 (2 * s)).card * pairResponse β (axisPoint s)
      ≤ 4 * ∑ x ∈ closedCube 0 (2 * s), ∑ y ∈ closedCube 0 (2 * s), pairResponse β (y - x) := by
  classical
  set z := axisPoint s with hz
  have hk0 := unit71_response_nonneg hβ
  have hpair : ∀ x y : Site, pairResponse β z
      ≤ 2 * pairResponse β (y - x) + 2 * pairResponse β (y - (x + z)) := fun x y => by
    have h := unit71_response_add hβ hs (y - x) (x + z - y)
    rw [show y - x + (x + z - y) = z by abel, ← neg_sub y (x + z), unit71_response_neg hβ] at h
    exact h
  have hsub : closedCube 0 s ⊆ closedCube 0 (2 * s) := closedCube_mono 0 (by omega)
  have hshift : (closedCube 0 s).image (fun x => x + z) ⊆ closedCube 0 (2 * s) := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    have h1 := mem_closedCube.mp hx
    rw [dist_zero_right] at h1
    rw [mem_closedCube, dist_zero_right]
    have h2 := norm_add_le x z
    rw [hz, norm_axisPoint] at h2
    push_cast
    rw [← hz] at h2
    linarith
  let f : Site → ℝ := fun x => ∑ y ∈ closedCube 0 (2 * s), pairResponse β (y - x)
  have hf0 : ∀ x, 0 ≤ f x := fun x => Finset.sum_nonneg fun y _ => hk0 _
  have h1 : ∀ x ∈ closedCube 0 s, ((closedCube 0 (2 * s)).card : ℝ) * pairResponse β z
      ≤ 2 * f x + 2 * f (x + z) := fun x _ => by
    have h2 := Finset.card_nsmul_le_sum (closedCube 0 (2 * s)) (fun y => 2 * pairResponse β (y - x)
      + 2 * pairResponse β (y - (x + z))) (pairResponse β z) fun y _ => hpair x y
    rwa [nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  have h3 := Finset.card_nsmul_le_sum (closedCube 0 s) (fun x => 2 * f x + 2 * f (x + z)) _ h1
  rw [nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h3
  have h4 : ∑ x ∈ closedCube 0 s, f x ≤ ∑ x ∈ closedCube 0 (2 * s), f x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hf0 x
  have h5 : ∑ x ∈ closedCube 0 s, f (x + z) ≤ ∑ x ∈ closedCube 0 (2 * s), f x := by
    rw [← Finset.sum_image (f := f) (g := fun x => x + z) fun a _ b _ hab => add_left_injective z hab]
    exact Finset.sum_le_sum_of_subset_of_nonneg hshift fun x _ _ => hf0 x
  rw [mul_assoc]
  change _ ≤ 4 * ∑ x ∈ closedCube 0 (2 * s), f x
  linarith

end Pairs

/-- **The norm of the functional from below.** -/
theorem unit71_norm_ge {ε K C Cp : ℝ} (hA : AvgBounds criticalCoupling ε K) {r s : ℕ}
    (h : ResponseSetup β C Cp r) (hs1 : 1 ≤ s) (hsr : 8 * s ≤ r) :
    pairResponse β (axisPoint s) ≤ 108 * K * cubeAverage criticalCorr (2 * s) * responseNorm β r (2 * s)
      + 1062882 * K * thermalChi β * cubeSum r := by
  have hβ := h.nonneg
  have hs := h.summable
  have hJ := gap_isCoupling hβ h.le
  set ρ := 2 * s with hρ
  have hρ1 : 1 ≤ ρ := by omega
  set Q := closedCube 0 ρ with hQ
  set n := responseNorm β r ρ with hn
  set A := cubeAverage criticalCorr ρ with hAρ
  set E := 2916 * K * thermalChi β * cubeSum r with hE
  have hK := hA.one_le
  have hn0 : 0 ≤ n := unit71_norm_nonneg β r ρ
  have hχ0 := unit71_chi_nonneg hβ hs
  have hU0 := unit71_cubeSum_nonneg r
  have hE0 : 0 ≤ E := by positivity
  -- the test function
  have hdep : ∀ x ∈ Q, ∀ y ∈ Q, DependsOn (bondSpin x y) (closedCube 0 ρ : Set Site) :=
    fun x hx y hy σ τ hστ => by rw [bondSpin, bondSpin, hστ x hx, hστ y hy]
  have hsq : spinSumOver Q ^ 2 = fun σ => ∑ x ∈ Q, ∑ y ∈ Q, bondSpin x y σ :=
    funext fun σ => unit_sum_sq Q σ
  have hdepF : DependsOn (spinSumOver Q ^ 2) (closedCube 0 ρ : Set Site) := by
    rw [hsq]
    exact unit71_dependsOn_sum Q fun x hx => unit71_dependsOn_sum Q fun y hy => hdep x hx y hy
  have h4ρ : 4 * ρ ≤ r := by omega
  have hL : responseFunctional β r (spinSumOver Q ^ 2)
      = ∑ x ∈ Q, ∑ y ∈ Q, responseFunctional β r (bondSpin x y) := by
    rw [hsq, unit71_functional_sum h h4ρ Q fun x hx => unit71_dependsOn_sum Q fun y hy => hdep x hx y hy]
    exact Finset.sum_congr rfl fun x hx => unit71_functional_sum h h4ρ Q fun y hy => hdep x hx y hy
  have hmem : ∀ x ∈ Q, x ∈ closedCube 0 r := fun x hx => closedCube_mono 0 (by omega) hx
  have hlow : (∑ x ∈ Q, ∑ y ∈ Q, pairResponse β (y - x)) - (Q.card : ℝ) ^ 2 * E
      ≤ responseFunctional β r (spinSumOver Q ^ 2) := by
    rw [hL]
    have h1 : ∀ x ∈ Q, ∀ y ∈ Q, pairResponse β (y - x) - E ≤ responseFunctional β r (bondSpin x y) :=
      fun x hx y hy => unit71_functional_pair_ge hβ hs hA h.le h.one_le (hmem x hx) (hmem y hy)
    have h2 := Finset.sum_le_sum fun x hx => Finset.sum_le_sum (h1 x hx)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h2
    refine le_trans (le_of_eq ?_) h2
    ring
  -- its mean
  have hmean : (couplingMean (coupling β) fun σ => |(spinSumOver Q ^ 2) σ|)
      ≤ 216 * K * ((ρ : ℝ) ^ 6 * A) := by
    have h1 : (fun σ => |(spinSumOver Q ^ 2) σ|) = fun σ => spinSumOver Q σ ^ 2 :=
      funext fun σ => abs_of_nonneg (sq_nonneg _)
    rw [h1]
    exact unit_block_sq_le hA hJ hρ1
  have hup : responseFunctional β r (spinSumOver Q ^ 2) ≤ n * (216 * K * ((ρ : ℝ) ^ 6 * A)) :=
    (le_abs_self _).trans ((unit71_functional_le_norm h h4ρ hdepF).trans
      (mul_le_mul_of_nonneg_left hmean hn0))
  have hsum := unit71_response_le_sum hβ hs s
  -- numbers of sites
  have hs0 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hρs : (ρ : ℝ) = 2 * s := by rw [hρ]; push_cast; ring
  have hc1 : (8 : ℝ) * (ρ : ℝ) ^ 6 ≤ ((closedCube 0 s).card : ℝ) * (closedCube 0 (2 * s)).card := by
    rw [card_closedCube, card_closedCube, hρs]
    push_cast
    calc (8 : ℝ) * (2 * (s : ℝ)) ^ 6 = (2 * (s : ℝ)) ^ 3 * (2 * (2 * (s : ℝ))) ^ 3 := by ring
      _ ≤ (2 * (s : ℝ) + 1) ^ 3 * (2 * (2 * (s : ℝ)) + 1) ^ 3 := by gcongr <;> linarith
  have hc2 : (Q.card : ℝ) ^ 2 ≤ 729 * (ρ : ℝ) ^ 6 := by
    have h1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
    rw [hQ, card_closedCube]
    push_cast
    calc ((2 * (ρ : ℝ) + 1) ^ 3) ^ 2 ≤ ((3 * ρ) ^ 3) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have hk0 := unit71_response_nonneg hβ (axisPoint s)
  have hρ0 : (0 : ℝ) < (ρ : ℝ) ^ 6 := by
    have h1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
    positivity
  have h1 : (8 : ℝ) * (ρ : ℝ) ^ 6 * pairResponse β (axisPoint s)
      ≤ 4 * (n * (216 * K * ((ρ : ℝ) ^ 6 * A)) + 729 * (ρ : ℝ) ^ 6 * E) := by
    have h2 := (mul_le_mul_of_nonneg_right hc1 hk0).trans hsum
    have h3 := mul_le_mul_of_nonneg_right hc2 hE0
    linarith
  have h2 : (ρ : ℝ) ^ 6 * pairResponse β (axisPoint s)
      ≤ (ρ : ℝ) ^ 6 * (108 * K * A * n + 1062882 * K * thermalChi β * cubeSum r) := by
    have h3 : 729 * (ρ : ℝ) ^ 6 * E = (ρ : ℝ) ^ 6 * (2 * (1062882 * K * thermalChi β * cubeSum r)) := by
      rw [hE]; ring
    rw [h3] at h1
    linarith
  exact le_of_mul_le_mul_left h2 hρ0

end IsingMag
