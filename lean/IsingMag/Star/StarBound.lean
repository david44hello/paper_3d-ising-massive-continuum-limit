-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Star.StateWeight
public import IsingMag.Star.TupleBounds

/-!
# The bound (star) and the collision bound in infinite volume

`exists_star_bounds`: for every coupling `J` between `β_c - S / W(r)` and `β_c`, the sum of the absolute
joint cumulants of a product of `p` spins and `k` bonds over all positions in the cube of radius `K r` is at
most `C ^ (p + k + 1) p! k! V(r) ^ p W(r) ^ k`, and the part with two positions at distance at most `h` is
smaller by `(h / r) ^ (1 / 10)`.
-/

@[expose] public section

open Finset MeasureTheory

namespace IsingMag

variable {J : Site → Site → ℝ} {box : Finset Site} {p k : ℕ}

/-- The product of the spins in `X`, and the bonds `e`. -/
noncomputable def bondVariable (X : Fin p → Site) (e : Fin k → Site × Fin 3) :
    Fin (k + 1) → (Site → Bool) → ℝ :=
  Fin.cons (fun σ => ∏ i, spin (σ (X i))) fun l => bondSpin (e l).1 (bondEnd (e l))

/-- The joint cumulant of the product of the spins in `X` and the bonds `e`. -/
noncomputable def bondCumulant (J : Site → Site → ℝ) (X : Fin p → Site) (e : Fin k → Site × Fin 3) : ℝ :=
  jointCumulant (couplingState J : Measure (Site → Bool)) (bondVariable X e)

theorem ne_bondEnd (e : Site × Fin 3) : e.1 ≠ bondEnd e := fun h => by
  have h1 := congrFun h e.2
  simp only [bondEnd, Pi.add_apply, Pi.single_eq_same] at h1
  omega

theorem boxLift_slotValue_inl (X : Fin p → Site) (e : Fin k → Site × Fin 3) (i : Fin p) (hX : X i ∈ box)
    (σ : Site → Bool) : boxLift box (slotValue box X e (.inl i)) σ = spin (σ (X i)) := by
  simp only [boxLift, slotValue, slotSites, Finset.prod_singleton]
  exact congrArg spin (extend_apply_mem (fun v : box => σ v) ⟨X i, hX⟩)

theorem boxLift_slotValue_inr (X : Fin p → Site) (e : Fin k → Site × Fin 3) (l : Fin k)
    (h1 : (e l).1 ∈ box) (h2 : bondEnd (e l) ∈ box) (σ : Site → Bool) :
    boxLift box (slotValue box X e (.inr l)) σ = bondSpin (e l).1 (bondEnd (e l)) σ := by
  simp only [boxLift, slotValue, slotSites]
  rw [Finset.prod_pair (ne_bondEnd (e l))]
  exact congrArg₂ (fun a b => spin a * spin b) (extend_apply_mem (fun v : box => σ v) ⟨_, h1⟩)
    (extend_apply_mem (fun v : box => σ v) ⟨_, h2⟩)

theorem boxLift_tupleVariable (X : Fin p → Site) (e : Fin k → Site × Fin 3) (hX : ∀ i, X i ∈ box)
    (h1 : ∀ l, (e l).1 ∈ box) (h2 : ∀ l, bondEnd (e l) ∈ box) (j : Fin (k + 1)) (σ : Site → Bool) :
    boxLift box (tupleVariable box X e j) σ = bondVariable X e j σ := by
  refine Fin.cases ?_ (fun l => ?_) j
  · simp only [tupleVariable, bondVariable, Fin.cons_zero]
    change (∏ i, slotValue box X e (.inl i)) (fun v => σ v) = _
    rw [Finset.prod_apply]
    exact Finset.prod_congr rfl fun i _ => boxLift_slotValue_inl X e i (hX i) σ
  · simp only [tupleVariable, bondVariable, Fin.cons_succ]
    exact boxLift_slotValue_inr X e l (h1 l) (h2 l) σ

/-- The cumulant in the box is the cumulant of the state. -/
theorem tupleCumulant_stateWeight (J : Site → Site → ℝ) (X : Fin p → Site) (e : Fin k → Site × Fin 3)
    (hX : ∀ i, X i ∈ box) (h1 : ∀ l, (e l).1 ∈ box) (h2 : ∀ l, bondEnd (e l) ∈ box) :
    tupleCumulant (stateWeight J box) X e = bondCumulant J X e := by
  rw [tupleCumulant, bondCumulant, jointCumulant_eq_cumulantOf]
  refine congrArg (fun m => cumulantOf m univ) (funext fun B => ?_)
  rw [fullMean, cellMean_stateWeight_box]
  refine congrArg (couplingMean J) (funext fun σ => ?_)
  change (∏ j ∈ B, tupleVariable box X e j) (fun v => σ v) = _
  rw [Finset.prod_apply]
  exact Finset.prod_congr rfl fun j _ => boxLift_tupleVariable X e hX h1 h2 j σ

theorem absCumulant_stateWeight (J : Site → Site → ℝ) {M : ℕ} (hM : cube M ⊆ box)
    (τ : (Fin p → cube M) × (Fin k → boxBonds M)) :
    absCumulant (stateWeight J box) τ
      = |bondCumulant J (fun i => (τ.1 i : Site)) fun l => (τ.2 l : Site × Fin 3)| := by
  have h := fun l => Finset.mem_filter.mp (τ.2 l).2
  rw [absCumulant, tupleCumulant_stateWeight J _ _ (fun i => hM (τ.1 i).2)
    (fun l => hM (Finset.mem_product.mp (h l).1).1) fun l => hM (h l).2]

variable {Δ E δ₀ t₁ C₁ : ℝ} {R₁ : ℕ}

open scoped Classical in
/-- **The bound (star) and the collision bound.** -/
theorem exists_star_bounds (hin : CriticalInputs Δ) (hodds : WeakOdds) (hE : BondLower E)
    (h : ResponseBounds E δ₀ t₁ R₁ C₁) {S : ℝ} (hS : 0 ≤ S) (K : ℕ) :
    ∃ (C : ℝ) (r₀ : ℕ), 1 ≤ C ∧ 1 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
      ∀ J, IsCoupling (criticalCoupling - S / critWeight r) criticalCoupling J → ∀ p k : ℕ,
        ∑ τ : (Fin p → cube (K * r)) × (Fin k → boxBonds (K * r)),
            |bondCumulant J (fun i => (τ.1 i : Site)) fun l => (τ.2 l : Site × Fin 3)|
          ≤ C ^ (p + k + 1) * p.factorial * k.factorial * spinScale (cubeAverage criticalCorr) r ^ p
            * critWeight r ^ k ∧
        ∀ n : ℕ, 1 ≤ n → ∑ τ : (Fin p → cube (K * r)) × (Fin k → boxBonds (K * r)),
            (if CloseSlots n (fun i => (τ.1 i : Site)) (fun l => (τ.2 l : Site × Fin 3)) then
              |bondCumulant J (fun i => (τ.1 i : Site)) fun l => (τ.2 l : Site × Fin 3)| else 0)
          ≤ C ^ (p + k + 1) * p.factorial * k.factorial * spinScale (cubeAverage criticalCorr) r ^ p
            * critWeight r ^ k * ((n : ℝ) / r) ^ (1 / 10 : ℝ) := by
  obtain ⟨c₀, CH, r₀, hc0, hc1, hCH, hnn, hcon⟩ := exists_cellContraction hin hodds hE h hS
  obtain ⟨Cg, hg⟩ := exists_scaleGrowth hin hE h
  have hCg := hg.one_le
  set CM : ℝ := 2 * (K + 1) / c₀ with hCM
  obtain ⟨C, hC, hmain⟩ := exists_tuple_bounds hg hCH (show 0 ≤ CM by positivity)
  set q : ℝ := 2 / c₀ with hq
  have hq1 : 1 ≤ q := by rw [hq, one_le_div hc0]; linarith
  set C' : ℝ := C * Cg * q with hC'
  have hC'1 : 1 ≤ C' := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hCg) hq1
  refine ⟨C', max (max r₀ ⌈c₀⁻¹⌉₊) 1, hC'1, le_max_right _ _, fun r hr J hJ p k => ?_⟩
  have hr0 : r₀ ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hr1 : 1 ≤ r := (le_max_right _ _).trans hr
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hrc : 1 ≤ c₀ * r := by
    have h1 : c₀⁻¹ ≤ r := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hr))
    calc (1 : ℝ) = c₀ * c₀⁻¹ := (mul_inv_cancel₀ hc0.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hc0.le
  -- the scale `N`
  set N : ℕ := Nat.log 2 ⌊c₀ * r⌋₊ with hN
  have hfl : ⌊c₀ * r⌋₊ ≠ 0 := (Nat.floor_pos.mpr hrc).ne'
  have hN1 : ((2 ^ N : ℕ) : ℝ) ≤ c₀ * r :=
    (by exact_mod_cast Nat.pow_log_le_self 2 hfl : ((2 ^ N : ℕ) : ℝ) ≤ ⌊c₀ * r⌋₊).trans
      (Nat.floor_le (by positivity))
  have hN2 : c₀ * r ≤ 2 * 2 ^ N := by
    have h1 : ⌊c₀ * r⌋₊ + 1 ≤ 2 ^ (N + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    have h2 : ((⌊c₀ * r⌋₊ : ℝ) + 1) ≤ 2 ^ (N + 1) := by exact_mod_cast h1
    have h3 := (Nat.lt_floor_add_one (c₀ * r)).le
    rw [pow_succ] at h2
    linarith
  have hNr : 2 ^ N ≤ r := by
    have : ((2 ^ N : ℕ) : ℝ) ≤ r := hN1.trans (mul_le_of_le_one_left hrpos.le hc1.le)
    exact_mod_cast this
  have hP0 : (0 : ℝ) < 2 ^ N := by positivity
  have htop : ((2 ^ (N - 1) : ℕ) : ℝ) ≤ c₀ * r :=
    (by exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.sub_le N 1) :
      ((2 ^ (N - 1) : ℕ) : ℝ) ≤ ((2 ^ N : ℕ) : ℝ)).trans hN1
  have hM : ((K * r : ℕ) : ℝ) + 1 ≤ CM * 2 ^ N := by
    have h1 : (r : ℝ) ≤ q * 2 ^ N := by
      rw [hq, div_mul_eq_mul_div, le_div_iff₀ hc0]; linarith
    have h2 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    calc ((K * r : ℕ) : ℝ) + 1 ≤ (K + 1) * r := by push_cast; linarith
      _ ≤ (K + 1) * (q * 2 ^ N) := by gcongr
      _ = _ := by rw [hCM, hq]; ring
  have hJ0 : IsCoupling 0 criticalCoupling J := hJ.mono (hnn r hr0) le_rfl
  set box : Finset Site := cube (K * r + 2 ^ (N + 1)) with hbox
  obtain ⟨hstar, hclose⟩ := hmain N (K * r) box (stateWeight J box) (cellWeight_stateWeight hJ0 box)
    subset_rfl (hcon r hr0 J hJ box _ htop) hM p k
  have hsub : cube (K * r) ⊆ box := cube_mono (Nat.le_add_right _ _)
  simp only [absCumulant_stateWeight J hsub] at hstar hclose
  -- the scales at `2 ^ N` and at `r`
  have hV0 := hg.spin_pos (Nat.one_le_two_pow (n := N))
  have hW0 := hg.bond_pos (Nat.one_le_two_pow (n := N))
  have hV := hg.spin_mono (Nat.one_le_two_pow (n := N)) hNr
  have hW := hg.bond_mono (Nat.one_le_two_pow (n := N)) hNr
  have hVr := hg.spin_pos hr1
  have hWr : 0 < critWeight r := hg.bond_pos hr1
  set V := spinScale (cubeAverage criticalCorr) r with hVdef
  have hbase : C ^ (p + k + 1) * p.factorial * k.factorial * spinScale (cubeAverage criticalCorr) (2 ^ N) ^ p
      * bondScale (fun n => critNorm n) (2 ^ N) ^ k
        ≤ (C * Cg) ^ (p + k + 1) * p.factorial * k.factorial * V ^ p * critWeight r ^ k := by
    have hC0 : 0 ≤ C := by linarith
    calc _ ≤ C ^ (p + k + 1) * p.factorial * k.factorial * (Cg * V) ^ p * (Cg * critWeight r) ^ k := by
          gcongr
          exact hW
      _ = C ^ (p + k + 1) * Cg ^ (p + k) * (p.factorial * k.factorial * V ^ p * critWeight r ^ k) := by ring
      _ ≤ C ^ (p + k + 1) * Cg ^ (p + k + 1) * (p.factorial * k.factorial * V ^ p * critWeight r ^ k) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hCg (Nat.le_succ _)) (by positivity)) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hlift : ∀ y : ℝ, 1 ≤ y → y ≤ q →
      (C * Cg) ^ (p + k + 1) * p.factorial * k.factorial * V ^ p * critWeight r ^ k * y
        ≤ C' ^ (p + k + 1) * p.factorial * k.factorial * V ^ p * critWeight r ^ k := by
    intro y hy hyq
    have hC0 : 0 ≤ C := by linarith
    have h1 : y ≤ q ^ (p + k + 1) := hyq.trans (le_self_pow₀ hq1 (by omega))
    calc _ = (C * Cg) ^ (p + k + 1) * y * (p.factorial * k.factorial * V ^ p * critWeight r ^ k) := by ring
      _ ≤ (C * Cg) ^ (p + k + 1) * q ^ (p + k + 1)
            * (p.factorial * k.factorial * V ^ p * critWeight r ^ k) := by gcongr
      _ = _ := by rw [hC', mul_pow (C * Cg) q]; ring
  refine ⟨?_, fun n hn => ?_⟩
  · refine (hstar.trans hbase).trans ?_
    have := hlift 1 le_rfl hq1
    rwa [mul_one] at this
  · refine (hclose n hn).trans ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hratio : ((n : ℝ) / 2 ^ N) ^ (1 / 10 : ℝ) ≤ q ^ (1 / 10 : ℝ) * ((n : ℝ) / r) ^ (1 / 10 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      rw [div_le_iff₀ hP0, hq]
      have h1 : (r : ℝ) ≤ 2 / c₀ * 2 ^ N := by rw [div_mul_eq_mul_div, le_div_iff₀ hc0]; linarith
      calc (n : ℝ) = n / r * r := (div_mul_cancel₀ _ hrpos.ne').symm
        _ ≤ n / r * (2 / c₀ * 2 ^ N) := by gcongr
        _ = _ := by ring
    have hq10 : 1 ≤ q ^ (1 / 10 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
    have hq11 : q ^ (1 / 10 : ℝ) ≤ q := by
      conv_rhs => rw [← Real.rpow_one q]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
    have hx0 : 0 ≤ ((n : ℝ) / r) ^ (1 / 10 : ℝ) := by positivity
    calc _ ≤ (C * Cg) ^ (p + k + 1) * p.factorial * k.factorial * V ^ p * critWeight r ^ k
            * (q ^ (1 / 10 : ℝ) * ((n : ℝ) / r) ^ (1 / 10 : ℝ)) := by
          have hC0 : 0 ≤ C * Cg := by positivity
          exact mul_le_mul hbase hratio (by positivity) (by positivity)
      _ = (C * Cg) ^ (p + k + 1) * p.factorial * k.factorial * V ^ p * critWeight r ^ k * q ^ (1 / 10 : ℝ)
            * ((n : ℝ) / r) ^ (1 / 10 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hlift _ hq10 hq11) hx0

end IsingMag
