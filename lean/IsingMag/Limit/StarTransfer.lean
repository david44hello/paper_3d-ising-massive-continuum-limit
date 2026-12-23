-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Averages
public import IsingMag.Limit.BondCumulants

/-!
# The sums of cumulants at a real scale

The bound (star) and the collision bound for the boxes of a real radius `r`, in the units `s_r` of the spins
and `V(r)` of the bonds.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E : ℝ} {k p : ℕ} {b c C : ℝ} {φ : CTest} {D : ℝ → ℝ}

/-- The bonds at the sites of the box of radius `K r`. -/
noncomputable def bondBox (K r : ℝ) : Finset (Site × Fin 3) := smearBox K r ×ˢ Finset.univ

/-- The tuples with entries in a finite set. -/
abbrev tuples {α : Type*} [DecidableEq α] (k : ℕ) (S : Finset α) : Finset (Fin k → α) := Fintype.piFinset fun _ => S

theorem sum_tuples {α : Type*} [DecidableEq α] (S : Finset α) (F : (Fin k → α) → ℝ) :
    ∑ e ∈ tuples k S, F e = ∑ τ : Fin k → S, F fun j => (τ j : α) := by
  refine Finset.sum_bij' (fun e he j => ⟨e j, Fintype.mem_piFinset.mp he j⟩) (fun τ _ j => (τ j : α)) ?_ ?_ ?_ ?_ ?_
  · intro e _
    exact Finset.mem_univ _
  · intro τ _
    exact Fintype.mem_piFinset.mpr fun j => (τ j).2
  · intro e _
    rfl
  · intro τ _
    rfl
  · intro e _
    rfl

theorem tuples_mono {α : Type*} [DecidableEq α] {S T : Finset α} (h : S ⊆ T) : tuples k S ⊆ tuples k T :=
  Fintype.piFinset_subset _ _ fun _ => h

theorem smearBox_subset {K r : ℝ} {m n : ℕ} (hr : 0 ≤ r) (hm : r ≤ m) (hK : |K| ≤ n) :
    smearBox K r ⊆ cube (n * m) := by
  refine cube_mono (Nat.ceil_le.mpr ?_)
  push_cast
  calc K * r ≤ |K| * r := mul_le_mul_of_nonneg_right (le_abs_self K) hr
    _ ≤ n * m := mul_le_mul hK hm hr (Nat.cast_nonneg n)

theorem bondBox_subset {K r : ℝ} {m n : ℕ} (hr : 0 ≤ r) (hm : r ≤ m) (hm1 : 1 ≤ m) (hK : |K| + 2 ≤ n) :
    bondBox K r ⊆ boxBonds (n * m) := by
  intro e he
  have h1 : e.1 ∈ smearBox K r := (Finset.mem_product.mp he).1
  have hceil : ⌈K * r⌉₊ + 1 ≤ n * m := by
    have h2 : (⌈K * r⌉₊ : ℝ) ≤ |K| * m + 1 := by
      have h3 : K * r ≤ |K| * m := by
        calc K * r ≤ |K| * r := mul_le_mul_of_nonneg_right (le_abs_self K) hr
          _ ≤ |K| * m := mul_le_mul_of_nonneg_left hm (abs_nonneg K)
      calc (⌈K * r⌉₊ : ℝ) ≤ (⌈|K| * m⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_mono h3
        _ ≤ |K| * m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have h4 : ((⌈K * r⌉₊ + 1 : ℕ) : ℝ) ≤ ((n * m : ℕ) : ℝ) := by
      push_cast
      nlinarith [abs_nonneg K]
    exact_mod_cast h4
  have h5 := mem_cube.mp h1
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_cube.mpr fun i => ?_, Finset.mem_univ _⟩,
    mem_cube.mpr fun i => ?_⟩
  · refine (h5 i).trans ?_
    exact_mod_cast (by omega : ⌈K * r⌉₊ ≤ n * m)
  · have h6 : |(Pi.single e.2 1 : Site) i| ≤ 1 := by
      by_cases hi : i = e.2
      · rw [hi, Pi.single_eq_same, abs_one]
      · rw [Pi.single_eq_of_ne hi, abs_zero]
        exact zero_le_one
    have h7 : |(e.1 + (Pi.single e.2 1 : Site)) i| ≤ |e.1 i| + |(Pi.single e.2 1 : Site) i| := abs_add_le _ _
    have h8 : ((⌈K * r⌉₊ + 1 : ℕ) : ℤ) ≤ ((n * m : ℕ) : ℤ) := by exact_mod_cast hceil
    have h9 := h5 i
    push_cast at h8 ⊢
    linarith

/-- The unit of a spin at the integer scale above `r` is at most a constant times `s_r`. -/
theorem exists_spinScale_le (hin : CriticalInputs Δ) : ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ᶠ r : ℝ in atTop,
    spinScale (cubeAverage criticalCorr) ⌈r⌉₊ ≤ Cs * criticalScale r := by
  obtain ⟨ε, K, hA⟩ := exists_avgBounds criticalCoupling_nonneg hin.pair hin.ratio
  obtain ⟨c₀, hc₀, hlow⟩ := hA.exists_le_blockScale_sq criticalCoupling_nonneg
  have hratio := tendsto_criticalScale_ratio hin (tendsto_id (α := ℝ) (x := atTop)) one_pos
    (ρ := fun r : ℝ => (⌈r⌉₊ : ℝ)) (tendsto_nat_ceil_div_atTop (R := ℝ))
  rw [Real.one_rpow] at hratio
  refine ⟨max 1 (2 / √c₀), le_max_left _ _, ?_⟩
  filter_upwards [hratio.eventually_lt_const (show (1 : ℝ) < 2 by norm_num), eventually_ge_atTop 1] with r h1 hr
  have hsr := criticalScale_pos hr
  have hm : (1 : ℝ) ≤ (⌈r⌉₊ : ℝ) := hr.trans (Nat.le_ceil r)
  have h2 := hlow _ hm
  rw [Nat.floor_natCast] at h2
  have h3 : criticalScale (⌈r⌉₊ : ℝ) ≤ 2 * criticalScale r := ((div_lt_iff₀ hsr).mp h1).le
  have hs0 := (criticalScale_pos hm).le
  have hsq : 0 < √c₀ := Real.sqrt_pos.mpr hc₀
  have hA0 : 0 ≤ cubeAverage criticalCorr ⌈r⌉₊ := (avg_pos criticalCoupling_nonneg (by exact_mod_cast hm)).le
  have h4 : spinScale (cubeAverage criticalCorr) ⌈r⌉₊ ≤ 2 / √c₀ * criticalScale r := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h5 : spinScale (cubeAverage criticalCorr) ⌈r⌉₊ ^ 2 = (⌈r⌉₊ : ℝ) ^ 6 * cubeAverage criticalCorr ⌈r⌉₊ := by
      rw [spinScale, mul_pow, Real.sq_sqrt hA0]
      ring
    have h6 : (2 / √c₀ * criticalScale r) ^ 2 = (2 * criticalScale r) ^ 2 / c₀ := by
      rw [mul_pow, div_pow, Real.sq_sqrt hc₀.le]
      ring
    rw [h5, h6, le_div_iff₀ hc₀, mul_comm]
    exact h2.trans (pow_le_pow_left₀ hs0 h3 2)
  exact h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hsr.le)

/-- The unit of a bond at the integer scale above `r`. -/
theorem BondRule.exists_critWeight_le (h : BondRule b φ D c C) (hin : ThermalInputs Δ E) :
    ∃ Cw : ℝ, 1 ≤ Cw ∧ ∀ᶠ r : ℝ in atTop, 0 < bondUnit D r ∧ critWeight (⌈r⌉₊ : ℝ) ≤ Cw * bondUnit D r := by
  obtain ⟨θ, -, hθ⟩ := h.exists_unit_power hin
  have h1 := (hθ (l := (atTop : Filter ℝ)) (R := fun r => r) (ρ := fun r : ℝ => (⌈r⌉₊ : ℝ)) one_pos tendsto_id
    (tendsto_nat_ceil_div_atTop (R := ℝ))).1
  rw [Real.one_rpow] at h1
  have hc := h.low
  have hceil : Tendsto (fun r : ℝ => (⌈r⌉₊ : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp tendsto_nat_ceil_atTop
  refine ⟨max 1 (2 / c), le_max_left _ _, ?_⟩
  filter_upwards [h1.eventually_lt_const (show (1 : ℝ) < 2 by norm_num), h.unit_compare, hceil.eventually h.unit_compare]
    with r h2 h3 h4
  refine ⟨h3.1, ?_⟩
  have h5 : bondUnit D (⌈r⌉₊ : ℝ) ≤ 2 * bondUnit D r := ((div_lt_iff₀ h3.1).mp h2).le
  calc critWeight (⌈r⌉₊ : ℝ) ≤ 2 / c * bondUnit D r := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
        exact h4.2.1.trans h5
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) h3.1.le

open scoped Classical in
/-- **The bound (star) and the collision bound at a real scale.** -/
theorem BondRule.exists_star_transfer (h : BondRule b φ D c C) (hin : ThermalInputs Δ E) (p : ℕ) (K L : ℝ) {S : ℝ}
    (hS : 0 ≤ S) : ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ r : ℝ in atTop, 0 < bondUnit D r ∧
      ∀ J, IsCoupling (criticalCoupling - S / bondUnit D r) criticalCoupling J → ∀ k : ℕ,
        (criticalScale r)⁻¹ ^ p * ∑ X ∈ tuples p (smearBox L r), ∑ e ∈ tuples k (bondBox K r), |bondCumulant J X e|
          ≤ A ^ (k + 1) * k.factorial * bondUnit D r ^ k ∧
        ∀ η : ℝ, 0 < η → 1 ≤ η * r →
          (criticalScale r)⁻¹ ^ p * ∑ X ∈ tuples p (smearBox L r), ∑ e ∈ tuples k (bondBox K r),
              (if CloseSlots ⌈2 * η * r⌉₊ X e then |bondCumulant J X e| else 0)
            ≤ A ^ (k + 1) * k.factorial * bondUnit D r ^ k * η ^ (1 / 10 : ℝ) := by
  obtain ⟨δ₀, t₁, R₁, C₁, hrb⟩ := exists_responseBounds hin
  obtain ⟨Cs, hCs, hspin⟩ := exists_spinScale_le hin.critical
  obtain ⟨Cw, hCw, hbond⟩ := h.exists_critWeight_le hin
  obtain ⟨n, hn⟩ := exists_nat_ge (|K| + |L| + 2)
  obtain ⟨C₀, r₀, hC₀, hr₀, hstar⟩ := exists_star_bounds hin.critical hin.odds hin.bond hrb
    (show 0 ≤ S * Cw by positivity) n
  have hK0 := abs_nonneg K
  have hL0 := abs_nonneg L
  set A₁ : ℝ := 3 * (C₀ ^ (p + 1) * p.factorial * Cs ^ p) with hA₁
  have hp1 : (1 : ℝ) ≤ p.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr p.factorial_ne_zero
  have hB1 : 1 ≤ C₀ ^ (p + 1) * p.factorial * Cs ^ p :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC₀) hp1) (one_le_pow₀ hCs)
  have hA₁1 : 1 ≤ A₁ := by linarith
  have hA₂1 : 1 ≤ C₀ * Cw := one_le_mul_of_one_le_of_one_le hC₀ hCw
  refine ⟨A₁ * (C₀ * Cw), one_le_mul_of_one_le_of_one_le hA₁1 hA₂1, ?_⟩
  filter_upwards [hspin, hbond, eventually_ge_atTop 1, eventually_ge_atTop (r₀ : ℝ)] with r h1 h2 hr1 hr2
  obtain ⟨hV, hW⟩ := h2
  have hr0 : 0 < r := by linarith
  set m := ⌈r⌉₊ with hm
  have hrm : r ≤ m := Nat.le_ceil r
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := hr1.trans hrm
    exact_mod_cast this
  have hmr₀ : r₀ ≤ m := by exact_mod_cast hr2.trans hrm
  have hsr := criticalScale_pos hr1
  have hW0 : 0 < critWeight (m : ℝ) := critWeight_pos hrb (by exact_mod_cast hm1)
  have hsubX : tuples p (smearBox L r) ⊆ tuples p (cube (n * m)) :=
    tuples_mono (smearBox_subset hr0.le hrm (by linarith))
  refine ⟨hV, fun J hJ k => ?_⟩
  have hsube : tuples k (bondBox K r) ⊆ tuples k (boxBonds (n * m)) :=
    tuples_mono (bondBox_subset hr0.le hrm hm1 (by linarith))
  have hJ' : IsCoupling (criticalCoupling - S * Cw / critWeight (m : ℝ)) criticalCoupling J := by
    refine hJ.mono ?_ le_rfl
    refine sub_le_sub_left ?_ _
    rw [div_le_div_iff₀ hV hW0]
    calc S * critWeight (m : ℝ) ≤ S * (Cw * bondUnit D r) := mul_le_mul_of_nonneg_left hW hS
      _ = _ := by ring
  obtain ⟨hs1, hs2⟩ := hstar m hmr₀ J hJ' p k
  -- the sums over the smaller boxes
  have hsum : ∀ F : (Fin p → Site) → (Fin k → Site × Fin 3) → ℝ, (∀ X e, 0 ≤ F X e) →
      ∑ X ∈ tuples p (smearBox L r), ∑ e ∈ tuples k (bondBox K r), F X e
        ≤ ∑ τ : (Fin p → cube (n * m)) × (Fin k → boxBonds (n * m)),
          F (fun i => (τ.1 i : Site)) fun l => (τ.2 l : Site × Fin 3) := by
    intro F hF
    calc _ ≤ ∑ X ∈ tuples p (cube (n * m)), ∑ e ∈ tuples k (boxBonds (n * m)), F X e := by
          refine (Finset.sum_le_sum fun X _ => Finset.sum_le_sum_of_subset_of_nonneg hsube fun e _ _ => hF X e).trans ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg hsubX fun X _ _ => Finset.sum_nonneg fun e _ => hF X e
      _ = _ := by
          rw [Fintype.sum_prod_type, sum_tuples (cube (n * m)) fun X => ∑ e ∈ tuples k (boxBonds (n * m)), F X e]
          exact Finset.sum_congr rfl fun τ _ => sum_tuples (boxBonds (n * m)) (F fun j => (τ j : Site))
  -- the constants
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hvs : 0 ≤ spinScale (cubeAverage criticalCorr) m :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hconst : (criticalScale r)⁻¹ ^ p * (C₀ ^ (p + k + 1) * p.factorial * k.factorial
      * spinScale (cubeAverage criticalCorr) m ^ p * critWeight (m : ℝ) ^ k)
      ≤ A₁ / 3 * (C₀ * Cw) ^ k * k.factorial * bondUnit D r ^ k := by
    calc _ ≤ (criticalScale r)⁻¹ ^ p * (C₀ ^ (p + k + 1) * p.factorial * k.factorial
          * (Cs * criticalScale r) ^ p * (Cw * bondUnit D r) ^ k) := by gcongr
      _ = ((criticalScale r)⁻¹ * criticalScale r) ^ p * (C₀ ^ (p + 1) * p.factorial * Cs ^ p) * (C₀ * Cw) ^ k
          * k.factorial * bondUnit D r ^ k := by
          rw [show p + k + 1 = (p + 1) + k by ring, pow_add C₀ (p + 1) k]
          ring
      _ = _ := by rw [inv_mul_cancel₀ hsr.ne', one_pow, one_mul, hA₁]; ring
  have hgrow : A₁ * (C₀ * Cw) ^ k ≤ (A₁ * (C₀ * Cw)) ^ (k + 1) := by
    rw [mul_pow A₁ (C₀ * Cw) (k + 1)]
    exact mul_le_mul (le_self_pow₀ hA₁1 (by omega)) (pow_le_pow_right₀ hA₂1 (by omega)) (by positivity) (by positivity)
  have hinv : 0 ≤ (criticalScale r)⁻¹ ^ p := by positivity
  constructor
  · calc _ ≤ (criticalScale r)⁻¹ ^ p * (C₀ ^ (p + k + 1) * p.factorial * k.factorial
          * spinScale (cubeAverage criticalCorr) m ^ p * critWeight (m : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left ((hsum _ fun X e => abs_nonneg _).trans hs1) hinv
      _ ≤ A₁ / 3 * (C₀ * Cw) ^ k * k.factorial * bondUnit D r ^ k := hconst
      _ ≤ A₁ * (C₀ * Cw) ^ k * k.factorial * bondUnit D r ^ k := by gcongr; linarith
      _ ≤ _ := by gcongr
  · intro η hη hηr
    have hn1 : 1 ≤ ⌈2 * η * r⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hq : ((⌈2 * η * r⌉₊ : ℝ) / m) ^ (1 / 10 : ℝ) ≤ 3 * η ^ (1 / 10 : ℝ) := by
      have h3 : (⌈2 * η * r⌉₊ : ℝ) / m ≤ 3 * η := by
        rw [div_le_iff₀ hm0]
        have h4 := (Nat.ceil_lt_add_one (show 0 ≤ 2 * η * r by positivity)).le
        have h5 : 3 * η * r ≤ 3 * η * m := by gcongr
        linarith
      calc _ ≤ (3 * η) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
        _ = 3 ^ (1 / 10 : ℝ) * η ^ (1 / 10 : ℝ) := Real.mul_rpow (by norm_num) hη.le
        _ ≤ 3 * η ^ (1 / 10 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hη.le _)
            calc (3 : ℝ) ^ (1 / 10 : ℝ) ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 3 := Real.rpow_one 3
    have h6 := hs2 _ hn1
    have hη' : 0 ≤ η ^ (1 / 10 : ℝ) := Real.rpow_nonneg hη.le _
    calc _ ≤ (criticalScale r)⁻¹ ^ p * (C₀ ^ (p + k + 1) * p.factorial * k.factorial
          * spinScale (cubeAverage criticalCorr) m ^ p * critWeight (m : ℝ) ^ k
          * ((⌈2 * η * r⌉₊ : ℝ) / m) ^ (1 / 10 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ((hsum _ fun X e => ?_).trans h6) hinv
          split_ifs
          · exact abs_nonneg _
          · exact le_rfl
      _ = (criticalScale r)⁻¹ ^ p * (C₀ ^ (p + k + 1) * p.factorial * k.factorial
          * spinScale (cubeAverage criticalCorr) m ^ p * critWeight (m : ℝ) ^ k)
          * ((⌈2 * η * r⌉₊ : ℝ) / m) ^ (1 / 10 : ℝ) := by ring
      _ ≤ A₁ / 3 * (C₀ * Cw) ^ k * k.factorial * bondUnit D r ^ k * (3 * η ^ (1 / 10 : ℝ)) := by gcongr
      _ = A₁ * (C₀ * Cw) ^ k * k.factorial * bondUnit D r ^ k * η ^ (1 / 10 : ℝ) := by ring
      _ ≤ _ := by gcongr

/-! ### Cumulants of smears -/

theorem isLocal_spinProd {p : ℕ} (X : Fin p → Site) : IsLocal fun σ : Site → Bool => ∏ i, spin (σ (X i)) := by
  refine isLocal_of_dependsOn (A := Finset.univ.image X) fun σ τ h => Finset.prod_congr rfl fun i _ => ?_
  rw [h (X i) (Finset.mem_coe.mpr (Finset.mem_image_of_mem X (Finset.mem_univ i)))]

theorem smearAt_eq_box {r L : ℝ} (hr : 0 < r) {f : CTest} (hf0 : ∀ x, L < ‖x‖ → f.1 x = 0) (σ : Site → Bool) :
    smearAt r 0 f.1 σ = (criticalScale r)⁻¹ * ∑ y ∈ smearBox L r, f.1 (scaled r y) * spin (σ y) := by
  rw [smearAt, tsum_eq_sum (s := smearBox L r) fun y hy => ?_]
  · simp only [sub_zero]
  · rw [sub_zero, hf0, zero_mul]
    by_contra hh
    exact hy (mem_smearBox hr (not_lt.mp hh))

/-- The joint cumulant of a product of smears and bonds is a sum of cumulants of spins and bonds. -/
theorem jointCumulant_smears (J : Site → Site → ℝ) {r L : ℝ} (hr : 0 < r) (f : Fin p → CTest)
    (hf0 : ∀ i x, L < ‖x‖ → (f i).1 x = 0) (e : Fin k → Site × Fin 3) :
    jointCumulant (couplingState J : Measure (Site → Bool))
        (Fin.cons (fun σ => ∏ i, smearAt r 0 (f i).1 σ) fun j => bondSpin (e j).1 (bondEnd (e j)) :
          Fin (k + 1) → (Site → Bool) → ℝ)
      = (criticalScale r)⁻¹ ^ p * ∑ X ∈ tuples p (smearBox L r),
        (∏ i, (f i).1 (scaled r (X i))) * bondCumulant J X e := by
  have h1 : (fun σ => ∏ i, smearAt r 0 (f i).1 σ) = fun σ => ∑ X ∈ tuples p (smearBox L r),
      ((criticalScale r)⁻¹ ^ p * ∏ i, (f i).1 (scaled r (X i))) * ∏ i, spin (σ (X i)) := by
    funext σ
    have h2 : ∀ i, smearAt r 0 (f i).1 σ = (criticalScale r)⁻¹ * ∑ y ∈ smearBox L r, (f i).1 (scaled r y) * spin (σ y) :=
      fun i => smearAt_eq_box hr (hf0 i) σ
    simp only [h2]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_univ_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun X _ => by rw [Finset.prod_mul_distrib]; ring
  rw [h1, jointCumulant_cons_sum, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun X _ => by rw [bondCumulant, bondVariable]; ring
  · intro X _ B
    exact ((isLocal_spinProd X).mul' (isLocal_prod_family B fun j => isLocal_bondSpin _ _)).integrable _

end IsingMag
