-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PairingBound
public import IsingMag.Lattice.PairingSum
public import IsingMag.Lattice.Symmetry
public import IsingMag.Lattice.UniformMixing
public import IsingMag.Lattice.PairEstimates

/-!
# Uniform bounds for the moments of the spins at the magnetic scale

The moment `b_R^k E_h[∏ σ_{z i}]` at the field `h = t / s_R`, `0 ≤ t ≤ t₁`, is at most `C^k` times the
sum over all partial pairings of the `k` indices of the products of the weights
`w_R(z i - z j) = 1 + ((|z i - z j| + 1) / R)^(-3/2)` over the pairs.  The constant `C` does not depend
on `R`, `t`, `k` or the sites.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### The pairing bound in infinite volume -/

section State

variable {β : ℝ}

/-- The moment of the spins at the sites `z i`, `i ∈ I`, in the infinite-volume state. -/
noncomputable def listMoment (β : ℝ) (g : Site → ℝ) (z : ι → Site) (I : Finset ι) : ℝ :=
  ∫ σ, ∏ i ∈ I, spin (σ (z i)) ∂(fieldState β g : Measure (Site → Bool))

omit [Fintype ι] [LinearOrder ι] in
theorem continuous_prod_spin (z : ι → Site) (I : Finset ι) :
    Continuous fun σ : Site → Bool => ∏ i ∈ I, spin (σ (z i)) :=
  continuous_finset_prod _ fun i _ => continuous_spin_apply (z i)

omit [LinearOrder ι] in
theorem eventually_forall_mem_cube (z : ι → Site) : ∀ᶠ n : ℕ in atTop, ∀ i, z i ∈ cube n := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨N, hN⟩ := exists_cube fun _ : Fin 1 => z i
  exact eventually_atTop.mpr ⟨N, fun n hn => hN n hn 0⟩

omit [Fintype ι] [LinearOrder ι] in
/-- A moment in a box that contains all sites is a mean of the finite model. -/
theorem boxExpect_prod_spin (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (z : ι → Site)
    (hz : ∀ i, z i ∈ Λ) (I : Finset ι) :
    boxExpect β Λ g (fun σ => ∏ i ∈ I, spin (σ (z i)))
      = gibbsMean (fun u v : Λ => coupling β u v) (fun u : Λ => g u)
          (spinList (fun i => (⟨z i, hz i⟩ : Λ)) I) := by
  rw [boxExpect]
  congr 1
  funext σ
  rw [spinList]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [extend, dif_pos (hz i)]

theorem coupling_nonneg' (hβ : 0 ≤ β) (u v : Site) : 0 ≤ coupling β u v := by
  rw [coupling]; split_ifs <;> [exact hβ; exact le_rfl]

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

theorem listMoment_nonneg {g : Site → ℝ} (hg : ∀ x, 0 ≤ g x) (z : ι → Site) (I : Finset ι) :
    0 ≤ listMoment β g z I := by
  refine ge_of_tendsto (tendsto_boxExpect_cube hβ hplus g (continuous_prod_spin z I)) ?_
  filter_upwards [eventually_forall_mem_cube z] with n hn
  rw [boxExpect_prod_spin β _ g z hn]
  exact gibbsMean_spinList_nonneg (fun u v : cube n => coupling β u v)
    (fun u v => coupling_nonneg' hβ u v) (fun u : cube n => g u) (fun u => hg u)
    (fun i => (⟨z i, hn i⟩ : cube n)) I

/-- **The pairing bound in infinite volume**, in a nonnegative field. -/
theorem listMoment_pairing {g : Site → ℝ} (hg : ∀ x, 0 ≤ g x) (z : ι → Site) (I : Finset ι)
    {i : ι} (hi : i ∈ I) :
    listMoment β g z I
      ≤ stateExpect β g (fun σ => spin (σ (z i))) * listMoment β g z (I.erase i)
        + ∑ k ∈ I.erase i, stateExpect β g (fun σ => spin (σ (z i)) * spin (σ (z k)))
            * listMoment β g z ((I.erase i).erase k) := by
  have hlim : ∀ J : Finset ι, Tendsto
      (fun n => boxExpect β (cube n) g fun σ => ∏ j ∈ J, spin (σ (z j))) atTop
        (𝓝 (listMoment β g z J)) := fun J =>
    tendsto_boxExpect_cube hβ hplus g (continuous_prod_spin z J)
  have hone : Tendsto (fun n => boxExpect β (cube n) g fun σ => spin (σ (z i))) atTop
      (𝓝 (stateExpect β g fun σ => spin (σ (z i)))) :=
    tendsto_boxExpect_cube hβ hplus g (continuous_spin_apply _)
  have htwo : ∀ k, Tendsto (fun n => boxExpect β (cube n) g fun σ =>
      spin (σ (z i)) * spin (σ (z k))) atTop
        (𝓝 (stateExpect β g fun σ => spin (σ (z i)) * spin (σ (z k)))) := fun k =>
    tendsto_boxExpect_cube hβ hplus g
      ((continuous_spin_apply _).mul (continuous_spin_apply _))
  refine le_of_tendsto_of_tendsto (hlim I) ((hone.mul (hlim _)).add
    (tendsto_finset_sum _ fun k _ => (htwo k).mul (hlim _))) ?_
  filter_upwards [eventually_forall_mem_cube z] with n hn
  have h := gibbsMean_pairing (fun u v : cube n => coupling β u v)
    (fun u v => coupling_nonneg' hβ u v) (fun u : cube n => g u) (fun u => hg u)
    (fun i => (⟨z i, hn i⟩ : cube n)) I hi
  have h1 : boxExpect β (cube n) g (fun σ => spin (σ (z i)))
      = gibbsMean (fun u v : cube n => coupling β u v) (fun u : cube n => g u)
          (fun σ => spin (σ ⟨z i, hn i⟩)) := by
    rw [boxExpect]; congr 1; funext σ; rw [extend, dif_pos (hn i)]
  have h2 : ∀ k, boxExpect β (cube n) g (fun σ => spin (σ (z i)) * spin (σ (z k)))
      = gibbsMean (fun u v : cube n => coupling β u v) (fun u : cube n => g u)
          (fun σ => spin (σ ⟨z i, hn i⟩) * spin (σ ⟨z k, hn k⟩)) := fun k => by
    rw [boxExpect]; congr 1; funext σ; rw [extend, extend, dif_pos (hn i), dif_pos (hn k)]
  simp only [boxExpect_prod_spin β _ g z hn, h1, h2]
  exact h

/-- A function `S` of finite sets with `S ∅ = 1` that satisfies the pairing inequality is at most the sum
over the partial pairings, with the means of the pairs and of the single spins, all multiplied with
powers of `b`. -/
theorem scaled_le_pairingSum {g : Site → ℝ} (hg : ∀ x, 0 ≤ g x) {b : ℝ} (hb : 0 ≤ b)
    (z : ι → Site) (S : Finset ι → ℝ) (h0 : S ∅ = 1)
    (hstep : ∀ J : Finset ι, ∀ i ∈ J, S J ≤ stateExpect β g (fun σ => spin (σ (z i))) * S (J.erase i)
        + ∑ k ∈ J.erase i, stateExpect β g (fun σ => spin (σ (z i)) * spin (σ (z k)))
            * S ((J.erase i).erase k)) (I : Finset ι) :
    b ^ I.card * S I
      ≤ pairingSum (fun j k => b ^ 2 * stateExpect β g (fun σ => spin (σ (z j)) * spin (σ (z k))))
          (fun j => b * stateExpect β g fun σ => spin (σ (z j))) I := by
  have hsingle : ∀ j, 0 ≤ stateExpect β g fun σ => spin (σ (z j)) := fun j => by
    have h := listMoment_nonneg hβ hplus hg z {j}
    simpa only [listMoment, Finset.prod_singleton, stateExpect] using h
  have hpair : ∀ j k, 0 ≤ stateExpect β g fun σ => spin (σ (z j)) * spin (σ (z k)) := fun j k => by
    have h := listMoment_nonneg hβ hplus hg (fun i : Fin 2 => ![z j, z k] i) Finset.univ
    simpa only [listMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      stateExpect] using h
  refine le_pairingSum (fun j k => mul_nonneg (sq_nonneg b) (hpair j k))
    (fun j => mul_nonneg hb (hsingle j)) (fun j k => ?_)
    (fun J => b ^ J.card * S J) ?_ (fun J i hi => ?_) I
  · congr 2
    funext σ
    exact mul_comm _ _
  · simp [h0]
  · have h := mul_le_mul_of_nonneg_left (hstep J i hi) (pow_nonneg hb J.card)
    refine h.trans (le_of_eq ?_)
    have hc : J.card = (J.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
    rw [mul_add, Finset.mul_sum]
    congr 1
    · rw [hc, pow_succ]; ring
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hc' : (J.erase i).card = ((J.erase i).erase k).card + 1 :=
        (Finset.card_erase_add_one hk).symm
      rw [hc, hc', pow_succ, pow_succ]; ring

omit hβ hplus in
/-- The product over the blocks of `c` of the moments of the spins of one block. -/
noncomputable def blockMoment {κ : Type*} [Fintype κ] [DecidableEq κ] (β : ℝ) (g : Site → ℝ)
    (z : ι → Site) (c : ι → κ) (I : Finset ι) : ℝ :=
  ∏ k, listMoment β g z (I.filter fun i => c i = k)

theorem blockMoment_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ] {g : Site → ℝ}
    (hg : ∀ x, 0 ≤ g x) (z : ι → Site) (c : ι → κ) (I : Finset ι) : 0 ≤ blockMoment β g z c I :=
  Finset.prod_nonneg fun _ _ => listMoment_nonneg hβ hplus hg z _

/-- The pairing inequality for products over blocks: only the block of `i` changes, and the terms with
partners in other blocks are nonnegative. -/
theorem blockMoment_pairing {κ : Type*} [Fintype κ] [DecidableEq κ] {g : Site → ℝ}
    (hg : ∀ x, 0 ≤ g x) (z : ι → Site) (c : ι → κ) (I : Finset ι) {i : ι} (hi : i ∈ I) :
    blockMoment β g z c I
      ≤ stateExpect β g (fun σ => spin (σ (z i))) * blockMoment β g z c (I.erase i)
        + ∑ k ∈ I.erase i, stateExpect β g (fun σ => spin (σ (z i)) * spin (σ (z k)))
            * blockMoment β g z c ((I.erase i).erase k) := by
  set F := I.filter fun j => c j = c i with hF
  set Q := ∏ k ∈ Finset.univ.erase (c i), listMoment β g z (I.filter fun j => c j = k) with hQ
  have hQ0 : 0 ≤ Q := Finset.prod_nonneg fun _ _ => listMoment_nonneg hβ hplus hg z _
  have hsplit : ∀ J : Finset ι, blockMoment β g z c J
      = listMoment β g z (J.filter fun j => c j = c i)
        * ∏ k ∈ Finset.univ.erase (c i), listMoment β g z (J.filter fun j => c j = k) := fun J =>
    (Finset.mul_prod_erase _ _ (Finset.mem_univ (c i))).symm
  -- removing members of the block of `i` changes only this block
  have hblock : ∀ J ⊆ I, (∀ j ∈ I, c j ≠ c i → j ∈ J) →
      blockMoment β g z c J = listMoment β g z (J.filter fun j => c j = c i) * Q := by
    intro J hJ hrest
    rw [hsplit]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    congr 1
    ext j
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => ⟨hJ h.1, h.2⟩
    · exact fun h => ⟨hrest j h.1 (h.2 ▸ (Finset.mem_erase.mp hk).1), h.2⟩
  have hiF : i ∈ F := Finset.mem_filter.mpr ⟨hi, rfl⟩
  have h1 : blockMoment β g z c (I.erase i) = listMoment β g z (F.erase i) * Q := by
    rw [hblock _ (Finset.erase_subset _ _)
      fun j hj hc => Finset.mem_erase.mpr ⟨fun h => hc (h ▸ rfl), hj⟩]
    congr 2
    ext j
    simp only [hF, Finset.mem_filter, Finset.mem_erase]
    tauto
  have h2 : ∀ k ∈ F.erase i, blockMoment β g z c ((I.erase i).erase k)
      = listMoment β g z ((F.erase i).erase k) * Q := by
    intro k hk
    have hck : c k = c i := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).2
    rw [hblock _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      fun j hj hc => Finset.mem_erase.mpr ⟨fun h => hc (h ▸ hck),
        Finset.mem_erase.mpr ⟨fun h => hc (h ▸ rfl), hj⟩⟩]
    congr 2
    ext j
    simp only [hF, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hpair : ∀ k, 0 ≤ stateExpect β g fun σ => spin (σ (z i)) * spin (σ (z k)) := fun k => by
    have h := listMoment_nonneg hβ hplus hg (fun j : Fin 2 => ![z i, z k] j) Finset.univ
    simpa only [listMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      stateExpect] using h
  have h3 : blockMoment β g z c I = listMoment β g z F * Q := hsplit I
  rw [h3, h1]
  refine (mul_le_mul_of_nonneg_right (listMoment_pairing hβ hplus hg z F hiF) hQ0).trans ?_
  rw [add_mul, mul_assoc, Finset.sum_mul]
  refine add_le_add le_rfl ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_))
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset_erase i (Finset.filter_subset _ I)) fun k _ _ =>
        mul_nonneg (hpair k) (blockMoment_nonneg hβ hplus hg z c _))
  rw [h2 k hk, mul_assoc]

end State

/-! ### The bound at the magnetic scale -/

/-- The weight `w_R(x) = 1 + ((|x| + 1) / R)^(-3/2)` of a pair of sites with difference `x`. -/
noncomputable def pairWeight (R : ℝ) (x : Site) : ℝ := 1 + ((‖x‖ + 1) / R) ^ (-(3 / 2) : ℝ)

theorem one_le_pairWeight {R : ℝ} (hR : 0 ≤ R) (x : Site) : 1 ≤ pairWeight R x :=
  le_add_of_nonneg_right (Real.rpow_nonneg (div_nonneg (by positivity) hR) _)

/-- The sum over the partial pairings of `I` of the products of the weights `w_R(z j - z k)` over the
pairs. -/
noncomputable def pairingWeight (R : ℝ) (z : ι → Site) (I : Finset ι) : ℝ :=
  pairingSum (fun j k => pairWeight R (z j - z k)) (fun _ => 1) I

theorem pairingSum_const_mul_le {P : ι → ι → ℝ} (hP : ∀ j k, 0 ≤ P j k) {C : ℝ} (hC : 1 ≤ C)
    (I : Finset ι) : pairingSum (fun j k => C * P j k) (fun _ => C) I
      ≤ C ^ I.card * pairingSum P (fun _ => 1) I := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  rw [pairingSum, pairingSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun π _ => ?_
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀
    (fun j _ => pairingFactor_nonneg (fun j k => mul_nonneg hC0 (hP j k)) (fun _ => hC0) π j)
    fun j _ => ?_
  rw [pairingFactor, pairingFactor]
  split_ifs <;> simp [hC]

variable {Δ : ℝ}

/-- `b_R² G(x)` is at most a constant times `w_R(x)`. -/
theorem exists_pair_le_weight (hin : CriticalInputs Δ) : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
    ∀ x : Site, bScale criticalScale R ^ 2 * criticalCorr 2 ![0, x] ≤ C * pairWeight R x := by
  have hβ := criticalCoupling_nonneg
  obtain ⟨hplus, ε, K, hA⟩ := hin.basic
  have hK := hA.K_pos hβ
  have hK1 := hA.one_le
  obtain ⟨c, hc, hscale⟩ := hA.exists_le_blockScale_sq hβ
  refine ⟨8 * K ^ 2 * (K * 4) / c, by positivity, fun R hR x => ?_⟩
  have hR0 : 0 < R := by linarith
  have hs : 0 < criticalScale R := blockScale_pos hβ hR
  set b := bScale criticalScale R with hb
  set L := ⌊R⌋₊ with hL
  have hL1 : 1 ≤ L := Nat.le_floor (by simpa using hR)
  have hLR : (L : ℝ) ≤ R := Nat.floor_le hR0.le
  -- the length of `x` is a natural number `n ≥ 1`
  obtain ⟨n, hn1, hn, hxn⟩ : ∃ n : ℕ, 1 ≤ n ∧ siteLength x = n ∧ ‖x‖ ≤ n := by
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨1, le_rfl, by simp [siteLength], by simp⟩
    · obtain ⟨n, h1, h2, h3⟩ := exists_siteLength_eq hx
      exact ⟨n, h1, h3, h2.le⟩
  have hw0 : 0 ≤ ((‖x‖ + 1) / R) ^ (-(3 / 2) : ℝ) :=
    Real.rpow_nonneg (div_nonneg (by positivity) hR0.le) _
  -- the average at the scale `min n L`
  have hr1 : 1 ≤ min n L := le_min hn1 hL1
  have h1 : criticalCorr 2 ![0, x] ≤ 8 * K ^ 2 * avg criticalCoupling (min n L) := by
    have h2 := hA.pair_le_ravg hβ hR x
    rw [hn] at h2
    have h3 : (1 : ℝ) ≤ min (n : ℝ) R := le_min (by exact_mod_cast hn1) hR
    have h4 := ravg_le_avg hβ h3
    have h5 : ⌊min (n : ℝ) R⌋₊ = min n L := by
      rcases le_total (n : ℝ) R with h | h
      · rw [min_eq_left h, Nat.floor_natCast, min_eq_left (Nat.le_floor h)]
      · rw [min_eq_right h, min_eq_right (by exact_mod_cast hLR.trans h)]
    rw [h5] at h4
    exact h2.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have hgrow := hA.growth (min n L) L hr1 (min_le_right _ _)
  have hratio : ((L : ℝ) / (min n L : ℕ)) ^ (3 / 2 : ℝ) ≤ 4 * pairWeight R x := by
    have hw1 := one_le_pairWeight hR0.le x
    rcases le_total L n with h | h
    · rw [min_eq_right h, div_self (by positivity), Real.one_rpow]
      linarith
    · rw [min_eq_left h]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have h6 : (L : ℝ) / n ≤ 2 * ((‖x‖ + 1) / R)⁻¹ := by
        rw [inv_div, mul_div_assoc', div_le_div_iff₀ hn0 (by positivity)]
        have h7 : ‖x‖ + 1 ≤ 2 * n := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          linarith
        calc (L : ℝ) * (‖x‖ + 1) ≤ R * (2 * n) :=
              mul_le_mul hLR h7 (by positivity) hR0.le
          _ = 2 * R * n := by ring
      have h8 : ((‖x‖ + 1) / R)⁻¹ ^ (3 / 2 : ℝ) = ((‖x‖ + 1) / R) ^ (-(3 / 2) : ℝ) := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      have h9 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
        calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := by norm_num
      calc ((L : ℝ) / n) ^ (3 / 2 : ℝ) ≤ (2 * ((‖x‖ + 1) / R)⁻¹) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h6 (by norm_num)
        _ = 2 ^ (3 / 2 : ℝ) * ((‖x‖ + 1) / R) ^ (-(3 / 2) : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), h8]
        _ ≤ 4 * pairWeight R x := by
            rw [pairWeight]
            nlinarith [mul_le_mul_of_nonneg_right h9 hw0]
  -- `b² A_L` is bounded
  have hbL : b ^ 2 * avg criticalCoupling L ≤ 1 / c := by
    have h2 := hscale R hR
    change c * (R ^ 6 * avg criticalCoupling L) ≤ criticalScale R ^ 2 at h2
    rw [hb, bScale, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hc]
    nlinarith [h2]
  have hL0 : 0 < avg criticalCoupling L := avg_pos hβ hL1
  calc b ^ 2 * criticalCorr 2 ![0, x]
      ≤ b ^ 2 * (8 * K ^ 2 * (K * (4 * pairWeight R x) * avg criticalCoupling L)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (sq_nonneg b)
        refine mul_le_mul_of_nonneg_left (hgrow.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hK.le) hL0.le
    _ = 8 * K ^ 2 * (K * 4) * pairWeight R x * (b ^ 2 * avg criticalCoupling L) := by ring
    _ ≤ 8 * K ^ 2 * (K * 4) * pairWeight R x * (1 / c) := by
        refine mul_le_mul_of_nonneg_left hbL ?_
        have := one_le_pairWeight hR0.le x
        positivity
    _ = _ := by ring

/-- **The uniform bound for products of moments over blocks.**  For `0 ≤ t ≤ t₁` and all `R ≥ 1` the
products over the blocks of `c` of the moments of the spins at the field `t / s_R`, multiplied by `b_R`
for every spin, are bounded by the pairing weight. -/
theorem exists_block_bound (hin : CriticalInputs Δ) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R t : ℝ, 1 ≤ R → 0 ≤ t → t ≤ t₁ →
      ∀ (ι κ : Type) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (z : ι → Site)
        (c : ι → κ) (I : Finset ι),
        0 ≤ blockMoment criticalCoupling (constField (t / criticalScale R)) z c I ∧
        bScale criticalScale R ^ I.card
            * blockMoment criticalCoupling (constField (t / criticalScale R)) z c I
          ≤ C ^ I.card * pairingWeight R z I := by
  have hβ := criticalCoupling_nonneg
  obtain ⟨hplus, -⟩ := hin.basic
  obtain ⟨C₁, hC₁, hpair⟩ := exists_pair_le_weight hin
  obtain ⟨C₂, hC₂, hmag⟩ := exists_magnetization_le hβ hin.limit.toZeroFieldMoments hin.plus ht₁
  refine ⟨1 + C₁ + C₂ + C₂ ^ 2, by nlinarith [sq_nonneg C₂],
    fun R t hR ht0 ht ι κ _ _ _ _ z c I => ?_⟩
  set C := 1 + C₁ + C₂ + C₂ ^ 2 with hC
  have hR0 : 0 < R := by linarith
  have hs : 0 < criticalScale R := blockScale_pos hβ hR
  set h := t / criticalScale R with hh
  have hh0 : 0 ≤ h := div_nonneg ht0 hs.le
  have hg : ∀ x : Site, 0 ≤ constField h x := fun _ => hh0
  set b := bScale criticalScale R with hb
  have hb0 : 0 < b := div_pos (by positivity) hs
  have hbm : b * magnetization criticalCoupling h ≤ C₂ := by
    have h1 := mul_le_mul_of_nonneg_left (hmag R t hR ht0 ht) hb0.le
    refine h1.trans (le_of_eq ?_)
    change R ^ 3 / criticalScale R * (C₂ * (criticalScale R / R ^ 3)) = C₂
    field_simp
  have hm0 : 0 ≤ magnetization criticalCoupling h := by
    have h1 := listMoment_nonneg hβ hplus hg (fun _ : Fin 1 => (0 : Site)) Finset.univ
    rw [← stateExpect_spin hβ hplus h 0]
    simpa [listMoment, stateExpect] using h1
  have hw : ∀ j k, 1 ≤ pairWeight R (z j - z k) := fun j k => one_le_pairWeight hR0.le _
  refine ⟨blockMoment_nonneg hβ hplus hg z c I, ?_⟩
  refine (scaled_le_pairingSum hβ hplus hg hb0.le z (blockMoment criticalCoupling (constField h) z c)
    (by simp [blockMoment, listMoment])
    (fun J i hi => blockMoment_pairing hβ hplus hg z c J hi) I).trans ?_
  refine le_trans (pairingSum_mono ?_ ?_ ?_ ?_ I)
    (pairingSum_const_mul_le (fun j k => zero_le_one.trans (hw j k)) (C := C)
      (by rw [hC]; nlinarith [sq_nonneg C₂]) I)
  · intro j k
    refine mul_nonneg (sq_nonneg b) ?_
    have h1 := listMoment_nonneg hβ hplus hg (fun i : Fin 2 => ![z j, z k] i) Finset.univ
    simpa only [listMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      stateExpect] using h1
  · intro j
    rw [stateExpect_spin hβ hplus]
    exact mul_nonneg hb0.le hm0
  · intro j k _
    have h1 := covar_spin_le hβ hplus (constField h) (z k) (z j)
    rw [covar_eq _ _ (continuous_spin_apply _) (continuous_spin_apply _),
      stateExpect_spin hβ hplus, stateExpect_spin hβ hplus, pair_eq_sub hβ] at h1
    have h2 := hpair R hR (z j - z k)
    have h3 : stateExpect criticalCoupling (constField h)
        (fun σ => spin (σ (z j)) * spin (σ (z k)))
          = stateExpect criticalCoupling (constField h)
              (fun σ => spin (σ (z k)) * spin (σ (z j))) := by
      congr 1; funext σ; exact mul_comm _ _
    rw [h3]
    have h4 : b ^ 2 * stateExpect criticalCoupling (constField h)
        (fun σ => spin (σ (z k)) * spin (σ (z j)))
          ≤ b ^ 2 * criticalCorr 2 ![0, z j - z k] + (b * magnetization criticalCoupling h) ^ 2 := by
      have h5 := mul_le_mul_of_nonneg_left h1 (sq_nonneg b)
      change _ ≤ b ^ 2 * stateCorr criticalCoupling 2 ![0, z j - z k] + _
      nlinarith [h5]
    have h6 : (b * magnetization criticalCoupling h) ^ 2 ≤ C₂ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hb0.le hm0) hbm 2
    have h7 := hw j k
    calc _ ≤ C₁ * pairWeight R (z j - z k) + C₂ ^ 2 := h4.trans (add_le_add h2 h6)
      _ ≤ C * pairWeight R (z j - z k) := by
        rw [hC]
        nlinarith [mul_le_mul_of_nonneg_left h7 (sq_nonneg C₂),
          mul_nonneg hC₂.le (zero_le_one.trans h7)]
  · intro j
    rw [stateExpect_spin hβ hplus]
    exact hbm.trans (by rw [hC]; nlinarith [sq_nonneg C₂])

/-- **The uniform moment bound.**  For `0 ≤ t ≤ t₁` and all `R ≥ 1` the moments of the spins at the
field `t / s_R`, multiplied by `b_R` for every spin, are bounded by the pairing weight. -/
theorem exists_moment_bound (hin : CriticalInputs Δ) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R t : ℝ, 1 ≤ R → 0 ≤ t → t ≤ t₁ →
      ∀ (ι : Type) [Fintype ι] [LinearOrder ι] (z : ι → Site) (I : Finset ι),
        0 ≤ ∫ σ, ∏ i ∈ I, spin (σ (z i))
              ∂(criticalState (t / criticalScale R) : Measure (Site → Bool)) ∧
        bScale criticalScale R ^ I.card * ∫ σ, ∏ i ∈ I, spin (σ (z i))
              ∂(criticalState (t / criticalScale R) : Measure (Site → Bool))
          ≤ C ^ I.card * pairingWeight R z I := by
  obtain ⟨C, hC, h⟩ := exists_block_bound hin ht₁
  refine ⟨C, hC, fun R t hR ht0 ht ι _ _ z I => ?_⟩
  have h1 := h R t hR ht0 ht ι Unit z (fun _ => ()) I
  have h2 : blockMoment criticalCoupling (constField (t / criticalScale R)) z (fun _ => ()) I
      = ∫ σ, ∏ i ∈ I, spin (σ (z i))
          ∂(criticalState (t / criticalScale R) : Measure (Site → Bool)) := by
    simp only [blockMoment, Finset.univ_unique, Finset.prod_singleton, Finset.filter_true]
    rfl
  rwa [h2] at h1

/-- For sites with mutual distances at least `δ R` the pairing weight is bounded by a constant that
depends only on `δ` and the number of sites. -/
theorem pairingWeight_le_of_separated {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (z : ι → Site)
    (I : Finset ι) (hz : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → δ * R ≤ ‖z j - z k‖) :
    pairingWeight R z I ≤ (Fintype.card ι).factorial * (1 + δ ^ (-(3 / 2) : ℝ)) ^ I.card := by
  have hD : 0 ≤ δ ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hδ.le _
  rw [pairingWeight, pairingSum]
  have hterm : ∀ π ∈ partialPairings I,
      ∏ j ∈ I, pairingFactor (fun j k => pairWeight R (z j - z k)) (fun _ => 1) π j
        ≤ (1 + δ ^ (-(3 / 2) : ℝ)) ^ I.card := by
    intro π hπ
    have h := mem_partialPairings.mp hπ
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun j _ => pairingFactor_nonneg
      (fun j k => zero_le_one.trans (one_le_pairWeight hR.le _)) (fun _ => zero_le_one) π j)
      fun j hj => ?_
    rw [pairingFactor]
    split_ifs with h1 h2
    · linarith
    · have hk : π j ∈ I := by
        by_contra hk
        have h3 := h.2 _ hk
        rw [h.1] at h3
        exact h1 h3.symm
      have h4 := hz j hj (π j) hk (Ne.symm h1)
      refine add_le_add le_rfl (Real.rpow_le_rpow_of_nonpos hδ ?_ (by norm_num))
      rw [le_div_iff₀ hR]
      linarith
    · linarith
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hcard : (partialPairings I).card ≤ (Fintype.card ι).factorial := by
    rw [← Fintype.card_perm]
    exact Finset.card_filter_le _ _
  exact_mod_cast hcard

end IsingMag
