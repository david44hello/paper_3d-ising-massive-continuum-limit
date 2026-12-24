-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.Pins
public import IsingMag.Units.PairResponse

/-!
# The tree bound with blocks in infinite volume

The sites are partitioned into finite blocks `Q k`.  For two sites `i`, `j` let `blockHit β (Q k) i j` be the
minimum of the pair function of `i`, `j` and of the product of the means of the two spins given plus spins on
`Q k`.
* `unit71_block_tree`: the tree bound for the covariance of two pairs of spins, with a sum over all blocks.
* `unit71_tree_response`: after summation over the second pair, the response of the pair `0`, `v` is at least
  `2 χ² - 2 ∑ P₀ k P_v k`, where `P_x k` bounds the sums of `blockHit β (Q k) x a` over `a`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {β : ℝ}

/-- The bound for the weight of the clusters of `i`, `j` that meet `P`. -/
noncomputable def blockHit (β : ℝ) (P : Finset Site) (i j : Site) : ℝ :=
  min (thermalPair β (j - i)) (plusPin β P i * plusPin β P j)

theorem unit71_blockHit_nonneg (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) (P : Finset Site) (i j : Site) :
    0 ≤ blockHit β P i j :=
  le_min (gap_thermalPair_nonneg hβ _)
    (mul_nonneg (unit71_plusPin_nonneg hβ hβc P i) (unit71_plusPin_nonneg hβ hβc P j))

theorem unit71_spinAvg_div {V : Type*} [Fintype V] [DecidableEq V] (J : V → V → ℝ) (F : (V → Bool) → ℝ) :
    spinAvg (fun σ => F σ * regionWeight J Finset.univ σ) / regionSum J Finset.univ = gibbsMean J 0 F := by
  have hc : ((Fintype.card (V → Bool) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [regionSum, spinAvg, spinAvg, unit71_regionWeight_eq, div_div_div_cancel_right₀ hc, gibbsMean, partitionFn]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => mul_comm _ _

theorem unit71_regionPair_eq (hβ : 0 ≤ β) {n : ℕ} {i j : Site} (hi : i ∈ cube n) (hj : j ∈ cube n) :
    regionPair (fun u v : cube n => coupling β u v) Finset.univ ⟨i, hi⟩ ⟨j, hj⟩
      = freeMean (coupling β) (cube n) (bondSpin i j) := by
  rw [regionPair, if_pos ⟨Finset.mem_univ _, Finset.mem_univ _⟩, unit71_spinAvg_div,
    unit71_freeMean_pair hi hj]

theorem unit71_boxCorr_pair (Λ : Finset Site) (i j : Site) :
    boxCorr β Λ ![i, j] = freeMean (coupling β) Λ (bondSpin i j) := by
  have h : (fun σ : Site → Bool => ∏ a, spin (σ ((![i, j] : Fin 2 → Site) a))) = bondSpin i j := by
    funext σ
    rw [Fin.prod_univ_two]
    rfl
  rw [boxCorr, h]
  rfl

theorem unit71_pair_box_le (hβ : 0 ≤ β) {n : ℕ} {i j : Site} (hi : i ∈ cube n) (hj : j ∈ cube n) :
    0 ≤ freeMean (coupling β) (cube n) (bondSpin i j) ∧
      freeMean (coupling β) (cube n) (bondSpin i j) ≤ thermalPair β (j - i) := by
  have hmem : ∀ a : Fin 2, (![i, j] : Fin 2 → Site) a ∈ cube n := fun a =>
    match a with
    | 0 => hi
    | 1 => hj
  have h8 : stateCorr β 2 ![i, j] = thermalPair β (j - i) := pair_eq_sub hβ i j
  rw [← unit71_boxCorr_pair, ← h8]
  exact ⟨boxCorr_nonneg hβ _ _ hmem, boxCorr_le_stateCorr hβ _ hmem⟩

/-- **The tree bound with blocks in infinite volume.** -/
theorem unit71_block_tree (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) {κ : Site → Site} {Q : Site → Finset Site}
    (hQ : ∀ v k, κ v = k ↔ v ∈ Q k) (i j k l : Site)
    (hsum : Summable fun w => blockHit β (Q w) i j * blockHit β (Q w) k l
      + blockHit β (Q w) i l * blockHit β (Q w) k j) :
    thermalPair β (j - i) * thermalPair β (l - k) + thermalPair β (l - i) * thermalPair β (j - k)
        - ∑' w, (blockHit β (Q w) i j * blockHit β (Q w) k l + blockHit β (Q w) i l * blockHit β (Q w) k j)
      ≤ pairCovariance β (bondSpin i k) (j, l) := by
  classical
  rw [unit71_pairCovariance_eq hβ]
  refine le_of_tendsto_of_tendsto
    ((((unit71_tendsto_pair hβ i j).mul (unit71_tendsto_pair hβ k l)).add
      ((unit71_tendsto_pair hβ i l).mul (unit71_tendsto_pair hβ k j))).sub_const _)
    ((unit71_tendsto_four hβ i k j l).sub
      ((unit71_tendsto_pair hβ i k).mul (unit71_tendsto_pair hβ j l))) ?_
  filter_upwards [unit71_eventually_mem {i, j, k, l}] with n hn
  have hi : i ∈ cube n := hn (by simp)
  have hj : j ∈ cube n := hn (by simp)
  have hk : k ∈ cube n := hn (by simp)
  have hl : l ∈ cube n := hn (by simp)
  let J : cube n → cube n → ℝ := fun u v => coupling β u v
  let W : Finset Site := (cube n).image κ
  let block : cube n → W := fun v => ⟨κ v, Finset.mem_image_of_mem κ v.2⟩
  have h := block_tree_bound (J := J) (fun u v => coupling_nonneg hβ _ _) (fun u v => coupling_comm β u v)
    (fun v => by simp [J, coupling, Adjacent]) block ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩
  have hfour : fourMean J ⟨i, hi⟩ ⟨k, hk⟩ ⟨j, hj⟩ ⟨l, hl⟩
      = freeMean (coupling β) (cube n) fun σ => bondSpin i k σ * bondSpin j l σ := by
    rw [fourMean, unit71_spinAvg_div, unit71_freeMean_four hi hk hj hl]
    congr 1
    funext σ
    ring
  rw [hfour] at h
  simp only [J, unit71_regionPair_eq hβ hi hj, unit71_regionPair_eq hβ hk hl, unit71_regionPair_eq hβ hi hl,
    unit71_regionPair_eq hβ hk hj, unit71_regionPair_eq hβ hi hk, unit71_regionPair_eq hβ hj hl] at h
  -- the blocks in the cube
  have hT : ∀ (w : W) (v : cube n), v ∈ ({v | block v = w} : Finset (cube n)) ↔ (v : Site) ∈ Q w := fun w v => by
    rw [Finset.mem_filter_univ, ← hQ]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hhit : ∀ (w : W) {x y : Site} (hx : x ∈ cube n) (hy : y ∈ cube n),
      0 ≤ min (freeMean (coupling β) (cube n) (bondSpin x y))
        (plusOn (fun u v : cube n => coupling β u v) ({v | block v = w} : Finset (cube n)) ⟨x, hx⟩
          * plusOn (fun u v : cube n => coupling β u v) ({v | block v = w} : Finset (cube n)) ⟨y, hy⟩) ∧
      min (freeMean (coupling β) (cube n) (bondSpin x y))
        (plusOn (fun u v : cube n => coupling β u v) ({v | block v = w} : Finset (cube n)) ⟨x, hx⟩
          * plusOn (fun u v : cube n => coupling β u v) ({v | block v = w} : Finset (cube n)) ⟨y, hy⟩)
        ≤ blockHit β (Q w) x y := fun w x y hx hy => by
    obtain ⟨h1, h2⟩ := unit71_plusOn_le hβ hβc (Q w) hx (hT w)
    obtain ⟨h3, h4⟩ := unit71_plusOn_le hβ hβc (Q w) hy (hT w)
    obtain ⟨h5, h6⟩ := unit71_pair_box_le hβ hx hy
    exact ⟨le_min h5 (mul_nonneg h1 h3), min_le_min h6 (mul_le_mul h2 h4 h3 (h1.trans h2))⟩
  have hterm : ∀ w : W, _ ≤ blockHit β (Q w) i j * blockHit β (Q w) k l
      + blockHit β (Q w) i l * blockHit β (Q w) k j := fun w =>
    add_le_add
      (mul_le_mul (hhit w hi hj).2 (hhit w hk hl).2 (hhit w hk hl).1 (unit71_blockHit_nonneg hβ hβc _ _ _))
      (mul_le_mul (hhit w hi hl).2 (hhit w hk hj).2 (hhit w hk hj).1 (unit71_blockHit_nonneg hβ hβc _ _ _))
  have hle := Finset.sum_le_sum fun (w : W) (_ : w ∈ Finset.univ) => hterm w
  have hall : ∑ w : W, (blockHit β (Q w) i j * blockHit β (Q w) k l
      + blockHit β (Q w) i l * blockHit β (Q w) k j)
      ≤ ∑' w, (blockHit β (Q w) i j * blockHit β (Q w) k l + blockHit β (Q w) i l * blockHit β (Q w) k j) := by
    rw [Finset.sum_coe_sort W fun w => blockHit β (Q w) i j * blockHit β (Q w) k l
      + blockHit β (Q w) i l * blockHit β (Q w) k j]
    exact hsum.sum_le_tsum W fun w _ => add_nonneg
      (mul_nonneg (unit71_blockHit_nonneg hβ hβc _ _ _) (unit71_blockHit_nonneg hβ hβc _ _ _))
      (mul_nonneg (unit71_blockHit_nonneg hβ hβc _ _ _) (unit71_blockHit_nonneg hβ hβc _ _ _))
  linarith

/-- The tree bound summed over finitely many second pairs. -/
theorem unit71_tree_finite (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) (hs : Summable (thermalPair β))
    {κ : Site → Site} {Q : Site → Finset Site} (hQ : ∀ v k, κ v = k ↔ v ∈ Q k) (v : Site) {P₀ Pv : Site → ℝ}
    (h0 : ∀ (w : Site) (B : Finset Site), ∑ a ∈ B, blockHit β (Q w) 0 a ≤ P₀ w)
    (hv : ∀ (w : Site) (B : Finset Site), ∑ a ∈ B, blockHit β (Q w) v a ≤ Pv w)
    (hsum : Summable fun w => P₀ w * Pv w) (B : Finset Site) :
    2 * ((∑ a ∈ B, thermalPair β (a - 0)) * ∑ b ∈ B, thermalPair β (b - v)) - 2 * ∑' w, P₀ w * Pv w
      ≤ pairResponse β v := by
  have hpos := unit71_blockHit_nonneg hβ hβc
  have hP0 : ∀ w, 0 ≤ P₀ w := fun w => by simpa using h0 w ∅
  have h01 : ∀ w a, blockHit β (Q w) 0 a ≤ P₀ w := fun w a => by simpa using h0 w {a}
  have hv1 : ∀ w a, blockHit β (Q w) v a ≤ Pv w := fun w a => by simpa using hv w {a}
  have hsumm : ∀ a b, Summable fun w => blockHit β (Q w) 0 a * blockHit β (Q w) v b := fun a b =>
    .of_nonneg_of_le (fun w => mul_nonneg (hpos _ _ _) (hpos _ _ _))
      (fun w => mul_le_mul (h01 w a) (hv1 w b) (hpos _ _ _) (hP0 w)) hsum
  let hit : Site × Site → Site → ℝ := fun p w => blockHit β (Q w) 0 p.1 * blockHit β (Q w) v p.2
    + blockHit β (Q w) 0 p.2 * blockHit β (Q w) v p.1
  have hhit : ∀ p, Summable (hit p) := fun p => (hsumm p.1 p.2).add (hsumm p.2 p.1)
  let top : Site × Site → ℝ := fun p => thermalPair β (p.1 - 0) * thermalPair β (p.2 - v)
    + thermalPair β (p.2 - 0) * thermalPair β (p.1 - v)
  have h1 : ∀ p ∈ B ×ˢ B, top p - ∑' w, hit p w ≤ pairCovariance β (bondSpin 0 v) p :=
    fun p _ => unit71_block_tree hβ hβc hQ 0 p.1 v p.2 (hhit p)
  have h2 := Finset.sum_le_sum h1
  have h2' : ∑ p ∈ B ×ˢ B, pairCovariance β (bondSpin 0 v) p ≤ pairResponse β v :=
    (unit71_summable_cov hβ hs 0 v).sum_le_tsum (B ×ˢ B) fun p _ => unit71_pairCovariance_nonneg hβ 0 v p
  have hsplit : ∀ f g : Site → ℝ, ∑ p ∈ B ×ˢ B, (f p.1 * g p.2 + f p.2 * g p.1)
      = 2 * ((∑ a ∈ B, f a) * ∑ b ∈ B, g b) := fun f g => by
    have e1 : ∑ p ∈ B ×ˢ B, f p.1 * g p.2 = (∑ a ∈ B, f a) * ∑ b ∈ B, g b := by
      rw [Finset.sum_mul_sum, Finset.sum_product]
    have e2 : ∑ p ∈ B ×ˢ B, f p.2 * g p.1 = (∑ a ∈ B, f a) * ∑ b ∈ B, g b := by
      rw [Finset.sum_mul_sum, Finset.sum_product_right]
    rw [Finset.sum_add_distrib, e1, e2]
    ring
  have h3 : ∑ p ∈ B ×ˢ B, top p = 2 * ((∑ a ∈ B, thermalPair β (a - 0)) * ∑ b ∈ B, thermalPair β (b - v)) :=
    hsplit (fun a => thermalPair β (a - 0)) fun b => thermalPair β (b - v)
  have h5 : ∑ p ∈ B ×ˢ B, ∑' w, hit p w ≤ 2 * ∑' w, P₀ w * Pv w := by
    rw [← Summable.tsum_finsetSum fun p _ => hhit p, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun w => ?_) (summable_sum fun p _ => hhit p) (hsum.mul_left 2)
    have h6 : (∑ a ∈ B, blockHit β (Q w) 0 a) * ∑ b ∈ B, blockHit β (Q w) v b ≤ P₀ w * Pv w :=
      mul_le_mul (h0 w B) (hv w B) (Finset.sum_nonneg fun _ _ => hpos _ _ _) (hP0 w)
    have h7 := hsplit (fun a => blockHit β (Q w) 0 a) fun b => blockHit β (Q w) v b
    calc ∑ p ∈ B ×ˢ B, hit p w = _ := h7
      _ ≤ _ := by linarith
  rw [Finset.sum_sub_distrib, h3] at h2
  linarith

/-- **The response of a pair and the blocks.** -/
theorem unit71_tree_response (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) (hs : Summable (thermalPair β))
    {κ : Site → Site} {Q : Site → Finset Site} (hQ : ∀ v k, κ v = k ↔ v ∈ Q k) (v : Site) {P₀ Pv : Site → ℝ}
    (h0 : ∀ (w : Site) (B : Finset Site), ∑ a ∈ B, blockHit β (Q w) 0 a ≤ P₀ w)
    (hv : ∀ (w : Site) (B : Finset Site), ∑ a ∈ B, blockHit β (Q w) v a ≤ Pv w)
    (hsum : Summable fun w => P₀ w * Pv w) :
    2 * thermalChi β ^ 2 - 2 * ∑' w, P₀ w * Pv w ≤ pairResponse β v := by
  -- all pairs
  have hlim : ∀ x : Site, Tendsto (fun B : Finset Site => ∑ a ∈ B, thermalPair β (a - x)) atTop
      (𝓝 (thermalChi β)) := fun x => by
    have h := (unit71_summable_shift hs x).hasSum
    rw [unit71_tsum_shift] at h
    exact h
  have hfinal := le_of_tendsto (((hlim 0).mul (hlim v)).const_mul 2 |>.sub_const
    (2 * ∑' w, P₀ w * Pv w)) (Eventually.of_forall
      (unit71_tree_finite hβ hβc hs hQ v h0 hv hsum))
  rw [pow_two]
  exact hfinal

end IsingMag
