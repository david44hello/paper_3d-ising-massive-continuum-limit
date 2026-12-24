-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.UnitResponse
public import IsingMag.Thermal.PredictionBounds
public import IsingMag.Thermal.StabilityScale

/-!
# The square of a block spin below the critical coupling

* `unit_sq_drop_le`: if the pair function is stable, the second moment of the sum of the spins in a cube
  changes by at most the tolerance times its critical value.
* `unit_sq_drop_ge`: if every bond near the cube has a covariance of at least `d` with the square, then
  lowering all these bonds by `t` lowers the second moment by at least `t |I| d / 2`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {Δ E : ℝ}

theorem unit_coupling_pair_eq {β : ℝ} (hβ : 0 ≤ β) (y y' : Site) :
    couplingMean (coupling β) (bondSpin y y') = thermalPair β (y' - y) := by
  have h1 := couplingMean_coupling_prod hβ ![y, y']
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  rw [thermalPair, ← pair_eq_sub hβ]
  exact h1

/-- Stability bounds the change of the second moment. -/
theorem unit_sq_drop_le {ε K : ℝ} (hA : AvgBounds criticalCoupling ε K) {t δ : ℝ} (hδ : 0 ≤ δ)
    (hβ : 0 ≤ criticalCoupling - t) {n r : ℕ} (hr : 1 ≤ r) (hrn : 2 * r ≤ n)
    (hs : IsStableThrough (criticalCoupling - t) δ n) :
    (couplingMean (coupling criticalCoupling) fun σ => spinSumOver (closedCube 0 r) σ ^ 2)
        - (couplingMean (coupling (criticalCoupling - t)) fun σ => spinSumOver (closedCube 0 r) σ ^ 2)
      ≤ δ * K * (216 * K * ((r : ℝ) ^ 6 * cubeAverage criticalCorr r)) := by
  have hK := hA.one_le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (unit_block_sq_le hA isCoupling_critical' hr)
    (by positivity))
  rw [unit_couplingMean_sq_eq, unit_couplingMean_sq_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun y' hy' => ?_
  rw [unit_coupling_pair_eq hβ, unit_critical_pair_eq]
  have e1 : criticalCorr 2 ![y, y'] = criticalCorr 2 ![0, y' - y] :=
    pair_eq_sub criticalCoupling_nonneg y y'
  rw [e1]
  have hG0 : 0 ≤ criticalCorr 2 ![0, y' - y] := stateCorr_nonneg criticalCoupling_nonneg _
  obtain ⟨m, hm⟩ := exists_norm_eq (y' - y)
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · have hyy : y' - y = 0 := by rw [← norm_eq_zero, hm, h0, Nat.cast_zero]
    have h1 : criticalCorr 2 ![0, y' - y] - thermalPair (criticalCoupling - t) (y' - y) = 0 := by
      rw [hyy, thermalPair, pair_self hβ]
      change stateCorr criticalCoupling 2 ![0, 0] - 1 = 0
      rw [pair_self criticalCoupling_nonneg, sub_self]
    rw [h1]
    positivity
  · have h1 : m ≤ n := by
      have h2 := mem_closedCube.mp hy
      have h3 := mem_closedCube.mp hy'
      have h4 := dist_triangle y' 0 y
      rw [dist_comm 0 y, dist_eq_norm y' y, hm] at h4
      have h5 : (m : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by push_cast; linarith
      exact (Nat.cast_le.mp h5).trans hrn
    have h2 := hs (y' - y) m h0 h1 hm
    have h3 := hA.le_pair (y' - y) m h0 hm
    calc criticalCorr 2 ![0, y' - y] - thermalPair (criticalCoupling - t) (y' - y)
        ≤ δ * cubeAverage criticalCorr m := h2
      _ ≤ δ * (K * criticalCorr 2 ![0, y' - y]) := mul_le_mul_of_nonneg_left h3 hδ
      _ = _ := by ring

/-- Lowering the bonds that meet a ball lowers the second moment. -/
theorem unit_sq_drop_ge {t : ℝ} (ht : 0 ≤ t) (htc : t ≤ criticalCoupling) (ρ : ℝ) (T : Finset Site)
    {d : ℝ} (hd : ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J → ∀ u ∈ eBall 0 ρ,
      d ≤ couplingMean J fun σ => centred J (bondSpin u (u + axisPoint 1)) σ * spinSumOver T σ ^ 2) :
    1 / 2 * (t * ((eBall 0 ρ).card * d))
      ≤ (couplingMean (coupling criticalCoupling) fun σ => spinSumOver T σ ^ 2)
        - couplingMean (lowered (eBall 0 ρ) t) fun σ => spinSumOver T σ ^ 2 := by
  classical
  set β := criticalCoupling with hβ
  set I := eBall 0 ρ with hI
  set F : (Site → Bool) → ℝ := fun σ => spinSumOver T σ ^ 2 with hF
  have hFl : IsLocal F := unit_isLocal_sum_pow T 2
  set w : Site → Site → ℝ := fun u v => if (u ∈ I ∨ v ∈ I) ∧ Adjacent u v then t else 0 with hw
  set Λ := eBall 0 (ρ + 1) with hΛ
  have hw0 : ∀ u v, 0 ≤ w u v := fun u v => by simp only [hw]; split_ifs <;> linarith
  have hmem : ∀ u v, u ∈ I → Adjacent u v → u ∈ Λ ∧ v ∈ Λ := by
    intro u v hu huv
    have h1 := mem_eBall.mp hu
    have h2 := norm_scaled_sub_le 0 v u
    rw [norm_scaled_sub_of_adjacent huv] at h2
    exact ⟨mem_eBall.mpr (by linarith), mem_eBall.mpr (by linarith)⟩
  have hwΛ : ∀ u v, ¬(u ∈ Λ ∧ v ∈ Λ) → w u v = 0 := by
    intro u v huv
    simp only [hw]
    refine if_neg fun hh => huv ?_
    obtain ⟨hu | hv, hadj⟩ := hh
    · exact hmem u v hu hadj
    · exact (hmem v u hv ((adjacent_comm u v).mp hadj)).symm
  have hpath : ∀ θ : ℝ, (fun u v => coupling β u v - θ * w u v) = lowered I (θ * t) := by
    intro θ
    funext u v
    simp only [hw, lowered, hβ]
    split_ifs <;> ring
  have hJθ : ∀ θ ∈ Icc (0 : ℝ) 1, IsCoupling (β - t) β fun u v => coupling β u v - θ * w u v := by
    intro θ hθ
    rw [hpath]
    exact (isCoupling_lowered I (t := θ * t) (mul_nonneg hθ.1 ht)).mono (by nlinarith [hθ.2]) le_rfl
  have hJθ0 : ∀ θ ∈ Icc (0 : ℝ) 1, IsCoupling 0 β fun u v => coupling β u v - θ * w u v :=
    fun θ hθ => (hJθ θ hθ).mono (by linarith) le_rfl
  set κ : ℝ := 1 / 2 * (t * (I.card * d)) with hκ
  set φ' : ℝ → ℝ := fun θ =>
    -(couplingMean (fun u v => coupling β u v - θ * w u v) (fun σ => F σ * pairEnergy Λ w σ)
      - couplingMean (fun u v => coupling β u v - θ * w u v) F
        * couplingMean (fun u v => coupling β u v - θ * w u v) (pairEnergy Λ w)) with hφ'
  have hder : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun s : ℝ => couplingMean (fun u v => coupling β u v - s * w u v) F) (φ' θ) (Icc 0 1) θ :=
    fun θ hθ => hasDerivWithinAt_couplingMean hwΛ hJθ0 hFl hθ
  have hbound : ∀ θ ∈ Icc (0 : ℝ) 1, φ' θ ≤ -κ := by
    intro θ hθ
    have hJ := hJθ θ hθ
    have hJ0 := hJθ0 θ hθ
    simp only [hφ']
    set J : Site → Site → ℝ := fun u v => coupling β u v - θ * w u v with hJdef
    have e1 : couplingMean J (fun σ => F σ * pairEnergy Λ w σ)
        - couplingMean J F * couplingMean J (pairEnergy Λ w)
        = couplingMean J fun σ => F σ * centred J (pairEnergy Λ w) σ := by
      have h1 := unit_couplingMean_centred_mul J (pairEnergy_isLocal Λ w) hFl
      simp only [mul_comm (F _)]
      rw [h1]
      ring
    rw [e1, couplingMean_mul_centred_pairEnergy J Λ w hFl, neg_le_neg_iff, hκ]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hterm : ∀ u v, 0 ≤ w u v * couplingMean J fun σ => F σ * centred J (bondSpin u v) σ := by
      intro u v
      refine mul_nonneg (hw0 u v) ?_
      simp only [mul_comm (F _)]
      exact unit_bond_sq_nonneg hJ0 u v T
    have hIΛ : I ⊆ Λ := fun u hu => (hmem u _ hu (adjacent_add_axisPoint u)).1
    calc t * (I.card * d) = ∑ _u ∈ I, t * d := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ u ∈ I, ∑ v ∈ Λ, w u v * couplingMean J fun σ => F σ * centred J (bondSpin u v) σ := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hadj := adjacent_add_axisPoint u
          refine le_trans ?_ (Finset.single_le_sum (f := fun v =>
            w u v * couplingMean J fun σ => F σ * centred J (bondSpin u v) σ)
            (fun v _ => hterm u v) (hmem u _ hu hadj).2)
          have h1 : w u (u + axisPoint 1) = t := by
            simp only [hw]; exact if_pos ⟨Or.inl hu, hadj⟩
          simp only [h1, mul_comm (F _)]
          exact mul_le_mul_of_nonneg_left (hd J hJ u hu) ht
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hIΛ fun u _ _ =>
          Finset.sum_nonneg fun v _ => hterm u v
  have hanti : AntitoneOn (fun θ : ℝ =>
      couplingMean (fun u v => coupling β u v - θ * w u v) F + θ * κ) (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun θ => φ' θ + κ) (convex_Icc 0 1)
      (fun θ hθ => ((hder θ hθ).continuousWithinAt.add
        (continuousWithinAt_id.mul continuousWithinAt_const))) (fun θ hθ => ?_) fun θ hθ => ?_
    · have h1 := (hder θ (interior_subset hθ)).add
        (((hasDerivAt_id θ).mul_const κ).hasDerivWithinAt (s := Icc (0 : ℝ) 1))
      rw [one_mul] at h1
      exact h1.mono interior_subset
    · linarith [hbound θ (interior_subset hθ)]
  have h := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have e0 : (fun u v => coupling β u v - 0 * w u v) = coupling β := by funext u v; ring
  have e1 : (fun u v => coupling β u v - 1 * w u v) = lowered I t := by rw [hpath, one_mul]
  simp only [e0, e1] at h
  linarith

/-- The homogeneous couplings are at most the ones lowered in a ball only. -/
theorem unit_coupling_sq_le_lowered {t : ℝ} (ht : 0 ≤ t) (htc : t ≤ criticalCoupling) (I T : Finset Site) :
    (couplingMean (coupling (criticalCoupling - t)) fun σ => spinSumOver T σ ^ 2)
      ≤ couplingMean (lowered I t) fun σ => spinSumOver T σ ^ 2 := by
  classical
  rw [unit_couplingMean_sq_eq, unit_couplingMean_sq_eq]
  refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ => ?_
  have hβ : 0 ≤ criticalCoupling - t := by linarith
  have h1 : ∀ u v, coupling (criticalCoupling - t) u v ≤ lowered I t u v := fun u v => by
    rw [lowered, coupling, coupling]
    by_cases huv : Adjacent u v
    · rw [if_pos huv, if_pos huv]; split_ifs <;> linarith
    · rw [if_neg huv, if_neg huv, if_neg fun h => huv h.2, sub_zero]
  have h := couplingMean_prod_mono (isCoupling_coupling hβ (le_refl (criticalCoupling - t)))
    ((isCoupling_lowered I ht).mono hβ le_rfl) h1 ![y, y']
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact h

/-- A ball of radius `r ≥ 2` contains at least `r³ / 8` sites. -/
theorem unit_card_eBall_ge {r : ℕ} (hr : 2 ≤ r) : (r : ℝ) ^ 3 / 8 ≤ ((eBall 0 (r : ℝ)).card : ℝ) := by
  set m := (r - 1) / 2 with hm
  have h1 : closedCube 0 m ⊆ eBall 0 (r : ℝ) := by
    intro y hy
    have h2 := mem_closedCube.mp hy
    have h3 := norm_scaled_le_two_mul (y - 0)
    rw [← dist_eq_norm] at h3
    refine mem_eBall.mpr (h3.trans_lt ?_)
    have h4 : 2 * m < r := by omega
    have h5 : 2 * (m : ℝ) < r := by exact_mod_cast h4
    linarith
  have h2 : ((closedCube 0 m).card : ℝ) ≤ ((eBall 0 (r : ℝ)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card h1
  rw [card_closedCube] at h2
  refine le_trans ?_ h2
  have h3 : r ≤ 2 * (2 * m + 1) := by omega
  have h4 : (r : ℝ) ≤ 2 * (2 * m + 1) := by exact_mod_cast h3
  push_cast
  calc (r : ℝ) ^ 3 / 8 ≤ (2 * (2 * (m : ℝ) + 1)) ^ 3 / 8 := by gcongr
    _ = _ := by ring

end IsingMag
