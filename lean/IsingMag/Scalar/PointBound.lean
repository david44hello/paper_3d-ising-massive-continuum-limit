-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Scalar.WeakLimit
public import IsingMag.Limit.FarSum

/-!
# The cumulant of separated spins and bonds is bounded in critical units

* `critMean_mul_spins`: separated spins may be replaced by their predictions from the rims of balls about them.
* `BondRule.exists_point_bound`: for spins `X` and bonds `e` at mutual distances at least `η r`, the cumulant of the
  product of the spins and the bonds is at most a constant times `(s_r / r³)^p D(r)^k`, for all large `r`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace

namespace IsingMag

variable {Δ E b c C : ℝ} {φ : CTest} {Dn : ℝ → ℝ} {p k : ℕ}

/-- The prediction of the spin at `x` from the rim of the ball of radius `ρ` about it. -/
noncomputable def rimSpin (ρ : ℝ) (x : Site) : (Site → Bool) → ℝ :=
  predict (coupling criticalCoupling) (eRim x ρ) fun σ => spin (σ x)

theorem isLocal_rimSpin (ρ : ℝ) (x : Site) : IsLocal (rimSpin ρ x) := isLocal_predict _ _ _

theorem isLocal_spinAt (x : Site) : IsLocal fun σ : Site → Bool => spin (σ x) :=
  isLocal_of_dependsOn (show DependsOn _ (({x} : Finset Site) : Set Site) from fun σ τ h => by
    have h1 : σ x = τ x := h x (by simp)
    simp only [h1])

/-- Separated spins may be replaced by their predictions. -/
theorem critMean_mul_spins {I : Type} [DecidableEq I] {ρ : ℝ} (hρ : 0 < ρ) (s : Finset I) {X : I → Site}
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * ρ + 1 ≤ ‖scaled 1 (X i - X j)‖) {G : (Site → Bool) → ℝ} (hG : IsLocal G)
    (hGd : DependsOn G {y | ∀ j ∈ s, ρ ≤ ‖scaled 1 (y - X j)‖}) :
    critMean (fun σ => G σ * ∏ j ∈ s, spin (σ (X j))) = critMean fun σ => G σ * ∏ j ∈ s, rimSpin ρ (X j) σ := by
  induction s using Finset.induction_on generalizing G with
  | empty => rfl
  | insert a s ha ih =>
    have hne : ∀ j ∈ s, j ≠ a := fun j hj h => ha (h ▸ hj)
    have hoff : {y | ∀ j ∈ insert a s, ρ ≤ ‖scaled 1 (y - X j)‖} ⊆ ((eBall (X a) ρ : Finset Site) : Set Site)ᶜ :=
      fun y hy hy' => absurd (mem_eBall.mp (Finset.mem_coe.mp hy')) (not_lt.mpr (hy a (Finset.mem_insert_self a s)))
    have hbd : DependsOn (fun σ : Site → Bool => ∏ j ∈ s, spin (σ (X j))) ((eBall (X a) ρ : Finset Site) : Set Site)ᶜ := by
      refine dependsOn_prod_family s fun j hj σ τ hστ => ?_
      have h1 : σ (X j) = τ (X j) := hστ _ fun hy => by
        have h2 := hsep j (Finset.mem_insert_of_mem hj) a (Finset.mem_insert_self a s) (hne j hj)
        have h3 := mem_eBall.mp (Finset.mem_coe.mp hy)
        linarith
      simp only [h1]
    have hself : DependsOn (fun σ : Site → Bool => spin (σ (X a))) ((eBall (X a) ρ ∪ eRim (X a) ρ : Finset Site) : Set Site) :=
      fun σ τ hστ => by
        have h1 : σ (X a) = τ (X a) := hστ _ (Finset.mem_coe.mpr (Finset.mem_union_left _ (mem_eBall.mpr (by
          rwa [sub_self, scaled_zero, norm_zero]))))
        simp only [h1]
    have h1 := couplingMean_mul_eq isCoupling_critical' (encloses_eRim (X a) hρ.le) hself
      (hG.mul' (isLocal_prod_family s fun j => isLocal_spinAt (X j)))
      (dependsOn_fun_mul (dependsOn_weaken hGd hoff) hbd)
    have h2 := ih (fun i hi j hj => hsep i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (G := fun σ => G σ * rimSpin ρ (X a) σ) (hG.mul' (isLocal_rimSpin ρ (X a)))
      (dependsOn_fun_mul (dependsOn_weaken hGd fun y hy j hj => hy j (Finset.mem_insert_of_mem hj)) (by
        intro σ τ hστ
        refine dependsOn_predict _ _ _ fun y hy => hστ y fun j hj => ?_
        have h3 := (mem_eRim.mp (Finset.mem_coe.mp hy)).2
        have h4 := hsep a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) (hne j hj).symm
        have h5 := norm_scaled_sub_le (X j) (X a) y
        rw [norm_scaled_sub_comm y (X a)] at h5
        linarith))
    calc critMean (fun σ => G σ * ∏ j ∈ insert a s, spin (σ (X j)))
        = critMean fun σ => spin (σ (X a)) * (G σ * ∏ j ∈ s, spin (σ (X j))) := by
          refine congrArg _ (funext fun σ => ?_)
          rw [Finset.prod_insert ha]
          ring
      _ = critMean fun σ => rimSpin ρ (X a) σ * (G σ * ∏ j ∈ s, spin (σ (X j))) := h1
      _ = critMean fun σ => G σ * rimSpin ρ (X a) σ * ∏ j ∈ s, spin (σ (X j)) :=
          congrArg _ (funext fun σ => by ring)
      _ = _ := h2
      _ = _ := by
          refine congrArg _ (funext fun σ => ?_)
          rw [Finset.prod_insert ha]
          ring

/-- For all large `r` the prediction of a spin from the distance `a r` is at most a constant times `s_r / r³`. -/
theorem exists_rimSpin_bound (hin : ThermalInputs Δ E) {a : ℝ} (ha : 0 < a) : ∃ M : ℝ, 0 < M ∧ ∀ᶠ r : ℝ in atTop,
    ∀ x σ, r ^ 3 / criticalScale r * |rimSpin (a * r) x σ| ≤ M := by
  obtain ⟨C₅, hC₅, hspin⟩ := exists_predict_spin_rim hin.critical hin.odds
  obtain ⟨Cs, hCs, hs⟩ := exists_spinScale_le hin.critical
  obtain ⟨ε, K, hA⟩ := exists_avgBounds criticalCoupling_nonneg hin.critical.pair hin.critical.ratio
  have hK : 0 < K := by linarith [hA.one_le]
  set q : ℝ := min (a / 4) (1 / 2) with hq
  have hq0 : 0 < q := lt_min (by positivity) (by norm_num)
  set C₆ : ℝ := √(K * (4 / q) ^ (3 / 2 : ℝ)) with hC₆
  have hqt : Tendsto (fun r : ℝ => q * r) atTop atTop := tendsto_id.const_mul_atTop hq0
  refine ⟨C₅ * C₆ * Cs + 1, by positivity, ?_⟩
  filter_upwards [hs, hqt.eventually_ge_atTop 2, eventually_ge_atTop 1] with r h1 h2 hr x σ
  have hr0 : 0 < r := by linarith
  have hsr := criticalScale_pos hr
  set m : ℕ := ⌈r⌉₊ with hm
  set j : ℕ := ⌊q * r⌋₊ with hj
  have hmr : r ≤ m := Nat.le_ceil r
  have hm2 : (m : ℝ) ≤ 2 * r := by linarith [Nat.ceil_lt_add_one hr0.le]
  have hj1 : 1 ≤ j := Nat.le_floor (by push_cast; linarith)
  have hjr : (j : ℝ) ≤ q * r := Nat.floor_le (by positivity)
  have hj2 : q * r / 2 ≤ j := by linarith [Nat.lt_floor_add_one (q * r)]
  have hjm : j ≤ m := by
    have h3 : (j : ℝ) ≤ m := hjr.trans (le_trans (by nlinarith [min_le_right (a / 4) (1 / 2 : ℝ)]) hmr)
    exact_mod_cast h3
  have h3 := hspin _ isCoupling_critical' x (a * r) j hj1 (by nlinarith [min_le_left (a / 4) (1 / 2 : ℝ)]) σ
  have hAm : 0 ≤ cubeAverage criticalCorr m := (avg_pos criticalCoupling_nonneg (by omega)).le
  have h4 : cubeAverage criticalCorr j ≤ K * (4 / q) ^ (3 / 2 : ℝ) * cubeAverage criticalCorr m := by
    refine (hA.growth j m hj1 hjm).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK.le) hAm)
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    have hjp : (0 : ℝ) < j := by exact_mod_cast hj1
    rw [div_le_div_iff₀ hjp hq0]
    nlinarith
  have h5 : √(cubeAverage criticalCorr j) ≤ C₆ * √(cubeAverage criticalCorr m) := by
    rw [hC₆, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt h4
  have h6 : r ^ 3 * √(cubeAverage criticalCorr m) ≤ Cs * criticalScale r := by
    refine le_trans ?_ h1
    rw [spinScale]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0.le hmr 3) (Real.sqrt_nonneg _)
  have h7 : r ^ 3 * |rimSpin (a * r) x σ| ≤ C₅ * C₆ * Cs * criticalScale r := by
    calc r ^ 3 * |rimSpin (a * r) x σ| ≤ r ^ 3 * (C₅ * (C₆ * √(cubeAverage criticalCorr m))) :=
          mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h5 hC₅.le)) (by positivity)
      _ = C₅ * C₆ * (r ^ 3 * √(cubeAverage criticalCorr m)) := by ring
      _ ≤ C₅ * C₆ * (Cs * criticalScale r) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ hsr]
  nlinarith

/-- The spins `X` and the bonds `e` are at mutual distances at least `η r`. -/
structure FarSlots (η r : ℝ) (X : Fin p → Site) (e : Fin k → Site × Fin 3) : Prop where
  spins : ∀ i j, i ≠ j → η ≤ ‖scaled r (X i) - scaled r (X j)‖
  mixed : ∀ i j, η ≤ ‖scaled r (X i) - scaled r (e j).1‖
  bonds : ∀ i j, i ≠ j → η ≤ ‖scaled r (e i).1 - scaled r (e j).1‖

/-- The mean of separated spins and bonds. -/
theorem abs_critMean_points_le {η r Ms Mb : ℝ} (hr : 0 < r) (hη : 16 ≤ η * r) (hMs : 0 ≤ Ms) (hMb : 0 ≤ Mb)
    (hs : ∀ x σ, |rimSpin (η / 4 * r) x σ| ≤ Ms) (hb : ∀ e : Site × Fin 3, ∀ σ, |rimBond (η / 4 * r) e σ| ≤ Mb)
    {X : Fin p → Site} {e : Fin k → Site × Fin 3} (h : FarSlots η r X e) (S : Finset (Fin p)) (T : Finset (Fin k)) :
    |critMean fun σ => (∏ i ∈ S, spin (σ (X i))) * ∏ j ∈ T, labelBond (e j) σ| ≤ Ms ^ S.card * Mb ^ T.card := by
  have hdist : ∀ x y : Site, η ≤ ‖scaled r x - scaled r y‖ → η * r ≤ ‖scaled 1 (x - y)‖ := fun x y hxy => by
    rw [norm_scaled_one_sub hr, mul_comm]
    exact mul_le_mul_of_nonneg_left hxy hr.le
  have hsl : IsLocal fun σ : Site → Bool => ∏ i ∈ S, spin (σ (X i)) := isLocal_prod_family S fun i => isLocal_spinAt (X i)
  have h1 := critMean_mul_bonds (show 4 ≤ η / 4 * r by linarith) T (e := e) (fun i _ j _ hij => by
      linarith [hdist _ _ (h.bonds i j hij)]) hsl (by
    refine dependsOn_prod_family S fun i _ σ τ hστ => ?_
    have h2 : σ (X i) = τ (X i) := hστ _ fun j _ => by linarith [hdist _ _ (h.mixed i j)]
    simp only [h2])
  have hbl : IsLocal fun σ => ∏ j ∈ T, rimBond (η / 4 * r) (e j) σ := isLocal_prod_family T fun j => isLocal_rimBond _ _
  have h3 := critMean_mul_spins (ρ := η / 4 * r) (by linarith) S (X := X) (fun i _ j _ hij => by
      linarith [hdist _ _ (h.spins i j hij)]) hbl (by
    refine dependsOn_prod_family T fun j _ σ τ hστ => dependsOn_predict _ _ _ fun y hy => hστ y fun i _ => ?_
    have h4 := (mem_eRim.mp (Finset.mem_coe.mp hy)).2
    have h5 := norm_scaled_sub_le (X i) (e j).1 y
    have h6 := hdist _ _ (h.mixed i j)
    rw [norm_scaled_sub_comm y (e j).1] at h5
    rw [norm_scaled_sub_comm (e j).1 (X i)] at h6
    linarith)
  have h7 : (critMean fun σ => (∏ i ∈ S, spin (σ (X i))) * ∏ j ∈ T, labelBond (e j) σ)
      = critMean fun σ => (∏ j ∈ T, rimBond (η / 4 * r) (e j) σ) * ∏ i ∈ S, rimSpin (η / 4 * r) (X i) σ := by
    rw [h1, ← h3]
    exact congrArg _ (funext fun σ => mul_comm _ _)
  rw [h7]
  refine (abs_couplingMean_le _ _).trans ?_
  have hsl' : IsLocal fun σ => ∏ i ∈ S, rimSpin (η / 4 * r) (X i) σ := isLocal_prod_family S fun i => isLocal_rimSpin _ _
  refine (couplingMean_mono _ (hbl.mul' hsl').abs (isLocal_const (Ms ^ S.card * Mb ^ T.card)) fun σ => ?_).trans
    (couplingMean_const _ _).le
  rw [abs_mul, Finset.abs_prod, Finset.abs_prod, mul_comm, ← Finset.prod_const, ← Finset.prod_const]
  exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hs _ σ)
    (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hb _ σ) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    (Finset.prod_nonneg fun _ _ => hMs)

/-- The cumulant of `p` spins, as one factor, and `k` bonds, in critical units. -/
noncomputable def pointCumulant (Dn : ℝ → ℝ) (r : ℝ) (X : Fin p → Site) (e : Fin k → Site × Fin 3) : ℝ :=
  (r ^ 3 / criticalScale r) ^ p * (Dn r)⁻¹ ^ k * bondCumulant (coupling criticalCoupling) X e

theorem pointCumulant_eq (Dn : ℝ → ℝ) (r : ℝ) (X : Fin p → Site) (e : Fin k → Site × Fin 3) :
    pointCumulant Dn r X e = cumulantOf (fun B : Finset (Fin (k + 1)) => ((if 0 ∈ B then (r ^ 3 / criticalScale r) ^ p else 1)
      * (Dn r)⁻¹ ^ (tailSet B).card) * critMean fun σ =>
        (if 0 ∈ B then ∏ i, spin (σ (X i)) else 1) * ∏ j ∈ tailSet B, labelBond (e j) σ) Finset.univ := by
  set a : Fin (k + 1) → ℝ := Fin.cons ((r ^ 3 / criticalScale r) ^ p) fun _ => (Dn r)⁻¹ with ha
  set Y : Fin (k + 1) → (Site → Bool) → ℝ := Fin.cons (fun σ => ∏ i, spin (σ (X i))) fun j => labelBond (e j) with hY
  have h1 : ∀ B : Finset (Fin (k + 1)), ((if 0 ∈ B then (r ^ 3 / criticalScale r) ^ p else 1)
      * (Dn r)⁻¹ ^ (tailSet B).card) * (critMean fun σ =>
        (if 0 ∈ B then ∏ i, spin (σ (X i)) else 1) * ∏ j ∈ tailSet B, labelBond (e j) σ)
      = (∏ i ∈ B, a i) * ∫ σ, ∏ i ∈ B, Y i σ ∂(couplingState (coupling criticalCoupling) : Measure (Site → Bool)) := by
    intro B
    have h2 : ∏ i ∈ B, a i = (if 0 ∈ B then (r ^ 3 / criticalScale r) ^ p else 1) * (Dn r)⁻¹ ^ (tailSet B).card := by
      rw [prod_block]
      simp only [ha, Fin.cons_zero, Fin.cons_succ, Finset.prod_const]
    have h3 : (fun σ => ∏ i ∈ B, Y i σ)
        = fun σ => (if 0 ∈ B then ∏ i, spin (σ (X i)) else 1) * ∏ j ∈ tailSet B, labelBond (e j) σ := by
      funext σ
      rw [prod_block fun i => Y i σ]
      simp only [hY, Fin.cons_zero, Fin.cons_succ]
    rw [h2, h3]
    rfl
  simp only [h1]
  rw [cumulantOf_scale, pointCumulant, bondCumulant, bondVariable,
    jointCumulant_labelBond (isLocal_spinProd X) e, jointCumulant_eq_cumulantOf]
  congr 1
  simp only [ha, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The cumulant of separated spins and bonds is bounded in critical units,** for all large `r`. -/
theorem BondRule.exists_point_bound (h : BondRule b φ Dn c C) (hin : ThermalInputs Δ E) {η : ℝ} (hη : 0 < η) (p k : ℕ) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ᶠ r in atTop, ∀ (X : Fin p → Site) (e : Fin k → Site × Fin 3), FarSlots η r X e →
      |pointCumulant Dn r X e| ≤ B₀ := by
  have ha : 0 < η / 4 := by positivity
  obtain ⟨Mb, hMb, hb⟩ := h.exists_rim_bound hin ha
  obtain ⟨Ms, hMs, hs⟩ := exists_rimSpin_bound hin ha
  set U : ℝ := max 1 Ms ^ p * max 1 Mb ^ k with hU
  have h1s : 1 ≤ max 1 Ms ^ p := one_le_pow₀ (le_max_left _ _)
  have h1b : 1 ≤ max 1 Mb ^ k := one_le_pow₀ (le_max_left _ _)
  have hU1 : 1 ≤ U := by nlinarith
  obtain ⟨B₀, hB₀, hB⟩ := exists_cumulantOf_le (Finset.univ : Finset (Fin (k + 1))) hU1
  refine ⟨B₀, hB₀, ?_⟩
  filter_upwards [hb, hs, (tendsto_id.const_mul_atTop hη).eventually_ge_atTop 16, eventually_ge_atTop 1]
    with r h2 h3 h4 hr X e hfar
  have hr0 : 0 < r := by linarith
  have hsr := criticalScale_pos hr
  rw [pointCumulant_eq]
  refine hB _ fun B => ?_
  have hq : 0 < r ^ 3 / criticalScale r := by positivity
  have hs' : ∀ x σ, |rimSpin (η / 4 * r) x σ| ≤ Ms / (r ^ 3 / criticalScale r) := fun x σ => by
    rw [le_div_iff₀ hq, mul_comm]
    exact h3 x σ
  have hD := h2.1
  have hcard : (tailSet B).card ≤ k := (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
  have hMt : Mb ^ (tailSet B).card ≤ max 1 Mb ^ k := (pow_le_pow_left₀ hMb.le (le_max_right _ _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) hcard)
  have hMp : Ms ^ p ≤ max 1 Ms ^ p := pow_le_pow_left₀ hMs.le (le_max_right _ _) _
  have hmain := fun S : Finset (Fin p) => abs_critMean_points_le hr0 (by simpa using h4)
    (show 0 ≤ Ms / (r ^ 3 / criticalScale r) by positivity) (mul_nonneg hMb.le hD.le) hs' h2.2 hfar S (tailSet B)
  have hfin : ∀ S : Finset (Fin p), (r ^ 3 / criticalScale r) ^ S.card * (Dn r)⁻¹ ^ (tailSet B).card
      * ((Ms / (r ^ 3 / criticalScale r)) ^ S.card * (Mb * Dn r) ^ (tailSet B).card)
        = Ms ^ S.card * Mb ^ (tailSet B).card := fun S => by
    have h7 : r ^ 3 / criticalScale r * (Ms / (r ^ 3 / criticalScale r)) = Ms := mul_div_cancel₀ _ hq.ne'
    have h8 : (Dn r)⁻¹ * (Mb * Dn r) = Mb := by field_simp
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, h7, h8]
  rw [abs_mul]
  by_cases h0 : (0 : Fin (k + 1)) ∈ B
  · simp only [if_pos h0]
    rw [abs_of_nonneg (by positivity)]
    have h5 := hmain Finset.univ
    have h6 := hfin Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at h5 h6
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (h6.le.trans ?_)
    exact mul_le_mul hMp hMt (by positivity) (by positivity)
  · simp only [if_neg h0]
    rw [abs_of_nonneg (by positivity)]
    have h5 := hmain ∅
    have h6 := hfin ∅
    simp only [Finset.card_empty, pow_zero, Finset.prod_empty, one_mul] at h5 h6
    simp only [one_mul]
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (h6.le.trans ?_)
    nlinarith

end IsingMag
