-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.PairCovariance
public import IsingMag.Lattice.Objects
public import IsingMag.Thermal.Coupling
public import IsingMag.Units.TreeBound
public import IsingMag.Limit.GapFamily

/-!
# Plus spins on a finite set

`plusPin β P i` is the mean of the spin at `i` in infinite volume, given plus spins on `P`.
* `unit71_plusOn_le`: the same mean in a finite cube is at most `plusPin β P i`.
* `unit71_mean_pair_le`: for `φ ≥ 0` that depends on the spins in `P`, and `a`, `b` off `P`, the mean of
  `φ σ_a σ_b` is at most the mean of `φ` times `G(b - a) + plusPin β P a * plusPin β P b`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {β : ℝ}

/-- The mean of a spin does not decrease when the box grows and the nonnegative field is raised. -/
theorem unit71_boxMean_mono (hβ : 0 ≤ β) {Λ Λ' : Finset Site} (hΛ : Λ ⊆ Λ') {g g' : Site → ℝ}
    (hg : ∀ y, 0 ≤ g y) (hgg : ∀ y ∈ Λ, g y ≤ g' y) (hg' : ∀ y, 0 ≤ g' y) {x : Site} (hx : x ∈ Λ) :
    boxMean β Λ g x ≤ boxMean β Λ' g' x := by
  let p : Λ' → Prop := fun v => (v : Site) ∈ Λ
  let cut : Λ' → Λ' → ℝ := fun u v => if p u ∧ p v then coupling β u v else 0
  let k : Λ' → ℝ := fun u => if p u then g u else 0
  have hcut0 : ∀ u v, 0 ≤ cut u v := fun u v => by
    simp only [cut]; split_ifs
    · exact coupling_nonneg hβ _ _
    · exact le_rfl
  have hcutle : ∀ u v, cut u v ≤ coupling β u v := fun u v => by
    simp only [cut]; split_ifs
    · exact le_rfl
    · exact coupling_nonneg hβ _ _
  have hcutsymm : ∀ u v, cut u v = cut v u := fun u v => by
    simp only [cut, and_comm (a := p u), coupling_comm β u v]
  let F : ({v // p v} → Bool) → ℝ := fun ξ => spin (ξ ⟨⟨x, hΛ hx⟩, hx⟩)
  let e : {v : Λ' // p v} ≃ Λ :=
    { toFun := fun v => ⟨v.1.1, v.2⟩
      invFun := fun w => ⟨⟨w.1, hΛ w.2⟩, w.2⟩
      left_inv := fun v => rfl
      right_inv := fun w => rfl }
  have hinside : ∀ η, inducedField p cut k η = fun u : {v // p v} => k u.1 := by
    intro η
    funext u
    rw [inducedField]
    rw [Finset.sum_eq_zero fun v _ => by simp only [cut, v.2, and_false, if_false, zero_mul], add_zero]
  have hsmall : gibbsMean (fun u v : {v // p v} => cut u v) (fun u : {v // p v} => k u.1) F = boxMean β Λ g x := by
    rw [boxMean, boxExpect, ← gibbsMean_relabel e (fun u v => cut u v) (fun u v : Λ => coupling β u v)
      (fun u : {v // p v} => k u.1) (fun u : Λ => g u) (fun u v => ?_) (fun u => ?_)]
    · congr 1
      funext σ
      rw [unit71_extend_of_mem _ hx]
      rfl
    · simp only [cut, u.2, v.2, and_self, if_true]
      rfl
    · simp only [k, u.2, if_true]
      rfl
  have hprod : (fun σ : Λ' → Bool => spin (σ ⟨x, hΛ hx⟩)) = spinProd (Pi.single (⟨x, hΛ hx⟩ : Λ') 1) := by
    funext σ
    rw [spinProd_single]
  calc boxMean β Λ g x ≤ gibbsMean cut k (fun σ => F fun v => σ v) :=
        le_gibbsMean_of_conditional p cut hcutsymm k F _ fun η => by rw [hinside, hsmall]
    _ = gibbsMean cut k (spinProd (Pi.single (⟨x, hΛ hx⟩ : Λ') 1)) := by rw [← hprod]
    _ ≤ gibbsMean (fun u v : Λ' => coupling β u v) (fun u : Λ' => g' u)
          (spinProd (Pi.single (⟨x, hΛ hx⟩ : Λ') 1)) :=
        gibbsMean_spinProd_mono _ _ hcut0 hcutle _ _
          (fun u => by simp only [k]; split_ifs <;> [exact hg _; exact le_rfl])
          (fun u => by
            simp only [k]; split_ifs with h
            · exact hgg _ h
            · exact hg' _) _
    _ = boxMean β Λ' g' x := by
        rw [← hprod, boxMean, boxExpect]
        congr 1
        funext σ
        rw [unit71_extend_of_mem _ (hΛ hx)]

/-- The field of plus spins on `P` in the box `Λ`. -/
theorem unit71_plusField_nonneg (hβ : 0 ≤ β) (Λ P : Finset Site) (y : Site) :
    0 ≤ pinnedField β Λ P 0 (fun _ => true) y := by
  rw [pinnedField]
  exact add_nonneg le_rfl (Finset.sum_nonneg fun u _ => mul_nonneg (coupling_nonneg hβ _ _)
    (by norm_num [spin]))

theorem unit71_boxPin_eq (Λ P : Finset Site) (η : Site → Bool) {i : Site} (hi : i ∈ Λ \ P) :
    boxPin β Λ 0 P η (fun σ => spin (σ i)) = boxMean β (Λ \ P) (pinnedField β Λ P 0 η) i :=
  boxPin_eq_boxExpect β Λ P 0 η fun _ _ h => congrArg spin (h i hi)

theorem unit71_boxPin_mem (hβ : 0 ≤ β) {Λ P : Finset Site} (η : Site → Bool) {i : Site} (hi : i ∈ Λ)
    (hP : i ∈ P) : boxPin β Λ 0 P η (fun σ => spin (σ i)) = spin (η i) := by
  rw [boxPin]
  have h := pinMean_const (isSpinWeight_box hβ Λ 0) (Subtype.val ⁻¹' (P : Set Site) : Set Λ) (fun v => η v)
    (spin (η i))
  rw [← h]
  refine pinMean_congr _ (fun x _ => rfl) fun σ hσ => ?_
  rw [unit71_extend_of_mem _ hi, hσ ⟨i, hi⟩ hP]

theorem unit71_boxPin_mono (hβ : 0 ≤ β) {Λ Λ' : Finset Site} (hΛ : Λ ⊆ Λ') (P : Finset Site) {i : Site}
    (hi : i ∈ Λ) : boxPin β Λ 0 P (fun _ => true) (fun σ => spin (σ i))
      ≤ boxPin β Λ' 0 P (fun _ => true) (fun σ => spin (σ i)) := by
  by_cases hP : i ∈ P
  · rw [unit71_boxPin_mem hβ _ hi hP, unit71_boxPin_mem hβ _ (hΛ hi) hP]
  · rw [unit71_boxPin_eq Λ P _ (Finset.mem_sdiff.mpr ⟨hi, hP⟩),
      unit71_boxPin_eq Λ' P _ (Finset.mem_sdiff.mpr ⟨hΛ hi, hP⟩)]
    refine unit71_boxMean_mono hβ (Finset.sdiff_subset_sdiff hΛ subset_rfl)
      (unit71_plusField_nonneg hβ Λ P) (fun y _ => ?_) (unit71_plusField_nonneg hβ Λ' P)
      (Finset.mem_sdiff.mpr ⟨hi, hP⟩)
    rw [pinnedField, pinnedField]
    refine add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.inter_subset_inter_right hΛ) fun u _ _ => ?_) _
    exact mul_nonneg (coupling_nonneg hβ _ _) (by norm_num [spin])

theorem unit71_tendsto_boxPin (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) (P : Finset Site) (i : Site) :
    Tendsto (fun n => boxPin β (cube n) 0 P (fun _ => true) (fun σ => spin (σ i))) atTop
      (𝓝 (plusPin β P i)) := by
  have hJ := unit71_isCoupling hβ
  have hloc := isLocal_agreeOn P fun _ => true
  have hpos := couplingMean_agreeOn_pos (gap_isCoupling hβ hβc) P fun _ => true
  have h1 := tendsto_freeMean hJ (hloc.mul' (isLocal_spin i))
  have h2 := tendsto_freeMean hJ hloc
  have h3 : Tendsto (fun n => freeMean (coupling β) (cube n) (fun σ => agreeOn (P : Set Site) (fun _ => true) σ
      * spin (σ i)) / freeMean (coupling β) (cube n) (agreeOn (P : Set Site) fun _ => true)) atTop
      (𝓝 ((couplingMean (coupling β) fun σ => agreeOn (P : Set Site) (fun _ => true) σ * spin (σ i))
        / couplingMean (coupling β) (agreeOn (P : Set Site) fun _ => true))) := h1.div h2 hpos.ne'
  have h4 : plusPin β P i = (couplingMean (coupling β) fun σ => agreeOn (P : Set Site) (fun _ => true) σ
      * spin (σ i)) / couplingMean (coupling β) (agreeOn (P : Set Site) fun _ => true) := rfl
  rw [h4]
  refine h3.congr' ?_
  filter_upwards [unit71_eventually_mem P] with n hn
  have h5 := boxPin_eq_div hβ (cube n) 0 (P := (P : Set Site)) (fun x hx => hn hx) (fun _ => true)
    fun σ => spin (σ i)
  rw [h5]
  rfl

theorem unit71_boxPin_le (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) (P : Finset Site) {n : ℕ} {i : Site}
    (hi : i ∈ cube n) : boxPin β (cube n) 0 P (fun _ => true) (fun σ => spin (σ i)) ≤ plusPin β P i :=
  ge_of_tendsto (unit71_tendsto_boxPin hβ hβc P i) (by
    filter_upwards [eventually_ge_atTop n] with m hm
    exact unit71_boxPin_mono hβ (cube_mono hm) P hi)

theorem unit71_boxPin_nonneg (hβ : 0 ≤ β) (P : Finset Site) {Λ : Finset Site} {i : Site} (hi : i ∈ Λ) :
    0 ≤ boxPin β Λ 0 P (fun _ => true) (fun σ => spin (σ i)) := by
  by_cases hP : i ∈ P
  · rw [unit71_boxPin_mem hβ _ hi hP]; norm_num [spin]
  · have hmem : i ∈ Λ \ P := Finset.mem_sdiff.mpr ⟨hi, hP⟩
    rw [unit71_boxPin_eq Λ P _ hmem, boxMean, boxExpect]
    have h := gibbsMean_spinProd_nonneg (fun u v : (Λ \ P : Finset Site) => coupling β u v)
      (fun u v => coupling_nonneg hβ _ _) (fun u => pinnedField β Λ P 0 (fun _ => true) u)
      (fun u => unit71_plusField_nonneg hβ Λ P u) (Pi.single ⟨i, hmem⟩ 1)
    have e : spinProd (Pi.single (⟨i, hmem⟩ : (Λ \ P : Finset Site)) 1)
        = fun σ => spin (extend (Λ \ P) σ i) := by
      funext σ
      rw [spinProd_single, unit71_extend_of_mem _ hmem]
    rwa [e] at h

theorem unit71_plusPin_nonneg (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) (P : Finset Site) (i : Site) :
    0 ≤ plusPin β P i := by
  obtain ⟨n, hn⟩ := (unit71_eventually_mem {i}).exists
  have hi : i ∈ cube n := hn (by simp)
  exact (unit71_boxPin_nonneg hβ P hi).trans (unit71_boxPin_le hβ hβc P hi)

theorem unit71_regionWeight_eq {V : Type*} [Fintype V] (J : V → V → ℝ) :
    regionWeight J Finset.univ = weight J 0 := by
  funext σ
  simp only [regionWeight, weight, interaction, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]

/-- The mean with plus spins on `P` in a finite cube is at most the one in infinite volume. -/
theorem unit71_plusOn_le (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) (P : Finset Site) {n : ℕ} {i : Site}
    (hi : i ∈ cube n) {T : Finset (cube n)} (hT : ∀ v : cube n, v ∈ T ↔ (v : Site) ∈ P) :
    0 ≤ plusOn (fun u v : cube n => coupling β u v) T ⟨i, hi⟩ ∧
      plusOn (fun u v : cube n => coupling β u v) T ⟨i, hi⟩ ≤ plusPin β P i := by
  have hset : (T : Set (cube n)) = Subtype.val ⁻¹' (P : Set Site) := by
    ext v
    exact hT v
  have h : plusOn (fun u v : cube n => coupling β u v) T ⟨i, hi⟩
      = boxPin β (cube n) 0 P (fun _ => true) (fun σ => spin (σ i)) := by
    rw [plusOn, unit71_regionWeight_eq, hset, boxPin]
    congr 1
    funext σ
    rw [unit71_extend_of_mem _ hi]
  rw [h]
  exact ⟨unit71_boxPin_nonneg hβ P hi, unit71_boxPin_le hβ hβc P hi⟩

/-- The mean of a pair of spins off `P`, for arbitrary given spins on `P`. -/
theorem unit71_boxPin_pair_le (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) {P : Finset Site} {n : ℕ}
    {a b : Site} (ha : a ∈ cube n) (hb : b ∈ cube n) (haP : a ∉ P) (hbP : b ∉ P) (η : Site → Bool) :
    boxPin β (cube n) 0 P η (bondSpin a b)
      ≤ thermalPair β (b - a) + plusPin β P a * plusPin β P b := by
  set Λ := cube n with hΛ
  have ha' : a ∈ Λ \ P := Finset.mem_sdiff.mpr ⟨ha, haP⟩
  have hb' : b ∈ Λ \ P := Finset.mem_sdiff.mpr ⟨hb, hbP⟩
  set h := pinnedField β Λ P 0 η with hh
  set k := pinnedField β Λ P 0 (fun _ => true) with hk
  have hhk : ∀ y, |h y| ≤ k y := fun y => by
    rw [hh, hk, pinnedField, pinnedField, Pi.zero_apply, zero_add, zero_add]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [abs_mul, abs_of_nonneg (coupling_nonneg hβ _ _)]
    refine mul_le_mul_of_nonneg_left ?_ (coupling_nonneg hβ _ _)
    cases η u <;> norm_num [spin]
  have hmean : ∀ c ∈ Λ \ P, |boxMean β (Λ \ P) h c| ≤ plusPin β P c := fun c hc => by
    have h1 : boxMean β (Λ \ P) k c ≤ plusPin β P c := by
      rw [hk, ← unit71_boxPin_eq Λ P _ hc]
      exact unit71_boxPin_le hβ hβc P (Finset.mem_sdiff.mp hc).1
    have h2 : ∀ g : Site → ℝ, boxMean β (Λ \ P) g c
        = spinMean (fun u v : (Λ \ P : Finset Site) => coupling β u v) (fun u => g u) ⟨c, hc⟩ := fun g => by
      rw [boxMean, boxExpect, spinMean]
      congr 1
      funext σ
      rw [unit71_extend_of_mem _ hc]
    have h3 := spinMean_mono (fun u v : (Λ \ P : Finset Site) => coupling β u v)
      (fun u v => coupling_nonneg hβ _ _) (g := fun u => h u) (k := fun u => k u)
      (fun u => (abs_le.mp (hhk u)).2) ⟨c, hc⟩
    have h4 := spinMean_mono (fun u v : (Λ \ P : Finset Site) => coupling β u v)
      (fun u v => coupling_nonneg hβ _ _) (g := fun u => -k u) (k := fun u => h u)
      (fun u => (abs_le.mp (hhk u)).1) ⟨c, hc⟩
    rw [spinMean_neg] at h4
    rw [h2] at h1 ⊢
    exact abs_le.mpr ⟨by linarith, h3.trans h1⟩
  have hdep : DependsOn (bondSpin a b) ((Λ \ P : Finset Site) : Set Site) := fun σ τ hστ => by
    rw [bondSpin, bondSpin, hστ a ha', hστ b hb']
  rw [boxPin_eq_boxExpect β Λ P 0 η hdep]
  have hcov := spin_cov_le (V := (Λ \ P : Finset Site)) (fun u v => coupling β u v)
    (fun u v => coupling_comm β u v) (fun u => by simp [coupling, Adjacent])
    (fun u v => coupling_nonneg hβ _ _) (fun u => h u) ⟨a, ha'⟩ ⟨b, hb'⟩
  have e1 : ∀ g : Site → ℝ, boxExpect β (Λ \ P) g (bondSpin a b)
      = gibbsMean (fun u v : (Λ \ P : Finset Site) => coupling β u v) (fun u => g u)
        fun σ => spin (σ ⟨a, ha'⟩) * spin (σ ⟨b, hb'⟩) := fun g => by
    rw [boxExpect]
    congr 1
    funext σ
    rw [bondSpin, unit71_extend_of_mem _ ha', unit71_extend_of_mem _ hb']
  have e2 : ∀ (c : Site) (hc : c ∈ Λ \ P), boxMean β (Λ \ P) h c
      = spinMean (fun u v : (Λ \ P : Finset Site) => coupling β u v) (fun u => h u) ⟨c, hc⟩ := fun c hc => by
    rw [boxMean, boxExpect, spinMean]
    congr 1
    funext σ
    rw [unit71_extend_of_mem _ hc]
  rw [← e1 h, ← e2 a ha', ← e2 b hb'] at hcov
  have h5 : gibbsMean (fun u v : (Λ \ P : Finset Site) => coupling β u v) (fun _ => 0)
      (fun σ => spin (σ ⟨a, ha'⟩) * spin (σ ⟨b, hb'⟩)) ≤ thermalPair β (b - a) := by
    have h6 := boxCorr_mono hβ (Finset.sdiff_subset (s := Λ) (t := P)) ![a, b]
      (by intro i; fin_cases i <;> assumption)
    have h7 := boxCorr_le_stateCorr hβ ![a, b] (n := n) (by intro i; fin_cases i <;> assumption)
    have h8 : stateCorr β 2 ![a, b] = thermalPair β (b - a) := pair_eq_sub hβ a b
    have h9 : boxCorr β (Λ \ P) ![a, b] = boxExpect β (Λ \ P) (fun _ => 0) (bondSpin a b) := by
      rw [boxCorr]
      congr 1
      funext σ
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, bondSpin]
    rw [← e1 fun _ => 0, ← h9, ← h8]
    exact h6.trans h7
  have h10 : boxMean β (Λ \ P) h a * boxMean β (Λ \ P) h b ≤ plusPin β P a * plusPin β P b := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (hmean a ha') (hmean b hb') (abs_nonneg _) (unit71_plusPin_nonneg hβ hβc P a)
  linarith

/-- The mean of a pair of far spins against a nonnegative function of the spins in `P`. -/
theorem unit71_mean_pair_le (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) {P : Finset Site} {a b : Site}
    (haP : a ∉ P) (hbP : b ∉ P) {φ : (Site → Bool) → ℝ} (hφ : DependsOn φ (P : Set Site))
    (hφ0 : ∀ σ, 0 ≤ φ σ) :
    (couplingMean (coupling β) fun σ => φ σ * bondSpin a b σ)
      ≤ couplingMean (coupling β) φ * (thermalPair β (b - a) + plusPin β P a * plusPin β P b) := by
  have hJ := unit71_isCoupling hβ
  have hloc : IsLocal φ := isLocal_of_dependsOn hφ
  refine le_of_tendsto_of_tendsto (tendsto_freeMean hJ (hloc.mul' (isLocal_bondSpin a b)))
    ((tendsto_freeMean hJ hloc).mul_const _) ?_
  filter_upwards [unit71_eventually_mem {a, b}, unit71_eventually_mem P] with n hn hP
  have ha : a ∈ cube n := hn (by simp)
  have hb : b ∈ cube n := hn (by simp)
  set w := weight (fun u v : cube n => coupling β u v) fun u : cube n => (0 : Site → ℝ) u with hw
  have hspin : IsSpinWeight w := isSpinWeight_box hβ (cube n) 0
  let Q : Set (cube n) := Subtype.val ⁻¹' (P : Set Site)
  let η : cube n → Bool := fun _ => true
  have hfree : ∀ F, freeMean (coupling β) (cube n) F = pinMean w ∅ η fun σ => F (extend (cube n) σ) :=
    fun F => by rw [hw, pinMean_empty]; rfl
  rw [hfree, hfree]
  have htower := pinMean_mul_tower hspin (P := ∅) (Q := Q) (Set.empty_subset _) η
    (φ := fun σ => φ (extend (cube n) σ)) (fun σ τ hστ => hφ fun x hx => by
      rw [unit71_extend_of_mem _ (hP hx), unit71_extend_of_mem _ (hP hx)]
      exact hστ ⟨x, hP hx⟩ hx) fun σ => bondSpin a b (extend (cube n) σ)
  rw [htower]
  have hle : ∀ σ : cube n → Bool, pinMean w Q σ (fun σ => bondSpin a b (extend (cube n) σ))
      ≤ thermalPair β (b - a) + plusPin β P a * plusPin β P b := fun σ => by
    have h := unit71_boxPin_pair_le hβ hβc ha hb haP hbP (extend (cube n) σ)
    have e : (fun v : cube n => extend (cube n) σ v) = σ := funext fun v => unit71_extend_of_mem σ v.2
    rw [boxPin, e] at h
    exact h
  refine (pinMean_le_pinMean hspin ∅ η fun σ _ =>
    mul_le_mul_of_nonneg_left (hle σ) (hφ0 _)).trans (le_of_eq ?_)
  rw [hw, pinMean_empty, pinMean_empty]
  simp only [gibbsMean, ← mul_assoc, ← Finset.sum_mul]
  ring

end IsingMag
