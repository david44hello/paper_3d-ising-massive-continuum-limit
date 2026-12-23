-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Star.TupleSums

/-!
# The two bounds in a finite system

`exists_tuple_bounds`: the sum of the absolute cumulants over all positions of `p` spins and `k` bonds is at most
`C ^ (p + k + 1) p! k! V ^ p W ^ k`, and the part with two positions at distance at most `h` is smaller by
`(h / 2 ^ N) ^ (1 / 10)`.  The proof averages over the shifts of the dyadic grids.
-/

@[expose] public section

open Finset

namespace IsingMag

theorem exists_smallRadius {d a : ℕ → ℝ} {Cg CH CM : ℝ} (hg : ScaleGrowth d a Cg) (hCH : 1 ≤ CH) :
    ∃ lam B₅ : ℝ, 0 < lam ∧ ∀ ν q₀, SmallRadius ⟨d, a, lam, ν, q₀⟩ Cg CH CM B₅ := by
  have hCg := hg.one_le
  set c₀ : CellScales := ⟨d, a, 0, 0, 0⟩ with hc₀
  have hC0 : 0 < CellSetup.atomConst c₀ Cg := CellSetup.atomConst_pos (c := c₀) hg
  set B₅ : ℝ := max 1 (max (8 * (32 * Cg ^ 2) + 192 * CellSetup.atomConst c₀ Cg)
    ((2 * CM + 4) ^ 3 + 48 * CM ^ 3 * CellSetup.atomConst c₀ Cg)) with hB₅
  have hB1 : 1 ≤ B₅ := le_max_left _ _
  have hA : 0 ≤ linearConst c₀ Cg CH := by unfold linearConst; positivity
  have hq : 0 ≤ (fineBase ^ 12 - 1)⁻¹ :=
    inv_nonneg.mpr (by linarith [one_lt_pow₀ one_lt_fineBase (show (12 : ℕ) ≠ 0 by norm_num)])
  have hP : 0 ≤ pairConst Cg := by unfold pairConst; positivity
  have hT : 0 ≤ transferConst Cg CH := by unfold transferConst; positivity
  set K₁ : ℝ := 8 * pairConst Cg ^ 2 * (B₅ * linearConst c₀ Cg CH) with hK₁
  set K₂ : ℝ := (3 * pairConst Cg ^ 2 * B₅ ^ 2 + 6 * (fineBase ^ 12 - 1)⁻¹ * transferConst Cg CH
    * pairConst Cg * B₅ ^ 2) * linearConst c₀ Cg CH ^ 2 with hK₂
  have hK1 : 0 ≤ K₁ := by positivity
  have hK2 : 0 ≤ K₂ := by positivity
  set lam : ℝ := 1 / (K₁ + K₂ + 1) with hlam
  have hl : 0 < lam := by positivity
  have hsmall : ∀ K, 0 ≤ K → K ≤ K₁ + K₂ → K * lam ≤ 1 := fun K hK hle => by
    rw [hlam, mul_one_div, div_le_one (by positivity)]; linarith
  refine ⟨lam, B₅, hl, fun ν q₀ => ⟨hl.le, hB1, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), ?_, ?_⟩⟩
  · have := hsmall K₁ hK1 (by linarith)
    refine le_trans (le_of_eq ?_) this
    change 8 * pairConst Cg ^ 2 * (B₅ * linearConst c₀ Cg CH * lam) = K₁ * lam
    rw [hK₁]; ring
  · exact hsmall K₂ hK2 (by linarith)

theorem connectedConst_pos (Cg CM : ℝ) : 0 < CellSetup.connectedConst Cg CM := Real.exp_pos _

theorem pow_self_le (n : ℕ) : (n : ℝ) ^ n ≤ Real.exp 1 ^ n * n.factorial := by
  have h1 := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  rw [div_le_iff₀ (by positivity)] at h1
  rwa [← Real.exp_nat_mul, mul_one]

/-- The product of the inverse radii. -/
theorem inverse_radii_le {lam V : ℝ} (hlam : 0 < lam) (hV : 0 < V) (p : ℕ) :
    1 ≤ (lam / (p * V)) ^ p * ((Real.exp 1 / lam) ^ p * p.factorial * V ^ p) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 := pow_self_le p
  calc 1 = (lam / (p * V)) ^ p * ((1 / lam) ^ p * (p : ℝ) ^ p * V ^ p) := by
        rw [← mul_pow, ← mul_pow, ← mul_pow]
        rw [show lam / (p * V) * (1 / lam * p * V) = 1 by field_simp, one_pow]
    _ ≤ (lam / (p * V)) ^ p * ((1 / lam) ^ p * (Real.exp 1 ^ p * p.factorial) * V ^ p) := by gcongr
    _ = _ := by rw [div_pow (Real.exp 1), div_pow 1, one_pow]; ring

section Family

variable {box : Finset Site} {w : (box → Bool) → ℝ} {d a : ℕ → ℝ} {Cg CH CM lam B₅ : ℝ} {M N p k : ℕ}

/-- The setup for one shift. -/
def shiftSetup (hw : CellWeight box w) (hbox : cube (M + 2 ^ (N + 1)) ⊆ box) (p k : ℕ) (ω : Shift N) :
    CellSetup := ⟨M, p, k, N, ω.site, box, w, hw, hbox⟩

/-- The base site of a slot. -/
def slotBase (τ : (Fin p → cube M) × (Fin k → boxBonds M)) : Fin p ⊕ Fin k → Site :=
  Sum.elim (fun i => (τ.1 i : Site)) fun l => (τ.2 l : Site × Fin 3).1

/-- The absolute cumulant of a tuple. -/
noncomputable def absCumulant (w : (box → Bool) → ℝ) (τ : (Fin p → cube M) × (Fin k → boxBonds M)) : ℝ :=
  |tupleCumulant w (fun i => (τ.1 i : Site)) fun l => (τ.2 l : Site × Fin 3)|

/-- The sum over tuples in `𝒯`, for one shift, with a lower bound `z` for the marks. -/
theorem sum_shift_le (hw : CellWeight box w) (hbox : cube (M + 2 ^ (N + 1)) ⊆ box)
    (hg : ScaleGrowth d a Cg) (hc : CellContraction box w d a CH (2 ^ (N - 1)))
    (hM : (M : ℝ) + 1 ≤ CM * 2 ^ N) {ν : ℕ} {q₀ : Site}
    (hr : SmallRadius ⟨d, a, lam, ν, q₀⟩ Cg CH CM B₅) (hν : ν ≤ N) (ω : Shift N)
    (𝒯 : Finset ((Fin p → cube M) × (Fin k → boxBonds M))) {z : ℝ} (hz0 : 0 ≤ z)
    (hz : ∀ τ ∈ 𝒯, z ≤ markFactor (N - ν) ((shiftSetup hw hbox p k ω).tupleAtoms τ.1 τ.2 univ
      ∩ cellAtoms M p k ω.site ν q₀).card) :
    z * ∑ τ ∈ 𝒯, absCumulant w τ * ((lam / (p * spinScale a (2 ^ N))) ^ p
        * (lam / (k * bondScale d (2 ^ N))) ^ k * ∏ j, shiftProduct ω.site N (slotBase τ j))
      ≤ CellSetup.connectedConst Cg CM := by
  have h1 := CellSetup.sum_tuples_le (s := shiftSetup hw hbox p k ω) (c := ⟨d, a, lam, ν, q₀⟩) hg hc hr hν hM
    𝒯 hz0 hz
  refine le_trans (le_of_eq ?_) h1
  congr 1
  refine sum_congr rfl fun τ _ => ?_
  rw [CellSetup.prod_radius_tuple]
  change _ = absCumulant w τ * _
  congr 2
  refine prod_congr rfl fun j _ => ?_
  rcases j with i | l <;> rfl

open scoped Classical in
/-- Averages over the shifts. -/
theorem average_shift_le {F : (Fin p → cube M) × (Fin k → boxBonds M) → ℝ} (hF : ∀ τ, 0 ≤ F τ)
    {𝒯 : Shift N → Finset ((Fin p → cube M) × (Fin k → boxBonds M))} {Q c₀ : ℝ}
    (hQ : ∀ ω, ∑ τ ∈ 𝒯 ω, F τ * ∏ j, shiftProduct ω.site N (slotBase τ j) ≤ Q)
    (𝒞 : Finset ((Fin p → cube M) × (Fin k → boxBonds M)))
    (hc₀ : ∀ τ ∈ 𝒞, c₀ * Fintype.card (Shift N)
      ≤ ∑ ω ∈ univ.filter (fun ω => τ ∈ 𝒯 ω), ∏ j, shiftProduct ω.site N (slotBase τ j)) :
    c₀ * ∑ τ ∈ 𝒞, F τ ≤ Q := by
  have hcard : (0 : ℝ) < Fintype.card (Shift N) := by
    have : 0 < Fintype.card (Shift N) := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, by positivity⟩⟩
    exact_mod_cast this
  have hpos : ∀ (ω : Shift N) τ, 0 ≤ ∏ j, shiftProduct ω.site N (slotBase (p := p) (k := k) (M := M) τ j) :=
    fun ω τ => prod_nonneg fun j _ => (shiftProduct_pos _ _ _).le
  have h1 : ∑ ω : Shift N, ∑ τ ∈ 𝒯 ω, F τ * ∏ j, shiftProduct ω.site N (slotBase τ j)
      ≤ Fintype.card (Shift N) * Q := by
    refine (sum_le_card_nsmul univ _ Q fun ω _ => hQ ω).trans (le_of_eq ?_)
    rw [card_univ, nsmul_eq_mul]
  have h2 : ∑ ω : Shift N, ∑ τ ∈ 𝒯 ω, F τ * ∏ j, shiftProduct ω.site N (slotBase τ j)
      = ∑ τ, F τ * ∑ ω ∈ univ.filter (fun ω => τ ∈ 𝒯 ω), ∏ j, shiftProduct ω.site N (slotBase τ j) := by
    calc _ = ∑ ω : Shift N, ∑ τ, if τ ∈ 𝒯 ω then F τ * ∏ j, shiftProduct ω.site N (slotBase τ j) else 0 := by
          refine sum_congr rfl fun ω _ => ?_
          rw [sum_ite_mem, univ_inter]
      _ = ∑ τ, ∑ ω : Shift N, if τ ∈ 𝒯 ω then F τ * ∏ j, shiftProduct ω.site N (slotBase τ j) else 0 :=
          sum_comm
      _ = _ := by
          refine sum_congr rfl fun τ _ => ?_
          rw [sum_filter, mul_sum]
          refine sum_congr rfl fun ω _ => ?_
          split_ifs
          · rfl
          · rw [mul_zero]
  have h3 : ∑ τ ∈ 𝒞, F τ * (c₀ * Fintype.card (Shift N))
      ≤ ∑ τ, F τ * ∑ ω ∈ univ.filter (fun ω => τ ∈ 𝒯 ω), ∏ j, shiftProduct ω.site N (slotBase τ j) := by
    refine (sum_le_sum fun τ hτ => mul_le_mul_of_nonneg_left (hc₀ τ hτ) (hF τ)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun τ _ _ =>
      mul_nonneg (hF τ) (sum_nonneg fun ω _ => hpos ω τ)
  rw [← sum_mul] at h3
  rw [h2] at h1
  have h4 : (c₀ * ∑ τ ∈ 𝒞, F τ) * Fintype.card (Shift N) ≤ Q * Fintype.card (Shift N) := by
    calc _ = (∑ τ ∈ 𝒞, F τ) * (c₀ * Fintype.card (Shift N)) := by ring
      _ ≤ _ := h3.trans h1
      _ = _ := by ring
  exact le_of_mul_le_mul_right h4 hcard

/-- Two slots with sites in one cell of the scale `ν` give the mark factor of two atoms. -/
theorem two_le_card_marks (hw : CellWeight box w) (hbox : cube (M + 2 ^ (N + 1)) ⊆ box) (ω : Shift N)
    {ν : ℕ} {q : Site} (τ : (Fin p → cube M) × (Fin k → boxBonds M)) {b b' : Fin p ⊕ Fin k} (hb : b ≠ b')
    {y z : Site} (hy : y ∈ slotSites (fun i => (τ.1 i : Site)) (fun l => (τ.2 l : Site × Fin 3)) b)
    (hz : z ∈ slotSites (fun i => (τ.1 i : Site)) (fun l => (τ.2 l : Site × Fin 3)) b')
    (hyq : y ∈ gridCell ω.site ν q) (hzq : z ∈ gridCell ω.site ν q) :
    2 ≤ ((shiftSetup hw hbox p k ω).tupleAtoms τ.1 τ.2 univ ∩ cellAtoms M p k ω.site ν q).card := by
  set s := shiftSetup hw hbox p k ω with hs
  have hcell : ∀ x : Atom M p k, (∃ y ∈ atomSupport x, y ∈ gridCell ω.site ν q) →
      x ∈ cellAtoms M p k ω.site ν q := fun x hx => by
    unfold cellAtoms
    exact mem_filter.mpr ⟨mem_univ _, hx⟩
  have hmem : ∀ {j : Fin p ⊕ Fin k} {x : Site},
      x ∈ slotSites (fun i => (τ.1 i : Site)) (fun l => (τ.2 l : Site × Fin 3)) j → x ∈ gridCell ω.site ν q →
      s.tupleAtom τ.1 τ.2 j ∈ s.tupleAtoms τ.1 τ.2 univ ∩ cellAtoms M p k ω.site ν q := by
    intro j x hx hxq
    refine mem_inter.mpr ⟨?_, ?_⟩
    · refine (CellSetup.mem_tupleAtoms s τ.1 τ.2).mpr ?_
      rcases j with i | l
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨l, mem_univ l, rfl⟩
    · refine hcell _ ⟨x, ?_, hxq⟩
      exact (Finset.ext_iff.mp (CellSetup.atomSupport_tupleAtom s τ.1 τ.2 j) x).mpr hx
  exact one_lt_card.mpr ⟨_, hmem hy hyq, _, hmem hz hzq, fun h => hb ((s.tupleAtom τ.1 τ.2).injective h)⟩

theorem slotSites_subset_cube (τ : (Fin p → cube M) × (Fin k → boxBonds M)) (j : Fin p ⊕ Fin k) {y : Site}
    (hy : y ∈ slotSites (fun i => (τ.1 i : Site)) (fun l => (τ.2 l : Site × Fin 3)) j) : y ∈ cube M := by
  rcases j with i | l
  · rw [slotSites, mem_singleton] at hy
    rw [hy]; exact (τ.1 i).2
  · have h1 := mem_filter.mp (τ.2 l).2
    rw [slotSites, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact (mem_product.mp h1.1).1
    · exact h1.2

open scoped Classical in
/-- The tuples with two slots in one cell of the scale `ν`. -/
noncomputable def sharedTuples (M N p k ν : ℕ) (ω : Shift N) :
    Finset ((Fin p → cube M) × (Fin k → boxBonds M)) :=
  univ.filter fun τ => ∃ b b' : Fin p ⊕ Fin k, b ≠ b' ∧ ∃ y ∈ slotSites (fun i => (τ.1 i : Site))
    (fun l => (τ.2 l : Site × Fin 3)) b, ∃ z ∈ slotSites (fun i => (τ.1 i : Site))
      (fun l => (τ.2 l : Site × Fin 3)) b', ∃ q, y ∈ gridCell ω.site ν q ∧ z ∈ gridCell ω.site ν q

/-- For one shift, the sum over the tuples with two slots in one cell of the scale `ν`. -/
theorem sum_shared_le (hw : CellWeight box w) (hbox : cube (M + 2 ^ (N + 1)) ⊆ box)
    (hg : ScaleGrowth d a Cg) (hc : CellContraction box w d a CH (2 ^ (N - 1)))
    (hM : (M : ℝ) + 1 ≤ CM * 2 ^ N) (hCM : 0 ≤ CM) (hlam : 0 < lam)
    (hr : ∀ ν q₀, SmallRadius ⟨d, a, lam, ν, q₀⟩ Cg CH CM B₅) {ν : ℕ} (hν : ν ≤ N) (ω : Shift N) :
    ∑ τ ∈ sharedTuples M N p k ν ω, absCumulant w τ * ((lam / (p * spinScale a (2 ^ N))) ^ p
        * (lam / (k * bondScale d (2 ^ N))) ^ k) * ∏ j, shiftProduct ω.site N (slotBase τ j)
      ≤ (2 * CM + 4) ^ 3 * CellSetup.connectedConst Cg CM * (fineBase ^ (10 * (N - ν)))⁻¹ := by
  classical
  have hq := fineBase_pos
  have hC := connectedConst_pos Cg CM
  have hV := (hg.spin_pos (Nat.one_le_two_pow (n := N))).le
  have hW := (hg.bond_pos (Nat.one_le_two_pow (n := N))).le
  set F : (Fin p → cube M) × (Fin k → boxBonds M) → ℝ := fun τ =>
    absCumulant w τ * ((lam / (p * spinScale a (2 ^ N))) ^ p * (lam / (k * bondScale d (2 ^ N))) ^ k
      * ∏ j, shiftProduct ω.site N (slotBase τ j)) with hF
  have hF0 : ∀ τ, 0 ≤ F τ := fun τ => by
    have h1 : 0 ≤ ∏ j, shiftProduct ω.site N (slotBase τ j) := prod_nonneg fun j _ => (shiftProduct_pos _ _ _).le
    have h2 : 0 ≤ absCumulant w τ := abs_nonneg _
    simp only [hF]; positivity
  set z : ℝ := fineBase ^ (310 * (N - ν)) with hz
  have hz0 : 0 < z := pow_pos hq _
  let 𝒮 : Site → Finset ((Fin p → cube M) × (Fin k → boxBonds M)) := fun q => univ.filter fun τ =>
    2 ≤ ((shiftSetup hw hbox p k ω).tupleAtoms τ.1 τ.2 univ ∩ cellAtoms M p k ω.site ν q).card
  have hcell : ∀ q, ∑ τ ∈ 𝒮 q, F τ ≤ CellSetup.connectedConst Cg CM / z := fun q => by
    rw [le_div_iff₀ hz0, mul_comm]
    refine sum_shift_le hw hbox hg hc hM (hr ν q) hν ω (𝒮 q) hz0.le fun τ hτ => le_of_eq ?_
    have h1 := (mem_filter.mp hτ).2
    rw [markFactor, if_neg (by omega), if_neg (by omega)]
  have hcover : ∑ τ ∈ sharedTuples M N p k ν ω, F τ ≤ ∑ q ∈ allCells M ω.site N ν, ∑ τ ∈ 𝒮 q, F τ := by
    have h1 : ∀ τ ∈ sharedTuples M N p k ν ω,
        F τ ≤ ∑ q ∈ allCells M ω.site N ν, if τ ∈ 𝒮 q then F τ else 0 := by
      intro τ hτ
      obtain ⟨b, b', hb, y, hy, y', hy', q, hyq, hyq'⟩ := (mem_filter.mp hτ).2
      have hqcell : q ∈ allCells M ω.site N ν := by
        have h2 : cellIndex ω.site ν y = q := (mem_gridCell_iff.mp hyq).2
        rw [allCells, mem_biUnion]
        exact ⟨cellIndex ω.site N y, mem_image_of_mem _ (slotSites_subset_cube τ b hy),
          h2 ▸ cellIndex_mem_gridDesc ω.site hν y⟩
      have h3 : τ ∈ 𝒮 q := mem_filter.mpr ⟨mem_univ _, two_le_card_marks hw hbox ω τ hb hy hy' hyq hyq'⟩
      have h5 := single_le_sum (f := fun q => if τ ∈ 𝒮 q then F τ else 0) (fun q _ => by
        change 0 ≤ if τ ∈ 𝒮 q then F τ else 0
        by_cases h6 : τ ∈ 𝒮 q
        · rw [if_pos h6]; exact hF0 τ
        · rw [if_neg h6]) hqcell
      exact le_trans (le_of_eq (if_pos h3).symm) h5
    refine (sum_le_sum h1).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun q _ => ?_
    rw [sum_ite_mem]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun τ _ _ => hF0 τ
  have hcard : ((allCells M ω.site N ν).card : ℝ) ≤ (2 * CM + 4) ^ 3 * 8 ^ (N - ν) := by
    have h1 : (allCells M ω.site N ν).card ≤ (topCells M ω.site N).card * 8 ^ (N - ν) :=
      card_biUnion_le_card_mul _ _ _ fun q _ => (card_gridDesc _ _).le
    calc ((allCells M ω.site N ν).card : ℝ) ≤ (topCells M ω.site N).card * 8 ^ (N - ν) := by exact_mod_cast h1
      _ ≤ _ := by gcongr; exact card_topCells_le ω.site hM
  have hz1 : z = 8 ^ (N - ν) * fineBase ^ (10 * (N - ν)) := by
    rw [hz, ← fineBase_pow_three_hundred, ← pow_add]; congr 1; ring
  calc _ = ∑ τ ∈ sharedTuples M N p k ν ω, F τ := sum_congr rfl fun τ _ => by simp only [hF]; ring
    _ ≤ ∑ q ∈ allCells M ω.site N ν, CellSetup.connectedConst Cg CM / z := hcover.trans (sum_le_sum fun q _ => hcell q)
    _ = (allCells M ω.site N ν).card * (CellSetup.connectedConst Cg CM / z) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * CM + 4) ^ 3 * 8 ^ (N - ν) * (CellSetup.connectedConst Cg CM / z) := by gcongr
    _ = _ := by rw [hz1]; field_simp

end Family

open scoped Classical in
/-- The two bounds in a finite system. -/
theorem exists_tuple_bounds {d a : ℕ → ℝ} {Cg CH CM : ℝ} (hg : ScaleGrowth d a Cg) (hCH : 1 ≤ CH)
    (hCM : 0 ≤ CM) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (N M : ℕ) (box : Finset Site) (w : (box → Bool) → ℝ),
      CellWeight box w → cube (M + 2 ^ (N + 1)) ⊆ box → CellContraction box w d a CH (2 ^ (N - 1)) →
      (M : ℝ) + 1 ≤ CM * 2 ^ N → ∀ p k : ℕ,
        ∑ τ : (Fin p → cube M) × (Fin k → boxBonds M), absCumulant w τ
          ≤ C ^ (p + k + 1) * p.factorial * k.factorial * spinScale a (2 ^ N) ^ p * bondScale d (2 ^ N) ^ k ∧
        ∀ h : ℕ, 1 ≤ h → ∑ τ : (Fin p → cube M) × (Fin k → boxBonds M),
            (if CloseSlots h (fun i => (τ.1 i : Site)) (fun l => (τ.2 l : Site × Fin 3)) then absCumulant w τ
              else 0)
          ≤ C ^ (p + k + 1) * p.factorial * k.factorial * spinScale a (2 ^ N) ^ p * bondScale d (2 ^ N) ^ k
            * ((h : ℝ) / 2 ^ N) ^ (1 / 10 : ℝ) := by
  obtain ⟨lam, B₅, hlam, hr⟩ := exists_smallRadius (CM := CM) hg hCH
  have hQ := connectedConst_pos Cg CM
  set Q := CellSetup.connectedConst Cg CM with hQdef
  set J := shiftConstant with hJ
  have hJ0 : 0 ≤ J := div_nonneg (by norm_num) (by linarith [one_lt_fineBase])
  set y₁ : ℝ := Real.exp (2 * J) * (Real.exp 1 / lam) with hy₁
  have hy₁0 : 0 < y₁ := by positivity
  set C : ℝ := 1 + 2 * Q + 4 * (2 * CM + 4) ^ 3 * Q + 2 * y₁ with hC
  have hC1 : 1 ≤ C := by have : 0 ≤ 4 * (2 * CM + 4) ^ 3 * Q := by positivity
                         linarith
  refine ⟨C, hC1, fun N M box w hw hbox hc hM p k => ?_⟩
  have hV := hg.spin_pos (Nat.one_le_two_pow (n := N))
  have hW := hg.bond_pos (Nat.one_le_two_pow (n := N))
  set V := spinScale a (2 ^ N) with hVdef
  set W := bondScale d (2 ^ N) with hWdef
  set Rad : ℝ := (lam / (p * V)) ^ p * (lam / (k * W)) ^ k with hRad
  have hRad0 : 0 ≤ Rad := by positivity
  set T : ℝ := p.factorial * k.factorial * V ^ p * W ^ k with hT
  have hT0 : 0 ≤ T := by positivity
  have hinv : 1 ≤ Rad * ((Real.exp 1 / lam) ^ (p + k) * T) := by
    have h1 := inverse_radii_le hlam hV p
    have h2 := inverse_radii_le hlam hW k
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ _ := mul_le_mul h1 h2 zero_le_one (zero_le_one.trans h1)
      _ = _ := by rw [hRad, hT, pow_add]; ring
  have habs : ∀ τ : (Fin p → cube M) × (Fin k → boxBonds M), 0 ≤ absCumulant w τ := fun τ => abs_nonneg _
  -- from a weighted sum to the sum
  have hunweight : ∀ (𝒞 : Finset ((Fin p → cube M) × (Fin k → boxBonds M))) (c₀ Q' : ℝ), 0 < c₀ → 0 ≤ Q' →
      c₀ * ∑ τ ∈ 𝒞, absCumulant w τ * Rad ≤ Q' →
        ∑ τ ∈ 𝒞, absCumulant w τ ≤ Q' / c₀ * ((Real.exp 1 / lam) ^ (p + k) * T) := by
    intro 𝒞 c₀ Q' hc₀ hQ' hle
    have h1 : ∑ τ ∈ 𝒞, absCumulant w τ * Rad ≤ Q' / c₀ := by rw [le_div_iff₀ hc₀, mul_comm]; exact hle
    have h2 : 0 ≤ ∑ τ ∈ 𝒞, absCumulant w τ := sum_nonneg fun τ _ => habs τ
    calc ∑ τ ∈ 𝒞, absCumulant w τ ≤ (∑ τ ∈ 𝒞, absCumulant w τ) * (Rad * ((Real.exp 1 / lam) ^ (p + k) * T)) :=
          le_mul_of_one_le_right h2 hinv
      _ = (∑ τ ∈ 𝒞, absCumulant w τ * Rad) * ((Real.exp 1 / lam) ^ (p + k) * T) := by rw [← sum_mul]; ring
      _ ≤ _ := by gcongr
  have hcardι : (Fintype.card (Fin p ⊕ Fin k) : ℝ) = p + k := by simp
  -- the first bound, with a smaller constant
  have hstar : ∑ τ : (Fin p → cube M) × (Fin k → boxBonds M), absCumulant w τ ≤ Q * y₁ ^ (p + k) * T := by
    have h1 := average_shift_le (F := fun τ => absCumulant w τ * Rad) (𝒯 := fun _ : Shift N => univ) (Q := Q)
      (c₀ := Real.exp (-(J * (p + k)))) (fun τ => mul_nonneg (habs τ) hRad0) (fun ω => by
        have h2 := sum_shift_le hw hbox hg hc hM (hr N 0) le_rfl ω
          (univ : Finset ((Fin p → cube M) × (Fin k → boxBonds M))) (z := 1) zero_le_one fun τ _ => by
            rw [Nat.sub_self, markFactor]
            split_ifs <;> simp
        rw [one_mul] at h2
        refine le_trans (le_of_eq (sum_congr rfl fun τ _ => ?_)) h2
        rw [hRad]; ring) univ fun τ _ => by
        have h2 := exp_le_sum_prod_shiftProduct N (slotBase τ)
        rw [hcardι] at h2
        simpa using h2
    refine (hunweight univ _ Q (Real.exp_pos _) hQ.le h1).trans ?_
    rw [Real.exp_neg, div_inv_eq_mul]
    have h3 : Real.exp (J * (p + k)) ≤ Real.exp (2 * J) ^ (p + k) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have : (0 : ℝ) ≤ J * (p + k) := by positivity
      push_cast; linarith
    calc Q * Real.exp (J * (p + k)) * ((Real.exp 1 / lam) ^ (p + k) * T)
        ≤ Q * Real.exp (2 * J) ^ (p + k) * ((Real.exp 1 / lam) ^ (p + k) * T) := by gcongr
      _ = _ := by rw [hy₁, mul_pow]; ring
  have hy₁C : y₁ ≤ C := by
    have : 0 ≤ 4 * (2 * CM + 4) ^ 3 * Q := by positivity
    linarith
  have hbig : ∀ Q' : ℝ, 0 ≤ Q' → Q' ≤ C → Q' * y₁ ^ (p + k) * T
      ≤ C ^ (p + k + 1) * p.factorial * k.factorial * V ^ p * W ^ k := by
    intro Q' hQ' hle
    calc Q' * y₁ ^ (p + k) * T ≤ C * C ^ (p + k) * T := by gcongr
      _ = _ := by rw [hT, pow_succ]; ring
  have hCM4 : 0 ≤ 4 * (2 * CM + 4) ^ 3 * Q := by positivity
  refine ⟨hstar.trans (hbig Q hQ.le (by linarith)), fun h hh => ?_⟩
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  set e₀ : ℝ := ((h : ℝ) / 2 ^ N) ^ (1 / 10 : ℝ) with he₀
  have he0 : 0 ≤ e₀ := by positivity
  have h24 : (24 : ℝ) ^ (1 / 10 : ℝ) ≤ 2 := by
    calc (24 : ℝ) ^ (1 / 10 : ℝ) ≤ ((2 : ℝ) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 2 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  have h24e : (24 * (h : ℝ) / 2 ^ N) ^ (1 / 10 : ℝ) ≤ 2 * e₀ := by
    rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]
    gcongr
  rw [← sum_filter]
  set 𝒞 := univ.filter fun τ : (Fin p → cube M) × (Fin k → boxBonds M) =>
    CloseSlots h (fun i => (τ.1 i : Site)) (fun l => (τ.2 l : Site × Fin 3)) with h𝒞
  rcases lt_or_ge (2 ^ N) (24 * h) with hbigh | hsmallh
  · -- `h` is comparable to the top scale
    have h1 : 1 ≤ 2 * e₀ := by
      refine le_trans ?_ h24e
      refine Real.one_le_rpow ?_ (by norm_num)
      rw [one_le_div h2N]
      exact_mod_cast hbigh.le
    calc ∑ τ ∈ 𝒞, absCumulant w τ ≤ ∑ τ, absCumulant w τ :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun τ _ _ => habs τ
      _ ≤ Q * y₁ ^ (p + k) * T * 1 := by rw [mul_one]; exact hstar
      _ ≤ Q * y₁ ^ (p + k) * T * (2 * e₀) := by gcongr
      _ = 2 * Q * y₁ ^ (p + k) * T * e₀ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hbig (2 * Q) (by positivity) (by linarith)) he0
  -- the scale of the marked cells
  set ν := Nat.clog 2 (12 * h) with hν
  have hν1 : 12 * h ≤ 2 ^ ν := Nat.le_pow_clog (by norm_num) _
  have hν2 : 2 ^ ν < 24 * h := by
    have h1 : 2 ^ (ν - 1) < 12 * h := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
    have h2 : 1 ≤ ν := Nat.clog_pos (by norm_num) (by omega)
    have h3 : 2 ^ ν = 2 * 2 ^ (ν - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have hν3 : 1 ≤ ν := Nat.clog_pos (by norm_num) (by omega)
  have hνN : ν ≤ N := ((Nat.pow_lt_pow_iff_right (by norm_num)).mp (hν2.trans_le hsmallh)).le
  set Q' : ℝ := (2 * CM + 4) ^ 3 * Q * (fineBase ^ (10 * (N - ν)))⁻¹ with hQ'
  have hq := fineBase_pos
  have hQ'0 : 0 ≤ Q' := by positivity
  have h1 := average_shift_le (F := fun τ => absCumulant w τ * Rad) (𝒯 := sharedTuples M N p k ν) (Q := Q')
    (c₀ := Real.exp (-(2 * J * (p + k))) / 2) (fun τ => mul_nonneg (habs τ) hRad0)
    (fun ω => sum_shared_le hw hbox hg hc hM hCM hlam hr hνN ω) 𝒞 fun τ hτ => by
      obtain ⟨b, b', hb, y, hy, z, hz, hyz⟩ := (mem_filter.mp hτ).2
      have hyz' : ∀ j, |y j - z j| ≤ h := fun j => by
        have h2 := (dist_pi_le_iff (Nat.cast_nonneg h)).mp hyz j
        rw [Int.dist_eq] at h2
        exact_mod_cast h2
      have h3 := half_shifts_same_cell hν3 hνN hh hν1 hyz'
      have h4 := exp_le_sum_prod_shiftProduct_of_half N (slotBase τ) _ h3
      rw [hcardι] at h4
      refine h4.trans (sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_) fun ω _ _ =>
        prod_nonneg fun j _ => (shiftProduct_pos _ _ _).le)
      obtain ⟨q, hq1, hq2⟩ := (mem_filter.mp hω).2
      exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr
        ⟨mem_univ _, b, b', hb, y, hy, z, hz, q, hq1, hq2⟩⟩
  have h2 := hunweight 𝒞 _ Q' (by positivity) hQ'0 h1
  have h3 : (fineBase ^ (10 * (N - ν)))⁻¹ ≤ 2 * e₀ := by
    refine le_trans ?_ h24e
    rw [fineBase_pow_mul 10 (N - ν), ← Real.inv_rpow (by positivity)]
    have h4 : ((2 : ℝ) ^ (N - ν))⁻¹ ≤ 24 * h / 2 ^ N := by
      have h5 : (2 : ℝ) ^ N = 2 ^ (N - ν) * 2 ^ ν := by rw [← pow_add, Nat.sub_add_cancel hνN]
      have h6 : (2 : ℝ) ^ ν ≤ 24 * h := by exact_mod_cast hν2.le
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, h5]
      calc (2 : ℝ) ^ (N - ν) * 2 ^ ν ≤ 2 ^ (N - ν) * (24 * h) := by gcongr
        _ = _ := by ring
    calc ((2 : ℝ) ^ (N - ν))⁻¹ ^ (((10 : ℕ) : ℝ) / 100) = ((2 : ℝ) ^ (N - ν))⁻¹ ^ (1 / 10 : ℝ) := by
          congr 1; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
  have h5 : Real.exp (2 * J * (p + k)) = Real.exp (2 * J) ^ (p + k) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc ∑ τ ∈ 𝒞, absCumulant w τ
      ≤ Q' / (Real.exp (-(2 * J * (p + k))) / 2) * ((Real.exp 1 / lam) ^ (p + k) * T) := h2
    _ = 2 * (2 * CM + 4) ^ 3 * Q * (fineBase ^ (10 * (N - ν)))⁻¹ * y₁ ^ (p + k) * T := by
        rw [Real.exp_neg, h5, hy₁, mul_pow, hQ']; field_simp
    _ ≤ 2 * (2 * CM + 4) ^ 3 * Q * (2 * e₀) * y₁ ^ (p + k) * T := by gcongr
    _ = 4 * (2 * CM + 4) ^ 3 * Q * y₁ ^ (p + k) * T * e₀ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hbig _ hCM4 (by linarith)) he0

end IsingMag
