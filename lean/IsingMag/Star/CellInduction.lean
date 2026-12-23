-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Star.CellNorms
public import IsingMag.Star.CellRecursion
public import IsingMag.Star.SeriesNorm

/-!
# The induction over the scales

`cell_bounds`: if the radius `lam` is small, the series of every cell at every scale is small in the norm of
its scale, and its nonlinear part is of second order.  `norm_topShift_le` is the same for the top scale.
-/

@[expose] public section

open Finset

namespace IsingMag

/-- The constant `B` of the two weights. -/
noncomputable def pairConst (Cg : ℝ) : ℝ := 4 * Cg ^ 6

/-- The constant `A₀ = 1 + C₆`. -/
noncomputable def linearConst (c : CellScales) (Cg CH : ℝ) : ℝ := 1 + 24 * CH * CellSetup.atomConst c Cg

/-- The constant `C₄` of the transfer. -/
noncomputable def transferConst (Cg CH : ℝ) : ℝ := 2 * Cg ^ 3 * (8 * CH * Cg ^ 2)

/-- The conditions on the radius `lam`, with a constant `B₅` for the number of factors. -/
structure SmallRadius (c : CellScales) (Cg CH CM B₅ : ℝ) : Prop where
  nonneg : 0 ≤ c.lam
  one_le : 1 ≤ B₅
  children : 8 * (32 * Cg ^ 2) + 192 * CellSetup.atomConst c Cg ≤ B₅
  top : (2 * CM + 4) ^ 3 + 48 * CM ^ 3 * CellSetup.atomConst c Cg ≤ B₅
  small : 8 * pairConst Cg ^ 2 * (B₅ * linearConst c Cg CH * c.lam) ≤ 1
  square : (3 * pairConst Cg ^ 2 * B₅ ^ 2 + 6 * (fineBase ^ 12 - 1)⁻¹ * transferConst Cg CH * pairConst Cg
    * B₅ ^ 2) * linearConst c Cg CH ^ 2 * c.lam ≤ 1

namespace CellSetup

open SetSeries

variable {s : CellSetup} {c : CellScales} {Cg CH CM B₅ : ℝ}

theorem weightedNorm_mono_norm {Ω : Finset (Atom s.M s.p s.k) → ℝ} (hΩ : ∀ S, 0 ≤ Ω S) {f g : s.Series}
    (h : ∀ S, ‖f S‖ ≤ ‖g S‖) : weightedNorm Ω f ≤ weightedNorm Ω g :=
  sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (h S) (hΩ S)

theorem norm_meanCell_apply_le (n : ℕ) (q : Site) (f : s.Series) (S : Finset (Atom s.M s.p s.k)) :
    ‖s.meanCell n q f S‖ ≤ ‖f S‖ := by
  rw [show s.meanCell n q f S = cellMean s.w (gridCell s.ω n q) (f S) from seriesMean_apply _ _ _ _]
  exact norm_cellMean_le s.weight.pos _ _

theorem norm_meanAll_apply_le (f : s.Series) (S : Finset (Atom s.M s.p s.k)) :
    ‖s.meanAll f S‖ ≤ ‖f S‖ := by
  rw [show s.meanAll f S = cellMean s.w s.box (f S) from seriesMean_apply _ _ _ _]
  exact norm_cellMean_le s.weight.pos _ _

theorem atom_empty (x : Atom s.M s.p s.k) (g : s.Fn) : (atom x g : s.Series) ∅ = 0 := by
  simp [atom, eq_comm]

theorem meanAll_atom_deviation (x : Atom s.M s.p s.k) :
    s.meanAll (atom x (s.deviation x) : s.Series) = 0 := by
  funext S
  rw [show s.meanAll (atom x (s.deviation x)) S
    = cellMean s.w s.box ((atom x (s.deviation x) : s.Series) S) from seriesMean_apply _ _ _ _]
  by_cases hS : S = {x}
  · simp only [atom, if_pos hS]
    exact cellMean_deviation s x
  · simp only [atom, if_neg hS]
    rw [← cellMeanHom_apply, map_zero]
    rfl

/-- The factors of a product over cells and atoms, with one index type. -/
noncomputable def factor (s : CellSetup) (n : ℕ) : Site ⊕ Atom s.M s.p s.k → s.Series :=
  Sum.elim (s.part n) fun x => atom x (s.deviation x)

theorem factor_empty (n : ℕ) (i : Site ⊕ Atom s.M s.p s.k) : s.factor n i ∅ = 0 := by
  rcases i with q | x
  · exact part_empty s n q
  · exact atom_empty x (s.deviation x)

theorem meanAll_sum_factor (n : ℕ) (I : Finset (Site ⊕ Atom s.M s.p s.k)) :
    s.meanAll (∑ i ∈ I, s.factor n i) = 0 := by
  rw [map_sum]
  refine sum_eq_zero fun i _ => ?_
  rcases i with q | x
  · exact meanAll_part s n q
  · exact meanAll_atom_deviation x

/-- The mean of a product of small factors is of second order. -/
theorem norm_meanAll_product_le (hg : ScaleGrowth c.d c.a Cg) (hlam : 0 ≤ c.lam) {n m : ℕ} (hn : n ≤ s.N)
    (I : Finset (Site ⊕ Atom s.M s.p s.k)) {x : ℝ}
    (hx : ∑ i ∈ I, weightedNorm (s.weightOf c n) (s.factor m i) ≤ x) (hsmall : 8 * pairConst Cg ^ 2 * x ≤ 1) :
    weightedNorm (s.weightOf' c n) (s.meanAll (∏ i ∈ I, (1 + s.factor m i) - 1)) ≤ pairConst Cg * x ^ 2 := by
  have hW := twoWeight (s := s) hg hlam hn
  have hB : 0 ≤ pairConst Cg := by have := hg.one_le; unfold pairConst; positivity
  have hx0 : 0 ≤ ∑ i ∈ I, weightedNorm (s.weightOf c n) (s.factor m i) :=
    sum_nonneg fun i _ => sum_nonneg fun S _ => mul_nonneg (norm_nonneg _) (hW.nonneg S)
  have h1 := (hW.prod_bounds I (s.factor m) (fun i _ => factor_empty m i)
    ((mul_le_mul_of_nonneg_left hx (by positivity)).trans hsmall)).2
  have h2 : s.meanAll (∏ i ∈ I, (1 + s.factor m i) - 1)
      = s.meanAll (∏ i ∈ I, (1 + s.factor m i) - 1 - ∑ i ∈ I, s.factor m i) := by
    rw [map_sub _ _ (∑ i ∈ I, s.factor m i), meanAll_sum_factor, sub_zero]
  rw [h2]
  refine (weightedNorm_mono_norm hW.nonneg' (norm_meanAll_apply_le _)).trans (h1.trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx 2) hB

theorem product_eq (n : ℕ) (q : Site) :
    s.product n q = ∏ i ∈ (gridDesc 1 q).disjSum (s.newOf n q), (1 + s.factor (n - 1) i) - 1 := by
  rw [prod_disjSum]; rfl

theorem linear_eq (n : ℕ) (q : Site) :
    s.linear n q = ∑ i ∈ (gridDesc 1 q).disjSum (s.newOf n q), s.factor (n - 1) i := by
  rw [sum_disjSum]; rfl

theorem topProduct_eq :
    s.topProduct = ∏ i ∈ (topCells s.M s.ω s.N).disjSum (wallAtoms s.M s.p s.k s.ω s.N),
      (1 + s.factor s.N i) - 1 := by
  rw [prod_disjSum]; rfl

/-- The bounds for all cells at all scales. -/
theorem cell_bounds (hg : ScaleGrowth c.d c.a Cg)
    (hc : CellContraction s.box s.w c.d c.a CH (2 ^ (s.N - 1))) (hr : SmallRadius c Cg CH CM B₅) :
    ∀ n ≤ s.N, ∀ q, gridClosure s.ω n q ⊆ s.box →
      weightedNorm (s.weightOf c n) (s.part n q) ≤ linearConst c Cg CH * c.lam ∧
      (1 ≤ n → weightedNorm (s.weightOf' c n) (s.rest n q)
          ≤ 3 * pairConst Cg * (B₅ * linearConst c Cg CH * c.lam) ^ 2 ∧
        weightedNorm (s.weightOf' c n) (s.shift n q)
          ≤ pairConst Cg * (B₅ * linearConst c Cg CH * c.lam) ^ 2) := by
  have hCg := hg.one_le
  have hCH := hc.one_le
  have hlam := hr.nonneg
  have hC0 := atomConst_pos hg
  set A₀ := linearConst c Cg CH with hA₀
  have hA₀1 : 1 ≤ A₀ := by
    have : 0 ≤ 24 * CH * atomConst c Cg := by positivity
    rw [hA₀, linearConst]; linarith
  set B := pairConst Cg with hB
  have hB0 : 0 < B := by rw [hB, pairConst]; positivity
  set X := B₅ * A₀ * c.lam with hX
  have hB₅ := hr.one_le
  have hX0 : 0 ≤ X := by positivity
  set G := (fineBase ^ 12 - 1)⁻¹ with hG
  have hq12 : 1 < fineBase ^ 12 := one_lt_pow₀ one_lt_fineBase (by norm_num)
  have hG0 : 0 < G := inv_pos.mpr (by linarith)
  set C₄ := transferConst Cg CH with hC₄
  have hC₄0 : 0 < C₄ := by rw [hC₄, transferConst]; positivity
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn q hQ
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · refine ⟨?_, fun h => absurd h (by norm_num)⟩
    rw [part_zero]
    have : weightedNorm (s.weightOf c 0) (0 : s.Series) = 0 := sum_eq_zero fun S _ => by
      change ‖(0 : s.Fn)‖ * _ = 0
      rw [norm_zero, zero_mul]
    rw [this]; positivity
  have hW := twoWeight (s := s) hg hlam hn
  -- the factors
  set I := (gridDesc 1 q).disjSum (s.newOf n q) with hI
  have hxI : ∑ i ∈ I, weightedNorm (s.weightOf c n) (s.factor (n - 1) i) ≤ X := by
    rw [hI, sum_disjSum]
    have h1 : ∑ q' ∈ gridDesc 1 q, weightedNorm (s.weightOf c n) (s.part (n - 1) q')
        ≤ 8 * (32 * Cg ^ 2) * (A₀ * c.lam) := by
      have h2 : ∀ q' ∈ gridDesc 1 q, weightedNorm (s.weightOf c n) (s.part (n - 1) q')
          ≤ 32 * Cg ^ 2 * (A₀ * c.lam) := fun q' hq' => by
        have hq'' : q' ∈ gridDesc (n - (n - 1)) q := by rwa [show n - (n - 1) = 1 by omega]
        have h3 := (ih (n - 1) (by omega) (by omega) q'
          ((gridClosure_subset_of_mem_gridDesc s.ω (Nat.sub_le n 1) hq'').trans hQ)).1
        have h4 := norm_succ_le (s := s) hg hlam (n := n - 1) (by omega) (s.part (n - 1) q')
        rw [Nat.sub_add_cancel hn1] at h4
        exact h4.trans (by gcongr)
      refine (sum_le_card_nsmul _ _ _ h2).trans (le_of_eq ?_)
      rw [card_gridDesc, nsmul_eq_mul]; push_cast; ring
    have h2 := norm_new_le (s := s) hg hlam hn1 hn q
    have h3 : atomConst c Cg * c.lam ≤ atomConst c Cg * (A₀ * c.lam) := by
      gcongr; exact le_mul_of_one_le_left hlam hA₀1
    have h4 : 0 ≤ A₀ * c.lam := by positivity
    calc _ ≤ 8 * (32 * Cg ^ 2) * (A₀ * c.lam) + 192 * atomConst c Cg * c.lam := add_le_add h1 h2
      _ ≤ (8 * (32 * Cg ^ 2) + 192 * atomConst c Cg) * (A₀ * c.lam) := by linarith
      _ ≤ B₅ * (A₀ * c.lam) := mul_le_mul_of_nonneg_right hr.children h4
      _ = X := by rw [hX]; ring
  have hsmall : 8 * B ^ 2 * X ≤ 1 := hr.small
  have hxI0 : 0 ≤ ∑ i ∈ I, weightedNorm (s.weightOf c n) (s.factor (n - 1) i) :=
    sum_nonneg fun i _ => sum_nonneg fun S _ => mul_nonneg (norm_nonneg _) (hW.nonneg S)
  have hsmall' := (mul_le_mul_of_nonneg_left hxI (by positivity : 0 ≤ 8 * B ^ 2)).trans hsmall
  -- the nonlinear part
  have hrest : weightedNorm (s.weightOf' c n) (s.rest n q) ≤ 3 * B * X ^ 2 := by
    have h1 := (hW.step_bounds I (s.factor (n - 1)) (fun i _ => factor_empty _ i) hsmall'
      (s.meanCell n q) s.meanAll (norm_meanCell_apply_le n q) norm_meanAll_apply_le
      (meanAll_sum_factor _ _) (part_empty s n q) (by
        have h2 := step_identity s hn1 hQ
        rw [shift, product_eq] at h2
        exact h2)).2
    rw [← linear_eq] at h1
    refine h1.trans ?_
    have : (∑ i ∈ I, weightedNorm (s.weightOf c n) (s.factor (n - 1) i)) ^ 2 ≤ X ^ 2 :=
      pow_le_pow_left₀ hxI0 hxI 2
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hshift : weightedNorm (s.weightOf' c n) (s.shift n q) ≤ B * X ^ 2 := by
    rw [shift, product_eq]
    exact norm_meanAll_product_le hg hlam hn I hxI hsmall
  refine ⟨?_, fun _ => ⟨hrest, hshift⟩⟩
  -- all scales at once
  have hlin := norm_linear_le (s := s) hg hc hlam hn1 hn hQ
  have hown : weightedNorm (s.weightOf c n) (s.meanCell n q (s.rest n q)) ≤ B * (3 * B * X ^ 2) := by
    refine (weightedNorm_mono_norm hW.nonneg (norm_meanCell_apply_le n q _)).trans ?_
    exact (hW.norm_le (rest_empty s n q)).trans (mul_le_mul_of_nonneg_left hrest hB0.le)
  have hsub : ∀ i ∈ Ico 1 n, ∑ q' ∈ gridDesc (n - i) q,
      weightedNorm (s.weightOf c n) (s.meanCell n q (s.rest i q'))
        ≤ 2 * C₄ * (3 * B * X ^ 2) * (fineBase ^ (12 * (n - i)))⁻¹ := by
    intro i hi
    obtain ⟨hi1, hin⟩ := mem_Ico.mp hi
    set Y := C₄ * ((8 : ℝ) ^ (n - i))⁻¹ * (fineBase ^ (22 * (n - i)))⁻¹ * (3 * B * X ^ 2) with hY
    have hq0 := fineBase_pos
    have hY0 : 0 ≤ Y := by positivity
    have h1 : ∀ q' ∈ gridDesc (n - i) q, weightedNorm (s.weightOf c n) (s.meanCell n q (s.rest i q'))
        ≤ Y * markRatio s.ω c.ν c.q₀ i n q' := fun q' hq' => by
      have hQ' := (gridClosure_subset_of_mem_gridDesc s.ω hin.le hq').trans hQ
      have h2 := transfer hg hc hlam hi1 hin hn hq' hQ (rest_mem_supportRing s hi1 q')
        (rest_mem_localSeries s hi1 hQ') (parity_rest s i q') (rest_empty s i q') (meanAll_rest s i q')
      have h3 := ((ih i hin (hin.le.trans hn) q' hQ').2 hi1).1
      have h4 := markRatio_pos s.ω c.ν c.q₀ i n q'
      refine h2.trans ?_
      calc _ ≤ 2 * Cg ^ 3 * (8 * CH * Cg ^ 2) * ((8 : ℝ) ^ (n - i))⁻¹ * (fineBase ^ (22 * (n - i)))⁻¹
            * markRatio s.ω c.ν c.q₀ i n q' * (3 * B * X ^ 2) := by gcongr
        _ = _ := by rw [hY, hC₄, transferConst]; ring
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_markRatio_le s.ω c.ν c.q₀ hin.le q) hY0).trans (le_of_eq ?_)
    have h5 : fineBase ^ (22 * (n - i)) = fineBase ^ (12 * (n - i)) * fineBase ^ (10 * (n - i)) := by
      rw [← pow_add]; congr 1; ring
    rw [hY, h5]
    field_simp
  have hall : ∑ i ∈ Ico 1 n, 2 * C₄ * (3 * B * X ^ 2) * (fineBase ^ (12 * (n - i)))⁻¹
      ≤ 2 * C₄ * (3 * B * X ^ 2) * G := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : ∑ i ∈ Ico 1 n, (fineBase ^ (12 * (n - i)))⁻¹ = ∑ l ∈ Icc 1 (n - 1), (fineBase ^ (12 * l))⁻¹ :=
      sum_nbij' (fun i => n - i) (fun l => n - l)
        (fun i hi => by rw [mem_Ico] at hi; rw [mem_Icc]; omega)
        (fun l hl => by rw [mem_Icc] at hl; rw [mem_Ico]; omega)
        (fun i hi => by rw [mem_Ico] at hi; omega) (fun l hl => by rw [mem_Icc] at hl; omega)
        fun i _ => rfl
    rw [h1]
    exact sum_fineBase_twelve_le (n - 1)
  have hsum : weightedNorm (s.weightOf c n) (s.part n q)
      ≤ 24 * CH * atomConst c Cg * c.lam + (2 * C₄ * (3 * B * X ^ 2) * G + B * (3 * B * X ^ 2)) := by
    rw [part_eq_sum s hQ]
    refine (weightedNorm_add_le hW.nonneg _ _).trans (add_le_add ?_ ?_)
    · exact (weightedNorm_sum_le hW.nonneg _ _).trans hlin
    · refine (weightedNorm_sum_le hW.nonneg _ _).trans ?_
      have h1 : Icc 1 n = insert n (Ico 1 n) := by
        ext i; rw [mem_Icc, mem_insert, mem_Ico]; omega
      rw [h1, sum_insert (by simp), add_comm]
      refine add_le_add ?_ ?_
      · exact (sum_le_sum fun i hi => (weightedNorm_sum_le hW.nonneg _ _).trans (hsub i hi)).trans hall
      · rw [Nat.sub_self, gridDesc_zero, sum_singleton]
        exact hown
  refine hsum.trans ?_
  have hsq := mul_le_mul_of_nonneg_right hr.square hlam
  rw [one_mul] at hsq
  have h1 : 2 * C₄ * (3 * B * X ^ 2) * G + B * (3 * B * X ^ 2)
      = (3 * B ^ 2 * B₅ ^ 2 + 6 * G * C₄ * B * B₅ ^ 2) * A₀ ^ 2 * c.lam * c.lam := by rw [hX]; ring
  rw [h1]
  have h2 : A₀ * c.lam = 24 * CH * atomConst c Cg * c.lam + c.lam := by rw [hA₀, linearConst]; ring
  rw [h2]
  linarith

/-- The mean of the product over the top scale. -/
theorem norm_topShift_le (hg : ScaleGrowth c.d c.a Cg)
    (hc : CellContraction s.box s.w c.d c.a CH (2 ^ (s.N - 1))) (hr : SmallRadius c Cg CH CM B₅)
    (hν : c.ν ≤ s.N) (hM : (s.M : ℝ) + 1 ≤ CM * 2 ^ s.N) :
    weightedNorm (s.weightOf' c s.N) s.topShift
      ≤ pairConst Cg * (B₅ * linearConst c Cg CH * c.lam) ^ 2 := by
  have hCH := hc.one_le
  have hlam := hr.nonneg
  have hC0 := atomConst_pos hg
  set A₀ := linearConst c Cg CH with hA₀
  have hA₀1 : 1 ≤ A₀ := by
    have : 0 ≤ 24 * CH * atomConst c Cg := by positivity
    rw [hA₀, linearConst]; linarith
  have hCM : 0 ≤ CM := by
    by_contra h
    have h1 : CM * 2 ^ s.N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.mp h).le (by positivity)
    have h2 : (0 : ℝ) ≤ s.M := Nat.cast_nonneg _
    linarith
  rw [topShift, topProduct_eq]
  refine norm_meanAll_product_le hg hlam le_rfl _ ?_ hr.small
  rw [sum_disjSum]
  have h1 : ∑ q ∈ topCells s.M s.ω s.N, weightedNorm (s.weightOf c s.N) (s.part s.N q)
      ≤ (2 * CM + 4) ^ 3 * (A₀ * c.lam) := by
    have h2 : ∀ q ∈ topCells s.M s.ω s.N, weightedNorm (s.weightOf c s.N) (s.part s.N q) ≤ A₀ * c.lam :=
      fun q hq => (cell_bounds hg hc hr s.N le_rfl q (gridClosure_subset_box s le_rfl (by
        rw [allCells, Nat.sub_self]
        exact mem_biUnion.mpr ⟨q, hq, by rw [gridDesc_zero]; exact mem_singleton_self q⟩))).1
    refine (sum_le_card_nsmul _ _ _ h2).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_topCells_le s.ω hM) (by positivity)
  have h2 := norm_wall_le (s := s) hg hlam hν hM
  have h3 : atomConst c Cg * c.lam ≤ atomConst c Cg * (A₀ * c.lam) := by
    gcongr; exact le_mul_of_one_le_left hlam hA₀1
  have h4 : 48 * CM ^ 3 * (atomConst c Cg * c.lam) ≤ 48 * CM ^ 3 * (atomConst c Cg * (A₀ * c.lam)) := by
    gcongr
  calc _ ≤ (2 * CM + 4) ^ 3 * (A₀ * c.lam) + 48 * CM ^ 3 * atomConst c Cg * c.lam := add_le_add h1 h2
    _ ≤ ((2 * CM + 4) ^ 3 + 48 * CM ^ 3 * atomConst c Cg) * (A₀ * c.lam) := by linarith
    _ ≤ B₅ * (A₀ * c.lam) := mul_le_mul_of_nonneg_right hr.top (by positivity)
    _ = _ := by ring

end CellSetup

end IsingMag
