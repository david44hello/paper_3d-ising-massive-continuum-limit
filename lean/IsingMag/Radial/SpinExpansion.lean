-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.SinglePoint

/-!
# First order expansion of a family of vectors at the origin

A family of vectors `κ x`, `x ≠ 0`, whose scalar products are `c + d x·y` up to an error of order
`|x|² |y|²` has an expansion `κ z = σ + ∑ z_m P_m + O(|z|²)`, although `κ` need not be defined at the
origin.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace

namespace IsingMag

/-- The unit vector in the direction `m`. -/
noncomputable def axis (m : Fin 3) : Space := EuclideanSpace.single m 1

theorem norm_axis (m : Fin 3) : ‖axis m‖ = 1 := by simp [axis]

theorem inner_axis (y : Space) (m : Fin 3) : ⟪y, axis m⟫_ℝ = y m := by
  simp [axis, EuclideanSpace.inner_single_right]

theorem axis_apply (m i : Fin 3) : axis m i = if i = m then 1 else 0 := by
  simp [axis, Pi.single_apply]

theorem sum_smul_axis (z : Space) : ∑ m, z m • axis m = z := by
  ext i
  simp [axis, Finset.sum_apply, Pi.single_apply]

theorem axis_ne_zero (m : Fin 3) : axis m ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_axis]
  exact one_ne_zero

/-- `κ z` is `σ + ∑ z_m P_m` up to `C |z|²`, with orthogonal vectors `σ`, `P_m`. -/
structure IsSpinExpansion {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (κ : Space → H)
    (c d r C : ℝ) (σ : H) (P : Fin 3 → H) : Prop where
  bound : ∀ z : Space, z ≠ 0 → ‖z‖ ≤ r → ‖κ z - σ - ∑ m, z m • P m‖ ≤ C * ‖z‖ ^ 2
  inner_zero : ∀ y : Space, y ≠ 0 → ‖y‖ ≤ r → ⟪κ y, σ⟫_ℝ = c
  inner_one : ∀ y : Space, y ≠ 0 → ‖y‖ ≤ r → ∀ m, ⟪κ y, P m⟫_ℝ = d * y m
  zero_zero : ⟪σ, σ⟫_ℝ = c
  zero_one : ∀ m, ⟪σ, P m⟫_ℝ = 0
  one_one : ∀ m n, ⟪P m, P n⟫_ℝ = if m = n then d else 0

/-- Steps that tend to zero. -/
noncomputable def jetStep (r : ℝ) (n : ℕ) : ℝ := r / (n + 2)

theorem jetStep_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < jetStep r n := by
  unfold jetStep
  positivity

theorem two_mul_jetStep_le {r : ℝ} (hr : 0 < r) (n : ℕ) : 2 * jetStep r n ≤ r := by
  unfold jetStep
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem tendsto_jetStep (r : ℝ) : Tendsto (jetStep r) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem exists_spinExpansion {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {κ : Space → H} {c d M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r)
    (hκ : ∀ x y : Space, x ≠ 0 → y ≠ 0 → ‖x‖ ≤ r → ‖y‖ ≤ r →
      |⟪κ x, κ y⟫_ℝ - c - d * ⟪x, y⟫_ℝ| ≤ M * (‖x‖ ^ 2 * ‖y‖ ^ 2)) :
    ∃ (σ : H) (P : Fin 3 → H), IsSpinExpansion κ c d r (√M) σ P := by
  set t := jetStep r with htdef
  have ht0 : ∀ n, 0 < t n := jetStep_pos hr
  have ht2 : ∀ n, 2 * t n ≤ r := two_mul_jetStep_le hr
  have ht1 : ∀ n, t n ≤ r := fun n => by linarith [ht0 n, ht2 n]
  have htlim : Tendsto t atTop (𝓝 0) := tendsto_jetStep r
  have hn1 : ∀ n m, ‖t n • axis m‖ = t n := fun n m => by
    rw [norm_smul, norm_axis, mul_one, Real.norm_of_nonneg (ht0 n).le]
  have hn2 : ∀ n m, ‖(2 * t n) • axis m‖ = 2 * t n := fun n m => by
    rw [norm_smul, norm_axis, mul_one, Real.norm_of_nonneg (by linarith [ht0 n])]
  have h01 : ∀ n m, t n • axis m ≠ 0 := fun n m => smul_ne_zero (ht0 n).ne' (axis_ne_zero m)
  have h02 : ∀ n m, (2 * t n) • axis m ≠ 0 := fun n m =>
    smul_ne_zero (by linarith [ht0 n]) (axis_ne_zero m)
  let A : ℕ → H := fun n => (2 : ℝ) • κ (t n • axis 0) - κ ((2 * t n) • axis 0)
  let B : Fin 3 → ℕ → H := fun m n => (t n)⁻¹ • (κ ((2 * t n) • axis m) - κ (t n • axis m))
  -- both sequences converge
  have hA : CauchySeq A := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    have h0 : Tendsto (fun p : ℕ × ℕ => √M * (6 * t p.1 ^ 2 + 6 * t p.2 ^ 2)) (atTop ×ˢ atTop)
        (𝓝 0) := by
      have h1 := ((((htlim.comp (tendsto_fst (f := atTop) (g := (atTop : Filter ℕ)))).pow 2).const_mul
        6).add (((htlim.comp (tendsto_snd (f := (atTop : Filter ℕ)) (g := atTop))).pow 2).const_mul
          6)).const_mul √M
      rw [show √M * (6 * (0 : ℝ) ^ 2 + 6 * 0 ^ 2) = 0 by ring] at h1
      exact h1
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h0
    have h1 := norm_sum_smul_le hM hκ (![2, -1, -2, 1] : Fin 4 → ℝ)
      ![t p.1 • axis 0, (2 * t p.1) • axis 0, t p.2 • axis 0, (2 * t p.2) • axis 0]
      (fun i => by fin_cases i; exacts [h01 _ _, h02 _ _, h01 _ _, h02 _ _])
      (fun i => by
        fin_cases i
        · exact (hn1 _ _).trans_le (ht1 _)
        · exact (hn2 _ _).trans_le (ht2 _)
        · exact (hn1 _ _).trans_le (ht1 _)
        · exact (hn2 _ _).trans_le (ht2 _))
      (by rw [Fin.sum_univ_four]; norm_num [Matrix.cons_val_two, Matrix.cons_val_three])
      (by
        rw [Fin.sum_univ_four]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_smul]
        module)
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hn1, hn2] at h1
    rw [dist_eq_norm]
    calc ‖A p.1 - A p.2‖ = _ := congrArg norm (by simp only [A]; module)
      _ ≤ _ := h1
      _ = √M * (6 * t p.1 ^ 2 + 6 * t p.2 ^ 2) := by
        simp only [abs_neg, abs_two, abs_one]
        ring
  have hB : ∀ m, CauchySeq (B m) := fun m => by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    have h0 : Tendsto (fun p : ℕ × ℕ => √M * (5 * t p.1 + 5 * t p.2)) (atTop ×ˢ atTop)
        (𝓝 0) := by
      have h1 := (((htlim.comp (tendsto_fst (f := atTop) (g := (atTop : Filter ℕ)))).const_mul
        5).add ((htlim.comp (tendsto_snd (f := (atTop : Filter ℕ)) (g := atTop))).const_mul
          5)).const_mul √M
      simpa [Function.comp_def] using h1
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h0
    have hp1 := ht0 p.1
    have hp2 := ht0 p.2
    have h1 := norm_sum_smul_le hM hκ (![(t p.1)⁻¹, -(t p.1)⁻¹, -(t p.2)⁻¹, (t p.2)⁻¹] : Fin 4 → ℝ)
      ![(2 * t p.1) • axis m, t p.1 • axis m, (2 * t p.2) • axis m, t p.2 • axis m]
      (fun i => by fin_cases i; exacts [h02 _ _, h01 _ _, h02 _ _, h01 _ _])
      (fun i => by
        fin_cases i
        · exact (hn2 _ _).trans_le (ht2 _)
        · exact (hn1 _ _).trans_le (ht1 _)
        · exact (hn2 _ _).trans_le (ht2 _)
        · exact (hn1 _ _).trans_le (ht1 _))
      (by
        rw [Fin.sum_univ_four]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring)
      (by
        rw [Fin.sum_univ_four]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_smul, ← add_smul]
        rw [show (t p.1)⁻¹ * (2 * t p.1) + -(t p.1)⁻¹ * t p.1 + -(t p.2)⁻¹ * (2 * t p.2)
          + (t p.2)⁻¹ * t p.2 = 0 by field_simp; ring, zero_smul])
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hn1, hn2, abs_neg,
      abs_of_pos (inv_pos.mpr hp1), abs_of_pos (inv_pos.mpr hp2)] at h1
    rw [dist_eq_norm]
    calc ‖B m p.1 - B m p.2‖ = _ := congrArg norm (by simp only [B]; module)
      _ ≤ _ := h1
      _ = √M * (5 * t p.1 + 5 * t p.2) := by
        field_simp
        ring
  obtain ⟨σ, hσ⟩ := cauchySeq_tendsto_of_complete hA
  choose P hP using fun m => cauchySeq_tendsto_of_complete (hB m)
  -- pairings with the family
  have hy0 : ∀ y : Space, y ≠ 0 → ‖y‖ ≤ r → ⟪κ y, σ⟫_ℝ = c := fun y hy hyr => by
    refine tendsto_nhds_unique (tendsto_const_nhds.inner hσ) ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n => M * ‖y‖ ^ 2 * 6 * t n ^ 2) atTop (𝓝 0) := by
      simpa using (htlim.pow 2).const_mul (M * ‖y‖ ^ 2 * 6)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0
    have h1 := hκ y (t n • axis 0) hy (h01 n 0) hyr ((hn1 n 0).trans_le (ht1 n))
    have h2 := hκ y ((2 * t n) • axis 0) hy (h02 n 0) hyr ((hn2 n 0).trans_le (ht2 n))
    rw [hn1, real_inner_smul_right y] at h1
    rw [hn2, real_inner_smul_right y] at h2
    simp only [A]
    rw [inner_sub_right, real_inner_smul_right, Real.norm_eq_abs]
    rw [show 2 * ⟪κ y, κ (t n • axis 0)⟫_ℝ - ⟪κ y, κ ((2 * t n) • axis 0)⟫_ℝ - c
      = 2 * (⟪κ y, κ (t n • axis 0)⟫_ℝ - c - d * (t n * ⟪y, axis 0⟫_ℝ))
        - (⟪κ y, κ ((2 * t n) • axis 0)⟫_ℝ - c - d * (2 * t n * ⟪y, axis 0⟫_ℝ)) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_two]
    calc _ ≤ 2 * (M * (‖y‖ ^ 2 * t n ^ 2)) + M * (‖y‖ ^ 2 * (2 * t n) ^ 2) := by gcongr
      _ = M * ‖y‖ ^ 2 * 6 * t n ^ 2 := by ring
  have hy1 : ∀ y : Space, y ≠ 0 → ‖y‖ ≤ r → ∀ m, ⟪κ y, P m⟫_ℝ = d * y m := fun y hy hyr m => by
    refine tendsto_nhds_unique (tendsto_const_nhds.inner (hP m)) ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n => M * ‖y‖ ^ 2 * 5 * t n) atTop (𝓝 0) := by
      simpa using htlim.const_mul (M * ‖y‖ ^ 2 * 5)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0
    have hp := ht0 n
    have h1 := hκ y (t n • axis m) hy (h01 n m) hyr ((hn1 n m).trans_le (ht1 n))
    have h2 := hκ y ((2 * t n) • axis m) hy (h02 n m) hyr ((hn2 n m).trans_le (ht2 n))
    rw [hn1, real_inner_smul_right y, inner_axis] at h1
    rw [hn2, real_inner_smul_right y, inner_axis] at h2
    simp only [B]
    rw [real_inner_smul_right, inner_sub_right, Real.norm_eq_abs]
    rw [show (t n)⁻¹ * (⟪κ y, κ ((2 * t n) • axis m)⟫_ℝ - ⟪κ y, κ (t n • axis m)⟫_ℝ) - d * y m
      = (t n)⁻¹ * ((⟪κ y, κ ((2 * t n) • axis m)⟫_ℝ - c - d * (2 * t n * y m))
        - (⟪κ y, κ (t n • axis m)⟫_ℝ - c - d * (t n * y m))) by field_simp; ring]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hp)]
    calc _ ≤ (t n)⁻¹ * (M * (‖y‖ ^ 2 * (2 * t n) ^ 2) + M * (‖y‖ ^ 2 * t n ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (inv_pos.mpr hp).le
          gcongr
      _ = M * ‖y‖ ^ 2 * 5 * t n := by
        field_simp
        ring
  refine ⟨σ, P, fun z hz hzr => ?_, hy0, hy1, ?_, fun m => ?_, fun m m' => ?_⟩
  · -- the bound
    have hlim : Tendsto (fun n => ‖κ z - A n - ∑ m, z m • B m n‖) atTop
        (𝓝 ‖κ z - σ - ∑ m, z m • P m‖) :=
      ((tendsto_const_nhds.sub hσ).sub
        (tendsto_finsetSum _ fun m _ => (hP m).const_smul (z m))).norm
    have hlim' : Tendsto (fun n => √M * (‖z‖ ^ 2 + 6 * t n ^ 2 + 5 * t n * ∑ m, |z m|)) atTop
        (𝓝 (√M * ‖z‖ ^ 2)) := by
      have h1 := (((tendsto_const_nhds (x := ‖z‖ ^ 2)).add ((htlim.pow 2).const_mul 6)).add
        ((htlim.const_mul 5).mul_const (∑ m, |z m|))).const_mul √M
      simpa using h1
    refine le_of_tendsto_of_tendsto' hlim hlim' fun n => ?_
    have hp := ht0 n
    have h1 := norm_sum_smul_le hM hκ
      (Sum.elim ![1, -2, 1] fun p : Fin 3 × Fin 2 => ![(t n)⁻¹ * z p.1, -((t n)⁻¹ * z p.1)] p.2)
      (Sum.elim ![z, t n • axis 0, (2 * t n) • axis 0]
        fun p : Fin 3 × Fin 2 => ![t n • axis p.1, (2 * t n) • axis p.1] p.2)
      (by
        rintro (i | ⟨i, j⟩)
        · fin_cases i
          exacts [hz, h01 _ _, h02 _ _]
        · fin_cases j
          exacts [h01 _ _, h02 _ _])
      (by
        rintro (i | ⟨i, j⟩)
        · fin_cases i
          exacts [hzr, (hn1 _ _).trans_le (ht1 _), (hn2 _ _).trans_le (ht2 _)]
        · fin_cases j
          exacts [(hn1 _ _).trans_le (ht1 _), (hn2 _ _).trans_le (ht2 _)])
      (by
        simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
          Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring)
      (by
        simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
          Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul,
          ← add_smul]
        have h2 : ∀ m : Fin 3, ((t n)⁻¹ * z m * t n + -((t n)⁻¹ * z m) * (2 * t n)) • axis m
            = -(z m • axis m) := fun m => by
          rw [← neg_smul]
          congr 1
          field_simp
          ring
        simp only [h2, Finset.sum_neg_distrib, sum_smul_axis]
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_smul]
        module)
    calc ‖κ z - A n - ∑ m, z m • B m n‖ = _ := congrArg norm (by
          simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
            Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, A, B]
          module)
      _ ≤ _ := h1
      _ = √M * (‖z‖ ^ 2 + 6 * t n ^ 2 + 5 * t n * ∑ m, |z m|) := by
        simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
          Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hn1,
          hn2, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hp), abs_one, abs_two]
        field_simp
        ring
  · refine tendsto_nhds_unique (hσ.inner tendsto_const_nhds) ?_
    refine tendsto_const_nhds.congr fun n => ?_
    simp only [A]
    rw [inner_sub_left, real_inner_smul_left, hy0 _ (h01 n 0) ((hn1 n 0).trans_le (ht1 n)),
      hy0 _ (h02 n 0) ((hn2 n 0).trans_le (ht2 n))]
    ring
  · refine tendsto_nhds_unique (hσ.inner tendsto_const_nhds) ?_
    refine tendsto_const_nhds.congr fun n => ?_
    simp only [A]
    rw [inner_sub_left, real_inner_smul_left, hy1 _ (h01 n 0) ((hn1 n 0).trans_le (ht1 n)),
      hy1 _ (h02 n 0) ((hn2 n 0).trans_le (ht2 n))]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  · refine tendsto_nhds_unique ((hP m).inner tendsto_const_nhds) ?_
    refine tendsto_const_nhds.congr fun n => ?_
    have hp := (ht0 n).ne'
    simp only [B]
    rw [real_inner_smul_left, inner_sub_left, hy1 _ (h01 n m) ((hn1 n m).trans_le (ht1 n)),
      hy1 _ (h02 n m) ((hn2 n m).trans_le (ht2 n))]
    simp only [PiLp.smul_apply, smul_eq_mul, axis_apply]
    by_cases h : m = m'
    · subst h
      simp only [if_true, mul_one]
      field_simp
      ring
    · rw [if_neg h, if_neg (Ne.symm h)]
      ring

end IsingMag
