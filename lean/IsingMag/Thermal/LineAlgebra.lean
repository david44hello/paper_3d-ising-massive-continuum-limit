-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Transport along a chain of subspaces that almost keeps a line

`V k` are subspaces with unit vectors `q k`.  The scalar product between `V k` and `V (k + 1)` is almost
`lam` on the lines of `q k`, `q (k + 1)`, and at most `lam / 3` off these lines.  A sequence `x k ∈ V k` is
transported if `x (k + 1)` has the same scalar products with `V (k + 1)` as `x k`.  Then every transported
sequence approaches a multiple of the one that starts with `q 0`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace IsingMag

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The bounds between consecutive subspaces, with the small number `ε`. -/
structure LineChain (V : ℕ → Submodule ℝ H) (q : ℕ → H) (lam ε : ℝ) (m : ℕ) : Prop where
  lam_pos : 0 < lam
  eps_pos : 0 < ε
  eps_le : ε ≤ 1 / 2000
  mem : ∀ k ≤ m, q k ∈ V k
  unit : ∀ k ≤ m, ‖q k‖ = 1
  full : ∀ k < m, ∀ f ∈ V k, ∀ g ∈ V (k + 1), |⟪f, g⟫_ℝ| ≤ (1 + ε ^ 2) * lam * ‖f‖ * ‖g‖
  top : ∀ k < m, |⟪q k, q (k + 1)⟫_ℝ - lam| ≤ ε ^ 2 * lam
  off : ∀ k < m, ∀ f ∈ V k, ⟪f, q k⟫_ℝ = 0 → |⟪f, q (k + 1)⟫_ℝ| ≤ 4 * ε * lam * ‖f‖
  off' : ∀ k < m, ∀ g ∈ V (k + 1), ⟪g, q (k + 1)⟫_ℝ = 0 → |⟪q k, g⟫_ℝ| ≤ 4 * ε * lam * ‖g‖
  rest : ∀ k < m, ∀ f ∈ V k, ∀ g ∈ V (k + 1), ⟪f, q k⟫_ℝ = 0 → ⟪g, q (k + 1)⟫_ℝ = 0 →
    |⟪f, g⟫_ℝ| ≤ lam / 3 * ‖f‖ * ‖g‖

/-- The sequence `x i, …, x m` is transported. -/
structure IsTransported (V : ℕ → Submodule ℝ H) (i m : ℕ) (x : ℕ → H) : Prop where
  mem : ∀ k, i ≤ k → k ≤ m → x k ∈ V k
  step : ∀ k, i ≤ k → k < m → ∀ g ∈ V (k + 1), ⟪x (k + 1), g⟫_ℝ = ⟪x k, g⟫_ℝ

variable {V : ℕ → Submodule ℝ H} {q : ℕ → H} {lam ε : ℝ} {m : ℕ}

private theorem remainder_orthogonal (v e : H) (he : ‖e‖ = 1) :
    ⟪v - ⟪v, e⟫_ℝ • e, e⟫_ℝ = 0 := by
  simp [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he]

private theorem remainder_norm_sq (v e : H) (he : ‖e‖ = 1) :
    ‖v - ⟪v, e⟫_ℝ • e‖ ^ 2 = ‖v‖ ^ 2 - ⟪v, e⟫_ℝ ^ 2 := by
  calc
    ‖v - ⟪v, e⟫_ℝ • e‖ ^ 2 =
        ⟪v - ⟪v, e⟫_ℝ • e, v - ⟪v, e⟫_ℝ • e⟫_ℝ :=
      (real_inner_self_eq_norm_sq _).symm
    _ = ‖v‖ ^ 2 - ⟪v, e⟫_ℝ ^ 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]
      simp only [inner_smul_left, inner_smul_right]
      simp [real_inner_self_eq_norm_sq, real_inner_comm e v, he] <;> ring

private theorem remainder_norm_le (v e : H) (he : ‖e‖ = 1) :
    ‖v - ⟪v, e⟫_ℝ • e‖ ≤ ‖v‖ := by
  have hs := remainder_norm_sq v e he
  nlinarith [norm_nonneg v, norm_nonneg (v - ⟪v, e⟫_ℝ • e),
    sq_nonneg ⟪v, e⟫_ℝ]

private theorem remainder_inner (v e : H) (he : ‖e‖ = 1) :
    ‖v - ⟪v, e⟫_ℝ • e‖ ^ 2 = ⟪v, v - ⟪v, e⟫_ℝ • e⟫_ℝ := by
  rw [remainder_norm_sq v e he]
  simp [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] <;> ring

private theorem norm_le_top_add_remainder (v e : H) (he : ‖e‖ = 1) :
    ‖v‖ ≤ |⟪v, e⟫_ℝ| + ‖v - ⟪v, e⟫_ℝ • e‖ := by
  calc
    ‖v‖ = ‖⟪v, e⟫_ℝ • e + (v - ⟪v, e⟫_ℝ • e)‖ := by
      congr 1 <;> abel
    _ ≤ ‖⟪v, e⟫_ℝ • e‖ + ‖v - ⟪v, e⟫_ℝ • e‖ := norm_add_le _ _
    _ = |⟪v, e⟫_ℝ| + ‖v - ⟪v, e⟫_ℝ • e‖ := by
      rw [norm_smul, Real.norm_eq_abs, he, mul_one]

private theorem top_abs_le_norm (v e : H) (he : ‖e‖ = 1) :
    |⟪v, e⟫_ℝ| ≤ ‖v‖ := by
  calc
    |⟪v, e⟫_ℝ| ≤ ‖v‖ * ‖e‖ := abs_real_inner_le_norm _ _
    _ = ‖v‖ := by rw [he, mul_one]

private theorem chain_step (h : LineChain V q lam ε m) {k : ℕ} (hk : k < m)
    {f g : H} (hf : f ∈ V k) (hg : g ∈ V (k + 1))
    (hfg : ∀ v ∈ V (k + 1), ⟪g, v⟫_ℝ = ⟪f, v⟫_ℝ) :
    |⟪g, q (k + 1)⟫_ℝ - lam * ⟪f, q k⟫_ℝ| ≤
        ε ^ 2 * lam * |⟪f, q k⟫_ℝ| +
          4 * ε * lam * ‖f - ⟪f, q k⟫_ℝ • q k‖ ∧
      ‖g - ⟪g, q (k + 1)⟫_ℝ • q (k + 1)‖ ≤
        4 * ε * lam * |⟪f, q k⟫_ℝ| +
          lam / 3 * ‖f - ⟪f, q k⟫_ℝ • q k‖ := by
  have he : 0 < ε := h.eps_pos
  have hl : 0 < lam := h.lam_pos
  let u : ℝ := ⟪f, q k⟫_ℝ
  let w : H := f - u • q k
  let z : H := g - ⟪g, q (k + 1)⟫_ℝ • q (k + 1)
  have hqk : q k ∈ V k := h.mem k (by omega)
  have hqnext : q (k + 1) ∈ V (k + 1) := h.mem (k + 1) (by omega)
  have hw : w ∈ V k :=
    (V k).sub_mem hf ((V k).smul_mem u hqk)
  have hz : z ∈ V (k + 1) :=
    (V (k + 1)).sub_mem hg ((V (k + 1)).smul_mem _ hqnext)
  have hwo : ⟪w, q k⟫_ℝ = 0 :=
    remainder_orthogonal f (q k) (h.unit k (by omega))
  have hzo : ⟪z, q (k + 1)⟫_ℝ = 0 :=
    remainder_orthogonal g (q (k + 1)) (h.unit (k + 1) (by omega))
  have hsplit (v : H) :
      ⟪f, v⟫_ℝ = u * ⟪q k, v⟫_ℝ + ⟪w, v⟫_ℝ := by
    dsimp [w]
    simp [inner_sub_left, inner_smul_left] <;> ring
  have hoff := h.off k hk w hw hwo
  have hoff' := h.off' k hk z hz hzo
  have hrest := h.rest k hk w hw z hz hwo hzo
  change
    |⟪g, q (k + 1)⟫_ℝ - lam * u| ≤
        ε ^ 2 * lam * |u| + 4 * ε * lam * ‖w‖ ∧
      ‖z‖ ≤ 4 * ε * lam * |u| + lam / 3 * ‖w‖
  constructor
  · calc
      |⟪g, q (k + 1)⟫_ℝ - lam * u| =
          |u * (⟪q k, q (k + 1)⟫_ℝ - lam) + ⟪w, q (k + 1)⟫_ℝ| := by
        rw [hfg _ hqnext, hsplit _]
        congr 1 <;> ring
      _ ≤ |u * (⟪q k, q (k + 1)⟫_ℝ - lam)| + |⟪w, q (k + 1)⟫_ℝ| :=
        abs_add_le _ _
      _ = |u| * |⟪q k, q (k + 1)⟫_ℝ - lam| + |⟪w, q (k + 1)⟫_ℝ| := by
        rw [abs_mul]
      _ ≤ |u| * (ε ^ 2 * lam) + 4 * ε * lam * ‖w‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (h.top k hk) (abs_nonneg u)) hoff
      _ = ε ^ 2 * lam * |u| + 4 * ε * lam * ‖w‖ := by ring
  · have hz_inner : ‖z‖ ^ 2 = ⟪g, z⟫_ℝ :=
      remainder_inner g (q (k + 1)) (h.unit (k + 1) (by omega))
    have hsq_le :
        ‖z‖ ^ 2 ≤ (4 * ε * lam * |u| + lam / 3 * ‖w‖) * ‖z‖ := by
      calc
        ‖z‖ ^ 2 = ⟪g, z⟫_ℝ := hz_inner
        _ = ⟪f, z⟫_ℝ := hfg z hz
        _ = u * ⟪q k, z⟫_ℝ + ⟪w, z⟫_ℝ := hsplit z
        _ ≤ |u * ⟪q k, z⟫_ℝ + ⟪w, z⟫_ℝ| := le_abs_self _
        _ ≤ |u * ⟪q k, z⟫_ℝ| + |⟪w, z⟫_ℝ| := abs_add_le _ _
        _ = |u| * |⟪q k, z⟫_ℝ| + |⟪w, z⟫_ℝ| := by rw [abs_mul]
        _ ≤ |u| * (4 * ε * lam * ‖z‖) + lam / 3 * ‖w‖ * ‖z‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hoff' (abs_nonneg u)) hrest
        _ = (4 * ε * lam * |u| + lam / 3 * ‖w‖) * ‖z‖ := by ring
    by_cases hz0 : ‖z‖ = 0
    · rw [hz0]
      positivity
    · have hzpos : 0 < ‖z‖ :=
        lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
      apply (mul_le_mul_iff_right₀ hzpos).mp
      nlinarith only [hsq_le]

private theorem cone_step {u v r s : ℝ}
    (he : 0 < ε) (hemax : ε ≤ 1 / 2000) (hl : 0 < lam)
    (hu : 0 < u) (hr : r ≤ 14 * ε * u)
    (hv : |v - lam * u| ≤ ε ^ 2 * lam * |u| + 4 * ε * lam * r)
    (hs : s ≤ 4 * ε * lam * |u| + lam / 3 * r) :
    0 < v ∧ s ≤ 14 * ε * v ∧
      (1 - 2 * ε) * lam * u ≤ v ∧ v ≤ (1 + 2 * ε) * lam * u := by
  rw [abs_of_pos hu] at hv hs
  have h57 : 57 * ε ≤ 1 := by linarith only [hemax]
  have hsmall : 57 * ε ^ 2 ≤ ε := by
    calc
      57 * ε ^ 2 = (57 * ε) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right h57 he.le
      _ = ε := one_mul _
  have hvsmall : |v - lam * u| ≤ ε * lam * u := by
    calc
      |v - lam * u| ≤ ε ^ 2 * lam * u + 4 * ε * lam * r := hv
      _ ≤ ε ^ 2 * lam * u + 4 * ε * lam * (14 * ε * u) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hr (show 0 ≤ 4 * ε * lam by positivity))
      _ = (57 * ε ^ 2) * lam * u := by ring
      _ ≤ ε * lam * u :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsmall hl.le) hu.le
  have hlow : (1 - ε) * lam * u ≤ v := by
    have hh := (abs_le.mp hvsmall).1
    nlinarith only [hh]
  have hupp : v ≤ (1 + ε) * lam * u := by
    have hh := (abs_le.mp hvsmall).2
    nlinarith only [hh]
  have hfactor : 0 < 1 - ε := by linarith only [hemax]
  have hvpos : 0 < v :=
    lt_of_lt_of_le (mul_pos (mul_pos hfactor hl) hu) hlow
  have hs' : s ≤ (4 + 14 / 3 : ℝ) * ε * lam * u := by
    calc
      s ≤ 4 * ε * lam * u + lam / 3 * r := hs
      _ ≤ 4 * ε * lam * u + lam / 3 * (14 * ε * u) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hr (show 0 ≤ lam / 3 by positivity))
      _ = (4 + 14 / 3 : ℝ) * ε * lam * u := by ring
  have hcoef : (4 + 14 / 3 : ℝ) ≤ 14 * (1 - ε) := by
    linarith only [hemax]
  have hscone : s ≤ 14 * ε * v := by
    calc
      s ≤ (4 + 14 / 3 : ℝ) * ε * lam * u := hs'
      _ ≤ (14 * (1 - ε)) * ε * lam * u :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoef he.le) hl.le) hu.le
      _ = 14 * ε * ((1 - ε) * lam * u) := by ring
      _ ≤ 14 * ε * v :=
        mul_le_mul_of_nonneg_left hlow (show 0 ≤ 14 * ε by positivity)
  have hnonneg : 0 ≤ ε * lam * u := by positivity
  refine ⟨hvpos, hscone, ?_, ?_⟩
  · nlinarith only [hlow, hnonneg]
  · nlinarith only [hupp, hnonneg]

/-- The transported sequence `y` that starts with `q 0`. -/
theorem LineChain.main_line (h : LineChain V q lam ε m) {y : ℕ → H} (hy : IsTransported V 0 m y)
    (h0 : y 0 = q 0) {k : ℕ} (hk : k ≤ m) :
    0 < ⟪y k, q k⟫_ℝ ∧ ‖y k - ⟪y k, q k⟫_ℝ • q k‖ ≤ 14 * ε * ⟪y k, q k⟫_ℝ := by
  have he : 0 < ε := h.eps_pos
  suffices hall : ∀ j, j ≤ m →
      0 < ⟪y j, q j⟫_ℝ ∧
        ‖y j - ⟪y j, q j⟫_ℝ • q j‖ ≤ 14 * ε * ⟪y j, q j⟫_ℝ by
    exact hall k hk
  intro j
  induction j with
  | zero =>
      intro _
      have hq : ⟪q 0, q 0⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, h.unit 0 (Nat.zero_le m)]
        norm_num
      rw [h0, hq]
      constructor
      · norm_num
      · simpa only [one_smul, sub_self, norm_zero, mul_one] using
          (show (0 : ℝ) ≤ 14 * ε by positivity)
  | succ j ih =>
      intro hj
      obtain ⟨hu, hw⟩ := ih (by omega)
      obtain ⟨hs, hr⟩ := chain_step h (k := j) (f := y j) (g := y (j + 1))
        (by omega)
        (hy.mem j (Nat.zero_le _) (by omega))
        (hy.mem (j + 1) (Nat.zero_le _) (by omega))
        (hy.step j (Nat.zero_le _) (by omega))
      have hc := cone_step h.eps_pos h.eps_le h.lam_pos hu hw hs hr
      exact ⟨hc.1, hc.2.1⟩

theorem LineChain.main_line_ratio (h : LineChain V q lam ε m) {y : ℕ → H}
    (hy : IsTransported V 0 m y) (h0 : y 0 = q 0) {k : ℕ} (hk : k < m) :
    (1 - 2 * ε) * lam * ⟪y k, q k⟫_ℝ ≤ ⟪y (k + 1), q (k + 1)⟫_ℝ ∧
      ⟪y (k + 1), q (k + 1)⟫_ℝ ≤ (1 + 2 * ε) * lam * ⟪y k, q k⟫_ℝ := by
  obtain ⟨hu, hw⟩ := h.main_line hy h0 (Nat.le_of_lt hk)
  obtain ⟨hs, hr⟩ := chain_step h (k := k) (f := y k) (g := y (k + 1))
    hk
    (hy.mem k (Nat.zero_le _) (by omega))
    (hy.mem (k + 1) (Nat.zero_le _) (by omega))
    (hy.step k (Nat.zero_le _) hk)
  exact (cone_step h.eps_pos h.eps_le h.lam_pos hu hw hs hr).2.2

private theorem coefficient_increment (h : LineChain V q lam ε m) {y : ℕ → H}
    (hy : IsTransported V 0 m y) (h0 : y 0 = q 0) {i : ℕ} {x : ℕ → H}
    (hx : IsTransported V i m x) {k : ℕ} (hik : i ≤ k) (hk : k < m) :
    |⟪x (k + 1), q (k + 1)⟫_ℝ / ⟪y (k + 1), q (k + 1)⟫_ℝ -
        ⟪x k, q k⟫_ℝ / ⟪y k, q k⟫_ℝ|
      ≤ 6 * ε * ‖x k - (⟪x k, q k⟫_ℝ / ⟪y k, q k⟫_ℝ) • y k‖ /
        ⟪y k, q k⟫_ℝ := by
  have he : 0 < ε := h.eps_pos
  have hl : 0 < lam := h.lam_pos
  let a : ℝ := ⟪y k, q k⟫_ℝ
  let b : ℝ := ⟪y (k + 1), q (k + 1)⟫_ℝ
  let c : ℝ := ⟪x k, q k⟫_ℝ / a
  let z : H := x k - c • y k
  let t : H := x (k + 1) - c • y (k + 1)
  have ha : 0 < a := (h.main_line hy h0 (by omega)).1
  have hb : 0 < b := (h.main_line hy h0 (by omega)).1
  have hc : c * a = ⟪x k, q k⟫_ℝ := div_mul_cancel₀ _ ha.ne'
  have hz : z ∈ V k :=
    (V k).sub_mem (hx.mem k hik (by omega))
      ((V k).smul_mem c (hy.mem k (Nat.zero_le _) (by omega)))
  have htmem : t ∈ V (k + 1) :=
    (V (k + 1)).sub_mem (hx.mem (k + 1) (by omega) (by omega))
      ((V (k + 1)).smul_mem c
        (hy.mem (k + 1) (Nat.zero_le _) (by omega)))
  have hz0 : ⟪z, q k⟫_ℝ = 0 := by
    have hh : ⟪z, q k⟫_ℝ = ⟪x k, q k⟫_ℝ - c * a := by
      dsimp [z, a]
      simp [inner_sub_left, inner_smul_left]
    rw [hh, hc, sub_self]
  have htransport :
      ∀ v ∈ V (k + 1), ⟪t, v⟫_ℝ = ⟪z, v⟫_ℝ := by
    intro v hv
    dsimp [t, z]
    simp only [inner_sub_left, inner_smul_left]
    rw [hx.step k hik hk v hv, hy.step k (Nat.zero_le _) hk v hv]
  have htop := (chain_step h hk hz htmem htransport).1
  simp only [hz0, mul_zero, sub_zero, abs_zero, zero_add, zero_smul] at htop
  have ht :
      ⟪t, q (k + 1)⟫_ℝ = ⟪x (k + 1), q (k + 1)⟫_ℝ - c * b := by
    dsimp [t, b]
    simp [inner_sub_left, inner_smul_left]
  have hd :
      ⟪x (k + 1), q (k + 1)⟫_ℝ / b - c =
        ⟪t, q (k + 1)⟫_ℝ / b := by
    rw [ht]
    field_simp [hb.ne'] <;> ring
  have hdelta :
      |⟪x (k + 1), q (k + 1)⟫_ℝ / b - c| ≤
        (4 * ε * lam * ‖z‖) / b := by
    rw [hd, abs_div, abs_of_pos hb]
    exact div_le_div_of_nonneg_right htop hb.le
  have hratio : (3 / 4 : ℝ) * lam * a ≤ b := by
    have hlow := (h.main_line_ratio hy h0 hk).1
    change (1 - 2 * ε) * lam * a ≤ b at hlow
    calc
      (3 / 4 : ℝ) * lam * a ≤ (1 - 2 * ε) * lam * a :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (show (3 / 4 : ℝ) ≤ 1 - 2 * ε by linarith only [h.eps_le])
            hl.le) ha.le
      _ ≤ b := hlow
  have hfinal : (4 * ε * lam * ‖z‖) / b ≤ 6 * ε * ‖z‖ / a := by
    apply (div_le_iff₀ hb).2
    calc
      4 * ε * lam * ‖z‖ ≤ (9 / 2 : ℝ) * ε * lam * ‖z‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (show (4 : ℝ) ≤ 9 / 2 by norm_num) he.le) hl.le)
          (norm_nonneg z)
      _ = (6 * ε * ‖z‖ / a) * ((3 / 4 : ℝ) * lam * a) := by
        field_simp [ha.ne'] <;> ring
      _ ≤ (6 * ε * ‖z‖ / a) * b :=
        mul_le_mul_of_nonneg_left hratio
          (show 0 ≤ 6 * ε * ‖z‖ / a by positivity)
  change |⟪x (k + 1), q (k + 1)⟫_ℝ / b - c| ≤ 6 * ε * ‖z‖ / a
  exact hdelta.trans hfinal

private theorem residual_initial (h : LineChain V q lam ε m) {y : ℕ → H}
    (hy : IsTransported V 0 m y) (h0 : y 0 = q 0) {i : ℕ}
    (hi : i ≤ m) (v : H) :
    ‖v - (⟪v, q i⟫_ℝ / ⟪y i, q i⟫_ℝ) • y i‖ ≤ 2 * ‖v‖ := by
  have he : 0 < ε := h.eps_pos
  let a : ℝ := ⟪y i, q i⟫_ℝ
  let u : ℝ := ⟪v, q i⟫_ℝ
  let c : ℝ := u / a
  have ha : 0 < a := (h.main_line hy h0 hi).1
  have hca : c * a = u := div_mul_cancel₀ _ ha.ne'
  have hcabs : |c| * a = |u| := by
    simpa only [abs_mul, abs_of_pos ha] using congrArg abs hca
  have hcone : ‖y i - a • q i‖ ≤ 14 * ε * a :=
    (h.main_line hy h0 hi).2
  have htop : |u| ≤ ‖v‖ :=
    top_abs_le_norm v (q i) (h.unit i hi)
  have hres :
      v - c • y i = (v - u • q i) - c • (y i - a • q i) := by
    rw [smul_sub, smul_smul, hca]
    abel
  have hsmall : 14 * ε ≤ 1 := by
    linarith only [h.eps_le]
  change ‖v - c • y i‖ ≤ 2 * ‖v‖
  calc
    ‖v - c • y i‖ =
        ‖(v - u • q i) - c • (y i - a • q i)‖ :=
      congrArg norm hres
    _ ≤ ‖v - u • q i‖ + ‖c • (y i - a • q i)‖ :=
      norm_sub_le _ _
    _ = ‖v - u • q i‖ + |c| * ‖y i - a • q i‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖v‖ + |c| * (14 * ε * a) :=
      add_le_add
        (remainder_norm_le v (q i) (h.unit i hi))
        (mul_le_mul_of_nonneg_left hcone (abs_nonneg c))
    _ = ‖v‖ + 14 * ε * (|c| * a) := by ring
    _ = ‖v‖ + 14 * ε * |u| := by rw [hcabs]
    _ ≤ ‖v‖ + 14 * ε * ‖v‖ :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_left htop (show 0 ≤ 14 * ε by positivity))
    _ ≤ 2 * ‖v‖ := by
      have hh := mul_le_mul_of_nonneg_right hsmall (norm_nonneg v)
      linarith only [hh]

private theorem residual_step (h : LineChain V q lam ε m) {y : ℕ → H}
    (hy : IsTransported V 0 m y) (h0 : y 0 = q 0) {i : ℕ} {x : ℕ → H}
    (hx : IsTransported V i m x) {k : ℕ} (hik : i ≤ k) (hk : k < m) :
    ‖x (k + 1) -
        (⟪x (k + 1), q (k + 1)⟫_ℝ / ⟪y (k + 1), q (k + 1)⟫_ℝ) •
          y (k + 1)‖
      ≤ lam / 2 *
        ‖x k - (⟪x k, q k⟫_ℝ / ⟪y k, q k⟫_ℝ) • y k‖ := by
  have he : 0 < ε := h.eps_pos
  have hl : 0 < lam := h.lam_pos
  let a : ℝ := ⟪y k, q k⟫_ℝ
  let b : ℝ := ⟪y (k + 1), q (k + 1)⟫_ℝ
  let c : ℝ := ⟪x k, q k⟫_ℝ / a
  let d : ℝ := ⟪x (k + 1), q (k + 1)⟫_ℝ / b
  let z : H := x k - c • y k
  let t : H := x (k + 1) - c • y (k + 1)
  let p : ℝ := ⟪t, q (k + 1)⟫_ℝ
  have ha : 0 < a := (h.main_line hy h0 (by omega)).1
  have hb : 0 < b := (h.main_line hy h0 (by omega)).1
  have hc : c * a = ⟪x k, q k⟫_ℝ := div_mul_cancel₀ _ ha.ne'
  have hz : z ∈ V k :=
    (V k).sub_mem (hx.mem k hik (by omega))
      ((V k).smul_mem c (hy.mem k (Nat.zero_le _) (by omega)))
  have htmem : t ∈ V (k + 1) :=
    (V (k + 1)).sub_mem (hx.mem (k + 1) (by omega) (by omega))
      ((V (k + 1)).smul_mem c
        (hy.mem (k + 1) (Nat.zero_le _) (by omega)))
  have hz0 : ⟪z, q k⟫_ℝ = 0 := by
    have hh : ⟪z, q k⟫_ℝ = ⟪x k, q k⟫_ℝ - c * a := by
      dsimp [z, a]
      simp [inner_sub_left, inner_smul_left]
    rw [hh, hc, sub_self]
  have htransport :
      ∀ v ∈ V (k + 1), ⟪t, v⟫_ℝ = ⟪z, v⟫_ℝ := by
    intro v hv
    dsimp [t, z]
    simp only [inner_sub_left, inner_smul_left]
    rw [hx.step k hik hk v hv, hy.step k (Nat.zero_le _) hk v hv]
  have hstep := chain_step h hk hz htmem htransport
  simp only [hz0, mul_zero, sub_zero, abs_zero, zero_add, zero_smul] at hstep
  have htop : |p| ≤ 4 * ε * lam * ‖z‖ := hstep.1
  have hrest :
      ‖t - p • q (k + 1)‖ ≤ lam / 3 * ‖z‖ := hstep.2
  have hp :
      p = ⟪x (k + 1), q (k + 1)⟫_ℝ - c * b := by
    dsimp [p, t, b]
    simp [inner_sub_left, inner_smul_left]
  have hdb : (d - c) * b = p := by
    rw [hp]
    dsimp [d]
    field_simp [hb.ne'] <;> ring
  have habs : |d - c| * b = |p| := by
    simpa only [abs_mul, abs_of_pos hb] using congrArg abs hdb
  have hcone :
      ‖y (k + 1) - b • q (k + 1)‖ ≤ 14 * ε * b :=
    (h.main_line hy h0 (by omega)).2
  have hcorr :
      |d - c| * ‖y (k + 1) - b • q (k + 1)‖ ≤
        14 * ε * (4 * ε * lam * ‖z‖) := by
    calc
      |d - c| * ‖y (k + 1) - b • q (k + 1)‖ ≤
          |d - c| * (14 * ε * b) :=
        mul_le_mul_of_nonneg_left hcone (abs_nonneg (d - c))
      _ = 14 * ε * (|d - c| * b) := by ring
      _ = 14 * ε * |p| := by rw [habs]
      _ ≤ 14 * ε * (4 * ε * lam * ‖z‖) :=
        mul_le_mul_of_nonneg_left htop (show 0 ≤ 14 * ε by positivity)
  have hres :
      x (k + 1) - d • y (k + 1) =
        (t - p • q (k + 1)) -
          (d - c) • (y (k + 1) - b • q (k + 1)) := by
    rw [smul_sub, smul_smul, hdb]
    dsimp [t]
    rw [sub_smul]
    abel
  have heone : ε ≤ 1 := by
    linarith only [h.eps_le]
  have he2 : ε ^ 2 ≤ ε := by
    nlinarith only [mul_le_mul_of_nonneg_left heone he.le]
  have hcoef : (1 / 3 : ℝ) + 56 * ε ^ 2 ≤ 1 / 2 := by
    nlinarith only [he2, h.eps_le]
  change ‖x (k + 1) - d • y (k + 1)‖ ≤ lam / 2 * ‖z‖
  calc
    ‖x (k + 1) - d • y (k + 1)‖ =
        ‖(t - p • q (k + 1)) -
          (d - c) • (y (k + 1) - b • q (k + 1))‖ :=
      congrArg norm hres
    _ ≤ ‖t - p • q (k + 1)‖ +
        ‖(d - c) • (y (k + 1) - b • q (k + 1))‖ :=
      norm_sub_le _ _
    _ = ‖t - p • q (k + 1)‖ +
        |d - c| * ‖y (k + 1) - b • q (k + 1)‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ lam / 3 * ‖z‖ + 14 * ε * (4 * ε * lam * ‖z‖) :=
      add_le_add hrest hcorr
    _ = ((1 / 3 : ℝ) + 56 * ε ^ 2) * lam * ‖z‖ := by ring
    _ ≤ (1 / 2 : ℝ) * lam * ‖z‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef hl.le) (norm_nonneg z)
    _ = lam / 2 * ‖z‖ := by ring

private theorem residual_decay (h : LineChain V q lam ε m) {y : ℕ → H}
    (hy : IsTransported V 0 m y) (h0 : y 0 = q 0) {i : ℕ} {x : ℕ → H}
    (hx : IsTransported V i m x) {k : ℕ} (hik : i ≤ k) (hk : k ≤ m) :
    ‖x k - (⟪x k, q k⟫_ℝ / ⟪y k, q k⟫_ℝ) • y k‖
      ≤ 2 * (2 / 3) ^ (k - i) *
        (⟪y k, q k⟫_ℝ / ⟪y i, q i⟫_ℝ) * ‖x i‖ := by
  have hl : 0 < lam := h.lam_pos
  have hi : i ≤ m := le_trans hik hk
  have hA : 0 < ⟪y i, q i⟫_ℝ := (h.main_line hy h0 hi).1
  have hall : ∀ j, i ≤ j → j ≤ m →
      ‖x j - (⟪x j, q j⟫_ℝ / ⟪y j, q j⟫_ℝ) • y j‖
        ≤ 2 * (2 / 3) ^ (j - i) *
          (⟪y j, q j⟫_ℝ / ⟪y i, q i⟫_ℝ) * ‖x i‖ := by
    intro j hij
    induction j, hij using Nat.le_induction with
    | base =>
        intro _
        simpa only [Nat.sub_self, pow_zero, div_self hA.ne', mul_one] using
          (residual_initial h hy h0 hi (x i))
    | succ j hij ih =>
        intro hj
        have hjm : j < m := by omega
        have hprev := ih (by omega)
        have hstep := residual_step h hy h0 hx hij hjm
        have haj : 0 < ⟪y j, q j⟫_ℝ :=
          (h.main_line hy h0 (Nat.le_of_lt hjm)).1
        have hgrowth :
            (3 / 4 : ℝ) * lam * ⟪y j, q j⟫_ℝ ≤
              ⟪y (j + 1), q (j + 1)⟫_ℝ := by
          calc
            (3 / 4 : ℝ) * lam * ⟪y j, q j⟫_ℝ ≤
                (1 - 2 * ε) * lam * ⟪y j, q j⟫_ℝ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (show (3 / 4 : ℝ) ≤ 1 - 2 * ε by
                    linarith only [h.eps_le])
                  hl.le) haj.le
            _ ≤ ⟪y (j + 1), q (j + 1)⟫_ℝ :=
              (h.main_line_ratio hy h0 hjm).1
        have hexp : j + 1 - i = j - i + 1 := by omega
        calc
          ‖x (j + 1) -
              (⟪x (j + 1), q (j + 1)⟫_ℝ /
                ⟪y (j + 1), q (j + 1)⟫_ℝ) • y (j + 1)‖
              ≤ lam / 2 *
                ‖x j - (⟪x j, q j⟫_ℝ / ⟪y j, q j⟫_ℝ) • y j‖ :=
            hstep
          _ ≤ lam / 2 *
              (2 * (2 / 3) ^ (j - i) *
                (⟪y j, q j⟫_ℝ / ⟪y i, q i⟫_ℝ) * ‖x i‖) :=
            mul_le_mul_of_nonneg_left hprev
              (show 0 ≤ lam / 2 by positivity)
          _ = 2 * (2 / 3) ^ (j + 1 - i) *
              (((3 / 4 : ℝ) * lam * ⟪y j, q j⟫_ℝ) /
                ⟪y i, q i⟫_ℝ) * ‖x i‖ := by
            rw [hexp, pow_succ]
            ring
          _ ≤ 2 * (2 / 3) ^ (j + 1 - i) *
              (⟪y (j + 1), q (j + 1)⟫_ℝ /
                ⟪y i, q i⟫_ℝ) * ‖x i‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hgrowth hA.le)
                (show 0 ≤ 2 * (2 / 3 : ℝ) ^ (j + 1 - i) by positivity))
              (norm_nonneg (x i))
  exact hall k hik hk

private theorem coefficient_tail (h : LineChain V q lam ε m) {y : ℕ → H}
    (hy : IsTransported V 0 m y) (h0 : y 0 = q 0) {i : ℕ} {x : ℕ → H}
    (hx : IsTransported V i m x) {k l : ℕ}
    (hik : i ≤ k) (hkl : k ≤ l) (hl : l ≤ m) :
    |⟪x l, q l⟫_ℝ / ⟪y l, q l⟫_ℝ - ⟪x k, q k⟫_ℝ / ⟪y k, q k⟫_ℝ|
      ≤ 36 * ε * ((2 / 3) ^ (k - i) - (2 / 3) ^ (l - i)) *
        ‖x i‖ / ⟪y i, q i⟫_ℝ := by
  have he : 0 < ε := h.eps_pos
  let C : ℕ → ℝ := fun j => ⟪x j, q j⟫_ℝ / ⟪y j, q j⟫_ℝ
  let A : ℝ := ⟪y i, q i⟫_ℝ
  let N : ℝ := ‖x i‖
  let ρ : ℝ := 2 / 3
  have hA : 0 < A := (h.main_line hy h0 (by omega)).1
  have hN : 0 ≤ N := norm_nonneg (x i)
  have hinc : ∀ j, i ≤ j → j < m →
      |C (j + 1) - C j| ≤ 12 * ε * ρ ^ (j - i) * N / A := by
    intro j hij hj
    have haj : 0 < ⟪y j, q j⟫_ℝ :=
      (h.main_line hy h0 (Nat.le_of_lt hj)).1
    have hv := coefficient_increment h hy h0 hx hij hj
    have hr :
        ‖x j - (⟪x j, q j⟫_ℝ / ⟪y j, q j⟫_ℝ) • y j‖ ≤
          2 * ρ ^ (j - i) * (⟪y j, q j⟫_ℝ / A) * N :=
      residual_decay h hy h0 hx hij (Nat.le_of_lt hj)
    calc
      |C (j + 1) - C j| ≤
          6 * ε * ‖x j - (⟪x j, q j⟫_ℝ / ⟪y j, q j⟫_ℝ) • y j‖ /
            ⟪y j, q j⟫_ℝ := hv
      _ ≤ 6 * ε * (2 * ρ ^ (j - i) * (⟪y j, q j⟫_ℝ / A) * N) /
            ⟪y j, q j⟫_ℝ :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hr (show 0 ≤ 6 * ε by positivity))
          haj.le
      _ = 12 * ε * ρ ^ (j - i) * N / A := by
        field_simp [haj.ne', hA.ne'] <;> ring
  have hsum : ∀ n, k ≤ n → n ≤ m →
      |C n - C k| ≤
        36 * ε * (ρ ^ (k - i) - ρ ^ (n - i)) * N / A := by
    intro n hkn
    induction n, hkn using Nat.le_induction with
    | base =>
        intro _
        simp
    | succ n hkn ih =>
        intro hnm
        have hin : i ≤ n := le_trans hik hkn
        have hn : n < m := by omega
        have hnext := hinc n hin hn
        have hprev := ih (by omega)
        have hexp : n + 1 - i = n - i + 1 := by omega
        calc
          |C (n + 1) - C k| = |(C (n + 1) - C n) + (C n - C k)| := by
            congr 1 <;> ring
          _ ≤ |C (n + 1) - C n| + |C n - C k| := abs_add_le _ _
          _ ≤ 12 * ε * ρ ^ (n - i) * N / A +
              36 * ε * (ρ ^ (k - i) - ρ ^ (n - i)) * N / A :=
            add_le_add hnext hprev
          _ = 36 * ε * (ρ ^ (k - i) - ρ ^ (n + 1 - i)) * N / A := by
            rw [hexp, pow_succ]
            dsimp [ρ]
            ring
  exact hsum l hkl hl

/-- The multiples converge. -/
theorem LineChain.coefficient_sub_le (h : LineChain V q lam ε m) {y : ℕ → H}
    (hy : IsTransported V 0 m y) (h0 : y 0 = q 0) {i : ℕ} {x : ℕ → H} (hx : IsTransported V i m x)
    {k l : ℕ} (hik : i ≤ k) (hkl : k ≤ l) (hl : l ≤ m) :
    |⟪x l, q l⟫_ℝ / ⟪y l, q l⟫_ℝ - ⟪x k, q k⟫_ℝ / ⟪y k, q k⟫_ℝ|
      ≤ 36 * ε * (2 / 3) ^ (k - i) * ‖x i‖ / ⟪y i, q i⟫_ℝ := by
  have he : 0 < ε := h.eps_pos
  have hA : 0 < ⟪y i, q i⟫_ℝ := (h.main_line hy h0 (by omega)).1
  calc
    |⟪x l, q l⟫_ℝ / ⟪y l, q l⟫_ℝ - ⟪x k, q k⟫_ℝ / ⟪y k, q k⟫_ℝ|
        ≤ 36 * ε * ((2 / 3) ^ (k - i) - (2 / 3) ^ (l - i)) *
            ‖x i‖ / ⟪y i, q i⟫_ℝ :=
      coefficient_tail h hy h0 hx hik hkl hl
    _ ≤ 36 * ε * (2 / 3) ^ (k - i) * ‖x i‖ / ⟪y i, q i⟫_ℝ :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (sub_le_self _ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) _))
            (show 0 ≤ 36 * ε by positivity))
          (norm_nonneg (x i)))
        hA.le

/-- Every transported sequence approaches a multiple of `y`. -/
theorem LineChain.close_to_line (h : LineChain V q lam ε m) {y : ℕ → H} (hy : IsTransported V 0 m y)
    (h0 : y 0 = q 0) {i : ℕ} {x : ℕ → H} (hx : IsTransported V i m x) {k : ℕ} (hik : i ≤ k)
    (hk : k ≤ m) :
    ‖x k - (⟪x k, q k⟫_ℝ / ⟪y k, q k⟫_ℝ) • y k‖
        ≤ 2 * (2 / 3) ^ (k - i) * (⟪y k, q k⟫_ℝ / ⟪y i, q i⟫_ℝ) * ‖x i‖ ∧
      ‖x k‖ ≤ 4 * (⟪y k, q k⟫_ℝ / ⟪y i, q i⟫_ℝ) * ‖x i‖ := by
  refine ⟨residual_decay h hy h0 hx hik hk, ?_⟩
  have he : 0 < ε := h.eps_pos
  let A : ℝ := ⟪y i, q i⟫_ℝ
  let B : ℝ := ⟪y k, q k⟫_ℝ
  let N : ℝ := ‖x i‖
  let c : ℝ := ⟪x k, q k⟫_ℝ / B
  let d : ℝ := ⟪x i, q i⟫_ℝ / A
  have hA : 0 < A := (h.main_line hy h0 (le_trans hik hk)).1
  have hB : 0 < B := (h.main_line hy h0 hk).1
  have hN : 0 ≤ N := norm_nonneg (x i)
  have htop : |⟪x i, q i⟫_ℝ| ≤ N :=
    top_abs_le_norm (x i) (q i) (h.unit i (le_trans hik hk))
  have hd : |d| ≤ N / A := by
    change |⟪x i, q i⟫_ℝ / A| ≤ N / A
    rw [abs_div, abs_of_pos hA]
    exact div_le_div_of_nonneg_right htop hA.le
  have hcoeff : |c - d| ≤ 36 * ε * N / A := by
    simpa only [Nat.sub_self, pow_zero, mul_one] using
      (h.coefficient_sub_le hy h0 hx (k := i) (l := k) le_rfl hik hk)
  have hc : |c| ≤ (1 + 36 * ε) * N / A := by
    calc
      |c| = |(c - d) + d| := by congr 1 <;> ring
      _ ≤ |c - d| + |d| := abs_add_le _ _
      _ ≤ 36 * ε * N / A + N / A := add_le_add hcoeff hd
      _ = (1 + 36 * ε) * N / A := by ring
  have hycone :
      ‖y k - B • q k‖ ≤ 14 * ε * B :=
    (h.main_line hy h0 hk).2
  have hynorm : ‖y k‖ ≤ (1 + 14 * ε) * B := by
    calc
      ‖y k‖ ≤ |B| + ‖y k - B • q k‖ :=
        norm_le_top_add_remainder (y k) (q k) (h.unit k hk)
      _ ≤ B + 14 * ε * B := by
        rw [abs_of_pos hB]
        exact add_le_add le_rfl hycone
      _ = (1 + 14 * ε) * B := by ring
  have hp : ∀ n : ℕ, (2 / 3 : ℝ) ^ n ≤ 1 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
        rw [pow_succ]
        calc
          (2 / 3 : ℝ) ^ n * (2 / 3) ≤ 1 * (2 / 3) :=
            mul_le_mul_of_nonneg_right ih (by norm_num)
          _ ≤ 1 := by norm_num
  have hrest :
      ‖x k - c • y k‖ ≤ 2 * (2 / 3) ^ (k - i) * (B / A) * N :=
    residual_decay h hy h0 hx hik hk
  have hrest' : ‖x k - c • y k‖ ≤ 2 * (B / A) * N := by
    calc
      ‖x k - c • y k‖ ≤ 2 * (2 / 3) ^ (k - i) * (B / A) * N := hrest
      _ = (2 * (2 / 3) ^ (k - i)) * ((B / A) * N) := by ring
      _ ≤ (2 * 1) * ((B / A) * N) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hp (k - i)) (by norm_num))
          (show 0 ≤ (B / A) * N by positivity)
      _ = 2 * (B / A) * N := by ring
  have heone : ε ≤ 1 := by linarith only [h.eps_le]
  have he2 : ε ^ 2 ≤ ε := by
    nlinarith only [mul_le_mul_of_nonneg_left heone he.le]
  have hconst : (1 + 36 * ε) * (1 + 14 * ε) + 2 ≤ 4 := by
    nlinarith only [he2, h.eps_le]
  change ‖x k‖ ≤ 4 * (B / A) * N
  calc
    ‖x k‖ = ‖c • y k + (x k - c • y k)‖ := by
      congr 1 <;> abel
    _ ≤ ‖c • y k‖ + ‖x k - c • y k‖ := norm_add_le _ _
    _ = |c| * ‖y k‖ + ‖x k - c • y k‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ((1 + 36 * ε) * N / A) * ((1 + 14 * ε) * B) + 2 * (B / A) * N :=
      add_le_add
        (mul_le_mul hc hynorm (norm_nonneg (y k))
          (show 0 ≤ (1 + 36 * ε) * N / A by positivity))
        hrest'
    _ = ((1 + 36 * ε) * (1 + 14 * ε) + 2) * ((B / A) * N) := by ring
    _ ≤ 4 * ((B / A) * N) :=
      mul_le_mul_of_nonneg_right hconst (show 0 ≤ (B / A) * N by positivity)
    _ = 4 * (B / A) * N := by ring

/-- A sequence with a part on the line keeps it. -/
theorem LineChain.stays_on_line (h : LineChain V q lam ε m) {y : ℕ → H} (hy : IsTransported V 0 m y)
    (h0 : y 0 = q 0) {i : ℕ} {x : ℕ → H} (hx : IsTransported V i m x)
    (htop : ‖x i‖ / 20 ≤ |⟪x i, q i⟫_ℝ|) {k : ℕ} (hik : i ≤ k) (hk : k ≤ m) :
    1 / 40 * (⟪y k, q k⟫_ℝ / ⟪y i, q i⟫_ℝ) * ‖x i‖ ≤ |⟪x k, q k⟫_ℝ| ∧
      ‖x k‖ / 160 ≤ |⟪x k, q k⟫_ℝ| := by
  let A : ℝ := ⟪y i, q i⟫_ℝ
  let B : ℝ := ⟪y k, q k⟫_ℝ
  let N : ℝ := ‖x i‖
  let U : ℝ := ⟪x i, q i⟫_ℝ
  let T : ℝ := ⟪x k, q k⟫_ℝ
  have hA : 0 < A := (h.main_line hy h0 (le_trans hik hk)).1
  have hB : 0 < B := (h.main_line hy h0 hk).1
  have hN : 0 ≤ N := norm_nonneg (x i)
  have htop' : N / 20 ≤ |U| := htop
  have hcoeff : |T / B - U / A| ≤ 36 * ε * N / A := by
    simpa only [Nat.sub_self, pow_zero, mul_one] using
      (h.coefficient_sub_le hy h0 hx (k := i) (l := k) le_rfl hik hk)
  have ht : |U / A| ≤ |T / B| + 36 * ε * N / A := by
    calc
      |U / A| = |T / B - (T / B - U / A)| := by
        congr 1 <;> ring
      _ = |T / B + -(T / B - U / A)| := by rw [sub_eq_add_neg]
      _ ≤ |T / B| + |-(T / B - U / A)| := abs_add_le _ _
      _ = |T / B| + |T / B - U / A| := by rw [abs_neg]
      _ ≤ |T / B| + 36 * ε * N / A := add_le_add le_rfl hcoeff
  simp only [abs_div, abs_of_pos hA, abs_of_pos hB] at ht
  have heprod : ε * N ≤ (1 / 2000) * N :=
    mul_le_mul_of_nonneg_right h.eps_le hN
  have hbudget : 1 / 40 * N + 36 * ε * N ≤ |U| := by
    nlinarith only [htop', heprod, hN]
  have hbudget' : (1 / 40 * N) / A + 36 * ε * N / A ≤ |U| / A := by
    rw [← add_div]
    exact (div_le_div_iff₀ hA hA).2
      (mul_le_mul_of_nonneg_right hbudget hA.le)
  have hbase : (1 / 40 * N) / A ≤ |T| / B := by
    linarith only [ht, hbudget']
  have hfirst : 1 / 40 * (B / A) * N ≤ |T| := by
    have hm := (le_div_iff₀ hB).mp hbase
    convert hm using 1 <;> ring
  have hclose : ‖x k‖ ≤ 4 * (B / A) * N :=
    (h.close_to_line hy h0 hx hik hk).2
  refine ⟨hfirst, ?_⟩
  change ‖x k‖ / 160 ≤ |T|
  nlinarith only [hfirst, hclose]

/-- A vector with almost no part on the line shrinks faster. -/
theorem LineChain.shrinks_off_line (h : LineChain V q lam ε m) {i : ℕ} {x : ℕ → H}
    (hx : IsTransported V i m x) {k : ℕ} (hik : i ≤ k) (hk : k < m)
    (htop : |⟪x k, q k⟫_ℝ| < ‖x k‖ / 20) : ‖x (k + 1)‖ ≤ lam / 2 * ‖x k‖ := by
  have he : 0 < ε := h.eps_pos
  have hl : 0 < lam := h.lam_pos
  let u : ℝ := ⟪x k, q k⟫_ℝ
  let v : ℝ := ⟪x (k + 1), q (k + 1)⟫_ℝ
  let r : ℝ := ‖x k - u • q k‖
  let s : ℝ := ‖x (k + 1) - v • q (k + 1)‖
  let N : ℝ := ‖x k‖
  have hN : 0 ≤ N := norm_nonneg (x k)
  have hstep := chain_step h (k := k) (f := x k) (g := x (k + 1))
    hk
    (hx.mem k hik (by omega))
    (hx.mem (k + 1) (by omega) (by omega))
    (hx.step k hik hk)
  change |v - lam * u| ≤ ε ^ 2 * lam * |u| + 4 * ε * lam * r ∧
    s ≤ 4 * ε * lam * |u| + lam / 3 * r at hstep
  have hr : r ≤ N :=
    remainder_norm_le (x k) (q k) (h.unit k (by omega))
  have hu : |u| ≤ N / 20 := le_of_lt htop
  have hnorm : ‖x (k + 1)‖ ≤ |v| + s :=
    norm_le_top_add_remainder (x (k + 1)) (q (k + 1))
      (h.unit (k + 1) (by omega))
  have hv : |v| ≤ (1 + ε ^ 2) * lam * |u| + 4 * ε * lam * r := by
    calc
      |v| = |(v - lam * u) + lam * u| := by
        congr 1 <;> ring
      _ ≤ |v - lam * u| + |lam * u| := abs_add_le _ _
      _ ≤ (ε ^ 2 * lam * |u| + 4 * ε * lam * r) + |lam * u| :=
        add_le_add hstep.1 le_rfl
      _ = (1 + ε ^ 2) * lam * |u| + 4 * ε * lam * r := by
        rw [abs_mul, abs_of_pos hl]
        ring
  have heone : ε ≤ 1 := by linarith only [h.eps_le]
  have he2 : ε ^ 2 ≤ ε := by
    nlinarith only [mul_le_mul_of_nonneg_left heone he.le]
  have hcoef :
      (1 + ε ^ 2 + 4 * ε) / 20 + 4 * ε + (1 / 3 : ℝ) ≤ 1 / 2 := by
    nlinarith only [he2, h.eps_le]
  calc
    ‖x (k + 1)‖ ≤ |v| + s := hnorm
    _ ≤ ((1 + ε ^ 2) * lam * |u| + 4 * ε * lam * r) +
        (4 * ε * lam * |u| + lam / 3 * r) :=
      add_le_add hv hstep.2
    _ = ((1 + ε ^ 2 + 4 * ε) * lam) * |u| +
        (4 * ε * lam + lam / 3) * r := by ring
    _ ≤ ((1 + ε ^ 2 + 4 * ε) * lam) * (N / 20) +
        (4 * ε * lam + lam / 3) * N :=
      add_le_add
        (mul_le_mul_of_nonneg_left hu
          (show 0 ≤ (1 + ε ^ 2 + 4 * ε) * lam by positivity))
        (mul_le_mul_of_nonneg_left hr
          (show 0 ≤ 4 * ε * lam + lam / 3 by positivity))
    _ = ((1 + ε ^ 2 + 4 * ε) / 20 + 4 * ε + (1 / 3 : ℝ)) * lam * N := by
      ring
    _ ≤ (1 / 2 : ℝ) * lam * N :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef hl.le) hN
    _ = lam / 2 * ‖x k‖ := by dsimp [N]; ring

end IsingMag
