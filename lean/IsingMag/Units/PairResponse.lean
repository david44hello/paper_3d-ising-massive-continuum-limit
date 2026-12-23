-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.PairCovariance
public import IsingMag.Limit.GapFamily

/-!
# The response of a pair of spins to all pairs

The pair function `G = thermalPair β` is summable, with sum `χ`.
* `unit71_sum_pairCovariance`: the sum of `Cov(σ_x σ_y, σ_a σ_b)` over `(a, b)` is `pairResponse β (y - x)`.
* `unit71_response_nsmul`, `unit71_response_add`: `pairResponse β (l z) ≤ l² pairResponse β z` and
  `pairResponse β (x + y) ≤ 2 pairResponse β x + 2 pairResponse β y`.
* `unit71_slab_le`: `pairResponse β (m e₁)` is at least `2 χ` times the sum of `G` over sites `a` with
  `0 ≤ a₁ < m`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {β : ℝ}

theorem unit71_summable_two {f g : Site → ℝ} (hf : Summable f) (hg : Summable g) (hf0 : ∀ x, 0 ≤ f x)
    (hg0 : ∀ x, 0 ≤ g x) : Summable fun p : Site × Site => f p.1 * g p.2 :=
  hf.mul_of_nonneg hg hf0 hg0

section Sums

variable (hβ : 0 ≤ β) (hs : Summable (thermalPair β))

include hs

theorem unit71_summable_shift (x : Site) : Summable fun a => thermalPair β (a - x) :=
  hs.comp_injective (sub_left_injective (b := x))

omit hs in
theorem unit71_tsum_shift (x : Site) : ∑' a, thermalPair β (a - x) = thermalChi β :=
  (Equiv.subRight x).tsum_eq (thermalPair β)

include hβ

theorem unit71_chi_nonneg : 0 ≤ thermalChi β := tsum_nonneg fun x => gap_thermalPair_nonneg hβ x

theorem unit71_one_le_chi : 1 ≤ thermalChi β := by
  have h := hs.le_tsum 0 fun x _ => gap_thermalPair_nonneg hβ x
  rwa [gap_thermalPair_zero hβ] at h

theorem unit71_sum_le_chi (T : Finset Site) (x : Site) :
    ∑ a ∈ T, thermalPair β (a - x) ≤ thermalChi β := by
  rw [← unit71_tsum_shift (β := β) x]
  exact (unit71_summable_shift hs x).sum_le_tsum T fun a _ => gap_thermalPair_nonneg hβ _

theorem unit71_summable_prod (x y : Site) :
    Summable fun p : Site × Site => thermalPair β (p.1 - x) * thermalPair β (p.2 - y) :=
  unit71_summable_two (f := fun a => thermalPair β (a - x)) (g := fun a => thermalPair β (a - y))
    (unit71_summable_shift hs x) (unit71_summable_shift hs y)
    (fun _ => gap_thermalPair_nonneg hβ _) fun _ => gap_thermalPair_nonneg hβ _

theorem unit71_summable_prod' (x y : Site) :
    Summable fun p : Site × Site => thermalPair β (p.2 - x) * thermalPair β (p.1 - y) :=
  (unit71_summable_prod hβ hs y x).congr fun p => mul_comm _ _

theorem unit71_tsum_prod (x y : Site) :
    ∑' p : Site × Site, thermalPair β (p.1 - x) * thermalPair β (p.2 - y) = thermalChi β ^ 2 := by
  have h := (unit71_summable_shift hs x).tsum_mul_tsum (unit71_summable_shift hs y)
    (unit71_summable_prod hβ hs x y)
  rw [← h, unit71_tsum_shift, unit71_tsum_shift, pow_two]

theorem unit71_tsum_prod' (x y : Site) :
    ∑' p : Site × Site, thermalPair β (p.2 - x) * thermalPair β (p.1 - y) = thermalChi β ^ 2 := by
  rw [← unit71_tsum_prod hβ hs y x]
  exact tsum_congr fun p => mul_comm _ _

theorem unit71_summable_cov (x y : Site) : Summable (pairCovariance β (bondSpin x y)) := by
  have h0 : ∀ p : Site × Site, pairCovariance β (bondSpin x y) p
      ≤ thermalPair β (p.1 - x) * thermalPair β (p.2 - y)
        + thermalPair β (p.2 - x) * thermalPair β (p.1 - y) := fun p =>
    unit71_pairCovariance_le hβ x y p.1 p.2
  exact .of_nonneg_of_le (unit71_pairCovariance_nonneg hβ x y) h0
    ((unit71_summable_prod hβ hs x y).add (unit71_summable_prod' hβ hs x y))

omit hs in
/-- The sum of the covariances depends on the difference of the two sites only. -/
theorem unit71_sum_pairCovariance (x y : Site) :
    ∑' p, pairCovariance β (bondSpin x y) p = pairResponse β (y - x) := by
  rw [pairResponse, ← ((Equiv.addRight x).prodCongr (Equiv.addRight x)).tsum_eq
    (pairCovariance β (bondSpin x y))]
  refine tsum_congr fun p => ?_
  have h := unit71_pairCovariance_translate hβ x 0 (y - x) p.1 p.2
  rw [zero_add, sub_add_cancel] at h
  exact h

omit hs in
theorem unit71_response_nonneg (z : Site) : 0 ≤ pairResponse β z :=
  tsum_nonneg fun p => unit71_pairCovariance_nonneg hβ 0 z p

omit hs in
theorem unit71_response_neg (z : Site) : pairResponse β (-z) = pairResponse β z := by
  have h1 := unit71_sum_pairCovariance hβ z 0
  have h2 := unit71_sum_pairCovariance hβ 0 z
  rw [unit71_pair_comm z 0, h2, sub_zero, zero_sub] at h1
  exact h1.symm

omit hs in
theorem unit71_response_zero : pairResponse β 0 = 0 := by
  have h : ∀ p, pairCovariance β (bondSpin 0 0) p = 0 := fun p => by
    have h1 : bondSpin 0 0 = fun _ => 1 := funext fun σ => spin_mul_self _
    rw [pairCovariance, h1, couplingMean_const]
    simp
  rw [pairResponse, tsum_congr h, tsum_zero]

theorem unit71_tsum_defect (x y : Site) :
    ∑' p, pairDefect β x y p = 2 * thermalChi β ^ 2 - pairResponse β (y - x) := by
  have h1 := unit71_summable_prod hβ hs x y
  have h2 := unit71_summable_prod' hβ hs x y
  have h3 := unit71_summable_cov hβ hs x y
  change ∑' p : Site × Site, (thermalPair β (p.1 - x) * thermalPair β (p.2 - y)
    + thermalPair β (p.2 - x) * thermalPair β (p.1 - y) - pairCovariance β (bondSpin x y) p) = _
  rw [(h1.add h2).tsum_sub h3, h1.tsum_add h2, unit71_tsum_prod hβ hs, unit71_tsum_prod' hβ hs,
    unit71_sum_pairCovariance hβ]
  ring

theorem unit71_summable_defect (x y : Site) : Summable (pairDefect β x y) :=
  ((unit71_summable_prod hβ hs x y).add (unit71_summable_prod' hβ hs x y)).sub (unit71_summable_cov hβ hs x y)

theorem unit71_response_kernel :
    (∀ (l : ℕ) (z : Site), pairResponse β (l • z) ≤ l ^ 2 * pairResponse β z) ∧
      ∀ x y : Site, pairResponse β (x + y) ≤ 2 * pairResponse β x + 2 * pairResponse β y := by
  have h := kernel_difference_le (D := fun z => 2 * thermalChi β ^ 2 - pairResponse β z)
    (fun z => by rw [unit71_response_neg hβ]) fun s ξ => by
      have h1 : ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * (2 * thermalChi β ^ 2 - pairResponse β (x - y))
          = ∑' p, ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * pairDefect β x y p := by
        rw [Summable.tsum_finsetSum fun x _ => summable_sum fun y _ =>
          (unit71_summable_defect hβ hs x y).mul_left _]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Summable.tsum_finsetSum fun y _ => (unit71_summable_defect hβ hs x y).mul_left _]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [tsum_mul_left, unit71_tsum_defect hβ hs, ← unit71_response_neg hβ (x - y), neg_sub]
      rw [h1]
      exact tsum_nonneg fun p => unit71_defect_form hβ p s ξ
  simp only [unit71_response_zero hβ, sub_zero, sub_sub_cancel] at h
  exact h

theorem unit71_response_nsmul (l : ℕ) (z : Site) : pairResponse β (l • z) ≤ l ^ 2 * pairResponse β z :=
  (unit71_response_kernel hβ hs).1 l z

theorem unit71_response_add (x y : Site) :
    pairResponse β (x + y) ≤ 2 * pairResponse β x + 2 * pairResponse β y :=
  (unit71_response_kernel hβ hs).2 x y

/-- The response of a pair at distance `m` along an axis and the sum of the pair function over a slab. -/
theorem unit71_slab_le {m : ℕ} {T : Finset Site} (hT : ∀ a ∈ T, 0 ≤ a 0 ∧ a 0 < m) :
    2 * thermalChi β * ∑ a ∈ T, thermalPair β a ≤ pairResponse β (axisPoint m) := by
  classical
  set G := thermalPair β with hG
  set z : Site := axisPoint m with hz
  have hG0 : ∀ x, 0 ≤ G x := gap_thermalPair_nonneg hβ
  let s : Site → ℝ := fun a => if a 0 < m then 1 else -1
  have hsabs : ∀ a, |s a| = 1 := fun a => by simp only [s]; split_ifs <;> simp
  have hz0 : z 0 = m := by simp [hz, axisPoint]
  -- two summable functions of one site
  have h1 : Summable fun a => s a * G a :=
    .of_norm_bounded hs fun a => by rw [Real.norm_eq_abs, abs_mul, hsabs, one_mul, abs_of_nonneg (hG0 a)]
  have h2 : Summable fun a => s a * G (a - z) :=
    .of_norm_bounded (unit71_summable_shift hs z) fun a => by
      rw [Real.norm_eq_abs, abs_mul, hsabs, one_mul, abs_of_nonneg (hG0 _)]
  have h3 : ∑' a, s a * G (a - z) = ∑' a, s (a + z) * G a := by
    rw [← (Equiv.addRight z).tsum_eq fun a => s a * G (a - z)]
    exact tsum_congr fun a => by simp
  have h2' : Summable fun a => s (a + z) * G a :=
    .of_norm_bounded hs fun a => by rw [Real.norm_eq_abs, abs_mul, hsabs, one_mul, abs_of_nonneg (hG0 a)]
  have h4 : 2 * ∑ a ∈ T, G a ≤ (∑' a, s a * G a) - ∑' a, s a * G (a - z) := by
    rw [h3, ← h1.tsum_sub h2', Finset.mul_sum]
    have h5 : ∀ a, 0 ≤ s a * G a - s (a + z) * G a := fun a => by
      rw [← sub_mul]
      refine mul_nonneg ?_ (hG0 a)
      simp only [s, Pi.add_apply, hz0]
      split_ifs <;> first | omega | norm_num
    refine le_trans (Finset.sum_le_sum fun a ha => ?_) ((h1.sub h2').sum_le_tsum T fun a _ => h5 a)
    obtain ⟨ha1, ha2⟩ := hT a ha
    have e1 : s a = 1 := if_pos ha2
    have e2 : s (a + z) = -1 := if_neg (by simp only [Pi.add_apply, hz0]; omega)
    rw [e1, e2]
    linarith
  have hχ := unit71_chi_nonneg hβ hs
  -- the double sum
  have hg : Summable fun b => G (b - z) := unit71_summable_shift hs z
  have h6 : Summable fun p : Site × Site => s p.1 * G p.1 * G (p.2 - z) := by
    refine .of_norm_bounded (unit71_summable_prod hβ hs 0 z) fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hsabs, one_mul, abs_of_nonneg (hG0 _), abs_of_nonneg (hG0 _),
      sub_zero]
  have h7 : Summable fun p : Site × Site => s p.1 * G (p.1 - z) * G p.2 := by
    refine .of_norm_bounded (unit71_summable_prod hβ hs z 0) fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hsabs, one_mul, abs_of_nonneg (hG0 _), abs_of_nonneg (hG0 _),
      sub_zero]
  have h8 : ∑' p : Site × Site, (s p.1 * G p.1 * G (p.2 - z) - s p.1 * G (p.1 - z) * G p.2)
      = thermalChi β * ((∑' a, s a * G a) - ∑' a, s a * G (a - z)) := by
    rw [h6.tsum_sub h7, ← h1.tsum_mul_tsum hg h6, ← h2.tsum_mul_tsum hs h7, unit71_tsum_shift]
    change _ - _ * thermalChi β = _
    ring
  have h9 := (h6.sub h7).tsum_le_tsum (fun p => ?_) (unit71_summable_cov hβ hs 0 z)
  · rw [h8] at h9
    calc 2 * thermalChi β * ∑ a ∈ T, G a = thermalChi β * (2 * ∑ a ∈ T, G a) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h4 hχ).trans h9
  · have h := unit71_four_point hβ 0 z p.1 p.2
    simp only [sub_zero] at h
    calc s p.1 * G p.1 * G (p.2 - z) - s p.1 * G (p.1 - z) * G p.2
        = s p.1 * (G p.1 * G (p.2 - z) - G p.2 * G (p.1 - z)) := by ring
      _ ≤ |s p.1 * (G p.1 * G (p.2 - z) - G p.2 * G (p.1 - z))| := le_abs_self _
      _ = |G p.1 * G (p.2 - z) - G p.2 * G (p.1 - z)| := by rw [abs_mul, hsabs, one_mul]
      _ ≤ _ := h

end Sums

end IsingMag
