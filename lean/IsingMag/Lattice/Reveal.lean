-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.BoxPins
public import IsingMag.Lattice.Moments

/-!
# Separating sets in a box

A set `S` separates an inner region from the rest when every neighbour of the inner region lies in
it or in `S`.  Given the spins in `S`, functions of the two sides are independent.

* `boxRange_le_reveal`: the range `D(F, B)` for a set `B` in the inner region is at most a weighted
  sum of the ranges on the patches of `S` (3.4).
* `abs_boxCov_le_range_mul`: the covariance of `F` with a function of the spins in `Q` is at most the
  range of `F` on `Q` times a standard deviation, as used in (3.5).
* `boxCov_spin_le`: in every field the covariance of two spins is at most their zero-field
  correlation, from the inequality of Ding, Song and Sun.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

open Filter Topology MeasureTheory Finset

namespace IsingMag

section Abstract

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- The configuration `σ`, replaced by `τ` on the set `I`. -/
noncomputable def mix (I : Set V) (σ τ : V → Bool) (x : V) : Bool := if x ∈ I then τ x else σ x

omit [Fintype V] [DecidableEq V] in
theorem mix_of_mem {I : Set V} {σ τ : V → Bool} {x : V} (h : x ∈ I) : mix I σ τ x = τ x := by
  simp only [mix, if_pos h]

omit [Fintype V] [DecidableEq V] in
theorem mix_of_notMem {I : Set V} {σ τ : V → Bool} {x : V} (h : x ∉ I) : mix I σ τ x = σ x := by
  simp only [mix, if_neg h]

/-- **Conditional independence.**  Every site of `I` interacts only with `I` and `S`.  Given the
spins in `S`, a function of the spins outside `I` and a function of the spins in `I ∪ S` are
uncorrelated. -/
theorem pinCov_eq_zero (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (hsymm : ∀ u v, J u v = J v u)
    (g : V → ℝ) {I S : Set V} (hsep : ∀ u ∈ I, ∀ v, v ∉ I → v ∉ S → J u v = 0)
    {F W : (V → Bool) → ℝ} (hF : ∀ σ τ : V → Bool, (∀ x, x ∉ I → σ x = τ x) → F σ = F τ)
    (hW : ∀ σ τ : V → Bool, (∀ x, x ∈ I ∨ x ∈ S → σ x = τ x) → W σ = W τ) (η : V → Bool) :
    pinCov (weight J g) S η F W = 0 := by
  set w := weight J g with hw
  have hspin := isSpinWeight_weight J hJ g
  -- exchanging the two copies on `I`
  let swap : (V → Bool) × (V → Bool) → (V → Bool) × (V → Bool) := fun p =>
    (mix I p.1 p.2, mix I p.2 p.1)
  have hswap : Function.Involutive swap := by
    rintro ⟨σ, τ⟩
    refine Prod.ext ?_ ?_ <;> funext x <;> by_cases hx : x ∈ I
    · simp only [swap, mix_of_mem hx]
    · simp only [swap, mix_of_notMem hx]
    · simp only [swap, mix_of_mem hx]
    · simp only [swap, mix_of_notMem hx]
  have hweight : ∀ σ τ : V → Bool, (∀ x ∈ S, σ x = τ x) →
      w σ * w τ = w (mix I σ τ) * w (mix I τ σ) := by
    intro σ τ h
    rw [hw, weight, weight, weight, weight, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have hpair : ∀ u v, J u v * (spin (σ u) * spin (σ v)) + J u v * (spin (τ u) * spin (τ v))
        = J u v * (spin (mix I σ τ u) * spin (mix I σ τ v))
          + J u v * (spin (mix I τ σ u) * spin (mix I τ σ v)) := by
      intro u v
      by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
      · rw [mix_of_mem hu, mix_of_mem hv, mix_of_mem hu, mix_of_mem hv]; ring
      · rw [mix_of_mem hu, mix_of_notMem hv, mix_of_mem hu, mix_of_notMem hv]
        by_cases hvS : v ∈ S
        · rw [h v hvS]; ring
        · rw [hsep u hu v hv hvS]; ring
      · rw [mix_of_notMem hu, mix_of_mem hv, mix_of_notMem hu, mix_of_mem hv]
        by_cases huS : u ∈ S
        · rw [h u huS]; ring
        · rw [hsymm u v, hsep v hv u hu huS]; ring
      · rw [mix_of_notMem hu, mix_of_notMem hv, mix_of_notMem hu, mix_of_notMem hv]
    have hfield : ∀ u, g u * spin (σ u) + g u * spin (τ u)
        = g u * spin (mix I σ τ u) + g u * spin (mix I τ σ u) := by
      intro u
      by_cases hu : u ∈ I
      · rw [mix_of_mem hu, mix_of_mem hu]; ring
      · rw [mix_of_notMem hu, mix_of_notMem hu]
    have h1 : ∑ u, ∑ v, J u v * (spin (σ u) * spin (σ v))
        + ∑ u, ∑ v, J u v * (spin (τ u) * spin (τ v))
        = ∑ u, ∑ v, J u v * (spin (mix I σ τ u) * spin (mix I σ τ v))
          + ∑ u, ∑ v, J u v * (spin (mix I τ σ u) * spin (mix I τ σ v)) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hpair u v
    have h2 : ∑ u, g u * spin (σ u) + ∑ u, g u * spin (τ u)
        = ∑ u, g u * spin (mix I σ τ u) + ∑ u, g u * spin (mix I τ σ u) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => hfield u
    unfold interaction
    linarith
  have hpin : ∀ σ τ : V → Bool, pinWeight w S η σ * pinWeight w S η τ
      = pinWeight w S η (mix I σ τ) * pinWeight w S η (mix I τ σ) := by
    intro σ τ
    by_cases hσ : ∀ x ∈ S, σ x = η x
    · by_cases hτ : ∀ x ∈ S, τ x = η x
      · have h1 : ∀ x ∈ S, mix I σ τ x = η x := fun x hx => by
          by_cases hxI : x ∈ I
          · rw [mix_of_mem hxI, hτ x hx]
          · rw [mix_of_notMem hxI, hσ x hx]
        have h2 : ∀ x ∈ S, mix I τ σ x = η x := fun x hx => by
          by_cases hxI : x ∈ I
          · rw [mix_of_mem hxI, hσ x hx]
          · rw [mix_of_notMem hxI, hτ x hx]
        rw [pinWeight_of_agree w hσ, pinWeight_of_agree w hτ, pinWeight_of_agree w h1,
          pinWeight_of_agree w h2]
        exact hweight σ τ fun x hx => (hσ x hx).trans (hτ x hx).symm
      · push Not at hτ
        obtain ⟨x, hx, hne⟩ := hτ
        have h0 : pinWeight w S η τ = 0 := pinWeight_of_not w fun h => hne (h x hx)
        by_cases hxI : x ∈ I
        · have : pinWeight w S η (mix I σ τ) = 0 := pinWeight_of_not w fun h => hne (by
            rw [← h x hx, mix_of_mem hxI])
          rw [h0, this, mul_zero, zero_mul]
        · have : pinWeight w S η (mix I τ σ) = 0 := pinWeight_of_not w fun h => hne (by
            rw [← h x hx, mix_of_notMem hxI])
          rw [h0, this, mul_zero, mul_zero]
    · push Not at hσ
      obtain ⟨x, hx, hne⟩ := hσ
      have h0 : pinWeight w S η σ = 0 := pinWeight_of_not w fun h => hne (h x hx)
      by_cases hxI : x ∈ I
      · have : pinWeight w S η (mix I τ σ) = 0 := pinWeight_of_not w fun h => hne (by
          rw [← h x hx, mix_of_mem hxI])
        rw [h0, this, mul_zero, zero_mul]
      · have : pinWeight w S η (mix I σ τ) = 0 := pinWeight_of_not w fun h => hne (by
          rw [← h x hx, mix_of_notMem hxI])
        rw [h0, this, zero_mul, zero_mul]
  have hFmix : ∀ σ τ : V → Bool, F (mix I σ τ) = F σ := fun σ τ =>
    hF _ _ fun x hx => mix_of_notMem hx
  have hWmix : ∀ σ τ : V → Bool, (∀ x ∈ S, σ x = η x) → (∀ x ∈ S, τ x = η x) →
      W (mix I σ τ) = W τ := by
    intro σ τ hσ hτ
    refine hW _ _ fun x hx => ?_
    by_cases hxI : x ∈ I
    · exact mix_of_mem hxI
    · rw [mix_of_notMem hxI, hσ x (hx.resolve_left hxI), hτ x (hx.resolve_left hxI)]
  have hZ := (sum_pinWeight_pos hspin S η).ne'
  have key : (∑ σ, pinWeight w S η σ * (F σ * W σ)) * ∑ τ, pinWeight w S η τ
      = (∑ σ, pinWeight w S η σ * F σ) * ∑ τ, pinWeight w S η τ * W τ := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
      ← Fintype.sum_prod_type', ← Equiv.sum_comp hswap.toPerm]
    refine Finset.sum_congr rfl fun p _ => ?_
    change pinWeight w S η (mix I p.1 p.2) * (F (mix I p.1 p.2) * W (mix I p.1 p.2))
        * pinWeight w S η (mix I p.2 p.1)
      = pinWeight w S η p.1 * F p.1 * (pinWeight w S η p.2 * W p.2)
    have e : pinWeight w S η (mix I p.1 p.2) * (F (mix I p.1 p.2) * W (mix I p.1 p.2))
        * pinWeight w S η (mix I p.2 p.1)
        = pinWeight w S η p.1 * pinWeight w S η p.2 * (F p.1 * W (mix I p.1 p.2)) := by
      rw [hpin p.1 p.2, hFmix]; ring
    rw [e]
    by_cases hσ : ∀ x ∈ S, p.1 x = η x
    · by_cases hτ : ∀ x ∈ S, p.2 x = η x
      · rw [hWmix _ _ hσ hτ]; ring
      · rw [pinWeight_of_not w hτ]; ring
    · rw [pinWeight_of_not w hσ]; ring
  unfold pinCov pinMean
  rw [sub_eq_zero, div_mul_div_comm, div_eq_div_iff hZ (mul_ne_zero hZ hZ)]
  linear_combination (∑ τ, pinWeight w S η τ) * key

/-- The covariance with a function of the spins in `Q` is at most the range on `Q` times the
standard deviation. -/
theorem abs_pinCov_le_range_mul {w : (V → Bool) → ℝ} (hw : IsSpinWeight w) (η : V → Bool)
    {Q : Set V} {F Z : (V → Bool) → ℝ} (hF : Monotone F)
    (hZ : ∀ σ τ : V → Bool, (∀ x ∈ Q, σ x = τ x) → Z σ = Z τ) :
    |pinCov w ∅ η F Z| ≤ pinRange w ∅ η Q F * √(pinCov w ∅ η Z Z) := by
  set f : (V → Bool) → ℝ := fun σ => pinMean w Q σ F with hf
  set m := pinMean w ∅ η F
  set z := pinMean w ∅ η Z
  have hD : 0 ≤ pinRange w ∅ η Q F := pinRange_nonneg hw ∅ η Q hF
  have hZF : pinMean w ∅ η (fun σ => F σ * Z σ) = pinMean w ∅ η fun σ => f σ * Z σ := by
    have h := pinMean_mul_tower hw (Set.empty_subset Q) η hZ F
    simp only [mul_comm (Z _)] at h
    exact h
  have hfm : pinMean w ∅ η f = m := pinMean_tower hw (Set.empty_subset Q) η F
  have hcentre : pinCov w ∅ η F Z = pinMean w ∅ η fun σ => (f σ - m) * (Z σ - z) := by
    have hexp : (fun σ => (f σ - m) * (Z σ - z))
        = fun σ => f σ * Z σ - (f σ * z + (m * Z σ - m * z)) := by funext σ; ring
    rw [hexp, pinMean_sub, pinMean_add, pinMean_sub, pinMean_mul_const, pinMean_const_mul,
      pinMean_const hw, hfm, pinCov, hZF]
    ring
  have hvar : pinCov w ∅ η Z Z = pinMean w ∅ η fun σ => (Z σ - z) ^ 2 := by
    have hexp : (fun σ => (Z σ - z) ^ 2) = fun σ => Z σ * Z σ - (2 * z * Z σ - z * z) := by
      funext σ; ring
    rw [hexp, pinMean_sub, pinMean_sub, pinMean_const_mul, pinMean_const hw, pinCov]
    ring
  have hfD : ∀ σ, |f σ - m| ≤ pinRange w ∅ η Q F := fun σ =>
    abs_pinMean_sub_le_range hw (P := ∅) (B := Q) (η := η) (fun x hx => hx.elim)
      (fun x hx => hx.elim) (Set.empty_subset _) (by rw [Set.empty_union]) subset_rfl
      (Set.empty_subset _) hF
  have habs : pinMean w ∅ η (fun σ => |Z σ - z|) ≤ √(pinCov w ∅ η Z Z) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [hvar]
    set a := pinMean w ∅ η fun σ => |Z σ - z|
    have hsq : 0 ≤ pinMean w ∅ η fun σ => (|Z σ - z| - a) ^ 2 := by
      have := pinMean_le_pinMean hw ∅ η (F := fun _ => 0) (G := fun σ => (|Z σ - z| - a) ^ 2)
        fun σ _ => sq_nonneg _
      rwa [pinMean_const hw] at this
    have hexp : (fun σ => (|Z σ - z| - a) ^ 2)
        = fun σ => (Z σ - z) ^ 2 - (2 * a * |Z σ - z| - a * a) := by
      funext σ
      rw [sub_sq, sq_abs]
      ring
    rw [hexp, pinMean_sub, pinMean_sub, pinMean_const_mul, pinMean_const hw] at hsq
    nlinarith
  rw [hcentre]
  refine (abs_pinMean_le hw ∅ η _).trans ?_
  refine le_trans (pinMean_le_pinMean hw ∅ η (G := fun σ => pinRange w ∅ η Q F * |Z σ - z|)
    fun σ _ => ?_) ?_
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hfD σ) (abs_nonneg _)
  · rw [pinMean_const_mul]
    exact mul_le_mul_of_nonneg_left habs hD

/-- **Covariance in a field.**  In every field the covariance of two spins is at most their
zero-field correlation. -/
theorem spin_cov_le {V : Type} [Fintype V] [DecidableEq V] (J : V → V → ℝ)
    (hJ : ∀ u v, J u v = J v u) (hJ' : ∀ u, J u u = 0) (hJ0 : ∀ u v, 0 ≤ J u v) (g : V → ℝ)
    (x y : V) :
    gibbsMean J g (fun σ => spin (σ x) * spin (σ y)) - spinMean J g x * spinMean J g y
      ≤ gibbsMean J (fun _ => 0) fun σ => spin (σ x) * spin (σ y) := by
  set t := Real.tanh 1 with ht
  have ht0 : 0 < t := by
    rw [ht, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr one_pos) (Real.cosh_pos 1)
  have ht1 : t < 1 := Real.tanh_lt_one 1
  -- the mean of the spin at `x` when the field at `y` is changed by `s = ±1`
  have hshift : ∀ (k : V → ℝ) (s : Bool),
      0 < 1 + spin s * t * spinMean J k y ∧
      spinMean J (fun v => k v + if v = y then spin s else 0) x
        = (spinMean J k x + spin s * t * gibbsMean J k fun σ => spin (σ x) * spin (σ y))
          / (1 + spin s * t * spinMean J k y) := by
    intro k s
    have hexp : ∀ b : Bool, Real.exp (spin s * spin b) = Real.cosh 1 * (1 + spin s * t * spin b) := by
      intro b
      have h1 : Real.exp 1 = Real.cosh 1 * (1 + t) := by
        rw [ht, Real.tanh_eq_sinh_div_cosh, mul_add, mul_one, mul_div_cancel₀ _
          (Real.cosh_pos 1).ne', Real.cosh_add_sinh]
      have h2 : Real.exp (-1) = Real.cosh 1 * (1 - t) := by
        rw [ht, Real.tanh_eq_sinh_div_cosh, mul_sub, mul_one, mul_div_cancel₀ _
          (Real.cosh_pos 1).ne', Real.cosh_sub_sinh]
      cases s <;> cases b <;> norm_num [spin] <;> first | rw [h1] | rw [h2] <;> ring
    have hweight : ∀ σ, weight J (fun v => k v + if v = y then spin s else 0) σ
        = Real.cosh 1 * (weight J k σ * (1 + spin s * t * spin (σ y))) := by
      intro σ
      have : interaction J (fun v => k v + if v = y then spin s else 0) σ
          = interaction J k σ + spin s * spin (σ y) := by
        simp only [interaction, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq', mem_univ, if_true]
        ring
      rw [weight, this, Real.exp_add, hexp, weight]
      ring
    have hZ := partitionFn_pos J k
    have hsum : ∀ F : (V → Bool) → ℝ,
        ∑ σ, weight J (fun v => k v + if v = y then spin s else 0) σ * F σ
          = Real.cosh 1 * partitionFn J k
            * (gibbsMean J k F + spin s * t * gibbsMean J k fun σ => F σ * spin (σ y)) := by
      intro F
      have e : ∀ σ, weight J (fun v => k v + if v = y then spin s else 0) σ * F σ
          = Real.cosh 1 * (weight J k σ * F σ)
            + Real.cosh 1 * (spin s * t) * (weight J k σ * (F σ * spin (σ y))) := fun σ => by
        rw [hweight]; ring
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, gibbsMean]
      field_simp
    have hone := hsum fun _ => 1
    simp only [mul_one, one_mul, gibbsMean_const] at hone
    have hZ' : 0 < partitionFn J fun v => k v + if v = y then spin s else 0 := partitionFn_pos _ _
    have hpos : 0 < 1 + spin s * t * spinMean J k y := by
      have h1 := abs_spinMean_lt_one J k y
      cases s <;> norm_num [spin] <;> nlinarith [h1.1, h1.2]
    refine ⟨hpos, ?_⟩
    have hone' : partitionFn J (fun v => k v + if v = y then spin s else 0)
        = Real.cosh 1 * partitionFn J k * (1 + spin s * t * spinMean J k y) := hone
    rw [spinMean, gibbsMean, hsum, hone']
    exact mul_div_mul_left _ _ (mul_pos (Real.cosh_pos 1) hZ).ne'
  have hDSS := dingSongSunComparison V J hJ hJ' hJ0 g (fun v => if v = y then 1 else 0)
    (fun v => by split_ifs <;> norm_num) x
  have hneg : ∀ k : V → ℝ, (fun v => k v - if v = y then (1 : ℝ) else 0)
      = fun v => k v + if v = y then spin false else 0 := fun k => funext fun v => by
    split_ifs <;> norm_num [spin, sub_eq_add_neg]
  have hpos : ∀ k : V → ℝ, (fun v => k v + if v = y then (1 : ℝ) else 0)
      = fun v => k v + if v = y then spin true else 0 := fun k => funext fun v => by
    split_ifs <;> norm_num [spin]
  have hz1 : (fun v => if v = y then (1 : ℝ) else 0)
      = fun v => (fun _ : V => (0 : ℝ)) v + if v = y then spin true else 0 := funext fun v => by
    split_ifs <;> norm_num [spin]
  have hz2 : (fun v => -if v = y then (1 : ℝ) else 0)
      = fun v => (fun _ : V => (0 : ℝ)) v + if v = y then spin false else 0 := funext fun v => by
    split_ifs <;> norm_num [spin]
  rw [hneg, hpos, hz1, hz2, (hshift g true).2, (hshift g false).2, (hshift _ true).2,
    (hshift _ false).2, spinMean_zero_field, spinMean_zero_field] at hDSS
  have hp := (hshift g true).1
  have hm := (hshift g false).1
  have e1 : spin true = 1 := by norm_num [spin]
  have e2 : spin false = -1 := by norm_num [spin]
  rw [e1] at hp hDSS
  rw [e2] at hm hDSS
  set a := spinMean J g x
  set b := spinMean J g y
  set c := gibbsMean J g fun σ => spin (σ x) * spin (σ y)
  set G := gibbsMean J (fun _ => 0) fun σ => spin (σ x) * spin (σ y)
  have hright : (0 + 1 * t * G) / (1 + 1 * t * 0) - (0 + -1 * t * G) / (1 + -1 * t * 0)
      = 2 * t * G := by
    rw [mul_zero, mul_zero, add_zero, div_one, div_one]; ring
  rw [hright, div_sub_div _ _ hp.ne' hm.ne', div_le_iff₀ (mul_pos hp hm)] at hDSS
  have hG : 0 ≤ G := by
    have := gibbsMean_spinProd_nonneg J hJ0 (fun _ => 0) (fun _ => le_rfl)
      (Pi.single x 1 + Pi.single y 1)
    have e : spinProd (Pi.single x 1 + Pi.single y 1) = fun σ : V → Bool =>
        spin (σ x) * spin (σ y) := funext fun σ => by
      rw [spinProd_add, spinProd_single, spinProd_single]
    rwa [e] at this
  have h3 : c - a * b ≤ G * (1 - t ^ 2 * b ^ 2) := by
    have h4 : 2 * t * (c - a * b) ≤ 2 * t * (G * (1 - t ^ 2 * b ^ 2)) := by nlinarith
    exact le_of_mul_le_mul_left h4 (by positivity)
  nlinarith [mul_nonneg hG (mul_nonneg (sq_nonneg t) (sq_nonneg b))]

end Abstract

/-! ### Boxes -/

variable {β : ℝ}

/-- The covariance in a box. -/
noncomputable def boxCov (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (F G : (Site → Bool) → ℝ) : ℝ :=
  boxExpect β Λ g (fun σ => F σ * G σ) - boxExpect β Λ g F * boxExpect β Λ g G

theorem boxCov_eq_pinCov (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (η : Λ → Bool)
    (F G : (Site → Bool) → ℝ) :
    boxCov β Λ g F G = pinCov (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u) ∅ η
      (fun σ => F (extend Λ σ)) fun σ => G (extend Λ σ) := by
  simp only [boxCov, pinCov, pinMean_empty]
  rfl

/-- Increasing functions are positively correlated. -/
theorem boxCov_nonneg (hβ : 0 ≤ β) (Λ : Finset Site) (g : Site → ℝ) {F G : (Site → Bool) → ℝ}
    (hF : Monotone F) (hG : Monotone G) : 0 ≤ boxCov β Λ g F G := by
  rw [boxCov_eq_pinCov β Λ g fun _ => true]
  exact pinCov_nonneg (isSpinWeight_box hβ Λ g) _ _ (fun _ _ h => hF (extend_mono Λ h))
    fun _ _ h => hG (extend_mono Λ h)

theorem boxRange_nonneg (hβ : 0 ≤ β) (Λ : Finset Site) (g : Site → ℝ) (B : Set Site)
    {F : (Site → Bool) → ℝ} (hF : Monotone F) : 0 ≤ boxRange β Λ g B F := by
  rw [boxRange_eq_pinRange β Λ g B fun _ => true]
  exact pinRange_nonneg (isSpinWeight_box hβ Λ g) _ _ _ fun _ _ h => hF (extend_mono Λ h)

theorem boxRange_mono (hβ : 0 ≤ β) (Λ : Finset Site) (g : Site → ℝ) {B B' : Set Site}
    (h : B ⊆ B') {F : (Site → Bool) → ℝ} (hF : Monotone F) :
    boxRange β Λ g B F ≤ boxRange β Λ g B' F := by
  rw [boxRange_eq_pinRange β Λ g B fun _ => true, boxRange_eq_pinRange β Λ g B' fun _ => true]
  exact pinRange_mono (isSpinWeight_box hβ Λ g) _ _ (Set.preimage_mono h)
    fun _ _ h => hF (extend_mono Λ h)

/-- The covariance of an increasing function with a function of the spins in `Q`. -/
theorem abs_boxCov_le_range_mul (hβ : 0 ≤ β) (Λ : Finset Site) (g : Site → ℝ) {Q : Set Site}
    {F Z : (Site → Bool) → ℝ} (hF : Monotone F) (hZ : DependsOn Z Q) :
    |boxCov β Λ g F Z| ≤ boxRange β Λ g Q F * √(boxCov β Λ g Z Z) := by
  rw [boxRange_eq_pinRange β Λ g Q fun _ => true, boxCov_eq_pinCov β Λ g fun _ => true,
    boxCov_eq_pinCov β Λ g fun _ => true]
  refine abs_pinCov_le_range_mul (isSpinWeight_box hβ Λ g) _
    (fun _ _ h => hF (extend_mono Λ h)) fun σ τ h => hZ fun x hx => ?_
  by_cases hxΛ : x ∈ Λ
  · simp only [extend, hxΛ, dite_true]; exact h ⟨x, hxΛ⟩ hx
  · simp only [extend, hxΛ, dite_false]

/-- In every field and every box the covariance of two spins is at most the zero-field correlation
in infinite volume. -/
theorem boxCov_spin_le (hβ : 0 ≤ β) (Λ : Finset Site) (g : Site → ℝ) (x y : Site) :
    boxCov β Λ g (fun σ => spin (σ x)) (fun σ => spin (σ y)) ≤ stateCorr β 2 ![x, y] := by
  by_cases hx : x ∈ Λ
  · by_cases hy : y ∈ Λ
    · have h := spin_cov_le (V := Λ) (fun u v => coupling β u v) (fun u v => coupling_comm β u v)
        (fun u => coupling_self β u) (fun u v => coupling_nonneg hβ _ _) (fun u => g u)
        ⟨x, hx⟩ ⟨y, hy⟩
      have hleft : boxCov β Λ g (fun σ => spin (σ x)) (fun σ => spin (σ y))
          = gibbsMean (fun u v : Λ => coupling β u v) (fun u : Λ => g u)
              (fun σ => spin (σ ⟨x, hx⟩) * spin (σ ⟨y, hy⟩))
            - spinMean (fun u v : Λ => coupling β u v) (fun u : Λ => g u) ⟨x, hx⟩
              * spinMean (fun u v : Λ => coupling β u v) (fun u : Λ => g u) ⟨y, hy⟩ := by
        simp only [boxCov, boxExpect, spinMean, extend, hx, hy, dite_true]
      rw [hleft]
      refine h.trans ?_
      have hz : ∀ i, (![x, y] : Fin 2 → Site) i ∈ Λ := fun i => by fin_cases i <;> assumption
      have hcorr : gibbsMean (fun u v : Λ => coupling β u v) (fun _ => 0)
          (fun σ => spin (σ ⟨x, hx⟩) * spin (σ ⟨y, hy⟩)) = boxCorr β Λ ![x, y] := by
        change _ = gibbsMean (fun u v : Λ => coupling β u v) (fun _ => 0)
          fun σ => ∏ i, spin (extend Λ σ ((![x, y] : Fin 2 → Site) i))
        refine congrArg _ (funext fun σ => ?_)
        rw [Fin.prod_univ_two]
        change _ = spin (extend Λ σ x) * spin (extend Λ σ y)
        simp only [extend, hx, hy, dite_true]
      obtain ⟨N, hN⟩ := exists_cube_superset Λ
      rw [hcorr]
      exact (boxCorr_mono hβ (hN N le_rfl) _ hz).trans
        (boxCorr_le_stateCorr hβ _ fun i => hN N le_rfl (hz i))
    · have : boxCov β Λ g (fun σ => spin (σ x)) (fun σ => spin (σ y)) = 0 := by
        simp only [boxCov, boxExpect, extend, hy, dite_false]
        have e : spin true = 1 := by norm_num [spin]
        rw [e]
        simp only [mul_one, gibbsMean_const, sub_self]
      rw [this]
      exact stateCorr_nonneg hβ _
  · have : boxCov β Λ g (fun σ => spin (σ x)) (fun σ => spin (σ y)) = 0 := by
      simp only [boxCov, boxExpect, extend, hx, dite_false]
      have e : spin true = 1 := by norm_num [spin]
      rw [e]
      simp only [one_mul, gibbsMean_const, sub_self]
    rw [this]
    exact stateCorr_nonneg hβ _

/-- **Revealing a separating set (3.4).**  `B` lies in the inner region `I`, every neighbour of `I`
lies in `I ∪ S`, and `F` is an increasing function of the spins outside `I`.  The set `S` is the
union of patches `T i`. -/
theorem boxRange_le_reveal (hβ : 0 ≤ β) {Λ B S : Finset Site} {I : Set Site} (hBΛ : B ⊆ Λ)
    (hSΛ : S ⊆ Λ) (hBI : (B : Set Site) ⊆ I) (hSI : ∀ x ∈ S, x ∉ I)
    (hsep : ∀ u ∈ I, ∀ v, Adjacent u v → v ∈ I ∨ v ∈ S)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (T : ι → Finset Site) (hTS : ∀ i ∈ s, T i ⊆ S)
    (hcover : ∀ x ∈ S, ∃ i ∈ s, x ∈ T i) {b : ι → ℝ} {c : ℝ} (hb0 : ∀ i ∈ s, 0 ≤ b i)
    (hb : ∀ i ∈ s, OddsBound β B (T i) (b i)) (hc : OddsBound β B S c)
    (g : Site → ℝ) {F : (Site → Bool) → ℝ} (hF : Monotone F) (hFI : DependsOn F Iᶜ) :
    boxRange β Λ g B F
      ≤ ∑ i ∈ s, 2 * (Real.exp c * (Real.exp (b i) - 1)) * boxRange β Λ g (T i) F := by
  classical
  have hw := isSpinWeight_box hβ Λ g
  set w := weight (fun u v : Λ => coupling β u v) fun u : Λ => g u with hwdef
  let W : Bool → (Site → Bool) → ℝ := fun e σ =>
    agreeOn B (fun _ => e) σ / boxExpect β Λ g (agreeOn B fun _ => e)
  let η : Λ → Bool := fun _ => true
  let F' : (Λ → Bool) → ℝ := fun σ => F (extend Λ σ)
  have hF' : Monotone F' := fun _ _ h => hF (extend_mono Λ h)
  have hBS : Disjoint B S := Finset.disjoint_left.mpr fun x hx hxS => hSI x hxS (hBI hx)
  have hmass : ∀ e : Bool, 0 < boxExpect β Λ g (agreeOn B fun _ => e) := fun e =>
    boxExpect_agreeOn_pos _ _ _ hBΛ _
  -- the range as a difference of two covariances
  have hcovW : ∀ e : Bool, pinCov w ∅ η F' (fun σ => W e (extend Λ σ))
      = boxPin β Λ g B (fun _ => e) F - boxExpect β Λ g F := by
    intro e
    rw [hwdef, ← boxCov_eq_pinCov, boxCov, boxPin_eq_div hβ Λ g (fun x hx => hBΛ hx)]
    have h1 : boxExpect β Λ g (W e) = 1 := by
      have : W e = fun σ => (boxExpect β Λ g (agreeOn B fun _ => e))⁻¹ * agreeOn B (fun _ => e) σ :=
        funext fun σ => by simp only [W]; rw [div_eq_inv_mul]
      rw [this, boxExpect_const_mul, inv_mul_cancel₀ (hmass e).ne']
    have h2 : boxExpect β Λ g (fun σ => F σ * W e σ)
        = boxExpect β Λ g (fun σ => agreeOn B (fun _ => e) σ * F σ)
          / boxExpect β Λ g (agreeOn B fun _ => e) := by
      have : (fun σ => F σ * W e σ) = fun σ => (boxExpect β Λ g (agreeOn B fun _ => e))⁻¹
          * (agreeOn B (fun _ => e) σ * F σ) :=
        funext fun σ => by simp only [W]; rw [div_eq_inv_mul]; ring
      rw [this, boxExpect_const_mul, div_eq_inv_mul]
    rw [h1, h2, mul_one]
  -- the reveal bound for each sign
  have hreveal : ∀ e : Bool, |pinCov w ∅ η F' (fun σ => W e (extend Λ σ))|
      ≤ ∑ i ∈ s, Real.exp c * (Real.exp (b i) - 1) * boxRange β Λ g (T i) F := by
    intro e
    let T' : s → Set Λ := fun i => Subtype.val ⁻¹' (T i : Set Site)
    let a : s → ℝ := fun i => Real.exp c * (Real.exp (b i) - 1)
    have ha : ∀ i, 0 ≤ a i := fun i => mul_nonneg (Real.exp_pos _).le (by
      have := Real.add_one_le_exp (b i)
      have := hb0 i i.2
      linarith)
    have hlist : (∑ i ∈ s, Real.exp c * (Real.exp (b i) - 1) * boxRange β Λ g (T i) F)
        = (((univ : Finset s).toList).map fun i => a i * pinRange w ∅ η (T' i) F').sum := by
      rw [Finset.sum_map_toList, ← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [boxRange_eq_pinRange β Λ g (T i) η]
    rw [hlist]
    refine abs_pinCov_le_reveal hw (Subtype.val ⁻¹' (S : Set Site)) T' a ha hF' ?_ _
      (fun i _ x hx => hTS i i.2 hx) ∅ (Set.empty_subset _) η ?_
    · intro i Q hQ σ
      let P : Finset Site := (univ.filter fun v : Λ => v ∈ Q).map ⟨Subtype.val, Subtype.val_injective⟩
      have hP : ∀ v : Λ, (v : Site) ∈ P ↔ v ∈ Q := fun v => by
        simp only [P, Finset.mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨u, hu, huv⟩ => Subtype.ext huv ▸ hu, fun h => ⟨v, h, rfl⟩⟩
      have hPQ : (Subtype.val ⁻¹' (P : Set Site) : Set Λ) = Q := Set.ext hP
      have hPS : P ⊆ S := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
        exact hQ (mem_filter.mp hv).2
      have hσ : (fun v : Λ => extend Λ σ v) = σ := funext fun v => by simp [extend, v.2]
      have h := abs_step_le hβ hSΛ (hTS i i.2) hBΛ hBS (hb i i.2) hc g (extend Λ σ)
        (fun _ => e) hPS
      simp only [boxPin, Set.preimage_union, hPQ, hσ] at h
      exact h
    · intro σ
      have hunion : (∅ ∪ ⋃ i ∈ (univ : Finset s).toList, T' i : Set Λ)
          = Subtype.val ⁻¹' (S : Set Site) := by
        ext v
        simp only [Set.empty_union, Set.mem_iUnion, Finset.mem_toList, mem_univ, exists_true_left,
          T', Set.mem_preimage, Finset.mem_coe]
        constructor
        · rintro ⟨i, hi⟩; exact hTS i i.2 hi
        · intro hv
          obtain ⟨i, hi, hvi⟩ := hcover v hv
          exact ⟨⟨i, hi⟩, hvi⟩
      rw [hunion]
      refine pinCov_eq_zero (V := Λ) (fun u v => coupling β u v)
        (fun u v => coupling_nonneg hβ _ _) (fun u v => coupling_comm β u v) _
        (I := Subtype.val ⁻¹' I) (fun u hu v hv hvS => ?_) (fun σ τ h => hFI fun x hx => ?_)
        (fun σ τ h => ?_) σ
      · have : ¬ Adjacent (u : Site) v := fun hadj => (hsep u hu v hadj).elim hv hvS
        simp only [coupling, if_neg this]
      · by_cases hxΛ : x ∈ Λ
        · simp only [extend, hxΛ, dite_true]; exact h ⟨x, hxΛ⟩ hx
        · simp only [extend, hxΛ, dite_false]
      · simp only [W]
        congr 1
        refine dependsOn_agreeOn _ _ fun x hx => ?_
        have hxΛ : x ∈ Λ := hBΛ hx
        simp only [extend, hxΛ, dite_true]
        exact h ⟨x, hxΛ⟩ (Or.inl (hBI hx))
  have h1 := (abs_le.mp (hreveal true)).2
  have h2 := (abs_le.mp (hreveal false)).1
  rw [hcovW] at h1 h2
  have hsum : ∑ i ∈ s, 2 * (Real.exp c * (Real.exp (b i) - 1)) * boxRange β Λ g (T i) F
      = 2 * ∑ i ∈ s, Real.exp c * (Real.exp (b i) - 1) * boxRange β Λ g (T i) F := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, boxRange]
  linarith

end IsingMag
