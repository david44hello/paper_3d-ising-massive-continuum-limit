-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.ClusterDecay
public import IsingMag.Lattice.CumulantSplit
public import IsingMag.Lattice.TupleGap
public import IsingMag.Lattice.LatticeSumRule
public import IsingMag.Lattice.PointShift
public import IsingMag.Limit.GapFamily

/-!
# Exponential decay of the cumulants below the critical coupling at zero field

The coupling is at most the critical one, the field is zero, and the inverse correlation length along an
axis is at least `c₀ / R`.  All constants depend only on `c₀` and the number of sites.

* `resp_exists_cluster`: the scaled moment of two groups of spins on the two sides of a gap of length
  `D ≥ R` differs from the product of the moments by at most `C exp (-c D / R)` times the pairing weights.
* `resp_cumulant_decay`: the scaled cumulant of `n` spins is at most a constant times the pairing weight
  times `exp (-c M / R)`, where `M` is the distance of any two of the sites.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {Δ : ℝ}

/-- A coupling up to the critical one and a scale `R ≥ 8` such that the inverse correlation length along an
axis at zero field is at least `c₀ / R`. -/
structure MassPoint (c₀ β R : ℝ) : Prop where
  nonneg : 0 ≤ β
  le : β ≤ criticalCoupling
  plus : Tendsto (plusMean β) atTop (𝓝 0)
  length : 8 ≤ R
  mass : ∃ μ : ℝ, 0 < μ ∧ c₀ / R ≤ μ ∧
    Tendsto (fun j : ℕ => -Real.log (pairCov β 0 (axisPoint j)) / j) atTop (𝓝 μ)

/-! ### Moments -/

/-- The mean of a product of spins at zero field as a correlation. -/
theorem resp_expect_spinBlock {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) {ι : Type}
    (z : ι → Site) (I : Finset ι) : stateExpect β (constField 0) (spinBlock z I)
      = stateCorr β I.card fun j => z (I.equivFin.symm j) := by
  rw [← integral_prod_spin hβ hplus]
  change ∫ σ, spinBlock z I σ ∂_ = _
  congr 1
  funext σ
  rw [spinBlock, ← Finset.prod_coe_sort I, ← Equiv.prod_comp I.equivFin.symm]

/-- The uniform moment bound at zero field for all couplings up to the critical one. -/
theorem resp_exists_moment_le (hin : CriticalInputs Δ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ β R : ℝ, 0 ≤ β →
    β ≤ criticalCoupling → 1 ≤ R → ∀ (ι : Type) [Fintype ι] [LinearOrder ι] (z : ι → Site) (I : Finset ι),
      0 ≤ stateExpect β (constField 0) (spinBlock z I) ∧
      bScale criticalScale R ^ I.card * stateExpect β (constField 0) (spinBlock z I)
        ≤ C ^ I.card * pairingWeight R z I := by
  obtain ⟨C, hC, h⟩ := exists_moment_bound hin one_pos
  refine ⟨C, hC, fun β R hβ hβc hR ι _ _ z I => ?_⟩
  have hplus := gap_tendsto_plusMean hin hβ hβc
  have h0 := criticalCoupling_nonneg
  refine ⟨stateExpect_spinBlock_nonneg hβ hplus le_rfl z I, ?_⟩
  have h1 := (h R 0 hR le_rfl zero_le_one ι z I).2
  rw [zero_div] at h1
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (bScale_nonneg (by linarith)) _)) h1
  change _ ≤ stateExpect criticalCoupling (constField 0) (spinBlock z I)
  rw [resp_expect_spinBlock hβ hplus, resp_expect_spinBlock h0 hin.basic.1]
  exact gap_stateCorr_le hβ hβc _

/-- The moment of a group together with its mirror image. -/
theorem resp_exists_double (hin : CriticalInputs Δ) (ι : Type) [Fintype ι] [LinearOrder ι] :
    ∃ C : ℝ, 0 < C ∧ ∀ β R : ℝ, 0 ≤ β → β ≤ criticalCoupling → 1 ≤ R → ∀ (y : ι → Site) (I : Finset ι),
      (∀ a ∈ I, R / 8 ≤ (y a 0 : ℝ)) →
        bScale criticalScale R ^ (2 * I.card) * stateExpect β (constField 0)
            (fun σ => spinBlock (fun a => mirror (y a)) I σ * spinBlock y I σ)
          ≤ C * pairingWeight R y I ^ 2 := by
  obtain ⟨C₁, hC₁, hmom⟩ := resp_exists_moment_le hin
  set N := Fintype.card ι with hN
  refine ⟨C₁ ^ (2 * N) * ((Fintype.card (ι ⊕ₗ ι)).factorial * (17 ^ N * 17 ^ N)), by positivity,
    fun β R hβ hβc hR y I hy => ?_⟩
  have hR0 : 0 < R := by linarith
  -- the doubled list
  let z : ι ⊕ₗ ι → Site := fun x => Sum.elim (fun a => mirror (y a)) y (ofLex x)
  let e₁ : ι ↪o ι ⊕ₗ ι := OrderEmbedding.ofStrictMono (fun a => toLex (Sum.inl a))
    Sum.Lex.inl_strictMono
  let e₂ : ι ↪o ι ⊕ₗ ι := OrderEmbedding.ofStrictMono (fun a => toLex (Sum.inr a))
    Sum.Lex.inr_strictMono
  have hne : ∀ j k, e₁ j ≠ e₂ k := fun j k h => by
    have h1 : (Sum.inl j : ι ⊕ ι) = Sum.inr k := toLex.injective h
    exact Sum.inl_ne_inr h1
  have hdisj : Disjoint (I.map e₁.toEmbedding) (I.map e₂.toEmbedding) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨k, -, hk⟩ := Finset.mem_map.mp hu'
    exact hne j k hk.symm
  have hcard : (I.map e₁.toEmbedding ∪ I.map e₂.toEmbedding).card = 2 * I.card := by
    rw [card_union_of_disjoint hdisj, card_map, card_map, two_mul]
  have hprod : spinBlock z (I.map e₁.toEmbedding ∪ I.map e₂.toEmbedding)
      = fun σ => spinBlock (fun a => mirror (y a)) I σ * spinBlock y I σ := funext fun σ => by
    rw [spinBlock, prod_union hdisj, prod_map, prod_map]
    rfl
  have h1 := (hmom β R hβ hβc hR (ι ⊕ₗ ι) z (I.map e₁.toEmbedding ∪ I.map e₂.toEmbedding)).2
  rw [hprod, hcard] at h1
  refine le_trans h1 ?_
  -- pairs across the plane
  have hfar : ∀ j ∈ I, ∀ k ∈ I, R / 4 ≤ ‖mirror (y j) - y k‖ := fun j hj k hk => by
    refine le_trans ?_ (norm_site_ge _)
    have h2 : (mirror (y j) - y k) 0 = -(y j 0) - y k 0 := by simp [mirror]
    rw [h2]
    push_cast
    have h3 := hy j hj
    have h4 := hy k hk
    refine le_trans ?_ (neg_le_abs _)
    linarith
  have hP : ∀ u v, 0 ≤ pairWeight R (z u - z v) := fun u v =>
    zero_le_one.trans (one_le_pairWeight hR0.le _)
  have h2 := pairingSum_le_mul e₁ e₂ hP (A := 17) (by norm_num) I I hne
    (fun j hj k hk => pairWeight_le_of_far hR0 (hfar j hj k hk))
    (fun j hj k hk => pairWeight_le_of_far hR0 (by rw [norm_sub_rev]; exact hfar j hj k hk))
  have h3 : pairingSum (fun j k => pairWeight R (z (e₁ j) - z (e₁ k))) (fun _ => 1) I
      = pairingWeight R y I :=
    pairingWeight_congr (y := fun a => mirror (y a)) (fun a b => by
      rw [mirror_sub, norm_mirror]) I
  have h4 : pairingSum (fun j k => pairWeight R (z (e₂ j) - z (e₂ k))) (fun _ => 1) I
      = pairingWeight R y I := rfl
  rw [h3, h4] at h2
  have hW := pairingWeight_nonneg hR0.le y I
  have hIN : I.card ≤ N := card_le_univ I
  have h5 : (17 : ℝ) ^ I.card ≤ 17 ^ N := pow_le_pow_right₀ (by norm_num) hIN
  have h6 : C₁ ^ (2 * I.card) ≤ C₁ ^ (2 * N) := pow_le_pow_right₀ hC₁ (by omega)
  calc C₁ ^ (2 * I.card) * pairingWeight R z (I.map e₁.toEmbedding ∪ I.map e₂.toEmbedding)
      ≤ C₁ ^ (2 * N) * ((Fintype.card (ι ⊕ₗ ι)).factorial * (17 ^ N * 17 ^ N)
          * (pairingWeight R y I * pairingWeight R y I)) := by
        refine mul_le_mul h6 (h2.trans ?_) (pairingWeight_nonneg hR0.le _ _) (by positivity)
        gcongr
    _ = _ := by ring

/-! ### Two groups on the two sides of a gap -/

/-- The decay for a gap in the first coordinate. -/
theorem resp_exists_cluster_axis (hin : CriticalInputs Δ) {c₀ : ℝ} (hc₀ : 0 < c₀) (ι : Type)
    [Fintype ι] [LinearOrder ι] :
    ∃ C : ℝ, 0 < C ∧ ∀ β R : ℝ, MassPoint c₀ β R → ∀ (z : ι → Site) (I J : Finset ι)
      (s : ℤ) (D : ℕ), R ≤ D → (∀ a ∈ I, z a 0 ≤ s) → (∀ b ∈ J, s + D ≤ z b 0) →
        bScale criticalScale R ^ (I.card + J.card)
            * |covar β (constField 0) (spinBlock z I) (spinBlock z J)|
          ≤ C * Real.exp (-(c₀ / 2 * D / R)) * (pairingWeight R z I * pairingWeight R z J) := by
  obtain ⟨C₂, hC₂, hdouble⟩ := resp_exists_double hin ι
  refine ⟨C₂ * Real.exp (3 * c₀ / 2), by positivity, fun β R hP z I J s D hD hI hJ => ?_⟩
  have hβ := hP.nonneg
  have hplus := hP.plus
  have hR8 := hP.length
  obtain ⟨μ, hμ0, hμ, hlim⟩ := hP.mass
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hs : 0 < criticalScale R := blockScale_pos criticalCoupling_nonneg hR1
  have hb0 : 0 < bScale criticalScale R := div_pos (by positivity) hs
  set b := bScale criticalScale R with hb
  -- the plane and the positions
  have hD8 : 8 ≤ D := by exact_mod_cast hR8.trans hD
  set d := D / 2 with hd
  set m := d / 2 with hm
  let p : Site := Pi.single 0 (s + d)
  let y₁ : ι → Site := fun a => mirror (z a - p) - axisPoint m
  let y₂ : ι → Site := fun a => z a - p - axisPoint m
  have hp0 : p 0 = s + d := Pi.single_eq_same _ _
  have hy₁0 : ∀ a, y₁ a 0 = s + d - z a 0 - m := fun a => by
    simp only [y₁, Pi.sub_apply, axisPoint_apply_zero, mirror, ite_true, hp0]; ring
  have hy₂0 : ∀ a, y₂ a 0 = z a 0 - s - d - m := fun a => by
    simp only [y₂, Pi.sub_apply, axisPoint_apply_zero, hp0]; ring
  have hy₁ : ∀ a ∈ I, (D : ℤ) ≤ 8 * y₁ a 0 := fun a ha => by
    have h1 := hI a ha
    rw [hy₁0]
    omega
  have hy₂ : ∀ a ∈ J, (D : ℤ) ≤ 8 * y₂ a 0 := fun a ha => by
    have h1 := hJ a ha
    rw [hy₂0]
    omega
  have hreal : ∀ k : ℤ, (D : ℤ) ≤ 8 * k → R / 8 ≤ (k : ℝ) := fun k hk => by
    have h1 : (D : ℝ) ≤ 8 * k := by exact_mod_cast hk
    linarith
  have key := covar_spinBlock_sq_le hβ hplus le_rfl hμ0 hlim (y₁ := y₁) (y₂ := y₂) (I := I) (J := J)
    (fun a ha => by have := hy₁ a ha; omega) (fun a ha => by have := hy₂ a ha; omega) m
  have e₁ : (fun a => mirror (y₁ a + axisPoint m)) = fun a => z a - p := by
    funext a
    simp only [y₁, sub_add_cancel, mirror_mirror]
  have e₂ : (fun a => y₂ a + axisPoint m) = fun a => z a - p := by
    funext a
    simp only [y₂, sub_add_cancel]
  rw [e₁, e₂, ← covar_spinBlock_translate hβ hplus 0 z I J p] at key
  have hW₁ : pairingWeight R y₁ I = pairingWeight R z I := pairingWeight_congr (fun a a' => by
    simp only [y₁]
    rw [sub_sub_sub_cancel_right, mirror_sub, norm_mirror, sub_sub_sub_cancel_right]) I
  have hW₂ : pairingWeight R y₂ J = pairingWeight R z J := pairingWeight_congr (fun a a' => by
    simp only [y₂]
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]) J
  have hE₁ := hdouble β R hβ hP.le hR1 y₁ I fun a ha => hreal _ (hy₁ a ha)
  have hE₂ := hdouble β R hβ hP.le hR1 y₂ J fun a ha => hreal _ (hy₂ a ha)
  rw [hW₁] at hE₁
  rw [hW₂] at hE₂
  set E₁ := stateExpect β (constField 0)
    (fun σ => spinBlock (fun a => mirror (y₁ a)) I σ * spinBlock y₁ I σ) with hE₁def
  set E₂ := stateExpect β (constField 0)
    (fun σ => spinBlock (fun a => mirror (y₂ a)) J σ * spinBlock y₂ J σ) with hE₂def
  set W₁ := pairingWeight R z I with hW₁def
  set W₂ := pairingWeight R z J with hW₂def
  have hW₁0 : 0 ≤ W₁ := pairingWeight_nonneg hR0.le z I
  have hW₂0 : 0 ≤ W₂ := pairingWeight_nonneg hR0.le z J
  have hE₂0 : 0 ≤ E₂ := stateExpect_mirror_nonneg hβ hplus 0
    (onRight_spinBlock fun a ha => by have := hy₂ a ha; omega) (continuous_spinBlock y₂ J)
  set K := covar β (constField 0) (spinBlock z I) (spinBlock z J) with hK
  set x := Real.exp (-(2 * m * μ)) with hx
  have hx0 : 0 < x := Real.exp_pos _
  -- the bound without the exponent
  have hsq : (b ^ (I.card + J.card) * |K|) ^ 2 ≤ (C₂ * x * (W₁ * W₂)) ^ 2 := by
    calc (b ^ (I.card + J.card) * |K|) ^ 2
        = b ^ (2 * I.card) * b ^ (2 * J.card) * K ^ 2 := by
          rw [mul_pow, sq_abs, ← pow_mul, ← pow_add]
          congr 2
          ring
      _ ≤ b ^ (2 * I.card) * b ^ (2 * J.card) * ((x * E₁) * (x * E₂)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = x ^ 2 * ((b ^ (2 * I.card) * E₁) * (b ^ (2 * J.card) * E₂)) := by ring
      _ ≤ x ^ 2 * ((C₂ * W₁ ^ 2) * (C₂ * W₂ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hE₁ hE₂ ?_ ?_) (sq_nonneg x)
          · exact mul_nonneg (by positivity) hE₂0
          · positivity
      _ = (C₂ * x * (W₁ * W₂)) ^ 2 := by ring
  have hle := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  refine hle.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hW₁0 hW₂0))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₂.le
  rw [hx, ← Real.exp_add, Real.exp_le_exp]
  have hmD : (D : ℝ) - 3 ≤ 4 * m := by
    have h1 : D ≤ 4 * m + 3 := by omega
    have h2 : (D : ℝ) ≤ 4 * m + 3 := by exact_mod_cast h1
    linarith
  have h1 : 2 * (m : ℝ) * (c₀ / R) ≤ 2 * m * μ := mul_le_mul_of_nonneg_left hμ (by positivity)
  have h2 : ((D : ℝ) - 3) / 2 * (c₀ / R) ≤ 2 * m * (c₀ / R) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h3 : c₀ / R ≤ c₀ := div_le_self hc₀.le hR1
  have h4 : ((D : ℝ) - 3) / 2 * (c₀ / R) = c₀ / 2 * D / R - 3 / 2 * (c₀ / R) := by ring
  linarith

/-- The scaled moment of the spins at the sites `z i`, `i ∈ B`. -/
noncomputable def respMoment (β R : ℝ) {n : ℕ} (z : Fin n → Site) (B : Finset (Fin n)) : ℝ :=
  bScale criticalScale R ^ B.card * stateExpect β (constField 0) (spinBlock z B)

/-- **Exponential decay of the correlation of two groups**, for a gap in any coordinate. -/
theorem resp_exists_cluster (hin : CriticalInputs Δ) {c₀ : ℝ} (hc₀ : 0 < c₀) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β R : ℝ, MassPoint c₀ β R → ∀ (z : Fin n → Site) (i : Fin 3)
      (s : ℤ) (D : ℕ) (I J : Finset (Fin n)), R ≤ D → (∀ a ∈ I, z a i ≤ s) →
        (∀ b ∈ J, s + D ≤ z b i) →
          |respMoment β R z (I ∪ J) - respMoment β R z I * respMoment β R z J|
            ≤ C * Real.exp (-(c₀ / 2 * D / R)) * (pairingWeight R z I * pairingWeight R z J) := by
  obtain ⟨C, hC, hmain⟩ := resp_exists_cluster_axis hin hc₀ (Fin n)
  refine ⟨C, hC, fun β R hP z i s D I J hD hI hJ => ?_⟩
  have hβ := hP.nonneg
  have hplus := hP.plus
  have hR1 : 1 ≤ R := by linarith [hP.length]
  have hs : 0 < criticalScale R := blockScale_pos criticalCoupling_nonneg hR1
  have hb0 : 0 < bScale criticalScale R := div_pos (by positivity) hs
  have hD0 : 0 < D := by
    have : (0 : ℝ) < D := by linarith
    exact_mod_cast this
  have hdisj : Disjoint I J := Finset.disjoint_left.mpr fun a ha ha' => by
    have h1 := hI a ha
    have h2 := hJ a ha'
    omega
  -- the coordinate `i` becomes the first coordinate
  let z' : Fin n → Site := fun a k => z a (Equiv.swap 0 i k)
  have hz' : ∀ a, z' a 0 = z a i := fun a => by simp only [z', Equiv.swap_apply_left]
  have h1 := hmain β R hP z' I J s D hD (fun a ha => by rw [hz']; exact hI a ha)
    fun b hb => by rw [hz']; exact hJ b hb
  have hnorm : ∀ a a', ‖z' a - z' a'‖ = ‖z a - z a'‖ := fun a a' =>
    norm_comp_perm (Equiv.swap 0 i) (z a - z a')
  rw [pairingWeight_congr hnorm, pairingWeight_congr hnorm] at h1
  refine le_of_eq_of_le ?_ h1
  have hunion : ∀ (w : Fin n → Site) (σ : Site → Bool),
      spinBlock w (I ∪ J) σ = spinBlock w I σ * spinBlock w J σ := fun w σ => prod_union hdisj
  have hcov : covar β (constField 0) (spinBlock z' I) (spinBlock z' J)
      = stateExpect β (constField 0) (spinBlock z (I ∪ J))
        - stateExpect β (constField 0) (spinBlock z I)
          * stateExpect β (constField 0) (spinBlock z J) := by
    rw [covar_eq _ _ (continuous_spinBlock z' I) (continuous_spinBlock z' J),
      ← stateExpect_spinBlock_swap hβ hplus 0 z (I ∪ J) i,
      ← stateExpect_spinBlock_swap hβ hplus 0 z I i, ← stateExpect_spinBlock_swap hβ hplus 0 z J i]
    congr 2
    funext σ
    exact (hunion z' σ).symm
  rw [hcov, respMoment, respMoment, respMoment, card_union_of_disjoint hdisj, pow_add,
    ← abs_of_pos (mul_pos (pow_pos hb0 I.card) (pow_pos hb0 J.card)), ← abs_mul]
  rw [abs_of_pos (mul_pos (pow_pos hb0 I.card) (pow_pos hb0 J.card))]
  congr 1
  ring

/-! ### Cumulants -/

/-- The scaled cumulant is the cumulant of the scaled moments. -/
theorem resp_scaled_cumulant (β R : ℝ) {n : ℕ} (z : Fin n → Site) :
    bScale criticalScale R ^ n * spinCumulant β 0 z = cumulantOf (respMoment β R z) Finset.univ := by
  rw [spinCumulant, jointCumulant_eq_cumulantOf, cumulantOf, cumulantOf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  have h1 : ∏ B ∈ π.parts, respMoment β R z B
      = bScale criticalScale R ^ n * ∏ B ∈ π.parts, ∫ σ, ∏ i ∈ B, spin (σ (z i))
          ∂(fieldState β (constField 0) : Measure (Site → Bool)) := by
    simp only [respMoment]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, π.sum_card_parts, Finset.card_univ,
      Fintype.card_fin]
    rfl
  rw [h1]
  ring

/-- **Exponential decay of the scaled cumulants.** -/
theorem resp_cumulant_decay (hin : CriticalInputs Δ) {c₀ : ℝ} (hc₀ : 0 < c₀) (n : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ β R : ℝ, MassPoint c₀ β R → ∀ (z : Fin n → Site) (i j : Fin n),
      bScale criticalScale R ^ n * |spinCumulant β 0 z|
        ≤ C * Real.exp (-(c * ‖z i - z j‖ / R)) * pairingWeight R z Finset.univ := by
  obtain ⟨C₁, hC₁, hmom⟩ := resp_exists_moment_le hin
  obtain ⟨C₂, hC₂, hcluster⟩ := resp_exists_cluster hin hc₀ n
  set c : ℝ := c₀ / 2 with hc_def
  have hc : 0 < c := by positivity
  set k₀ := cumulantConst (Finset.univ : Finset (Fin n)) with hk₀
  have hk₀0 : 0 ≤ k₀ := cumulantConst_nonneg _
  set K : ℝ := ((Fintype.card (Fin n)).factorial : ℝ) ^ 2 with hK
  have hK1 : 1 ≤ K := one_le_pow₀ (by exact_mod_cast Nat.factorial_pos _)
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hC₁0 : 0 ≤ C₁ := zero_le_one.trans hC₁
  -- the constant of the bounds for the blocks
  set K₁ : ℝ := C₁ ^ n * C₁ ^ n * K + C₂ * K with hK₁
  have hpow1 : 1 ≤ C₁ ^ n := one_le_pow₀ hC₁
  have hK₁1 : 1 ≤ K₁ := by
    have h1 : 1 ≤ C₁ ^ n * C₁ ^ n * K :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hpow1 hpow1) hK1
    have h2 : 0 ≤ C₂ * K := mul_nonneg hC₂.le hK0
    linarith
  have hK₁0 : 0 ≤ K₁ := zero_le_one.trans hK₁1
  set c' := c / (n + 1) with hc'
  have hc'0 : 0 < c' := by positivity
  refine ⟨c', (k₀ + 1) * (K₁ ^ n * K ^ n) * Real.exp (2 * c), hc'0, by positivity,
    fun β R hP z i j => ?_⟩
  have hR1 : 1 ≤ R := by linarith [hP.length]
  have hR0 : 0 < R := by linarith
  have hs : 0 < criticalScale R := blockScale_pos criticalCoupling_nonneg hR1
  have hb0 : 0 < bScale criticalScale R := div_pos (by positivity) hs
  set W := pairingWeight R z with hW
  have hW0 : ∀ B, 0 ≤ W B := pairingWeight_nonneg hR0.le z
  have hPw : ∀ a b, 0 ≤ pairWeight R (z a - z b) := fun a b =>
    zero_le_one.trans (one_le_pairWeight hR0.le _)
  -- bounds for the moments
  have hS : ∀ B, |respMoment β R z B| ≤ C₁ ^ n * W B := fun B => by
    obtain ⟨h1, h2⟩ := hmom β R hP.nonneg hP.le hR1 (Fin n) z B
    have h3 : 0 ≤ respMoment β R z B := mul_nonneg (pow_nonneg hb0.le _) h1
    rw [abs_of_nonneg h3]
    refine h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC₁ ?_) (hW0 B))
    exact (card_le_univ B).trans (by simp)
  have hK₁C : C₁ ^ n ≤ K₁ := by
    have h1 : C₁ ^ n * 1 ≤ C₁ ^ n * (C₁ ^ n * K) := mul_le_mul_of_nonneg_left
      (one_le_mul_of_one_le_of_one_le hpow1 hK1) (by positivity)
    have h2 : 0 ≤ C₂ * K := mul_nonneg hC₂.le hK0
    calc C₁ ^ n = C₁ ^ n * 1 := (mul_one _).symm
      _ ≤ C₁ ^ n * (C₁ ^ n * K) := h1
      _ ≤ K₁ := by rw [hK₁]; linarith
  have hm : ∀ B : Finset (Fin n), B ⊆ Finset.univ → |respMoment β R z B| ≤ K₁ * W B :=
    fun B _ => (hS B).trans (mul_le_mul_of_nonneg_right hK₁C (hW0 B))
  -- products over the blocks of a partition
  have hprod : ∀ π : Finpartition (Finset.univ : Finset (Fin n)),
      ∏ B ∈ π.parts, K₁ * W B ≤ K₁ ^ n * K ^ n * W Finset.univ := fun π => by
    have hcard : π.parts.card ≤ n := π.card_parts_le_card.trans (by simp)
    have h1 := prod_pairingSum_le hPw π
    have hn : (Finset.univ : Finset (Fin n)).card = n := by simp
    rw [hn] at h1
    rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
    refine mul_le_mul (pow_le_pow_right₀ hK₁1 hcard) ?_ (Finset.prod_nonneg fun B _ => hW0 B)
      (by positivity)
    exact h1
  have hP0 : 0 ≤ K₁ ^ n * K ^ n * W Finset.univ := mul_nonneg (by positivity) (hW0 _)
  have hscaled : bScale criticalScale R ^ n * |spinCumulant β 0 z|
      = |cumulantOf (respMoment β R z) Finset.univ| := by
    rw [← resp_scaled_cumulant, abs_mul, abs_of_pos (pow_pos hb0 n)]
  rw [hscaled]
  obtain ⟨k, s, D, p, q, hD, hgap, hp, hq⟩ := exists_gap z i j
  have hM : ‖z i - z j‖ ≤ (n + 1) * ((D : ℝ) + 1) :=
    hD.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hexpo : c' * ‖z i - z j‖ / R ≤ c * (D + 1) / R := by
    refine div_le_div_of_nonneg_right ?_ hR0.le
    calc c' * ‖z i - z j‖ ≤ c' * ((n + 1) * ((D : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hM hc'0.le
      _ = c * (D + 1) := by rw [hc']; field_simp
  have hfinal : ∀ ε : ℝ, 0 ≤ ε →
      ε ≤ Real.exp (2 * c) * Real.exp (-(c' * ‖z i - z j‖ / R)) →
      k₀ * (ε * (K₁ ^ n * K ^ n * W Finset.univ)) ≤ (k₀ + 1) * (K₁ ^ n * K ^ n) * Real.exp (2 * c)
        * Real.exp (-(c' * ‖z i - z j‖ / R)) * W Finset.univ := fun ε hε0 hε => by
    calc k₀ * (ε * (K₁ ^ n * K ^ n * W Finset.univ))
        ≤ (k₀ + 1) * ((Real.exp (2 * c) * Real.exp (-(c' * ‖z i - z j‖ / R)))
            * (K₁ ^ n * K ^ n * W Finset.univ)) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hε hP0) (mul_nonneg hε0 hP0)
            (by linarith)
      _ = _ := by ring
  rcases lt_or_ge (D : ℝ) R with hDR | hDR
  · -- all sites are close to each other
    have h1 := abs_cumulantOf_le hm hP0 hprod
    rw [← one_mul (K₁ ^ n * K ^ n * W Finset.univ)] at h1
    refine h1.trans (hfinal 1 zero_le_one ?_)
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have h2 : c * ((D : ℝ) + 1) / R ≤ 2 * c := by
      rw [div_le_iff₀ hR0]
      nlinarith
    linarith
  · -- the two sides of the gap
    have hD0 : 0 < D := by
      have : (0 : ℝ) < D := by linarith
      exact_mod_cast this
    set I : Finset (Fin n) := Finset.univ.filter fun l => z l k ≤ s with hI
    set J : Finset (Fin n) := Finset.univ.filter fun l => ¬ z l k ≤ s with hJ
    have hIJ : Disjoint I J := Finset.disjoint_filter_filter_not _ _ _
    have hunion : I ∪ J = Finset.univ := Finset.filter_union_filter_not_eq _ _
    have hIne : I.Nonempty := ⟨p, by simp [hI, hp]⟩
    have hJne : J.Nonempty := ⟨q, by simp only [hJ, mem_filter, mem_univ, true_and]; omega⟩
    set ε := Real.exp (-(c * D / R)) with hε
    have hε0 : 0 < ε := Real.exp_pos _
    have hsplit : ∀ B : Finset (Fin n), B ∩ I ∪ B ∩ J = B := fun B => by
      rw [← inter_union_distrib_left, hunion, inter_univ]
    have hBd : ∀ B : Finset (Fin n), Disjoint (B ∩ I) (B ∩ J) := fun B =>
      hIJ.mono inter_subset_right inter_subset_right
    have hWW : ∀ B, W (B ∩ I) * W (B ∩ J) ≤ K * W B := fun B => by
      have h1 := mul_pairingSum_le hPw (hBd B)
      rw [hsplit B] at h1
      exact h1
    have hm' : ∀ B : Finset (Fin n), B ⊆ Finset.univ →
        |respMoment β R z (B ∩ I) * respMoment β R z (B ∩ J)| ≤ K₁ * W B := fun B _ => by
      rw [abs_mul]
      calc |respMoment β R z (B ∩ I)| * |respMoment β R z (B ∩ J)|
          ≤ (C₁ ^ n * W (B ∩ I)) * (C₁ ^ n * W (B ∩ J)) :=
            mul_le_mul (hS _) (hS _) (abs_nonneg _) (mul_nonneg (by positivity) (hW0 _))
        _ = C₁ ^ n * C₁ ^ n * (W (B ∩ I) * W (B ∩ J)) := by ring
        _ ≤ C₁ ^ n * C₁ ^ n * (K * W B) := mul_le_mul_of_nonneg_left (hWW B) (by positivity)
        _ = C₁ ^ n * C₁ ^ n * K * W B := by ring
        _ ≤ K₁ * W B := by
            refine mul_le_mul_of_nonneg_right ?_ (hW0 B)
            rw [hK₁]
            linarith [mul_nonneg hC₂.le hK0]
    have hdiff : ∀ B : Finset (Fin n), B ⊆ Finset.univ →
        |respMoment β R z B - respMoment β R z (B ∩ I) * respMoment β R z (B ∩ J)|
          ≤ ε * (K₁ * W B) := fun B _ => by
      have h1 := hcluster β R hP z k s D (B ∩ I) (B ∩ J) hDR
        (fun a ha => (mem_filter.mp (mem_inter.mp ha).2).2)
        fun b hb => (hgap b).resolve_left (mem_filter.mp (mem_inter.mp hb).2).2
      rw [hsplit B] at h1
      refine h1.trans ?_
      calc C₂ * ε * (W (B ∩ I) * W (B ∩ J)) ≤ C₂ * ε * (K * W B) :=
            mul_le_mul_of_nonneg_left (hWW B) (by positivity)
        _ = ε * (C₂ * K * W B) := by ring
        _ ≤ ε * (K₁ * W B) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (hW0 B)) hε0.le
            have h2 : 0 ≤ C₁ ^ n * C₁ ^ n * K := by positivity
            rw [hK₁]
            linarith
    have hempty : respMoment β R z ∅ = 1 := by
      rw [respMoment, Finset.card_empty, pow_zero, one_mul]
      exact stateExpect_const β _ 1
    have h1 := abs_cumulantOf_le_of_split hIJ hIne hJne hunion hempty hε0.le hm hm' hdiff hP0 hprod
    refine h1.trans (hfinal ε hε0.le ?_)
    rw [hε, ← Real.exp_add, Real.exp_le_exp]
    have h2 : c * ((D : ℝ) + 1) / R = c * D / R + c / R := by ring
    have h3 : c / R ≤ c := div_le_self hc.le hR1
    linarith

end IsingMag
