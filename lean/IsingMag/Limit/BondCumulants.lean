-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.CutTests
public import IsingMag.Star.StarBound

/-!
# Joint cumulants of smears and separated critical bonds

`bondK`: the joint cumulant of a product of cut smears, as one variable, and `k` bonds, in units of `D(r)`.
It is bounded as long as the bonds are at distances of order `r`, and it converges if the bonds converge at
the scale `r` to distinct points.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E : ℝ} {k p : ℕ}

/-! ### Cumulants and blocks -/

theorem cumulantOf_scale {ι : Type*} [DecidableEq ι] (m : Finset ι → ℝ) (c : ι → ℝ) (s : Finset ι) :
    cumulantOf (fun B => (∏ i ∈ B, c i) * m B) s = (∏ i ∈ s, c i) * cumulantOf m s := by
  rw [cumulantOf, cumulantOf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  have h1 : ∏ B ∈ π.parts, ∏ i ∈ B, c i = ∏ i ∈ s, c i := by
    have h2 := Finset.prod_biUnion (f := c) π.disjoint
    rw [← Finset.sup_eq_biUnion, π.sup_parts] at h2
    exact h2.symm
  rw [Finset.prod_mul_distrib, h1]
  ring

theorem exists_cumulantOf_le {ι : Type*} [DecidableEq ι] (s : Finset ι) {U : ℝ} (hU : 1 ≤ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : Finset ι → ℝ, (∀ B, |m B| ≤ U) → |cumulantOf m s| ≤ C := by
  refine ⟨∑ π : Finpartition s, |cumulantCoeff π.parts.card| * U ^ π.parts.card,
    Finset.sum_nonneg fun π _ => by positivity, fun m hm => ?_⟩
  rw [cumulantOf]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ∏ B ∈ π.parts, |m B| ≤ ∏ _B ∈ π.parts, U := by
        gcongr with B _
        exact hm B
    _ = U ^ π.parts.card := Finset.prod_const U

theorem tendsto_cumulantOf {ι α : Type*} [DecidableEq ι] {l : Filter α} {m : α → Finset ι → ℝ} {m₀ : Finset ι → ℝ}
    (h : ∀ B, Tendsto (fun a => m a B) l (𝓝 (m₀ B))) (s : Finset ι) :
    Tendsto (fun a => cumulantOf (m a) s) l (𝓝 (cumulantOf m₀ s)) :=
  tendsto_finset_sum _ fun _ _ => (tendsto_finset_prod _ fun B _ => h B).const_mul _

/-- The bonds in the block `B`. -/
def tailSet (B : Finset (Fin (k + 1))) : Finset (Fin k) := Finset.univ.filter fun j => j.succ ∈ B

theorem prod_block {M : Type*} [CommMonoid M] (F : Fin (k + 1) → M) (B : Finset (Fin (k + 1))) :
    ∏ i ∈ B, F i = (if 0 ∈ B then F 0 else 1) * ∏ j ∈ tailSet B, F j.succ := by
  have h1 : ∏ i ∈ B, F i = ∏ i : Fin (k + 1), if i ∈ B then F i else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [h1, Fin.prod_univ_succ, tailSet, Finset.prod_filter]

/-- The sites of the bonds at the scale `r`. -/
noncomputable def bondPoints (r : ℝ) (e : Fin k → Site × Fin 3) : Fin k → Space := fun j => scaled r (e j).1

/-- The polynomial of the block. -/
noncomputable def blockPoly (Q : TestPoly) (B : Finset (Fin (k + 1))) : TestPoly := if 0 ∈ B then Q else 1

/-- The joint cumulant of the polynomial `Q` at the scale `r`, as one variable, and the bonds `e`, in units of
`D(r)`. -/
noncomputable def unitCumulant (D : ℝ → ℝ) (r : ℝ) (Q : TestPoly) (e : Fin k → Site × Fin 3) : ℝ :=
  jointCumulant (couplingState (coupling criticalCoupling) : Measure (Site → Bool))
    (Fin.cons (polyAt r 0 Q) fun j => bondSpin (e j).1 (bondEnd (e j)) : Fin (k + 1) → (Site → Bool) → ℝ) / D r ^ k

theorem polyAt_one (r : ℝ) (x : Site) : polyAt r x 1 = fun _ => 1 := by
  funext σ
  rw [polyAt, map_one]

/-- The constants may be subtracted from the bonds. -/
theorem jointCumulant_labelBond {G : (Site → Bool) → ℝ} (hG : IsLocal G) (e : Fin k → Site × Fin 3) :
    jointCumulant (couplingState (coupling criticalCoupling) : Measure (Site → Bool))
        (Fin.cons G fun j => bondSpin (e j).1 (bondEnd (e j)) : Fin (k + 1) → (Site → Bool) → ℝ)
      = jointCumulant (couplingState (coupling criticalCoupling) : Measure (Site → Bool))
        (Fin.cons G fun j => labelBond (e j) : Fin (k + 1) → (Site → Bool) → ℝ) := by
  cases k with
  | zero =>
    congr 1
    congr 1
    exact Subsingleton.elim _ _
  | succ k =>
    have hloc : ∀ i, IsLocal ((Fin.cons G fun j => bondSpin (e j).1 (bondEnd (e j)) :
        Fin (k + 2) → (Site → Bool) → ℝ) i) := fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hG
      · exact isLocal_bondSpin _ _
    have h1 := jointCumulant_sub_const (couplingState (coupling criticalCoupling) : Measure (Site → Bool))
      (Fin.cons G fun j => bondSpin (e j).1 (bondEnd (e j)) : Fin (k + 2) → (Site → Bool) → ℝ)
      (fun B => (isLocal_prod_family B hloc).integrable _)
      (Fin.cons 0 fun j => critMean (bondSpin (e j).1 (bondEnd (e j))) : Fin (k + 2) → ℝ)
    rw [← h1]
    congr 1
    funext i σ
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, sub_zero]
    · simp only [Fin.cons_succ]
      rfl

theorem unitCumulant_eq {D : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (Q : TestPoly) (e : Fin k → Site × Fin 3) :
    unitCumulant D r Q e = cumulantOf (fun B => bondMean D r (blockPoly Q B) (tailSet B) e) Finset.univ := by
  set c : Fin (k + 1) → ℝ := Fin.cons 1 fun _ => (D r)⁻¹ with hc
  set X : Fin (k + 1) → (Site → Bool) → ℝ := Fin.cons (polyAt r 0 Q) fun j => labelBond (e j) with hX
  have h1 : ∀ B : Finset (Fin (k + 1)), bondMean D r (blockPoly Q B) (tailSet B) e
      = (∏ i ∈ B, c i) * ∫ σ, ∏ i ∈ B, X i σ ∂(couplingState (coupling criticalCoupling) : Measure (Site → Bool)) := by
    intro B
    have h2 : ∏ i ∈ B, c i = (D r ^ (tailSet B).card)⁻¹ := by
      rw [prod_block]
      simp only [hc, Fin.cons_zero, Fin.cons_succ, ite_self, one_mul, Finset.prod_const, inv_pow]
    have h3 : (fun σ => ∏ i ∈ B, X i σ) = fun σ => polyAt r 0 (blockPoly Q B) σ * ∏ j ∈ tailSet B, labelBond (e j) σ := by
      funext σ
      rw [prod_block fun i => X i σ]
      simp only [hX, Fin.cons_zero, Fin.cons_succ, blockPoly]
      split_ifs
      · rfl
      · rw [polyAt_one]
    rw [h2, h3, bondMean, div_eq_inv_mul]
    rfl
  simp only [h1]
  rw [cumulantOf_scale, unitCumulant, jointCumulant_labelBond (isLocal_polyAt hr 0 Q), jointCumulant_eq_cumulantOf,
    div_eq_inv_mul]
  congr 1
  simp only [hc, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, inv_pow]

/-! ### The cumulants of cut smears -/

section Rule

variable {b c C : ℝ} {φ : CTest} {D : ℝ → ℝ}

/-- The joint cumulant of the product of the cut smears and the bonds, in units of `D(r)`. -/
noncomputable def bondK (D : ℝ → ℝ) (η : ℝ) (f : Fin p → CTest) (r : ℝ) (e : Fin k → Site × Fin 3) : ℝ :=
  unitCumulant D r (cutPoly η f (bondPoints r e)) e

/-- **The cumulants converge if the bonds converge to distinct points.** -/
theorem BondRule.exists_bondK_limit (h : BondRule b φ D c C) (hin : ThermalInputs Δ E) {η : ℝ} (hη : 0 < η)
    (f : Fin p → CTest) {y : Fin k → Space} (hy : ∀ i j, i ≠ j → η / 2 < ‖y i - y j‖) : ∃ L : ℝ,
      ∀ (g : Space ≃ₗᵢ[ℝ] Space) (e : ℝ → Fin k → Site × Fin 3), BondsTend Finset.univ (fun j => g (y j)) e →
        Tendsto (fun r => bondK D η (turnTests g f) r (e r)) atTop (𝓝 L) := by
  have hη2 : 0 < η / 2 := by positivity
  have ha : 0 < η / 2 / 4 := by positivity
  have hlim : ∀ B : Finset (Fin (k + 1)), ∃ L : ℝ, ∀ (g : Space ≃ₗᵢ[ℝ] Space) (e : ℝ → Fin k → Site × Fin 3),
      BondsTend (tailSet B) (fun j => g (y j)) e →
        Tendsto (fun r => bondMean D r (turnPoly g (blockPoly (cutPoly η f y) B)) (tailSet B) (e r)) atTop (𝓝 L) := by
    intro B
    refine h.exists_separated_limit hin y (tailSet B) (η / 2) hη2 (fun i _ j _ hij => hy i j hij) _ ?_
    rw [blockPoly]
    split_ifs
    · exact MvPolynomial.supported_mono (awayTests_anti (Finset.Subset.refl _) (by linarith)) (cutPoly_away hη f y _)
    · exact Subalgebra.one_mem _
  choose L hL using hlim
  refine ⟨cumulantOf L Finset.univ, fun g e he => ?_⟩
  obtain ⟨M, hM, hMb⟩ := h.exists_rim_bound hin ha
  have hcrit := criticalLimit_critical hin.critical (tendsto_id (α := ℝ) (x := atTop))
  have hS := hcrit.toScaledFamily
  have hta : Tendsto (fun r : ℝ => η / 2 / 4 * r) atTop atTop := tendsto_id.const_mul_atTop ha
  have hgy : ∀ i ∈ (Finset.univ : Finset (Fin k)), ∀ j ∈ (Finset.univ : Finset (Fin k)), i ≠ j →
      η / 2 < ‖g (y i) - g (y j)‖ := fun i _ j _ hij => by
    rw [← map_sub, g.norm_map]
    exact hy i j hij
  have hblock : ∀ B : Finset (Fin (k + 1)), Tendsto (fun r => bondMean D r
      (blockPoly (cutPoly η (turnTests g f) (bondPoints r (e r))) B) (tailSet B) (e r)) atTop (𝓝 (L B)) := by
    intro B
    have h1 := hL B g e fun j _ => he j (Finset.mem_univ j)
    by_cases hB : 0 ∈ B
    · simp only [blockPoly, if_pos hB] at h1 ⊢
      rw [turnPoly_cutPoly] at h1
      set Q₀ := cutPoly η (turnTests g f) fun j => g (y j) with hQ₀
      have hvan : Vanishing atTop (fun _ : ℝ => coupling criticalCoupling)
          fun r σ => polyAt r 0 (cutPoly η (turnTests g f) (bondPoints r (e r))) σ - polyAt r 0 Q₀ σ :=
        hS.near_cutPoly hin.critical hη (turnTests g f) (y := fun r => bondPoints r (e r))
          fun j => he j (Finset.mem_univ j)
      have hclose := he.eventually_close (show 0 < η / 2 / 16 by positivity)
      have hgeo : ∀ᶠ r : ℝ in atTop, 0 < r ∧ SeparatedBonds (η / 2 / 4 * r) (tailSet B) (e r) ∧
          DependsOn (polyAt r 0 (cutPoly η (turnTests g f) (bondPoints r (e r)))) (offBalls (η / 2 / 4 * r) (tailSet B) (e r)) ∧
          DependsOn (polyAt r 0 Q₀) (offBalls (η / 2 / 4 * r) (tailSet B) (e r)) := by
        filter_upwards [hclose, eventually_gt_atTop 0, hta.eventually_ge_atTop 8] with r h2 h3 h4
        have hsub : tailSet B ⊆ Finset.univ := Finset.subset_univ _
        have h5 : CloseTo r (η / 2 / 16) (tailSet B) (fun j => g (y j)) (e r) := fun j _ => h2 j (Finset.mem_univ j)
        have h6 : CloseTo r (η / 2 / 16) (tailSet B) (bondPoints r (e r)) (e r) := fun j _ => by
          rw [bondPoints, sub_self, norm_zero]
          positivity
        refine ⟨h3, (h2.separated h3 (by linarith) hgy).mono hsub, h6.dependsOn h3 hη2 ?_, h5.dependsOn h3 hη2 ?_⟩
        · exact MvPolynomial.supported_mono (awayTests_anti (Finset.Subset.refl _) (by linarith))
            (cutPoly_away hη _ _ _)
        · exact MvPolynomial.supported_mono (awayTests_anti (Finset.Subset.refl _) (by linarith))
            (cutPoly_away hη _ _ _)
      have hdiff := tendsto_bonds_of_vanishing (D := D) hM.le (a := η / 2 / 4) (s := tailSet B) (e := e) hMb
        (hta.eventually_ge_atTop 4) (hgeo.mono fun r hr => hr.2.1) hvan (hgeo.mono fun r hr => fun σ τ hστ =>
          congrArg₂ (· - ·) (hr.2.2.1 hστ) (hr.2.2.2 hστ))
      have h7 := hdiff.add h1
      rw [zero_add] at h7
      refine h7.congr' ?_
      filter_upwards [hgeo] with r hr
      have hBl : IsLocal fun σ => ∏ j ∈ tailSet B, labelBond (e r j) σ := isLocal_prod_family _ fun j => isLocal_labelBond _
      have hl1 := isLocal_polyAt hr.1 0 (cutPoly η (turnTests g f) (bondPoints r (e r)))
      have hl2 := isLocal_polyAt hr.1 0 Q₀
      have h8 : (fun σ => (polyAt r 0 (cutPoly η (turnTests g f) (bondPoints r (e r))) σ - polyAt r 0 Q₀ σ)
          * ∏ j ∈ tailSet B, labelBond (e r j) σ)
          = fun σ => polyAt r 0 (cutPoly η (turnTests g f) (bondPoints r (e r))) σ * ∏ j ∈ tailSet B, labelBond (e r j) σ
            - polyAt r 0 Q₀ σ * ∏ j ∈ tailSet B, labelBond (e r j) σ := funext fun σ => sub_mul _ _ _
      rw [h8, bondMean, bondMean, critMean, couplingMean_sub _ (hl1.mul' hBl) (hl2.mul' hBl), ← add_div, sub_add_cancel]
    · simp only [blockPoly, if_neg hB] at h1 ⊢
      rwa [turnPoly, map_one] at h1
  refine (tendsto_cumulantOf hblock Finset.univ).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [bondK, unitCumulant_eq hr]

/-- **The cumulants are bounded, uniformly in the positions of bonds at distances of order `r`.** -/
theorem BondRule.exists_bondK_bound (h : BondRule b φ D c C) (hin : ThermalInputs Δ E) {η : ℝ} (hη : 0 < η)
    (f : Fin p → CTest) (k : ℕ) : ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ᶠ r in atTop, ∀ e : Fin k → Site × Fin 3,
      (∀ i j, i ≠ j → η / 2 < ‖bondPoints r e i - bondPoints r e j‖) → |bondK D η f r e| ≤ B₀ := by
  have hη2 : 0 < η / 2 := by positivity
  have ha : 0 < η / 2 / 4 := by positivity
  obtain ⟨M, hM, hMb⟩ := h.exists_rim_bound hin ha
  have hta : Tendsto (fun r : ℝ => η / 2 / 4 * r) atTop atTop := tendsto_id.const_mul_atTop ha
  -- the smears are bounded, uniformly in the points
  have hS : ScaledFamily ((atTop : Filter ℝ) ×ˢ (⊤ : Filter (Fin k → Site × Fin 3)))
      (fun _ => coupling criticalCoupling) fun i => i.1 :=
    ⟨Eventually.of_forall fun _ => isCoupling_critical', tendsto_fst⟩
  obtain ⟨CG, hCG, hG⟩ := (hS.tame_cutPoly hin.critical η f fun i => bondPoints i.1 i.2).exists_bound 1
  have hG' : ∀ᶠ r : ℝ in atTop, ∀ e : Fin k → Site × Fin 3,
      (critMean fun σ => |polyAt r 0 (cutPoly η f (bondPoints r e)) σ|) ≤ CG := by
    have h1 := Filter.eventually_prod_iff.mp hG
    obtain ⟨pa, ha', pb, hb', hab⟩ := h1
    rw [Filter.eventually_top] at hb'
    filter_upwards [ha'] with r hr e
    have h2 := hab hr (hb' e)
    simpa only [pow_one] using h2
  set U : ℝ := max 1 M ^ k * (CG + 1) with hU
  have hM1 : 1 ≤ max 1 M ^ k := one_le_pow₀ (le_max_left _ _)
  have hU1 : 1 ≤ U := by nlinarith
  obtain ⟨B₀, hB₀, hB⟩ := exists_cumulantOf_le (Finset.univ : Finset (Fin (k + 1))) hU1
  refine ⟨B₀, hB₀, ?_⟩
  filter_upwards [hG', hMb, hta.eventually_ge_atTop 8, eventually_gt_atTop 0] with r h1 h2 h3 hr e he
  rw [bondK, unitCumulant_eq hr]
  refine hB _ fun B => ?_
  have h6 : CloseTo r (η / 2 / 16) Finset.univ (bondPoints r e) e := fun j _ => by
    rw [bondPoints, sub_self, norm_zero]
    positivity
  have hsep := (h6.separated hr (by linarith) fun i _ j _ hij => he i j hij).mono (Finset.subset_univ (tailSet B))
  have h7 : CloseTo r (η / 2 / 16) (tailSet B) (bondPoints r e) e := fun j _ => h6 j (Finset.mem_univ j)
  have hdep : DependsOn (polyAt r 0 (blockPoly (cutPoly η f (bondPoints r e)) B)) (offBalls (η / 2 / 4 * r) (tailSet B) e) := by
    refine h7.dependsOn hr hη2 ?_
    rw [blockPoly]
    split_ifs
    · exact MvPolynomial.supported_mono (awayTests_anti (Finset.Subset.refl _) (by linarith)) (cutPoly_away hη _ _ _)
    · exact Subalgebra.one_mem _
  have h8 := abs_critMean_bonds_le (mul_nonneg hM.le h2.1.le) (show 4 ≤ η / 2 / 4 * r by linarith) h2.2 (tailSet B) hsep
    (isLocal_polyAt hr 0 _) hdep
  have hd : 0 < D r ^ (tailSet B).card := pow_pos h2.1 _
  have h9 : (critMean fun σ => |polyAt r 0 (blockPoly (cutPoly η f (bondPoints r e)) B) σ|) ≤ CG + 1 := by
    rw [blockPoly]
    split_ifs
    · linarith [h1 e]
    · rw [polyAt_one]
      simp only [abs_one, critMean, couplingMean_const]
      linarith
  have hcard : (tailSet B).card ≤ k := (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
  rw [bondMean, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  calc _ ≤ (M * D r) ^ (tailSet B).card * (CG + 1) := h8.trans (mul_le_mul_of_nonneg_left h9 (by
        have := h2.1
        positivity))
    _ = M ^ (tailSet B).card * (CG + 1) * D r ^ (tailSet B).card := by rw [mul_pow]; ring
    _ ≤ U * D r ^ (tailSet B).card := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith)) hd.le
        calc M ^ (tailSet B).card ≤ max 1 M ^ (tailSet B).card := pow_le_pow_left₀ hM.le (le_max_right _ _) _
          _ ≤ max 1 M ^ k := pow_le_pow_right₀ (le_max_left _ _) hcard

end Rule

end IsingMag
