-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Scalar.PointBound

/-!
# Cumulants of smears and separated bonds

* `fieldCumulant`: the joint cumulant of a polynomial in smears and `k` local fields of the variable `V`.
* `BondRule.tendsto_unitCumulant`: the lattice cumulants converge to it.
* `BondRule.tendsto_bond_average`: so do their averages over the positions of the bonds.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace

namespace IsingMag

variable {Δ E b c C : ℝ} {φ : CTest} {Dn : ℝ → ℝ} {p k : ℕ}

/-- The joint cumulant of `Q` and the local fields `a ^ θ V` about the points `y j`. -/
noncomputable def fieldCumulant (Δ θ : ℝ) (V : TemperedField → ℝ) (a : ℝ) (Q : TestPoly) (y : Fin k → Space) : ℝ :=
  jointCumulant criticalFieldLaw
    (Fin.cons (polyField Q) fun j ω => a ^ θ * V (zoomField Δ a (y j) ω) : Fin (k + 1) → TemperedField → ℝ)

/-- The points are at mutual distances more than `2 a`, and the tests of `Q` vanish within `η` of them. -/
structure SepAway (a η : ℝ) (Q : TestPoly) (y : Fin k → Space) : Prop where
  sep : ∀ i j, i ≠ j → 2 * a < ‖y i - y j‖
  away : Q ∈ MvPolynomial.supported ℝ (awayTests y Finset.univ η)

theorem blockPoly_away {η : ℝ} {Q : TestPoly} {y : Fin k → Space} (hQ : Q ∈ MvPolynomial.supported ℝ (awayTests y Finset.univ η))
    (B : Finset (Fin (k + 1))) : blockPoly Q B ∈ MvPolynomial.supported ℝ (awayTests y (tailSet B) η) := by
  rw [blockPoly]
  split_ifs
  · exact MvPolynomial.supported_mono (awayTests_anti (Finset.subset_univ _) le_rfl) hQ
  · exact Subalgebra.one_mem _

theorem polyField_one (ω : TemperedField) : polyField 1 ω = 1 := map_one _

/-- **The cumulants converge** if the bonds converge to separated points. -/
theorem BondRule.tendsto_unitCumulant (h : BondRule b φ Dn c C) (hin : ThermalInputs Δ E) {V : TemperedField → ℝ} {M : ℝ}
    (hV : BondVariable Dn V M) {θ : ℝ}
    (hθ : ∀ a, 0 < a → Tendsto (fun p : ℝ × ℝ => Dn (p.1 * p.2) / Dn p.2) (ratioFilter a) (𝓝 (a ^ θ)))
    {a η : ℝ} (ha : 0 < a) (haη : a < η) {Q : TestPoly} {y : Fin k → Space} (hy : SepAway a η Q y)
    {e : ℝ → Fin k → Site × Fin 3} (he : BondsTend Finset.univ y e) :
    Tendsto (fun r => unitCumulant Dn r Q (e r)) atTop (𝓝 (fieldCumulant Δ θ V a Q y)) := by
  have h1 := tendsto_cumulantOf (l := (atTop : Filter ℝ))
    (m := fun r B => bondMean Dn r (blockPoly Q B) (tailSet B) (e r))
    (m₀ := fun B : Finset (Fin (k + 1)) => ∫ ω, ∏ i ∈ B, (Fin.cons (polyField Q) fun j ω =>
      a ^ θ * V (zoomField Δ a (y j) ω) : Fin (k + 1) → TemperedField → ℝ) i ω ∂criticalFieldLaw)
    (fun B => by
      have h2 := h.tendsto_separated hin hV hθ ha haη (s := tailSet B) (fun i _ j _ hij => hy.sep i j hij)
        (blockPoly_away hy.away B) (e := e) (fun j _ => he j (Finset.mem_univ j))
      refine h2.trans (le_of_eq (congrArg _ (integral_congr_ae (Eventually.of_forall fun ω => ?_))))
      simp only
      rw [prod_block fun i => (Fin.cons (polyField Q) fun j ω =>
        a ^ θ * V (zoomField Δ a (y j) ω) : Fin (k + 1) → TemperedField → ℝ) i ω]
      simp only [Fin.cons_zero, Fin.cons_succ, blockPoly]
      split_ifs
      · rfl
      · rw [polyField_one]) Finset.univ
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact (unitCumulant_eq hr Q (e r)).symm

/-- The cumulants with one polynomial are bounded, uniformly in the positions of the bonds. -/
theorem BondRule.exists_unitCumulant_bound (h : BondRule b φ Dn c C) (hin : ThermalInputs Δ E) {a η : ℝ} (ha : 0 < a)
    (haη : a < η) (Q : TestPoly) (k : ℕ) : ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ᶠ r in atTop, ∀ e : Fin k → Site × Fin 3,
      SepAway a η Q (bondPoints r e) → |unitCumulant Dn r Q e| ≤ B₀ := by
  have hη : 0 < η := ha.trans haη
  have ha4 : 0 < a / 4 := by positivity
  obtain ⟨M, hM, hMb⟩ := h.exists_rim_bound hin ha4
  have hta : Tendsto (fun r : ℝ => a / 4 * r) atTop atTop := tendsto_id.const_mul_atTop ha4
  have hcrit := criticalLimit_critical hin.critical (tendsto_id (α := ℝ) (x := atTop))
  obtain ⟨CG, hCG, hG⟩ := (hcrit.toScaledFamily.tame_polyAt hin.critical Q).exists_bound 1
  simp only [pow_one, id_eq] at hG
  set U : ℝ := max 1 M ^ k * (CG + 1) with hU
  have hM1 : 1 ≤ max 1 M ^ k := one_le_pow₀ (le_max_left _ _)
  have hU1 : 1 ≤ U := by nlinarith
  obtain ⟨B₀, hB₀, hB⟩ := exists_cumulantOf_le (Finset.univ : Finset (Fin (k + 1))) hU1
  refine ⟨B₀, hB₀, ?_⟩
  filter_upwards [hG, hMb, hta.eventually_ge_atTop 8, eventually_gt_atTop 0] with r h1 h2 h3 hr e he
  rw [unitCumulant_eq hr]
  refine hB _ fun B => ?_
  have hsep : SeparatedBonds (a / 4 * r) (tailSet B) e := fun i _ j _ hij => by
    rw [norm_scaled_one_sub hr]
    have h4 : r * (2 * a) ≤ r * ‖scaled r (e i).1 - scaled r (e j).1‖ :=
      mul_le_mul_of_nonneg_left (he.sep i j hij).le hr.le
    linarith
  have hclose : CloseTo r (η / 16) (tailSet B) (bondPoints r e) e := fun j _ => by
    rw [bondPoints, sub_self, norm_zero]
    positivity
  have hdep : DependsOn (polyAt r 0 (blockPoly Q B)) (offBalls (a / 4 * r) (tailSet B) e) := by
    refine dependsOn_weaken (hclose.dependsOn hr hη (MvPolynomial.supported_mono
      (awayTests_anti (Finset.Subset.refl _) (by linarith)) (blockPoly_away he.away B))) fun y hy j hj => ?_
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hr.le) (hy j hj)
  have h8 := abs_critMean_bonds_le (mul_nonneg hM.le h2.1.le) (show 4 ≤ a / 4 * r by linarith) h2.2 (tailSet B) hsep
    (isLocal_polyAt hr 0 _) hdep
  have hd : 0 < Dn r ^ (tailSet B).card := pow_pos h2.1 _
  have h9 : (critMean fun σ => |polyAt r 0 (blockPoly Q B) σ|) ≤ CG + 1 := by
    rw [blockPoly]
    split_ifs
    · exact h1.trans (by linarith)
    · rw [polyAt_one]
      simp only [abs_one, critMean, couplingMean_const]
      linarith
  have hcard : (tailSet B).card ≤ k := (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
  rw [bondMean, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  calc _ ≤ (M * Dn r) ^ (tailSet B).card * (CG + 1) := h8.trans (mul_le_mul_of_nonneg_left h9 (by
        have := h2.1
        positivity))
    _ = M ^ (tailSet B).card * (CG + 1) * Dn r ^ (tailSet B).card := by rw [mul_pow]; ring
    _ ≤ U * Dn r ^ (tailSet B).card := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith)) hd.le
        calc M ^ (tailSet B).card ≤ max 1 M ^ (tailSet B).card := pow_le_pow_left₀ hM.le (le_max_right _ _) _
          _ ≤ max 1 M ^ k := pow_le_pow_right₀ (le_max_left _ _) hcard

/-- A family with finitely many extra labels converges if it does for each label. -/
theorem tendsto_prod_top {ι κ X : Type*} [Finite κ] {l : Filter ι} {f : ι × κ → X} {m : Filter X}
    (h : ∀ d, Tendsto (fun i => f (i, d)) l m) : Tendsto f (l ×ˢ (⊤ : Filter κ)) m := by
  intro s hs
  have h1 : ∀ᶠ i in l, ∀ d, f (i, d) ∈ s := eventually_all.mpr fun d => h d hs
  have h2 := h1.prod_mk (Filter.univ_mem : univ ∈ (⊤ : Filter κ))
  exact h2.mono fun q hq => hq.1 q.2

/-- The lattice point next to `y`, seen at the scale `r`. -/
noncomputable def stepTuple (r : ℝ) (y : Fin k → Space) : Fin k → Space := fun j => scaled r (latticeTuple r y j)

theorem measurable_stepTuple (r : ℝ) : Measurable (stepTuple r : (Fin k → Space) → Fin k → Space) :=
  (Measurable.of_discrete (f := fun (z : Fin k → Site) j => scaled r (z j))).comp (measurable_latticeTuple r k)

theorem tendsto_stepTuple (y : Fin k → Space) : Tendsto (fun r => stepTuple r y) atTop (𝓝 y) :=
  tendsto_pi_nhds.mpr fun j => tendsto_latticeTuple y j

theorem dist_stepTuple_le {r : ℝ} (hr : 0 < r) (y : Fin k → Space) : dist (stepTuple r y) y ≤ 2 / r :=
  (dist_pi_le_iff (by positivity)).mpr fun j => by
    rw [dist_eq_norm]
    exact latticePoint_near hr (y j)

/-- **The averages of the cumulants over the positions of the bonds converge.** -/
theorem BondRule.tendsto_bond_average (h : BondRule b φ Dn c C) (hin : ThermalInputs Δ E) {V : TemperedField → ℝ} {M : ℝ}
    (hV : BondVariable Dn V M) {θ : ℝ}
    (hθ : ∀ a, 0 < a → Tendsto (fun p : ℝ × ℝ => Dn (p.1 * p.2) / Dn p.2) (ratioFilter a) (𝓝 (a ^ θ)))
    {a η : ℝ} (ha : 0 < a) (haη : a < η) {Q : TestPoly} {w : (Fin k → Space) → ℝ} (hw : Continuous w)
    (hwc : HasCompactSupport w) (hsep : ∀ y ∈ tsupport w, SepAway a η Q y) :
    Tendsto (fun i : ℝ × (Fin k → Fin 3) => ∫ y : Fin k → Space, w (stepTuple i.1 y)
      * unitCumulant Dn i.1 Q fun j => (latticeTuple i.1 y j, i.2 j)) (atTop ×ˢ ⊤)
      (𝓝 (∫ y, w y * fieldCumulant Δ θ V a Q y)) := by
  refine tendsto_prod_top fun d => ?_
  obtain ⟨B₀, hB₀, hB⟩ := h.exists_unitCumulant_bound hin ha haη Q k
  obtain ⟨N, hN⟩ := hw.bounded_above_of_compact_support hwc
  set T := Metric.cthickening 1 (tsupport w) with hT
  have hTc : IsCompact T := (show IsCompact (tsupport w) from hwc).cthickening
  have hint : Integrable (T.indicator fun _ => N * B₀) (volume : Measure (Fin k → Space)) :=
    (integrable_indicator_iff hTc.measurableSet).mpr (integrableOn_const hTc.measure_lt_top.ne)
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun r => ?_) ?_ hint
    (Eventually.of_forall fun y => ?_)
  · exact ((hw.measurable.comp (measurable_stepTuple r)).mul ((Measurable.of_discrete
      (f := fun z : Fin k → Site => unitCumulant Dn r Q fun j => (z j, d j))).comp
        (measurable_latticeTuple r k))).aestronglyMeasurable
  · filter_upwards [hB, eventually_ge_atTop 2] with r h1 hr
    refine Eventually.of_forall fun y => ?_
    by_cases h0 : w (stepTuple r y) = 0
    · rw [h0, zero_mul, norm_zero]
      refine indicator_nonneg (fun _ _ => mul_nonneg ((norm_nonneg _).trans (hN y)) hB₀) _
    · have hmem : stepTuple r y ∈ tsupport w := subset_tsupport _ h0
      have hyT : y ∈ T := by
        refine Metric.mem_cthickening_of_dist_le y _ 1 _ hmem ?_
        rw [dist_comm]
        refine (dist_stepTuple_le (by linarith) y).trans ?_
        rw [div_le_one (by linarith)]
        exact hr
      rw [indicator_of_mem hyT, norm_mul]
      exact mul_le_mul (hN _) (h1 _ (hsep _ hmem)) (norm_nonneg _) ((norm_nonneg _).trans (hN y))
  · by_cases hy : y ∈ tsupport w
    · refine ((hw.tendsto y).comp (tendsto_stepTuple y)).mul ?_
      exact h.tendsto_unitCumulant hin hV hθ ha haη (hsep y hy)
        (e := fun r j => (latticeTuple r y j, d j)) fun j _ => tendsto_latticeTuple y j
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      refine tendsto_const_nhds.congr' ?_
      have h1 : ∀ᶠ r in atTop, stepTuple r y ∈ (tsupport w)ᶜ :=
        (tendsto_stepTuple y).eventually ((isClosed_tsupport w).isOpen_compl.mem_nhds hy)
      filter_upwards [h1] with r hr
      rw [image_eq_zero_of_notMem_tsupport hr, zero_mul]

end IsingMag
