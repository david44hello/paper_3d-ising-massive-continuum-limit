-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.OverlapMixing

/-!
# Products of overlaps in disjoint balls and insertions

* `overlap_product_closure`: a product of overlaps with supports in disjoint balls is a limit in mean of
  polynomials with tests in these balls.
* `overlap_product_insertion`: its mean with polynomials of the single copies away from the balls is the
  integral of the tests against the product of the two insertion densities.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ENNReal

namespace IsingMag

variable {Δ : ℝ} {m : ℕ}

theorem isSqLimit_overlap (hin : CriticalInputs Δ) {φ : OffTest} {q : (Fin 2 → TemperedField) → ℝ}
    (hq : IsOverlapLimit φ q) {U : Set Space} (hU : IsOpen U)
    (hφU : tsupport (φ.1 : Space → ℝ) ⊆ U) : IsSqLimit U q :=
  ⟨hq.1, fun _ hε => let ⟨_, a, f, g, hfg, h⟩ := overlap_limit_near hin hq hU hφU hε
    ⟨pairPoly a f g, inRegion_pairPoly a f g hfg, h⟩⟩

theorem isSqLimit_mollOverlap (hin : CriticalInputs Δ) (φ : OffTest) {U : Set Space} {n : ℕ}
    (hn : ∀ x ∈ tsupport (φ.1 : Space → ℝ), Metric.closedBall x (mollRadius n) ⊆ U ∩ {(0 : Space)}ᶜ) :
    IsSqLimit U (mollOverlap n φ.1) :=
  ⟨memLp_mollOverlap hin n φ.1.continuous φ.2.1, fun _ hε =>
    let ⟨_, a, f, g, hfg, h⟩ := mollOverlap_near hin φ hn hε
    ⟨pairPoly a f g, inRegion_pairPoly a f g hfg, h⟩⟩

/-- A product of overlaps in disjoint balls is a limit in mean of polynomials in these balls. -/
theorem overlap_product_closure (hin : CriticalInputs Δ) {x : Fin m → Space} {r C : ℝ}
    (hmix : BallMixing x r C) {φ : Fin m → OffTest} {q : Fin m → (Fin 2 → TemperedField) → ℝ}
    (hq : ∀ j, IsOverlapLimit (φ j) (q j))
    (hφ : ∀ j, tsupport ((φ j).1 : Space → ℝ) ⊆ Metric.ball (x j) r) :
    InMeanClosure 2 (⋃ j, Metric.ball (x j) r) fun ω => ∏ j, q j ω := by
  have hball : ∀ j, IsSqLimit (Metric.ball (x j) r) (q j) := fun j =>
    isSqLimit_overlap hin (hq j) Metric.isOpen_ball (hφ j)
  have hcl : ∀ j, IsSqLimit (Metric.closedBall (x j) r) (q j) := fun j =>
    (hball j).mono Metric.ball_subset_closedBall
  have hprod := mixing_sq hin hmix hcl
  refine ⟨hprod.1.integrable one_le_two, fun ε hε => ?_⟩
  choose p hp hlim using fun j => (hball j).exists_seq
  have hpL : ∀ j n, IsSqLimit (Metric.closedBall (x j) r) (fieldEval (p j n)) := fun j n =>
    ⟨memLp_fieldEval hin _, fun δ hδ => ⟨p j n, (hp j n).mono Metric.ball_subset_closedBall, by
      simpa using hδ⟩⟩
  obtain ⟨n, hn⟩ := ((tendsto_prod_sq hin hmix hcl hpL hlim).eventually_lt_const
    (by positivity : 0 < ε ^ 2)).exists
  refine ⟨∏ j, p j n, Subalgebra.prod_mem _ fun j _ => (hp j n).mono
    (subset_iUnion (fun j => Metric.ball (x j) r) j), ?_⟩
  have h1 : MemLp (fun ω => ∏ j, fieldEval (p j n) ω - ∏ j, q j ω) 2 (copiesLaw (Fin 2)) :=
    (mixing_sq hin hmix fun j => hpL j n).1.sub hprod.1
  refine lt_of_le_of_lt (le_of_eq ?_) (integral_abs_lt_of_sq h1 hε hn)
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change |∏ j, q j ω - fieldEval (∏ j, p j n) ω| = |∏ j, fieldEval (p j n) ω - ∏ j, q j ω|
  rw [fieldEval_prod, abs_sub_comm]

/-! ### Averages over products of bumps -/

/-- If a function is within `η` of `L` on a neighbourhood of the points of the bumps, so is its average
against the product of the bumps. -/
theorem moll_prod_average {s : (Fin m → Space) → ℝ} {K : Set (Fin m → Space)} (hK : MeasurableSet K)
    (hs : ContinuousOn s K) (n : ℕ) (X : Fin m → Space)
    (hsub : ∀ Y : Fin m → Space, (∀ j, ‖Y j - X j‖ < mollRadius n) → Y ∈ K) {L η : ℝ}
    (h : ∀ Y ∈ K, (∀ j, ‖Y j - X j‖ < mollRadius n) → |s Y - L| ≤ η) :
    |(∫ Y : Fin m → Space, (∏ j, moll n (X j) (Y j)) * s Y) - L| ≤ η := by
  let M : (Fin m → Space) → ℝ := fun Y => ∏ j, moll n (X j) (Y j)
  have hM0 : ∀ Y, 0 ≤ M Y := fun Y => Finset.prod_nonneg fun j _ => moll_nonneg _ _ _
  have hMint : Integrable M := Integrable.fintype_prod (𝕜 := ℝ)
    (f := fun j => ⇑(moll n (X j))) (μ := fun _ => (volume : Measure Space))
      fun j => (moll n (X j)).integrable
  have hM1 : ∫ Y, M Y = 1 := by
    have h1 := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) fun j (y : Space) => moll n (X j) y
    simp only [integral_moll, Finset.prod_const_one] at h1
    exact h1
  have hzero : ∀ Y, ¬ (∀ j, ‖Y j - X j‖ < mollRadius n) → M Y = 0 := fun Y hY => by
    push Not at hY
    obtain ⟨j, hj⟩ := hY
    exact Finset.prod_eq_zero (Finset.mem_univ j) (moll_eq_zero hj)
  have hind : ∀ Y, M Y * s Y = M Y * K.indicator s Y := fun Y => by
    by_cases hY : ∀ j, ‖Y j - X j‖ < mollRadius n
    · rw [indicator_of_mem (hsub Y hY)]
    · rw [hzero Y hY, zero_mul, zero_mul]
  have hsm : AEStronglyMeasurable (K.indicator s) (volume : Measure (Fin m → Space)) :=
    (aestronglyMeasurable_indicator_iff hK).mpr (hs.aestronglyMeasurable hK)
  have hbound : ∀ Y, M Y * |s Y - L| ≤ M Y * η := fun Y => by
    by_cases hY : ∀ j, ‖Y j - X j‖ < mollRadius n
    · exact mul_le_mul_of_nonneg_left (h Y (hsub Y hY) hY) (hM0 Y)
    · rw [hzero Y hY, zero_mul, zero_mul]
  have hint : Integrable fun Y => M Y * s Y := by
    have hm : AEStronglyMeasurable (fun Y => M Y * s Y) (volume : Measure (Fin m → Space)) := by
      simp only [hind]
      exact hMint.aestronglyMeasurable.mul hsm
    refine (hMint.mul_const (|L| + η)).mono' hm (Eventually.of_forall fun Y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hM0 Y)]
    have h1 := abs_sub_abs_le_abs_sub (s Y) L
    have h2 := mul_le_mul_of_nonneg_left (by linarith : |s Y| ≤ |L| + |s Y - L|) (hM0 Y)
    have h3 := hbound Y
    rw [mul_add] at h2 ⊢
    linarith
  have h1 : (∫ Y, M Y * s Y) - L = ∫ Y, M Y * (s Y - L) := by
    simp only [mul_sub]
    rw [integral_sub hint (hMint.mul_const L), integral_mul_const, hM1, one_mul]
  change |(∫ Y, M Y * s Y) - L| ≤ η
  rw [h1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hMint.mul_const η) (Eventually.of_forall fun Y => ?_)).trans
    (le_of_eq ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hM0 Y)]
    exact hbound Y
  · rw [integral_mul_const, hM1, one_mul]

/-! ### Means of single copies -/

/-- The mean of a function of one copy as a mean over a family with one member. -/
theorem integral_copies_one (G : TemperedField → ℝ) :
    ∫ ω, G (ω 0) ∂copiesLaw (Fin 1) = ∫ T, G T ∂criticalFieldLaw :=
  (measurePreserving_funUnique criticalFieldLaw (Fin 1)).integral_comp' (g := G)

theorem integral_bumps_insertion {x : Fin m → Space} {r : ℝ} {G : FieldPoly (Fin 1)}
    {s : (Fin m → Space) → ℝ} (hs : IsInsertionDensity x r G s) {n : ℕ} {X : Fin m → Space}
    (hX : ∀ j, Metric.closedBall (X j) (mollRadius n) ⊆ Metric.ball (x j) r ∩ {(0 : Space)}ᶜ) :
    ∫ T, (∏ j, T (moll n (X j))) * fieldEval G (fun _ => T) ∂criticalFieldLaw
      = ∫ Y : Fin m → Space, (∏ j, moll n (X j) (Y j)) * s Y := by
  have hsub : ∀ j, tsupport (moll n (X j) : Space → ℝ) ⊆ Metric.ball (x j) r ∩ {(0 : Space)}ᶜ :=
    fun j => (tsupport_moll n (X j)).trans (hX j)
  let t : Fin m → OffTest := fun j =>
    ⟨moll n (X j), hasCompactSupport_moll n (X j), fun h0 => (hsub j h0).2 rfl⟩
  have h1 := hs.2 t fun j y hy => (hsub j hy).1
  refine Eq.trans ?_ h1
  rw [fieldMean, ← integral_copies_one fun T => (∏ j, T (moll n (X j))) * fieldEval G fun _ => T]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change (∏ j, ω 0 (moll n (X j))) * fieldEval G (fun _ => ω 0) = _
  have h2 : (fun _ : Fin 1 => ω 0) = ω := funext fun i => by rw [Subsingleton.elim i 0]
  rw [h2, fieldEval_mul, fieldEval_prod]
  simp only [fieldEval_X, t]

theorem memLp_single_copies (hin : CriticalInputs Δ) (G₀ G₁ : FieldPoly (Fin 1)) :
    MemLp (fun ω : Fin 2 → TemperedField => fieldEval G₀ (fun _ => ω 0) * fieldEval G₁ fun _ => ω 1) 2
      (copiesLaw (Fin 2)) := by
  have h : ∀ (G : FieldPoly (Fin 1)) (i : Fin 2) (ω : Fin 2 → TemperedField),
      fieldEval G (fun _ => ω i) = fieldEval (MvPolynomial.rename (fun y => (i, y.2)) G) ω :=
    fun G i ω => by
      rw [fieldEval, fieldEval, MvPolynomial.eval_rename]
      rfl
  simp only [h, ← fieldEval_mul]
  exact memLp_fieldEval hin _

/-! ### Insertions -/

section Insertion

variable (hin : CriticalInputs Δ) {x : Fin m → Space} {r C : ℝ} (hmix : BallMixing x r C)
  {φ : Fin m → OffTest} {q : Fin m → (Fin 2 → TemperedField) → ℝ}
  (hq : ∀ j, IsOverlapLimit (φ j) (q j))
  (hφ : ∀ j, tsupport ((φ j).1 : Space → ℝ) ⊆ Metric.ball (x j) r)
  {G₀ G₁ : FieldPoly (Fin 1)} {s₀ s₁ : (Fin m → Space) → ℝ} (h₀ : IsInsertionDensity x r G₀ s₀)
  (h₁ : IsInsertionDensity x r G₁ s₁)

include hin hmix hq hφ

/-- The means of products of mollified overlaps converge to the mean of the product of overlaps. -/
theorem tendsto_mollOverlap_product {g : (Fin 2 → TemperedField) → ℝ}
    (hg : MemLp g 2 (copiesLaw (Fin 2))) :
    Tendsto (fun n => ∫ ω, (∏ j, mollOverlap n (φ j).1 ω) * g ω ∂copiesLaw (Fin 2)) atTop
      (𝓝 (∫ ω, (∏ j, q j ω) * g ω ∂copiesLaw (Fin 2))) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (eventually_all.mpr fun j =>
    eventually_ball_off (φ j) Metric.isOpen_ball (hφ j))
  have hcl : ∀ j, IsSqLimit (Metric.closedBall (x j) r) (q j) := fun j =>
    (isSqLimit_overlap hin (hq j) Metric.isOpen_ball (hφ j)).mono Metric.ball_subset_closedBall
  have hF : ∀ j n, IsSqLimit (Metric.closedBall (x j) r) (mollOverlap (n + n₀) (φ j).1) := fun j n =>
    (isSqLimit_mollOverlap hin (φ j) (hn₀ (n + n₀) (Nat.le_add_left _ _) j)).mono
      Metric.ball_subset_closedBall
  have hlim : ∀ j, Tendsto (fun n => ∫ ω, (mollOverlap (n + n₀) (φ j).1 ω - q j ω) ^ 2
      ∂copiesLaw (Fin 2)) atTop (𝓝 0) := fun j => (hq j).2.comp (tendsto_add_atTop_nat n₀)
  refine (tendsto_add_atTop_iff_nat n₀).mp ?_
  exact tendsto_integral_mul (fun n => (mixing_sq hin hmix fun j => hF j n).1) (fun _ => hg)
    (mixing_sq hin hmix hcl).1 hg (tendsto_prod_sq hin hmix hcl hF hlim) (tendsto_const_sq g)

include h₀ h₁

/-- **Insertion of a product of overlaps.** -/
theorem overlap_product_insertion :
    ∫ ω, (∏ j, q j ω) * (fieldEval G₀ (fun _ => ω 0) * fieldEval G₁ fun _ => ω 1) ∂copiesLaw (Fin 2)
      = ∫ X : Fin m → Space, (∏ j, (φ j).1 (X j)) * (s₀ X * s₁ X) := by
  set g : (Fin 2 → TemperedField) → ℝ := fun ω =>
    fieldEval G₀ (fun _ => ω 0) * fieldEval G₁ fun _ => ω 1 with hg
  have hgL : MemLp g 2 (copiesLaw (Fin 2)) := memLp_single_copies hin G₀ G₁
  refine tendsto_nhds_unique (tendsto_mollOverlap_product hin hmix hq hφ hgL) ?_
  let K : Set (Fin m → Space) := {X | ∀ j, X j ∈ Metric.closedBall (x j) r}
  have hKeq : K = univ.pi fun j => Metric.closedBall (x j) r := by ext X; simp [K]
  have hKc : IsCompact K := hKeq ▸ isCompact_univ_pi fun j => isCompact_closedBall _ _
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  obtain ⟨S₀, hS₀⟩ := hKc.exists_bound_of_continuousOn h₀.1
  obtain ⟨S₁, hS₁⟩ := hKc.exists_bound_of_continuousOn h₁.1
  -- the averages of the densities
  let a : ((Fin m → Space) → ℝ) → ℕ → (Fin m → Space) → ℝ := fun s n X =>
    ∫ Y : Fin m → Space, (∏ j, moll n (X j) (Y j)) * s Y
  let J : ℕ → (Fin m → Space) → ℝ := fun n X =>
    ∫ ω, (∏ j, bumpProduct n (X j) ω) * g ω ∂copiesLaw (Fin 2)
  have hball : ∀ᶠ n in atTop, ∀ X : Fin m → Space, (∀ j, X j ∈ tsupport ((φ j).1 : Space → ℝ)) →
      ∀ j, Metric.closedBall (X j) (mollRadius n) ⊆ Metric.ball (x j) r ∩ {(0 : Space)}ᶜ :=
    (eventually_all.mpr fun j => eventually_ball_off (φ j) Metric.isOpen_ball (hφ j)).mono
      fun n hn X hX j => hn j (X j) (hX j)
  have hJ : ∀ n (X : Fin m → Space),
      (∀ j, Metric.closedBall (X j) (mollRadius n) ⊆ Metric.ball (x j) r ∩ {(0 : Space)}ᶜ) →
        J n X = a s₀ n X * a s₁ n X := fun n X hX => by
    simp only [a]
    rw [← integral_bumps_insertion h₀ hX, ← integral_bumps_insertion h₁ hX, ← integral_two_copies]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change (∏ j, ω 0 (moll n (X j)) * ω 1 (moll n (X j))) * (fieldEval G₀ (fun _ => ω 0)
      * fieldEval G₁ fun _ => ω 1) = (∏ j, ω 0 (moll n (X j))) * fieldEval G₀ (fun _ => ω 0)
        * ((∏ j, ω 1 (moll n (X j))) * fieldEval G₁ fun _ => ω 1)
    rw [Finset.prod_mul_distrib]
    ring
  have hsubK : ∀ n (X : Fin m → Space),
      (∀ j, Metric.closedBall (X j) (mollRadius n) ⊆ Metric.ball (x j) r ∩ {(0 : Space)}ᶜ) →
        ∀ Y : Fin m → Space, (∀ j, ‖Y j - X j‖ < mollRadius n) → Y ∈ K := fun n X hX Y hY j =>
    Metric.ball_subset_closedBall (hX j (by rw [Metric.mem_closedBall, dist_eq_norm]; exact (hY j).le)).1
  have hale : ∀ {s : (Fin m → Space) → ℝ} {S : ℝ}, ContinuousOn s K → (∀ X ∈ K, ‖s X‖ ≤ S) →
      ∀ n (X : Fin m → Space),
        (∀ j, Metric.closedBall (X j) (mollRadius n) ⊆ Metric.ball (x j) r ∩ {(0 : Space)}ᶜ) →
          |a s n X| ≤ S := fun hs hS n X hX => by
    have h2 := moll_prod_average hKm hs n X (hsubK n X hX) (L := 0) (fun Y hY _ => by
      rw [sub_zero]; exact hS Y hY)
    rwa [sub_zero] at h2
  have halim : ∀ {s : (Fin m → Space) → ℝ}, ContinuousOn s K → ∀ X : Fin m → Space,
      (∀ j, X j ∈ tsupport ((φ j).1 : Space → ℝ)) →
        Tendsto (fun n => a s n X) atTop (𝓝 (s X)) := fun {s} hs X hX => by
    have hXK : X ∈ K := fun j => Metric.ball_subset_closedBall (hφ j (hX j))
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, h2⟩ := Metric.continuousWithinAt_iff.mp (hs X hXK) (ε / 2) (half_pos hε)
    filter_upwards [hball, tendsto_mollRadius.eventually_lt_const hδ] with n hn1 hn2
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (moll_prod_average hKm hs n X (hsubK n X (hn1 X hX)) fun Y hY hYX => ?_)
      (half_lt_self hε)
    refine (h2 hY ?_).le
    refine (dist_pi_lt_iff hδ).mpr fun j => ?_
    rw [dist_eq_norm]
    exact (hYX j).trans hn2
  have hfub : ∀ n, ∫ ω, (∏ j, mollOverlap n (φ j).1 ω) * g ω ∂copiesLaw (Fin 2)
      = ∫ X : Fin m → Space, (∏ j, (φ j).1 (X j)) * J n X := fun n =>
    (integral_prod_mollOverlap hin (fun _ => n) (fun j => (φ j).1.continuous) (fun j => (φ j).2.1)
      hgL).2
  refine Tendsto.congr (fun n => (hfub n).symm) ?_
  have hφint : Integrable fun X : Fin m → Space => ∏ j, (φ j).1 (X j) :=
    Integrable.fintype_prod (𝕜 := ℝ) (f := fun j => ⇑(φ j).1)
      (μ := fun _ => (volume : Measure Space)) fun j => (φ j).1.integrable
  have hJm : ∀ n, AEStronglyMeasurable (J n) (volume : Measure (Fin m → Space)) := fun n => by
    have hbm : Measurable fun p : (Fin m → Space) × (Fin 2 → TemperedField) =>
        ∏ j, bumpProduct n (p.1 j) p.2 := Finset.measurable_fun_prod _ fun j _ => by
      have h2 : Measurable fun p : (Fin m → Space) × (Fin 2 → TemperedField) => (p.1 j, p.2) :=
        ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
      exact (measurable_bumpProduct_uncurry n).comp h2
    exact (hbm.aestronglyMeasurable.mul hgL.aestronglyMeasurable.comp_snd).integral_prod_right'
  have hsupp : ∀ X : Fin m → Space, ∏ j, (φ j).1 (X j) ≠ 0 →
      ∀ j, X j ∈ tsupport ((φ j).1 : Space → ℝ) := fun X hX j =>
    subset_tsupport _ (Finset.prod_ne_zero_iff.mp hX j (Finset.mem_univ j))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun X => ‖∏ j, (φ j).1 (X j)‖ * (|S₀| * |S₁|))
    (Eventually.of_forall fun n => hφint.aestronglyMeasurable.mul (hJm n))
    (hball.mono fun n hn => Eventually.of_forall fun X => ?_) (hφint.norm.mul_const _)
    (Eventually.of_forall fun X => ?_)
  · rw [norm_mul]
    rcases eq_or_ne (∏ j, (φ j).1 (X j)) 0 with h | h
    · rw [h, norm_zero, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hX := hn X (hsupp X h)
      rw [hJ n X hX, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hale h₀.1 hS₀ n X hX).trans (le_abs_self _))
        ((hale h₁.1 hS₁ n X hX).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
  · rcases eq_or_ne (∏ j, (φ j).1 (X j)) 0 with h | h
    · simp only [h, zero_mul]
      exact tendsto_const_nhds
    · have hX := hsupp X h
      refine ((halim h₀.1 X hX).mul (halim h₁.1 X hX)).const_mul _ |>.congr' ?_
      filter_upwards [hball] with n hn
      rw [hJ n X (hn X hX)]

end Insertion

end IsingMag
