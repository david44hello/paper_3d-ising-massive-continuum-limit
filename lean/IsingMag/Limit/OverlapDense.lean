-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Objects

/-!
# Overlaps of tests determine an integrable function, and weak limits in a Hilbert space
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace

namespace IsingMag

/-- The overlap of the tests `f 0, …, f k` at the differences `v`. -/
noncomputable def testOverlap {k : ℕ} (f : Fin (k + 1) → 𝓢(Space, ℝ)) (v : Fin k → Space) : ℝ :=
  ∫ u : Space, f 0 u * ∏ i : Fin k, f i.succ (u + v i)

private theorem od_schwartz_bound (g : 𝓢(Space, ℝ)) (hg : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |g x| ≤ C := by
  obtain ⟨x₀, hx₀⟩ :=
    g.continuous.norm.exists_forall_ge_of_hasCompactSupport hg.norm
  refine ⟨‖g x₀‖, norm_nonneg _, ?_⟩
  intro x
  simpa only [Real.norm_eq_abs] using hx₀ x

private theorem od_product_bound {k : ℕ} (g : Fin k → 𝓢(Space, ℝ))
    {B : Fin k → ℝ} (hB : ∀ i x, |g i x| ≤ B i) (v : Fin k → Space) :
    |∏ i, g i (v i)| ≤ ∏ i, B i := by
  classical
  rw [Finset.abs_prod]
  have hprod (s : Finset (Fin k)) :
      s.prod (fun i => |g i (v i)|) ≤ s.prod B := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        exact mul_le_mul (hB i (v i)) ih
          (Finset.prod_nonneg fun j _ => abs_nonneg (g j (v j)))
          ((abs_nonneg (g i (v i))).trans (hB i (v i)))
  exact hprod Finset.univ

private theorem od_continuous_testOverlap {k : ℕ}
    (f : Fin (k + 1) → 𝓢(Space, ℝ))
    (hf : ∀ i, HasCompactSupport (f i)) :
    Continuous (testOverlap f) := by
  classical
  choose B hB0 hB using fun i => od_schwartz_bound (f i) (hf i)
  change Continuous
    (fun v : Fin k → Space =>
      ∫ u : Space, f 0 u * ∏ i : Fin k, f i.succ (u + v i))
  refine continuous_of_dominated
    (bound := fun u => |f 0 u| * ∏ i : Fin k, B i.succ)
    (fun v => ?_)
    (fun v => Eventually.of_forall fun u => ?_)
    ((f 0).integrable.abs.mul_const _)
    (Eventually.of_forall fun u => ?_)
  · have hp :
        Continuous (fun u : Space => ∏ i : Fin k, f i.succ (u + v i)) := by
      exact continuous_finset_prod _ fun i _ =>
        (f i.succ).continuous.comp (continuous_id.add continuous_const)
    exact ((f 0).continuous.mul hp).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (od_product_bound (fun i : Fin k => f i.succ)
        (fun i x => hB i.succ x) (fun i => u + v i))
      (abs_nonneg _)
  · have hp :
        Continuous
          (fun v : Fin k → Space => ∏ i : Fin k, f i.succ (u + v i)) := by
      exact continuous_finset_prod _ fun i _ =>
        (f i.succ).continuous.comp
          (continuous_const.add (continuous_apply i))
    exact continuous_const.mul hp

private theorem od_testOverlap_bound {k : ℕ}
    (f : Fin (k + 1) → 𝓢(Space, ℝ))
    (hf : ∀ i, HasCompactSupport (f i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, |testOverlap f v| ≤ C := by
  classical
  choose B hB0 hB using fun i => od_schwartz_bound (f i) (hf i)
  refine ⟨(∫ u : Space, |f 0 u|) * ∏ i : Fin k, B i.succ, ?_, ?_⟩
  · exact mul_nonneg
      (integral_nonneg fun u => abs_nonneg (f 0 u))
      (Finset.prod_nonneg fun i _ => hB0 i.succ)
  · intro v
    change
      |∫ u : Space, f 0 u * ∏ i : Fin k, f i.succ (u + v i)| ≤
        (∫ u : Space, |f 0 u|) * ∏ i : Fin k, B i.succ
    calc
      |∫ u : Space, f 0 u * ∏ i : Fin k, f i.succ (u + v i)| ≤
          ∫ u : Space, |f 0 u| * ∏ i : Fin k, B i.succ := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le
          ((f 0).integrable.abs.mul_const _)
          (Eventually.of_forall fun u => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (od_product_bound (fun i : Fin k => f i.succ)
            (fun i x => hB i.succ x) (fun i => u + v i))
          (abs_nonneg _)
      _ = (∫ u : Space, |f 0 u|) * ∏ i : Fin k, B i.succ := by
        rw [integral_mul_const]

private noncomputable def odRadius (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

private theorem odRadius_pos (n : ℕ) : 0 < odRadius n := by
  unfold odRadius
  positivity

private theorem od_tendsto_radius :
    Tendsto odRadius atTop (𝓝 0) := by
  exact tendsto_one_div_add_atTop_nhds_zero_nat

private noncomputable def odBump (n : ℕ) : ContDiffBump (0 : Space) :=
  ⟨odRadius n / 2, odRadius n,
    half_pos (odRadius_pos n), half_lt_self (odRadius_pos n)⟩

private noncomputable def odMoll (n : ℕ) : 𝓢(Space, ℝ) :=
  ((odBump n).hasCompactSupport_normed (μ := volume)).toSchwartzMap
    (odBump n).contDiff_normed

private theorem odMoll_nonneg (n : ℕ) (y : Space) :
    0 ≤ odMoll n y :=
  (odBump n).nonneg_normed _

private theorem od_integral_moll (n : ℕ) :
    (∫ y : Space, odMoll n y) = 1 := by
  change (∫ y : Space, (odBump n).normed volume y) = 1
  exact (odBump n).integral_normed

private theorem odMoll_compact (n : ℕ) :
    HasCompactSupport (odMoll n) := by
  exact (odBump n).hasCompactSupport_normed (μ := volume)

private theorem odMoll_eq_zero {n : ℕ} {y : Space}
    (h : odRadius n ≤ ‖y‖) :
    odMoll n y = 0 := by
  change (odBump n).normed volume y = 0
  by_contra hne
  have h1 : y ∈ Function.support ((odBump n).normed volume) := hne
  rw [(odBump n).support_normed_eq, Metric.mem_ball, dist_zero_right] at h1
  exact absurd h1 (not_lt.mpr h)

private theorem od_moll_average {F : Space → ℝ}
    (hF : AEStronglyMeasurable F volume) {L η : ℝ} (n : ℕ)
    (h : ∀ y, ‖y‖ < odRadius n → |F y - L| ≤ η) :
    Integrable (fun y => odMoll n y * F y) ∧
      |(∫ y, odMoll n y * F y) - L| ≤ η := by
  have hint : Integrable (fun y => odMoll n y * F y) := by
    refine ((odMoll n).integrable.mul_const (|L| + η)).mono'
      ((odMoll n).continuous.aestronglyMeasurable.mul hF)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (odMoll_nonneg n y)]
    rcases lt_or_ge ‖y‖ (odRadius n) with h1 | h1
    · refine mul_le_mul_of_nonneg_left ?_ (odMoll_nonneg n y)
      have h2 := abs_sub_abs_le_abs_sub (F y) L
      linarith [h y h1]
    · rw [odMoll_eq_zero h1, zero_mul, zero_mul]
  refine ⟨hint, ?_⟩
  have h1 :
      (∫ y, odMoll n y * F y) - L =
        ∫ y, odMoll n y * (F y - L) := by
    simp only [mul_sub]
    rw [integral_sub hint ((odMoll n).integrable.mul_const L),
      integral_mul_const, od_integral_moll, one_mul]
  rw [h1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((odMoll n).integrable.mul_const η)
    (Eventually.of_forall fun y => ?_)).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (odMoll_nonneg n y)]
    rcases lt_or_ge ‖y‖ (odRadius n) with h2 | h2
    · exact mul_le_mul_of_nonneg_left (h y h2) (odMoll_nonneg n y)
    · rw [odMoll_eq_zero h2, zero_mul, zero_mul]
  · rw [integral_mul_const, od_integral_moll, one_mul]

private theorem od_tendsto_moll_average {F : Space → ℝ}
    (hF : AEStronglyMeasurable F volume) (hcont : ContinuousAt F 0) :
    Tendsto (fun n => ∫ y, odMoll n y * F y) atTop (𝓝 (F 0)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ :=
    Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  filter_upwards [od_tendsto_radius.eventually_lt_const hδ] with n hn
  rw [Real.dist_eq]
  refine lt_of_le_of_lt
    (od_moll_average hF (L := F 0) (η := ε / 2) n
      (fun y hy => ?_)).2
    (half_lt_self hε)
  exact (h (by
    simpa only [dist_zero_right] using hy.trans hn)).le

/-- The same normalized bumps, now centered at an arbitrary point. -/
private noncomputable def odBumpAt (n : ℕ) (a : Space) : ContDiffBump a :=
  ⟨odRadius n / 2, odRadius n,
    half_pos (odRadius_pos n), half_lt_self (odRadius_pos n)⟩

private noncomputable def odMollAt (n : ℕ) (a : Space) : 𝓢(Space, ℝ) :=
  ((odBumpAt n a).hasCompactSupport_normed (μ := volume)).toSchwartzMap
    (odBumpAt n a).contDiff_normed

private theorem odMollAt_nonneg (n : ℕ) (a y : Space) :
    0 ≤ odMollAt n a y :=
  (odBumpAt n a).nonneg_normed _

private theorem od_integral_mollAt (n : ℕ) (a : Space) :
    (∫ y : Space, odMollAt n a y) = 1 := by
  change (∫ y : Space, (odBumpAt n a).normed volume y) = 1
  exact (odBumpAt n a).integral_normed

private theorem odMollAt_compact (n : ℕ) (a : Space) :
    HasCompactSupport (odMollAt n a) := by
  exact (odBumpAt n a).hasCompactSupport_normed (μ := volume)

private theorem odMollAt_eq_zero {n : ℕ} {a y : Space}
    (h : odRadius n ≤ dist y a) :
    odMollAt n a y = 0 := by
  change (odBumpAt n a).normed volume y = 0
  by_contra hne
  have h1 : y ∈ Function.support ((odBumpAt n a).normed volume) := hne
  rw [(odBumpAt n a).support_normed_eq, Metric.mem_ball] at h1
  exact absurd h1 (not_lt.mpr h)

/-- A normalized tensor kernel supported in a shrinking product of balls. -/
private noncomputable def odTensorMoll {k : ℕ} (n : ℕ)
    (a v : Fin k → Space) : ℝ :=
  ∏ i, odMollAt n (a i) (v i)

private theorem odTensorMoll_nonneg {k : ℕ} (n : ℕ)
    (a v : Fin k → Space) :
    0 ≤ odTensorMoll n a v := by
  exact Finset.prod_nonneg fun i _ => odMollAt_nonneg n (a i) (v i)

private theorem od_continuous_tensorMoll {k : ℕ} (n : ℕ)
    (a : Fin k → Space) :
    Continuous (odTensorMoll n a) := by
  unfold odTensorMoll
  exact continuous_finset_prod _ fun i _ =>
    (odMollAt n (a i)).continuous.comp (continuous_apply i)

private theorem od_integral_tensorMoll {k : ℕ} (n : ℕ)
    (a : Fin k → Space) :
    (∫ v, odTensorMoll n a v) = 1 := by
  unfold odTensorMoll
  rw [integral_fin_nat_prod_volume_eq_prod
    (fun (i : Fin k) (y : Space) => odMollAt n (a i) y)]
  simp only [od_integral_mollAt, Finset.prod_const_one]

private theorem od_integrable_tensorMoll {k : ℕ} (n : ℕ)
    (a : Fin k → Space) :
    Integrable (odTensorMoll n a) := by
  by_contra h
  have hz : (∫ v, odTensorMoll n a v) = 0 := integral_undef h
  rw [od_integral_tensorMoll] at hz
  exact one_ne_zero hz

private theorem odTensorMoll_eq_zero {k : ℕ} {n : ℕ}
    {a v : Fin k → Space}
    (h : ∃ i, odRadius n ≤ dist (v i) (a i)) :
    odTensorMoll n a v = 0 := by
  classical
  obtain ⟨i, hi⟩ := h
  unfold odTensorMoll
  exact Finset.prod_eq_zero (Finset.mem_univ i) (odMollAt_eq_zero hi)

/-- An error bound on the support of a tensor kernel bounds its averaging error. -/
private theorem od_tensor_moll_average {k : ℕ}
    {F : (Fin k → Space) → ℝ}
    (hF : AEStronglyMeasurable F volume) {L η : ℝ}
    (n : ℕ) (a : Fin k → Space)
    (h : ∀ v, (∀ i, dist (v i) (a i) < odRadius n) → |F v - L| ≤ η) :
    Integrable (fun v => odTensorMoll n a v * F v) ∧
      |(∫ v, odTensorMoll n a v * F v) - L| ≤ η := by
  classical
  have hint : Integrable (fun v => odTensorMoll n a v * F v) := by
    refine ((od_integrable_tensorMoll n a).mul_const (|L| + η)).mono'
      ((od_continuous_tensorMoll n a).aestronglyMeasurable.mul hF)
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (odTensorMoll_nonneg n a v)]
    by_cases hv : ∀ i, dist (v i) (a i) < odRadius n
    · refine mul_le_mul_of_nonneg_left ?_ (odTensorMoll_nonneg n a v)
      have h1 := abs_sub_abs_le_abs_sub (F v) L
      linarith [h v hv]
    · push_neg at hv
      rw [odTensorMoll_eq_zero hv, zero_mul, zero_mul]
  refine ⟨hint, ?_⟩
  have h1 :
      (∫ v, odTensorMoll n a v * F v) - L =
        ∫ v, odTensorMoll n a v * (F v - L) := by
    simp only [mul_sub]
    rw [integral_sub hint ((od_integrable_tensorMoll n a).mul_const L),
      integral_mul_const, od_integral_tensorMoll, one_mul]
  rw [h1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((od_integrable_tensorMoll n a).mul_const η)
    (Eventually.of_forall fun v => ?_)).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (odTensorMoll_nonneg n a v)]
    by_cases hv : ∀ i, dist (v i) (a i) < odRadius n
    · exact mul_le_mul_of_nonneg_left (h v hv) (odTensorMoll_nonneg n a v)
    · push_neg at hv
      rw [odTensorMoll_eq_zero hv, zero_mul, zero_mul]
  · rw [integral_mul_const, od_integral_tensorMoll, one_mul]

/-- Tensor averages converge at every point of continuity. -/
private theorem od_tendsto_tensor_moll_average {k : ℕ}
    {F : (Fin k → Space) → ℝ}
    (hF : AEStronglyMeasurable F volume)
    {a : Fin k → Space} (hcont : ContinuousAt F a) :
    Tendsto (fun n => ∫ v, odTensorMoll n a v * F v)
      atTop (𝓝 (F a)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ :=
    Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  filter_upwards [od_tendsto_radius.eventually_lt_const hδ] with n hn
  rw [Real.dist_eq]
  refine lt_of_le_of_lt
    (od_tensor_moll_average hF (L := F a) (η := ε / 2) n a
      (fun v hv => ?_)).2
    (half_lt_self hε)
  have hnorm : ‖v - a‖ ≤ odRadius n := by
    apply (pi_norm_le_iff_of_nonneg (odRadius_pos n).le).2
    intro i
    simpa only [Pi.sub_apply, dist_eq_norm] using (hv i).le
  exact (h (by
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hnorm hn)).le

/-- The mollifier reduction: vanishing against overlaps implies vanishing against
products of compactly supported Schwartz functions on the separate coordinates. -/
private theorem od_integral_products_eq_zero {k : ℕ}
    {U : (Fin k → Space) → ℝ} (hU : Integrable U)
    (h : ∀ f : Fin (k + 1) → 𝓢(Space, ℝ),
      (∀ i, HasCompactSupport (f i)) →
        ∫ v, testOverlap f v * U v = 0) :
    ∀ g : Fin k → 𝓢(Space, ℝ), (∀ i, HasCompactSupport (g i)) →
      ∫ v, (∏ i, g i (v i)) * U v = 0 := by
  classical
  intro g hg
  choose B hB0 hB using fun i => od_schwartz_bound (g i) (hg i)
  have hcont (v : Fin k → Space) :
      Continuous (fun u : Space => ∏ i : Fin k, g i (u + v i)) := by
    exact continuous_finset_prod _ fun i _ =>
      (g i).continuous.comp (continuous_id.add continuous_const)
  have hfun (n : ℕ) :
      ∀ i : Fin (k + 1),
        HasCompactSupport
          (((Fin.cons (odMoll n) g :
            Fin (k + 1) → 𝓢(Space, ℝ)) i) : Space → ℝ) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using odMoll_compact n
    · simpa only [Fin.cons_succ] using hg j
  have hpoint (v : Fin k → Space) :
      Tendsto (fun n => testOverlap (Fin.cons (odMoll n) g) v)
        atTop (𝓝 (∏ i, g i (v i))) := by
    simpa only [testOverlap, Fin.cons_zero, Fin.cons_succ, zero_add] using
      (od_tendsto_moll_average
        (hcont v).aestronglyMeasurable (hcont v).continuousAt)
  have hbound (n : ℕ) (v : Fin k → Space) :
      |testOverlap (Fin.cons (odMoll n) g) v| ≤ ∏ i, B i := by
    have hav :=
      od_moll_average (hcont v).aestronglyMeasurable
        (L := 0) (η := ∏ i, B i) n
        (fun u _ => by
          simpa only [sub_zero] using
            od_product_bound g hB (fun i => u + v i))
    simpa only [testOverlap, Fin.cons_zero, Fin.cons_succ, sub_zero] using hav.2
  have hconv :=
    tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure (Fin k → Space)))
      (F := fun (n : ℕ) v =>
        testOverlap (Fin.cons (odMoll n) g) v * U v)
      (f := fun v => (∏ i, g i (v i)) * U v)
      (l := atTop)
      (fun v => (∏ i, B i) * |U v|)
      (Eventually.of_forall fun n =>
        (od_continuous_testOverlap _ (hfun n)).aestronglyMeasurable.mul
          hU.aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hbound n v) (abs_nonneg _))
      (hU.abs.const_mul (∏ i, B i))
      (Eventually.of_forall fun v => (hpoint v).mul_const (U v))
  have hzero (n : ℕ) :
      (∫ v, testOverlap (Fin.cons (odMoll n) g) v * U v) = 0 :=
    h _ (hfun n)
  apply tendsto_nhds_unique hconv
  simpa only [hzero] using
    (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

private theorem od_integral_fin_zero (G : (Fin 0 → Space) → ℝ) :
    (∫ v, G v) = G 0 := by
  letI : ∀ i : Fin 0, IsProbabilityMeasure (volume : Measure Space) :=
    fun i => Fin.elim0 i
  calc
    (∫ v, G v) = ∫ _ : Fin 0 → Space, G 0 := by
      exact integral_congr_ae
        (Eventually.of_forall fun v =>
          congrArg G (Subsingleton.elim v 0))
    _ = G 0 := by simp

/-- Translation of the normalized bump reduces its center to zero. -/
private theorem odMollAt_translate (n : ℕ) (a y : Space) :
    odMollAt n a y = odMoll n (y - a) := by
  have hraw (x : Space) :
      (odBumpAt n a) x = (odBump n) (x - a) := by
    change
      (someContDiffBumpBase Space).toFun
          (odRadius n / (odRadius n / 2))
          ((odRadius n / 2)⁻¹ • (x - a)) =
        (someContDiffBumpBase Space).toFun
          (odRadius n / (odRadius n / 2))
          ((odRadius n / 2)⁻¹ • ((x - a) - 0))
    rw [sub_zero]
  have hint :
      (∫ x : Space, (odBumpAt n a) x) =
        ∫ x : Space, (odBump n) x := by
    simp_rw [hraw]
    first
    | exact integral_sub_right_eq_self (fun x : Space => (odBump n) x) a
    | simpa only [sub_eq_add_neg] using
        (integral_add_right_eq_self (fun x : Space => (odBump n) x) (-a))
  change
    (odBumpAt n a).normed volume y =
      (odBump n).normed volume (y - a)
  simp only [ContDiffBump.normed_def]
  rw [hint, hraw]

private theorem odMollAt_symm (n : ℕ) (a y : Space) :
    odMollAt n a y = odMollAt n y a := by
  rw [odMollAt_translate, odMollAt_translate]
  change (odBump n).normed volume (y - a) =
    (odBump n).normed volume (a - y)
  simpa only [neg_sub] using
    ((odBump n).normed_neg (μ := volume) (a - y))

private theorem odTensorMoll_symm {k : ℕ} (n : ℕ)
    (a v : Fin k → Space) :
    odTensorMoll n a v = odTensorMoll n v a := by
  unfold odTensorMoll
  apply Finset.prod_congr rfl
  intro i hi
  exact odMollAt_symm n (a i) (v i)

private theorem od_continuous_tensorMoll_joint {k : ℕ} (n : ℕ) :
    Continuous
      (fun p : (Fin k → Space) × (Fin k → Space) =>
        odTensorMoll n p.1 p.2) := by
  unfold odTensorMoll
  refine continuous_finset_prod _ fun i _ => ?_
  simp only [odMollAt_translate]
  exact (odMoll n).continuous.comp
    (((continuous_apply i).comp continuous_snd).sub
      ((continuous_apply i).comp continuous_fst))

private theorem od_tensorMoll_uniform_bound {k : ℕ} (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a v : Fin k → Space, |odTensorMoll n a v| ≤ C := by
  classical
  obtain ⟨B, hB0, hB⟩ :=
    od_schwartz_bound (odMoll n) (odMoll_compact n)
  refine ⟨∏ _i : Fin k, B,
    Finset.prod_nonneg (fun _ _ => hB0), ?_⟩
  intro a v
  unfold odTensorMoll
  simp only [odMollAt_translate]
  exact od_product_bound (fun _ : Fin k => odMoll n)
    (B := fun _ => B) (fun _ x => hB x) (fun i => v i - a i)

/-- Transposition of a tensor-mollifier pairing. The kernel is symmetric, and
Fubini transfers its action from an integrable function to a compactly supported
continuous test. -/
private theorem od_tensor_moll_pairing {k : ℕ}
    (n : ℕ) {U F : (Fin k → Space) → ℝ}
    (hU : Integrable U) (hF : Continuous F)
    (hFc : HasCompactSupport F) :
    Integrable
        (fun v => (∫ a, odTensorMoll n v a * F a) * U v) ∧
      (∫ v, (∫ a, odTensorMoll n v a * F a) * U v) =
        ∫ a, F a * (∫ v, odTensorMoll n a v * U v) := by
  have hFi : Integrable F := by
    first
    | exact hF.integrable_of_hasCompactSupport hFc
    | exact hFc.integrable hF
    | exact hFc.integrable hF.aestronglyMeasurable
  obtain ⟨C, hC0, hC⟩ := od_tensorMoll_uniform_bound (k := k) n
  have hUm :
      AEStronglyMeasurable
        (fun p : (Fin k → Space) × (Fin k → Space) => U p.1)
        (volume.prod volume) := by
    first
    | exact hU.aestronglyMeasurable.comp_fst
    | exact hU.aestronglyMeasurable.comp_fst _
  have hprod :
      Integrable
        (fun p : (Fin k → Space) × (Fin k → Space) =>
          odTensorMoll n p.1 p.2 * F p.2 * U p.1)
        (volume.prod volume) := by
    refine ((hU.abs.mul_prod hFi.abs).const_mul C).mono' ?_ ?_
    · exact
        ((od_continuous_tensorMoll_joint n).aestronglyMeasurable.mul
          (hF.comp continuous_snd).aestronglyMeasurable).mul hUm
    · refine Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc
        |odTensorMoll n p.1 p.2| * |F p.2| * |U p.1| ≤
            C * |F p.2| * |U p.1| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hC p.1 p.2) (abs_nonneg _))
            (abs_nonneg _)
        _ = C * (|U p.1| * |F p.2|) := by ring
  have hout :
      Integrable
        (fun v : Fin k → Space =>
          ∫ a, odTensorMoll n v a * F a * U v) := by
    first
    | exact hprod.integral_prod_right
    | exact hprod.integral_prod_left
  refine ⟨?_, ?_⟩
  · simpa only [integral_mul_const] using hout
  · calc
      (∫ v, (∫ a, odTensorMoll n v a * F a) * U v) =
          ∫ v, ∫ a, odTensorMoll n v a * F a * U v := by
        simp only [integral_mul_const]
      _ = ∫ a, ∫ v, odTensorMoll n v a * F a * U v :=
        integral_integral_swap hprod
      _ = ∫ a, F a * (∫ v, odTensorMoll n a v * U v) := by
        apply integral_congr_ae
        refine Eventually.of_forall fun a => ?_
        calc
          (∫ v, odTensorMoll n v a * F a * U v) =
              ∫ v, F a * (odTensorMoll n a v * U v) := by
            apply integral_congr_ae
            refine Eventually.of_forall fun v => ?_
            change odTensorMoll n v a * F a * U v =
              F a * (odTensorMoll n a v * U v)
            rw [odTensorMoll_symm n v a]
            ring
          _ = F a * (∫ v, odTensorMoll n a v * U v) := by
            rw [integral_const_mul]

/-- The remaining approximate-identity separation step only needs the explicit
normalized tensor kernels, rather than arbitrary products of tests. -/
private theorem od_ae_eq_zero_of_tensor_averages {k : ℕ}
    {U : (Fin (k + 1) → Space) → ℝ} (hU : Integrable U)
    (h : ∀ (n : ℕ) (a : Fin (k + 1) → Space),
      ∫ v, odTensorMoll n a v * U v = 0) :
    U =ᵐ[volume] 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hU.locallyIntegrable
  intro F hFd hFc
  obtain ⟨a₀, ha₀⟩ :=
    hFd.continuous.norm.exists_forall_ge_of_hasCompactSupport hFc.norm
  let C : ℝ := ‖F a₀‖
  have hC (v : Fin (k + 1) → Space) : |F v| ≤ C := by
    simpa only [C, Real.norm_eq_abs] using ha₀ v
  let A : ℕ → (Fin (k + 1) → Space) → ℝ :=
    fun n v => ∫ a, odTensorMoll n v a * F a
  have hint (n : ℕ) : Integrable (fun v => A n v * U v) := by
    exact (od_tensor_moll_pairing n hU hFd.continuous hFc).1
  have hzero (n : ℕ) : (∫ v, A n v * U v) = 0 := by
    change (∫ v, (∫ a, odTensorMoll n v a * F a) * U v) = 0
    rw [(od_tensor_moll_pairing n hU hFd.continuous hFc).2]
    simp only [h, mul_zero, integral_zero]
  have hbound (n : ℕ) (v : Fin (k + 1) → Space) :
      |A n v| ≤ C := by
    have hav :=
      od_tensor_moll_average hFd.continuous.aestronglyMeasurable
        (L := 0) (η := C) n v
        (fun a _ => by simpa only [sub_zero] using hC a)
    simpa only [A, sub_zero] using hav.2
  have hpoint (v : Fin (k + 1) → Space) :
      Tendsto (fun n => A n v) atTop (𝓝 (F v)) := by
    exact od_tendsto_tensor_moll_average
      hFd.continuous.aestronglyMeasurable hFd.continuous.continuousAt
  have hconv :=
    tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure (Fin (k + 1) → Space)))
      (F := fun (n : ℕ) v => A n v * U v)
      (f := fun v => F v * U v)
      (l := atTop)
      (fun v => C * |U v|)
      (Eventually.of_forall fun n => (hint n).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hbound n v) (abs_nonneg _))
      (hU.abs.const_mul C)
      (Eventually.of_forall fun v => (hpoint v).mul_const (U v))
  have htest : (∫ v, F v * U v) = 0 := by
    apply tendsto_nhds_unique hconv
    simpa only [hzero] using
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  simpa only [smul_eq_mul] using htest

/-- The positive-dimensional product-separation step. -/
private theorem od_ae_eq_zero_of_products_succ {k : ℕ}
    {U : (Fin (k + 1) → Space) → ℝ} (hU : Integrable U)
    (h : ∀ g : Fin (k + 1) → 𝓢(Space, ℝ),
      (∀ i, HasCompactSupport (g i)) →
        ∫ v, (∏ i, g i (v i)) * U v = 0) :
    U =ᵐ[volume] 0 := by
  apply od_ae_eq_zero_of_tensor_averages hU
  intro n a
  exact h (fun i => odMollAt n (a i))
    (fun i => odMollAt_compact n (a i))

/-- The remaining separation step no longer involves overlaps or a common translation. -/
private theorem od_ae_eq_zero_of_products {k : ℕ}
    {U : (Fin k → Space) → ℝ} (hU : Integrable U)
    (h : ∀ g : Fin k → 𝓢(Space, ℝ), (∀ i, HasCompactSupport (g i)) →
      ∫ v, (∏ i, g i (v i)) * U v = 0) :
    U =ᵐ[volume] 0 := by
  cases k with
  | zero =>
      have hzero : (∫ v, U v) = 0 := by
        simpa using h (fun _ => 0) (by
          intro i
          exact Fin.elim0 i)
      rw [od_integral_fin_zero] at hzero
      exact Eventually.of_forall fun v =>
        (congrArg U (Subsingleton.elim v 0)).trans hzero
  | succ k =>
      exact od_ae_eq_zero_of_products_succ hU h

/-- An integrable function that vanishes against all overlaps of compactly supported tests is zero. -/
theorem ae_eq_zero_of_testOverlap {k : ℕ} {U : (Fin k → Space) → ℝ} (hU : Integrable U)
    (h : ∀ f : Fin (k + 1) → 𝓢(Space, ℝ), (∀ i, HasCompactSupport (f i)) → ∫ v, testOverlap f v * U v = 0) :
    U =ᵐ[volume] 0 := by
  exact od_ae_eq_zero_of_products hU (od_integral_products_eq_zero hU h)

private theorem exists_inner_limit_on_span
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} {l : Filter ι} {x : ι → H} {T : Set H}
    (hlim : ∀ t ∈ T, ∃ a : ℝ,
      Tendsto (fun i => ⟪x i, t⟫_ℝ) l (𝓝 a)) :
    ∀ z ∈ Submodule.span ℝ T, ∃ a : ℝ,
      Tendsto (fun i => ⟪x i, z⟫_ℝ) l (𝓝 a) := by
  let S : Submodule ℝ H :=
    { carrier := {z | ∃ a : ℝ, Tendsto (fun i => ⟪x i, z⟫_ℝ) l (𝓝 a)}
      zero_mem' := by
        refine ⟨0, ?_⟩
        simpa only [inner_zero_right] using
          (tendsto_const_nhds :
            Tendsto (fun _ : ι => (0 : ℝ)) l (𝓝 0))
      add_mem' := by
        rintro z w ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨a + b, ?_⟩
        simpa only [inner_add_right] using ha.add hb
      smul_mem' := by
        intro r z hz
        rcases hz with ⟨a, ha⟩
        refine ⟨r * a, ?_⟩
        simpa only [inner_smul_right] using
          (tendsto_const_nhds.mul ha :
            Tendsto (fun i => r * ⟪x i, z⟫_ℝ) l (𝓝 (r * a))) }
  have hTS : T ⊆ (S : Set H) := by
    intro z hz
    exact hlim z hz
  have hspan : Submodule.span ℝ T ≤ S := Submodule.span_le.mpr hTS
  intro z hz
  exact hspan hz

private theorem exists_inner_limit_of_mem_closure
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {x : ι → H} {C : ℝ} (hx : ∀ᶠ i in l, ‖x i‖ ≤ C)
    {s : Set H}
    (hs : ∀ w ∈ s, ∃ a : ℝ,
      Tendsto (fun i => ⟪x i, w⟫_ℝ) l (𝓝 a))
    {z : H} (hz : z ∈ closure s) :
    ∃ a : ℝ, Tendsto (fun i => ⟪x i, z⟫_ℝ) l (𝓝 a) := by
  have hc : Cauchy (Filter.map (fun i => ⟪x i, z⟫_ℝ) l) := by
    refine Metric.cauchy_iff.2 ⟨by infer_instance, ?_⟩
    intro ε hε
    obtain ⟨w, hw, hzw⟩ :=
      Metric.mem_closure_iff.mp hz
        (ε / (4 * (|C| + 1))) (by positivity)
    have hn : ‖z - w‖ < ε / (4 * (|C| + 1)) := by
      first
      | simpa only [dist_eq_norm] using hzw
      | simpa only [dist_eq_norm, norm_sub_rev] using hzw
    have herr : |C| * ‖z - w‖ < ε / 4 := by
      have hden : 0 < 4 * (|C| + 1) := by positivity
      have hmul := (lt_div_iff₀ hden).mp hn
      nlinarith [norm_nonneg (z - w)]
    obtain ⟨a, ha⟩ := hs w hw
    have hnear : ∀ᶠ i in l, dist ⟪x i, w⟫_ℝ a < ε / 4 :=
      (Metric.tendsto_nhds.mp ha) (ε / 4) (by positivity)
    refine ⟨Metric.ball a (ε / 2), ?_, ?_⟩
    · change ∀ᶠ i in l, dist ⟪x i, z⟫_ℝ a < ε / 2
      filter_upwards [hx, hnear] with i hi hia
      have hdiff :
          dist ⟪x i, z⟫_ℝ ⟪x i, w⟫_ℝ ≤ |C| * ‖z - w‖ := by
        calc
          dist ⟪x i, z⟫_ℝ ⟪x i, w⟫_ℝ = ‖⟪x i, z - w⟫_ℝ‖ := by
            rw [dist_eq_norm, inner_sub_right]
          _ ≤ ‖x i‖ * ‖z - w‖ := norm_inner_le_norm _ _
          _ ≤ |C| * ‖z - w‖ :=
            mul_le_mul_of_nonneg_right
              (hi.trans (le_abs_self C)) (norm_nonneg _)
      calc
        dist ⟪x i, z⟫_ℝ a ≤
            dist ⟪x i, z⟫_ℝ ⟪x i, w⟫_ℝ + dist ⟪x i, w⟫_ℝ a :=
          dist_triangle _ _ _
        _ < ε / 2 := by linarith
    · intro b hb c hc
      have hb' : dist b a < ε / 2 := hb
      have hc' : dist c a < ε / 2 := hc
      have hbc : dist b c < ε := by
        calc
          dist b c ≤ dist b a + dist a c := dist_triangle _ _ _
          _ < ε := by
            rw [dist_comm a c]
            linarith
      first
      | exact hbc
      | exact le_of_lt hbc
  first
  | exact cauchy_map_iff_exists_tendsto.mp hc
  | exact cauchy_iff_exists_le_nhds.mp hc
  | exact CompleteSpace.complete hc
  | exact CompleteSpace.complete _ hc

/-- Bounded vectors of a Hilbert space whose scalar products with a set with dense span converge have a
weak limit. -/
theorem exists_weak_limit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → H} {C : ℝ} (hx : ∀ᶠ i in l, ‖x i‖ ≤ C) {T : Set H}
    (hT : (Submodule.span ℝ T).topologicalClosure = ⊤) (hlim : ∀ t ∈ T, ∃ a : ℝ, Tendsto (fun i => ⟪x i, t⟫_ℝ) l (𝓝 a)) :
    ∃ y : H, ∀ z, Tendsto (fun i => ⟪x i, z⟫_ℝ) l (𝓝 ⟪y, z⟫_ℝ) := by
  classical
  have hconv (z : H) :
      ∃ a : ℝ, Tendsto (fun i => ⟪x i, z⟫_ℝ) l (𝓝 a) := by
    refine exists_inner_limit_of_mem_closure hx
      (exists_inner_limit_on_span hlim) ?_
    change z ∈ (Submodule.span ℝ T).topologicalClosure
    rw [hT]
    trivial
  let a : H → ℝ := fun z => Classical.choose (hconv z)
  have ha (z : H) :
      Tendsto (fun i => ⟪x i, z⟫_ℝ) l (𝓝 (a z)) :=
    Classical.choose_spec (hconv z)
  let L : H →ₗ[ℝ] ℝ :=
    { toFun := a
      map_add' := by
        intro z w
        apply tendsto_nhds_unique (ha (z + w))
        simpa only [inner_add_right] using (ha z).add (ha w)
      map_smul' := by
        intro r z
        change a (r • z) = r * a z
        apply tendsto_nhds_unique (ha (r • z))
        simpa only [inner_smul_right] using
          (tendsto_const_nhds.mul (ha z) :
            Tendsto (fun i => r * ⟪x i, z⟫_ℝ) l (𝓝 (r * a z))) }
  have hbound : ∀ z : H, ‖L z‖ ≤ C * ‖z‖ := by
    intro z
    change ‖a z‖ ≤ C * ‖z‖
    apply le_of_tendsto (ha z).norm
    filter_upwards [hx] with i hi
    exact (norm_inner_le_norm (x i) z).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg z))
  let F : H →L[ℝ] ℝ := L.mkContinuous C hbound
  refine ⟨(InnerProductSpace.toDual ℝ H).symm F, ?_⟩
  intro z
  have hrepr :
      ⟪(InnerProductSpace.toDual ℝ H).symm F, z⟫_ℝ = F z := by
    exact congrArg (fun g : H →L[ℝ] ℝ => g z)
      ((InnerProductSpace.toDual ℝ H).apply_symm_apply F)
  rw [hrepr]
  exact ha z

/-- The dominated-limit assertion on the one-point, zero-dimensional space. -/
private theorem od_exists_dominated_weak_limit_zero
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {w : ι → (Fin 0 → Space) → ℝ} {m : (Fin 0 → Space) → ℝ}
    (hm : Integrable m) (hm0 : ∀ v, 0 < m v)
    (hw : ∀ᶠ i in l, AEStronglyMeasurable (w i) volume ∧ ∀ᵐ v, |w i v| ≤ m v)
    (hlim : ∀ f : Fin (0 + 1) → 𝓢(Space, ℝ),
      (∀ i, HasCompactSupport (f i)) →
        ∃ a : ℝ, Tendsto (fun i => ∫ v, testOverlap f v * w i v) l (𝓝 a)) :
    ∃ U : (Fin 0 → Space) → ℝ, Integrable U ∧ (∀ᵐ v, |U v| ≤ m v) ∧
      ∀ φ : (Fin 0 → Space) → ℝ, Measurable φ → (∃ C, ∀ v, |φ v| ≤ C) →
        Tendsto (fun i => ∫ v, φ v * w i v) l (𝓝 (∫ v, φ v * U v)) := by
  letI : ∀ i : Fin 0, IsProbabilityMeasure (volume : Measure Space) :=
    fun i => Fin.elim0 i
  let f : Fin (0 + 1) → 𝓢(Space, ℝ) := fun _ => odMoll 0
  have hf : ∀ i, HasCompactSupport (f i) := by
    intro i
    exact odMoll_compact 0
  have hoverlap (v : Fin 0 → Space) : testOverlap f v = 1 := by
    simpa [testOverlap, f] using od_integral_moll 0
  obtain ⟨a, ha⟩ := hlim f hf
  have ha0 : Tendsto (fun i => w i 0) l (𝓝 a) := by
    simpa only [hoverlap, one_mul, od_integral_fin_zero] using ha
  have hab : |a| ≤ m 0 := by
    apply le_of_tendsto ha0.abs
    filter_upwards [hw] with i hi
    obtain ⟨v, hv⟩ := hi.2.exists
    simpa only [Subsingleton.elim v (0 : Fin 0 → Space)] using hv
  refine ⟨(fun _ => a), integrable_const a, ?_, ?_⟩
  · refine Eventually.of_forall fun v => ?_
    calc
      |a| ≤ m 0 := hab
      _ = m v := congrArg m (Subsingleton.elim _ _)
  · intro φ hφ hφb
    simpa only [od_integral_fin_zero] using ha0.const_mul (φ 0)

/-- A positive integrable function has an everywhere-positive measurable version. -/
private theorem od_measurable_pos_version
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m : α → ℝ} (hm : Integrable m μ) (hm0 : ∀ v, 0 < m v) :
    ∃ ρ : α → ℝ, Measurable ρ ∧ Integrable ρ μ ∧
      (∀ v, 0 < ρ v) ∧ ρ =ᵐ[μ] m := by
  classical
  let hf := hm.aestronglyMeasurable
  let r : α → ℝ := hf.mk m
  have hrm : Measurable r := hf.stronglyMeasurable_mk.measurable
  let ρ : α → ℝ := fun v => if 0 < r v then r v else 1
  have hρm : Measurable ρ := by
    dsimp only [ρ]
    first
    | exact Measurable.ite
        (measurableSet_lt measurable_const hrm) hrm measurable_const
    | exact hrm.ite
        (measurableSet_lt measurable_const hrm) measurable_const
  have hρ0 : ∀ v, 0 < ρ v := by
    intro v
    dsimp only [ρ]
    split_ifs with hv
    · exact hv
    · norm_num
  have heq : ρ =ᵐ[μ] m := by
    filter_upwards [hf.ae_eq_mk] with v hv
    change m v = r v at hv
    change (if 0 < r v then r v else 1) = m v
    rw [← hv, if_pos (hm0 v)]
  exact ⟨ρ, hρm, hm.congr heq.symm, hρ0, heq⟩

/-- A function bounded by one almost everywhere has a measurable version bounded
by one everywhere. -/
private theorem od_measurable_unit_version
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hb : ∀ᵐ v ∂μ, |f v| ≤ 1) :
    ∃ g : α → ℝ, Measurable g ∧ (∀ v, |g v| ≤ 1) ∧ g =ᵐ[μ] f := by
  let r : α → ℝ := hf.mk f
  let g : α → ℝ := fun v => max (-1) (min 1 (r v))
  refine ⟨g, ?_, ?_, ?_⟩
  · exact measurable_const.max
      (measurable_const.min hf.stronglyMeasurable_mk.measurable)
  · intro v
    change |max (-1 : ℝ) (min 1 (r v))| ≤ 1
    refine abs_le.mpr ⟨le_max_left _ _, ?_⟩
    exact max_le (by norm_num) (min_le_left _ _)
  · filter_upwards [hf.ae_eq_mk, hb] with v hv hfv
    change f v = r v at hv
    change max (-1 : ℝ) (min 1 (r v)) = f v
    rw [← hv, min_eq_right (abs_le.mp hfv).2,
      max_eq_right (abs_le.mp hfv).1]

private theorem od_integrable_mul_of_unit_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m f : α → ℝ} (hm : Integrable m μ) (hm0 : ∀ v, 0 ≤ m v)
    (hf : AEStronglyMeasurable f μ) (hfb : ∀ᵐ v ∂μ, |f v| ≤ 1) :
    Integrable (fun v => f v * m v) μ ∧
      (∀ᵐ v ∂μ, |f v * m v| ≤ m v) := by
  have hb : ∀ᵐ v ∂μ, |f v * m v| ≤ m v := by
    filter_upwards [hfb] with v hv
    rw [abs_mul, abs_of_nonneg (hm0 v)]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hv (hm0 v)
  refine ⟨hm.mono' (hf.mul hm.aestronglyMeasurable) ?_, hb⟩
  simpa only [Real.norm_eq_abs] using hb

/-- Integrability for a real nonnegative density, with multiplication on the right. -/
private theorem od_density_integrable_iff
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m : α → ℝ} (hmm : Measurable m) (hm0 : ∀ v, 0 ≤ m v)
    (F : α → ℝ) :
    Integrable F (μ.withDensity (fun v => ENNReal.ofReal (m v))) ↔
      Integrable (fun v => F v * m v) μ := by
  have hd : Measurable (fun v => ENNReal.ofReal (m v)) := by
    fun_prop
  have hto (v : α) : (ENNReal.ofReal (m v)).toReal = m v :=
    ENNReal.toReal_ofReal (hm0 v)
  simpa only [hto, smul_eq_mul, mul_comm] using
    (integrable_withDensity_iff_integrable_smul'
      (μ := μ) (g := F) hd (by simp))

/-- Integration for a real nonnegative density, with multiplication on the right. -/
private theorem od_density_integral
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m : α → ℝ} (hmm : Measurable m) (hm0 : ∀ v, 0 ≤ m v)
    (F : α → ℝ) :
    (∫ v, F v ∂(μ.withDensity (fun v => ENNReal.ofReal (m v)))) =
      ∫ v, F v * m v ∂μ := by
  have hd : Measurable (fun v => ENNReal.ofReal (m v)) := by
    fun_prop
  have hto (v : α) : (ENNReal.ofReal (m v)).toReal = m v :=
    ENNReal.toReal_ofReal (hm0 v)
  first
  | simpa only [hto, smul_eq_mul, mul_comm] using
      (integral_withDensity_eq_integral_toReal_smul
        (μ := μ) hd (by simp) F)
  | simpa only [hto, smul_eq_mul, mul_comm] using
      (integral_withDensity_eq_integral_toReal_smul
        (μ := μ) hd F (by simp))

/-- Bounded measurable real functions belong to `L²` on a finite measure space. -/
private theorem od_bounded_memLp
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f : α → ℝ} (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ v, |f v| ≤ C) :
    MemLp f 2 ν := by
  obtain ⟨C, hC⟩ := hb
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun v => by
      simpa only [Real.norm_eq_abs] using hC v)

/-- An `L²` function is integrable on a finite measure space. -/
private theorem od_lp_integrable
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    (z : Lp ℝ 2 ν) :
    Integrable (fun v => z v) ν := by
  have hz : MemLp (fun v => z v) 2 ν := by
    first
    | exact Lp.memLp z
    | exact lt_top_iff_ne_top.mpr (Lp.eLpNorm_ne_top z)
  refine (hz.integrable_sq.add (integrable_const (1 : ℝ))).mono'
    (Lp.aestronglyMeasurable z) (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs]
  change |z v| ≤ z v ^ 2 + 1
  nlinarith [sq_nonneg (|z v| - 1), sq_abs (z v), abs_nonneg (z v)]

/-- Pairing with a `toLp` class is the corresponding integral. -/
private theorem od_lp_inner_bounded_test
    {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 ν) (z : Lp ℝ 2 ν) :
    ⟪z, hf.toLp f⟫_ℝ = ∫ v, f v * z v ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hf] with v hv
  simp [hv, mul_comm]

/-- A coarse common `L²` norm bound suffices for weak compactness. -/
private theorem od_unit_toLp_norm_le
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f : α → ℝ} (hf : MemLp f 2 ν) (hb : ∀ v, |f v| ≤ 1) :
    ‖hf.toLp f‖ ≤ ν.real univ + 1 := by
  have hsq : ‖hf.toLp f‖ ^ 2 ≤ ν.real univ := by
    rw [← real_inner_self_eq_norm_sq, od_lp_inner_bounded_test hf]
    calc
      (∫ v, f v * (hf.toLp f) v ∂ν) = ∫ v, f v ^ 2 ∂ν := by
        apply integral_congr_ae
        filter_upwards [MemLp.coeFn_toLp hf] with v hv
        rw [hv, pow_two]
      _ ≤ ∫ _ : α, (1 : ℝ) ∂ν := by
        apply integral_mono hf.integrable_sq (integrable_const 1)
        intro v
        obtain ⟨hl, hu⟩ := abs_le.mp (hb v)
        nlinarith
      _ = ν.real univ := by simp
  have hν : 0 ≤ ν.real univ := ENNReal.toReal_nonneg
  nlinarith [sq_nonneg (‖hf.toLp f‖ - 1)]

/-- Separation of integrable functions implies density of the bounded tests in `L²`. -/
private theorem od_dense_bounded_tests
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {J : Type*} (ψ : J → α → ℝ)
    (ht : ∀ j, MemLp (ψ j) 2 ν)
    (hsep : ∀ U : α → ℝ, Integrable U ν →
      (∀ j, ∫ v, ψ j v * U v ∂ν = 0) → U =ᵐ[ν] 0) :
    (Submodule.span ℝ (range (fun j => (ht j).toLp (ψ j)))).topologicalClosure = ⊤ := by
  first
  | apply (Submodule.topologicalClosure_eq_top_iff _).2
  | apply Submodule.topologicalClosure_eq_top_iff.mpr
  apply le_antisymm ?_ bot_le
  intro z hz
  have hzorth (j : J) : ⟪z, (ht j).toLp (ψ j)⟫_ℝ = 0 := by
    have htspan :
        (ht j).toLp (ψ j) ∈
          Submodule.span ℝ (range (fun j => (ht j).toLp (ψ j))) :=
      Submodule.subset_span (mem_range_self j)
    first
    | exact hz _ htspan
    | simpa only [real_inner_comm] using hz _ htspan
  have hzero : (fun v => z v) =ᵐ[ν] 0 := by
    apply hsep _ (od_lp_integrable z)
    intro j
    rw [← od_lp_inner_bounded_test (ht j) z]
    exact hzorth j
  have hn : ‖z‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc
      (∫ v, ⟪z v, z v⟫_ℝ ∂ν) = ∫ _ : α, (0 : ℝ) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hzero] with v hv
        simp [hv]
      _ = 0 := by simp
  have hnorm : ‖z‖ = 0 := by
    nlinarith [norm_nonneg z]
  simpa only [Submodule.mem_bot] using (norm_eq_zero.mp hnorm : z = 0)

/-- Multiplication by a measurable unit-bounded test preserves integrability. -/
private theorem od_lp_mul_unit_integrable
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    (z : Lp ℝ 2 ν) {f : α → ℝ}
    (hf : Measurable f) (hb : ∀ v, |f v| ≤ 1) :
    Integrable (fun v => f v * z v) ν := by
  refine (od_lp_integrable z).abs.mono'
    (hf.aestronglyMeasurable.mul (Lp.aestronglyMeasurable z))
    (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (hb v) (abs_nonneg (z v))

/-- The almost-everywhere order interval `[-1,1]` is closed under weak `L²` limits. -/
private theorem od_ae_unit_bound_of_weak_limit
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {x : ι → Lp ℝ 2 ν} {y : Lp ℝ 2 ν}
    (hx : ∀ᶠ i in l, ∀ᵐ v ∂ν, |x i v| ≤ 1)
    (hy : ∀ z : Lp ℝ 2 ν,
      Tendsto (fun i => ⟪x i, z⟫_ℝ) l (𝓝 ⟪y, z⟫_ℝ)) :
    ∀ᵐ v ∂ν, |y v| ≤ 1 := by
  classical
  let hyM := Lp.aestronglyMeasurable y
  let r : α → ℝ := hyM.mk (fun v => y v)
  have hr : Measurable r := hyM.stronglyMeasurable_mk.measurable
  have hre : (fun v => y v) =ᵐ[ν] r := hyM.ae_eq_mk
  let f : α → ℝ := fun v =>
    if 1 < r v then 1 else if r v < -1 then -1 else 0
  have hfm : Measurable f := by
    exact Measurable.ite (measurableSet_lt measurable_const hr)
      measurable_const (Measurable.ite (measurableSet_lt hr measurable_const)
        measurable_const measurable_const)
  have hfb (v : α) : |f v| ≤ 1 := by
    dsimp only [f]
    split_ifs <;> norm_num
  have hfL : MemLp f 2 ν := od_bounded_memLp hfm ⟨1, hfb⟩
  have hfi : Integrable (fun v => |f v|) ν := by
    refine (integrable_const (1 : ℝ)).mono'
      hfm.abs.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    simpa only [Real.norm_eq_abs, abs_abs] using hfb v
  have hp (z : Lp ℝ 2 ν) : Integrable (fun v => f v * z v) ν :=
    od_lp_mul_unit_integrable z hfm hfb
  have hc : Tendsto (fun i => ∫ v, f v * x i v ∂ν) l
      (𝓝 (∫ v, f v * y v ∂ν)) := by
    simpa only [od_lp_inner_bounded_test hfL] using hy (hfL.toLp f)
  have hle : (∫ v, f v * y v ∂ν) ≤ ∫ v, |f v| ∂ν := by
    apply le_of_tendsto hc
    filter_upwards [hx] with i hi
    apply integral_mono_ae (hp (x i)) hfi
    filter_upwards [hi] with v hv
    calc
      f v * x i v ≤ |f v * x i v| := le_abs_self _
      _ = |f v| * |x i v| := abs_mul _ _
      _ ≤ |f v| := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hv (abs_nonneg (f v))
  have hn : ∀ᵐ v ∂ν, 0 ≤ f v * y v - |f v| := by
    filter_upwards [hre] with v hv
    change y v = r v at hv
    dsimp only [f]
    rw [← hv]
    split_ifs <;> norm_num <;> linarith
  have hz : (∫ v, f v * y v - |f v| ∂ν) = 0 := by
    apply le_antisymm ?_ (integral_nonneg_of_ae hn)
    rw [integral_sub (hp y) hfi]
    linarith
  have hae :=
    (integral_eq_zero_iff_of_nonneg_ae hn ((hp y).sub hfi)).mp hz
  filter_upwards [hae, hre] with v hv hvr
  change f v * y v - |f v| = (0 : ℝ) at hv
  change y v = r v at hvr
  dsimp only [f] at hv
  rw [← hvr] at hv
  by_cases hu : 1 < y v
  · simp only [if_pos hu, one_mul, abs_one] at hv
    exfalso
    linarith
  · by_cases hl : y v < -1
    · simp only [if_neg hu, if_pos hl, neg_one_mul, abs_neg, abs_one] at hv
      exfalso
      linarith
    · exact abs_le.mpr ⟨le_of_not_gt hl, le_of_not_gt hu⟩

/-- The unweighted finite-measure unit-ball problem. A measurable, pointwise
bounded representative is requested so that it also works for the original measure. -/
private theorem od_exists_finite_unit_weak_limit_of_separating
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {J : Type*} (ψ : J → α → ℝ)
    (hψm : ∀ j, Measurable (ψ j))
    (hψb : ∀ j, ∃ C : ℝ, ∀ v, |ψ j v| ≤ C)
    (hsep : ∀ U : α → ℝ, Integrable U ν →
      (∀ j, ∫ v, ψ j v * U v ∂ν = 0) → U =ᵐ[ν] 0)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {q : ι → α → ℝ}
    (hqm : ∀ i, Measurable (q i))
    (hqb : ∀ i v, |q i v| ≤ 1)
    (hlim : ∀ j, ∃ a : ℝ,
      Tendsto (fun i => ∫ v, ψ j v * q i v ∂ν) l (𝓝 a)) :
    ∃ y : α → ℝ, Measurable y ∧ (∀ v, |y v| ≤ 1) ∧
      ∀ φ : α → ℝ, Measurable φ → (∃ C, ∀ v, |φ v| ≤ C) →
        Tendsto (fun i => ∫ v, φ v * q i v ∂ν) l
          (𝓝 (∫ v, φ v * y v ∂ν)) := by
  classical
  have ht (j : J) : MemLp (ψ j) 2 ν :=
    od_bounded_memLp (hψm j) (hψb j)
  have hq (i : ι) : MemLp (q i) 2 ν :=
    od_bounded_memLp (hqm i) ⟨1, hqb i⟩
  let x : ι → Lp ℝ 2 ν := fun i => (hq i).toLp (q i)
  let t : J → Lp ℝ 2 ν := fun j => (ht j).toLp (ψ j)
  have hx : ∀ᶠ i in l, ‖x i‖ ≤ ν.real univ + 1 :=
    Eventually.of_forall fun i => od_unit_toLp_norm_le (hq i) (hqb i)
  have htest (i : ι) (f : α → ℝ) (hf : MemLp f 2 ν) :
      ⟪x i, hf.toLp f⟫_ℝ = ∫ v, f v * q i v ∂ν := by
    rw [od_lp_inner_bounded_test hf]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (hq i)] with v hv
    change f v * ((hq i).toLp (q i)) v = f v * q i v
    rw [hv]
  have hT : (Submodule.span ℝ (range t)).topologicalClosure = ⊤ :=
    od_dense_bounded_tests ψ ht hsep
  have hlimT : ∀ z ∈ range t, ∃ a : ℝ,
      Tendsto (fun i => ⟪x i, z⟫_ℝ) l (𝓝 a) := by
    rintro z ⟨j, rfl⟩
    obtain ⟨a, ha⟩ := hlim j
    refine ⟨a, ?_⟩
    simpa only [t, htest] using ha
  obtain ⟨y, hy⟩ := exists_weak_limit hx hT hlimT
  have hxb : ∀ᶠ i in l, ∀ᵐ v ∂ν, |x i v| ≤ 1 := by
    refine Eventually.of_forall fun i => ?_
    filter_upwards [MemLp.coeFn_toLp (hq i)] with v hv
    change |((hq i).toLp (q i)) v| ≤ 1
    simpa only [hv] using hqb i v
  have hyb : ∀ᵐ v ∂ν, |y v| ≤ 1 :=
    od_ae_unit_bound_of_weak_limit hxb hy
  obtain ⟨g, hgm, hgb, hgeq⟩ :=
    od_measurable_unit_version (Lp.aestronglyMeasurable y) hyb
  refine ⟨g, hgm, hgb, ?_⟩
  intro φ hφ hφb
  have hφL : MemLp φ 2 ν := od_bounded_memLp hφ hφb
  have hrepr : ⟪y, hφL.toLp φ⟫_ℝ = ∫ v, φ v * g v ∂ν := by
    rw [od_lp_inner_bounded_test hφL]
    apply integral_congr_ae
    filter_upwards [hgeq] with v hv
    rw [hv]
  simpa only [htest, hrepr] using hy (hφL.toLp φ)

/-- The weighted unit-ball problem, with all input functions measurable and all
input bounds pointwise. This is the remaining Hilbert-space compactness step. -/
private theorem od_exists_unit_weak_limit_of_separating
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {J : Type*} (ψ : J → α → ℝ)
    (hψm : ∀ j, Measurable (ψ j))
    (hψb : ∀ j, ∃ C : ℝ, ∀ v, |ψ j v| ≤ C)
    (hsep : ∀ U : α → ℝ, Integrable U μ →
      (∀ j, ∫ v, ψ j v * U v ∂μ = 0) → U =ᵐ[μ] 0)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {q : ι → α → ℝ} {m : α → ℝ}
    (hmm : Measurable m) (hm : Integrable m μ) (hm0 : ∀ v, 0 < m v)
    (hqm : ∀ i, Measurable (q i))
    (hqb : ∀ i v, |q i v| ≤ 1)
    (hlim : ∀ j, ∃ a : ℝ,
      Tendsto (fun i => ∫ v, ψ j v * (q i v * m v) ∂μ) l (𝓝 a)) :
    ∃ y : α → ℝ, AEStronglyMeasurable y μ ∧ (∀ᵐ v ∂μ, |y v| ≤ 1) ∧
      ∀ φ : α → ℝ, Measurable φ → (∃ C, ∀ v, |φ v| ≤ C) →
        Tendsto (fun i => ∫ v, φ v * (q i v * m v) ∂μ) l
          (𝓝 (∫ v, φ v * (y v * m v) ∂μ)) := by
  let ν : Measure α := μ.withDensity (fun v => ENNReal.ofReal (m v))
  letI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hm.hasFiniteIntegral
  have htest (φ f : α → ℝ) :
      (∫ v, φ v * f v ∂ν) = ∫ v, φ v * (f v * m v) ∂μ := by
    calc
      (∫ v, φ v * f v ∂ν) = ∫ v, (φ v * f v) * m v ∂μ :=
        od_density_integral hmm (fun v => (hm0 v).le) _
      _ = ∫ v, φ v * (f v * m v) ∂μ := by
        simp only [mul_assoc]
  have hsepν : ∀ U : α → ℝ, Integrable U ν →
      (∀ j, ∫ v, ψ j v * U v ∂ν = 0) → U =ᵐ[ν] 0 := by
    intro U hU hz
    have hUi : Integrable (fun v => U v * m v) μ :=
      (od_density_integrable_iff hmm (fun v => (hm0 v).le) U).mp hU
    have hzμ : ∀ j, ∫ v, ψ j v * (U v * m v) ∂μ = 0 := by
      intro j
      rw [← htest (ψ j) U]
      exact hz j
    have heq := hsep (fun v => U v * m v) hUi hzμ
    have heqμ : U =ᵐ[μ] 0 := by
      filter_upwards [heq] with v hv
      exact (mul_eq_zero.mp hv).resolve_right (ne_of_gt (hm0 v))
    apply ae_iff.mpr
    exact withDensity_absolutelyContinuous μ _ (ae_iff.mp heqμ)
  have hlimν : ∀ j, ∃ a : ℝ,
      Tendsto (fun i => ∫ v, ψ j v * q i v ∂ν) l (𝓝 a) := by
    intro j
    obtain ⟨a, ha⟩ := hlim j
    exact ⟨a, by simpa only [htest] using ha⟩
  obtain ⟨y, hym, hyb, hyc⟩ :=
    od_exists_finite_unit_weak_limit_of_separating
      ψ hψm hψb hsepν hqm hqb hlimν
  refine ⟨y, hym.aestronglyMeasurable, Eventually.of_forall hyb, ?_⟩
  intro φ hφ hφb
  simpa only [htest] using hyc φ hφ hφb

/-- Abstract dominated weak compactness with a separating family of bounded measurable tests.
The measure-space and Hilbert-space argument is independent of overlaps. -/
private theorem od_exists_dominated_weak_limit_of_separating
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {J : Type*} (ψ : J → α → ℝ)
    (hψm : ∀ j, Measurable (ψ j))
    (hψb : ∀ j, ∃ C : ℝ, ∀ v, |ψ j v| ≤ C)
    (hsep : ∀ U : α → ℝ, Integrable U μ →
      (∀ j, ∫ v, ψ j v * U v ∂μ = 0) → U =ᵐ[μ] 0)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {w : ι → α → ℝ} {m : α → ℝ}
    (hm : Integrable m μ) (hm0 : ∀ v, 0 < m v)
    (hw : ∀ᶠ i in l, AEStronglyMeasurable (w i) μ ∧ ∀ᵐ v ∂μ, |w i v| ≤ m v)
    (hlim : ∀ j, ∃ a : ℝ,
      Tendsto (fun i => ∫ v, ψ j v * w i v ∂μ) l (𝓝 a)) :
    ∃ U : α → ℝ, Integrable U μ ∧ (∀ᵐ v ∂μ, |U v| ≤ m v) ∧
      ∀ φ : α → ℝ, Measurable φ → (∃ C, ∀ v, |φ v| ≤ C) →
        Tendsto (fun i => ∫ v, φ v * w i v ∂μ) l
          (𝓝 (∫ v, φ v * U v ∂μ)) := by
  classical
  obtain ⟨ρ, hρm, hρi, hρ0, hρeq⟩ := od_measurable_pos_version hm hm0
  let P : ι → Prop := fun i =>
    AEStronglyMeasurable (w i) μ ∧ ∀ᵐ v ∂μ, |w i v| ≤ m v
  have hq (i : ι) (hi : P i) :
      ∃ g : α → ℝ, Measurable g ∧ (∀ v, |g v| ≤ 1) ∧
        (fun v => g v * ρ v) =ᵐ[μ] w i := by
    have hdiv : AEStronglyMeasurable (fun v => w i v / ρ v) μ := by
      have hmeas : Measurable (fun v => hi.1.mk (w i) v / ρ v) :=
        hi.1.stronglyMeasurable_mk.measurable.div hρm
      refine hmeas.aestronglyMeasurable.congr ?_
      filter_upwards [hi.1.ae_eq_mk] with v hv
      exact congrArg (fun t : ℝ => t / ρ v) hv.symm
    have hb : ∀ᵐ v ∂μ, |w i v / ρ v| ≤ 1 := by
      filter_upwards [hi.2, hρeq] with v hv heq
      rw [abs_div, abs_of_pos (hρ0 v), div_le_iff₀ (hρ0 v), one_mul]
      simpa only [heq] using hv
    obtain ⟨g, hgm, hgb, hgeq⟩ := od_measurable_unit_version hdiv hb
    refine ⟨g, hgm, hgb, ?_⟩
    filter_upwards [hgeq] with v hv
    rw [hv]
    exact div_mul_cancel₀ _ (ne_of_gt (hρ0 v))
  let q : ι → α → ℝ := fun i =>
    if hi : P i then (hq i hi).choose else 0
  have hqm (i : ι) : Measurable (q i) := by
    dsimp only [q]
    split_ifs with hi
    · exact (hq i hi).choose_spec.1
    · exact measurable_const
  have hqb : ∀ i v, |q i v| ≤ 1 := by
    intro i v
    dsimp only [q]
    split_ifs with hi
    · exact (hq i hi).choose_spec.2.1 v
    · simp
  have hqeq : ∀ᶠ i in l, (fun v => q i v * ρ v) =ᵐ[μ] w i := by
    filter_upwards [hw] with i hi
    have hi' : P i := hi
    simpa only [q, dif_pos hi'] using (hq i hi').choose_spec.2.2
  have htest_eq (φ : α → ℝ) :
      (fun i => ∫ v, φ v * (q i v * ρ v) ∂μ) =ᶠ[l]
        (fun i => ∫ v, φ v * w i v ∂μ) := by
    filter_upwards [hqeq] with i hi
    apply integral_congr_ae
    filter_upwards [hi] with v hv
    rw [hv]
  have hlimq : ∀ j, ∃ a : ℝ,
      Tendsto (fun i => ∫ v, ψ j v * (q i v * ρ v) ∂μ) l (𝓝 a) := by
    intro j
    obtain ⟨a, ha⟩ := hlim j
    exact ⟨a, (tendsto_congr' (htest_eq (ψ j))).mpr ha⟩
  obtain ⟨y, hym, hyb, hyc⟩ :=
    od_exists_unit_weak_limit_of_separating
      ψ hψm hψb hsep hρm hρi hρ0 hqm hqb hlimq
  obtain ⟨hU, hUb⟩ :=
    od_integrable_mul_of_unit_bound hρi (fun v => (hρ0 v).le) hym hyb
  refine ⟨(fun v => y v * ρ v), hU, ?_, ?_⟩
  · filter_upwards [hUb, hρeq] with v hv heq
    simpa only [heq] using hv
  · intro φ hφ hφb
    exact (tendsto_congr' (htest_eq φ)).mp (hyc φ hφ hφb)

/-- Functions that are dominated by one integrable function and whose integrals against all overlaps
converge have a limit in the weak sense, against every bounded measurable function. -/
theorem exists_dominated_weak_limit {k : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]
    {w : ι → (Fin k → Space) → ℝ} {m : (Fin k → Space) → ℝ} (hm : Integrable m) (hm0 : ∀ v, 0 < m v)
    (hw : ∀ᶠ i in l, AEStronglyMeasurable (w i) volume ∧ ∀ᵐ v, |w i v| ≤ m v)
    (hlim : ∀ f : Fin (k + 1) → 𝓢(Space, ℝ), (∀ i, HasCompactSupport (f i)) →
      ∃ a : ℝ, Tendsto (fun i => ∫ v, testOverlap f v * w i v) l (𝓝 a)) :
    ∃ U : (Fin k → Space) → ℝ, Integrable U ∧ (∀ᵐ v, |U v| ≤ m v) ∧
      ∀ φ : (Fin k → Space) → ℝ, Measurable φ → (∃ C, ∀ v, |φ v| ≤ C) →
        Tendsto (fun i => ∫ v, φ v * w i v) l (𝓝 (∫ v, φ v * U v)) := by
  cases k with
  | zero =>
      exact od_exists_dominated_weak_limit_zero hm hm0 hw hlim
  | succ k =>
      let J := {f : Fin ((k + 1) + 1) → 𝓢(Space, ℝ) //
        ∀ i, HasCompactSupport (f i)}
      let ψ : J → (Fin (k + 1) → Space) → ℝ :=
        fun j => testOverlap j.1
      refine od_exists_dominated_weak_limit_of_separating
        ψ ?_ ?_ ?_ hm hm0 hw ?_
      · intro j
        exact (od_continuous_testOverlap j.1 j.2).measurable
      · intro j
        obtain ⟨C, _, hC⟩ := od_testOverlap_bound j.1 j.2
        exact ⟨C, hC⟩
      · intro U hU htest
        apply ae_eq_zero_of_testOverlap hU
        intro f hf
        exact htest (⟨f, hf⟩ : J)
      · intro j
        exact hlim j.1 j.2

end IsingMag
