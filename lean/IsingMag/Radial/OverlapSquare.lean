-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.OverlapLimit

/-!
# The mean square distance of the overlap field to sums of products

For a limit `q` in mean square of the mollified overlaps of `φ`:

* `overlap_limit_formula`: the mean square distance of `q` to a sum of products of one smeared spin of
  each copy is `overlapError`.
* `overlap_limit_near`: `q` is a limit in mean square of such sums with tests supported in any given
  neighbourhood of the support of `φ`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ENNReal

namespace IsingMag

variable {Δ : ℝ}

/-- `q` is the limit in mean square of the mollified overlaps of `φ`. -/
def IsOverlapLimit (φ : OffTest) (q : (Fin 2 → TemperedField) → ℝ) : Prop :=
  MemLp q 2 (copiesLaw (Fin 2)) ∧
    Tendsto (fun n => ∫ ω, (mollOverlap n φ.1 ω - q ω) ^ 2 ∂copiesLaw (Fin 2)) atTop (𝓝 0)

theorem tendsto_const_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (g : Ω → ℝ) :
    Tendsto (fun _ : ℕ => ∫ ω, (g ω - g ω) ^ 2 ∂μ) atTop (𝓝 0) := by
  simp

theorem memLp_fieldEval (hin : CriticalInputs Δ) {n : ℕ} (p : FieldPoly (Fin n)) :
    MemLp (fieldEval p) 2 (copiesLaw (Fin n)) := (poly_integrable hin n p).2 2 ENNReal.ofNat_ne_top

/-- The scalar product with a sum of products. -/
theorem integral_mul_pairPoly (hin : CriticalInputs Δ) {q : (Fin 2 → TemperedField) → ℝ}
    (hq : MemLp q 2 (copiesLaw (Fin 2))) {N : ℕ} (a : Fin N → ℝ) (f g : Fin N → OffTest) :
    ∫ ω, q ω * fieldEval (pairPoly a f g) ω ∂copiesLaw (Fin 2)
      = ∑ i, a i * ∫ ω, q ω * (ω 0 (f i).1 * ω 1 (g i).1) ∂copiesLaw (Fin 2) := by
  have hint : ∀ i, Integrable (fun ω => a i * (q ω * (ω 0 (f i).1 * ω 1 (g i).1)))
      (copiesLaw (Fin 2)) := fun i =>
    (hq.integrable_mul (memLp_field_mul hin (f i).1 (g i).1)).const_mul (a i)
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => hint i]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change q ω * fieldEval (pairPoly a f g) ω = ∑ i, a i * (q ω * (ω 0 (f i).1 * ω 1 (g i).1))
  rw [fieldEval_pairPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

section Limit

variable (hin : CriticalInputs Δ) {c : ℝ} (hc : IsPairConstant Δ c) {φ : OffTest}
  {q : (Fin 2 → TemperedField) → ℝ} (hq : IsOverlapLimit φ q)

include hin hc hq

theorem overlap_limit_self : ∫ ω, q ω * q ω ∂copiesLaw (Fin 2)
    = c ^ 2 * ∫ x, φ.1 x * powerPot (2 * (2 * Δ)) φ.1 x := by
  have hL := fun n => memLp_mollOverlap hin n φ.1.continuous φ.2.1
  have h0 := tendsto_mollOverlap_pair hin hc φ.1.continuous φ.2.1
  have hd : Tendsto (fun n : ℕ => (n, n)) atTop (atTop ×ˢ atTop) := tendsto_diag
  have h1 := h0.comp hd
  have h2 : Tendsto (fun n => ∫ ω, mollOverlap n φ.1 ω * mollOverlap n φ.1 ω ∂copiesLaw (Fin 2)) atTop
      (𝓝 (∫ ω, q ω * q ω ∂copiesLaw (Fin 2))) :=
    tendsto_integral_mul (F := fun n => mollOverlap n φ.1) (G := fun n => mollOverlap n φ.1)
      hL hL hq.1 hq.1 hq.2 hq.2
  exact tendsto_nhds_unique h2 h1

theorem overlap_limit_mul (f g : OffTest) : ∫ ω, q ω * (ω 0 f.1 * ω 1 g.1) ∂copiesLaw (Fin 2)
    = c ^ 2 * ∫ x, φ.1 x * (powerPot (2 * Δ) f.1 x * powerPot (2 * Δ) g.1 x) := by
  have hL := fun n => memLp_mollOverlap hin n φ.1.continuous φ.2.1
  have hv := memLp_field_mul hin f.1 g.1
  exact tendsto_nhds_unique (tendsto_integral_mul hL (fun _ => hv) hq.1 hv hq.2 (tendsto_const_sq _))
    (tendsto_mollOverlap_mul hin hc φ.1.continuous φ.2.1 f.2.1 g.2.1)

/-- The mean square distance of the overlap field to a sum of products. -/
theorem overlap_limit_formula {N : ℕ} (a : Fin N → ℝ) (f g : Fin N → OffTest) :
    ∫ ω, (q ω - fieldEval (pairPoly a f g) ω) ^ 2 ∂copiesLaw (Fin 2)
      = overlapError Δ c φ.1 a f g := by
  refine (integral_sub_sq hq.1 (memLp_fieldEval hin (pairPoly a f g))).trans ?_
  rw [overlap_limit_self hin hc hq, integral_mul_pairPoly hin hq.1, overlapError, fieldMean]
  simp only [overlap_limit_mul hin hc hq, fieldEval_mul]

end Limit

/-- The balls about the points of a compact set lie in a given neighbourhood if they are small. -/
theorem eventually_ball_subset {K V : Set Space} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∀ᶠ n in atTop, ∀ x ∈ K, Metric.closedBall x (mollRadius n) ⊆ V := by
  obtain ⟨δ, hδ, h⟩ := hK.exists_cthickening_subset_open hV hKV
  filter_upwards [tendsto_mollRadius.eventually_lt_const hδ] with n hn x hx
  exact (Metric.closedBall_subset_cthickening hx _).trans ((Metric.cthickening_mono hn.le K).trans h)

/-- A mollified overlap is a limit in mean square of sums of products with tests supported in `U`, if the
balls about the support of `φ` lie in `U` and do not contain the origin. -/
theorem mollOverlap_near (hin : CriticalInputs Δ) (φ : OffTest) {U : Set Space} {n : ℕ}
    (hn : ∀ x ∈ tsupport (φ.1 : Space → ℝ), Metric.closedBall x (mollRadius n) ⊆ U ∩ {(0 : Space)}ᶜ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (a : Fin N → ℝ) (f g : Fin N → OffTest),
      (∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ U ∧ tsupport ((g i).1 : Space → ℝ) ⊆ U) ∧
        ∫ ω, (mollOverlap n φ.1 ω - fieldEval (pairPoly a f g) ω) ^ 2 ∂copiesLaw (Fin 2) < ε := by
  have hφ := φ.1.continuous
  have hs := φ.2.1
  let I : Type := {k : OffTest × OffTest // tsupport (k.1.1 : Space → ℝ) ⊆ U ∧
    tsupport (k.2.1 : Space → ℝ) ⊆ U}
  let v : I → (Fin 2 → TemperedField) → ℝ := fun k ω => ω 0 k.1.1.1 * ω 1 k.1.2.1
  have hv : ∀ k, MemLp (v k) 2 (copiesLaw (Fin 2)) := fun k => memLp_field_mul hin _ _
  have hL := memLp_mollOverlap hin n hφ hs
  obtain ⟨N, a, k, hk⟩ := exists_combination_near hv hL (fun G hG horth => by
    rw [integral_mollOverlap_mul hin n hφ hs hG]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    change φ.1 x * _ = 0
    rcases eq_or_ne (φ.1 x) 0 with h | h
    · rw [h, zero_mul]
    · have hx := hn x (subset_tsupport (φ.1 : Space → ℝ) h)
      have hsub : tsupport (moll n x : Space → ℝ) ⊆ U ∩ {(0 : Space)}ᶜ := (tsupport_moll n x).trans hx
      let t : OffTest := ⟨moll n x, hasCompactSupport_moll n x, fun h0 => (hsub h0).2 rfl⟩
      have htU : tsupport (t.1 : Space → ℝ) ⊆ U := fun y hy => (hsub hy).1
      have h1 := horth ⟨(t, t), htU, htU⟩
      have h2 : ∫ ω, bumpProduct n x ω * G ω ∂copiesLaw (Fin 2) = 0 := h1
      rw [h2, mul_zero]) hε
  refine ⟨N, a, fun i => (k i).1.1, fun i => (k i).1.2, fun i => (k i).2, ?_⟩
  simp only [fieldEval_pairPoly]
  exact hk

/-- The balls about the support of a test off the origin avoid the origin and lie in a given
neighbourhood if they are small. -/
theorem eventually_ball_off (φ : OffTest) {U : Set Space} (hU : IsOpen U)
    (hφU : tsupport (φ.1 : Space → ℝ) ⊆ U) : ∀ᶠ n in atTop, ∀ x ∈ tsupport (φ.1 : Space → ℝ),
      Metric.closedBall x (mollRadius n) ⊆ U ∩ {(0 : Space)}ᶜ :=
  eventually_ball_subset φ.2.1.isCompact (hU.inter isOpen_compl_singleton) fun x hx =>
    ⟨hφU hx, fun h => φ.2.2 (by rwa [mem_singleton_iff.mp h] at hx)⟩

theorem overlap_limit_near (hin : CriticalInputs Δ) {φ : OffTest}
    {q : (Fin 2 → TemperedField) → ℝ} (hq : IsOverlapLimit φ q) {U : Set Space} (hU : IsOpen U)
    (hφU : tsupport (φ.1 : Space → ℝ) ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (a : Fin N → ℝ) (f g : Fin N → OffTest),
      (∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ U ∧ tsupport ((g i).1 : Space → ℝ) ⊆ U) ∧
        ∫ ω, (q ω - fieldEval (pairPoly a f g) ω) ^ 2 ∂copiesLaw (Fin 2) < ε := by
  obtain ⟨n, hn1, hn2⟩ := ((hq.2.eventually_lt_const (by positivity : 0 < ε / 4)).and
    (eventually_ball_off φ hU hφU)).exists
  obtain ⟨N, a, f, g, hfg, hk⟩ := mollOverlap_near hin φ hn2 (by positivity : 0 < ε / 4)
  refine ⟨N, a, f, g, hfg, ?_⟩
  have hL := memLp_mollOverlap hin n φ.1.continuous φ.2.1
  have e1 : MemLp (fun ω => -(mollOverlap n φ.1 ω - q ω)) 2 (copiesLaw (Fin 2)) := (hL.sub hq.1).neg
  have e2 : MemLp (fun ω => mollOverlap n φ.1 ω - fieldEval (pairPoly a f g) ω) 2
      (copiesLaw (Fin 2)) := hL.sub (memLp_fieldEval hin _)
  have h3 := integral_add_sq_le e1 e2
  have h4 : ∀ ω, (-(mollOverlap n φ.1 ω - q ω) + (mollOverlap n φ.1 ω
      - fieldEval (pairPoly a f g) ω)) ^ 2 = (q ω - fieldEval (pairPoly a f g) ω) ^ 2 := fun ω => by
    ring
  simp only [h4, neg_sq] at h3
  linarith

end IsingMag
