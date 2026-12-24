-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Proofs.StieltjesContinuity
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The thermodynamic zero measure

Compactness gives a cluster point of the empirical measures on the unit interval.
The derivative limits identify its resolvent integrals. Successive differences
then give all moments, and polynomial approximation gives every continuous test.
-/

open Filter Topology Set MeasureTheory

namespace IsingMag
namespace ZeroLimit

noncomputable section

private abbrev I := Icc (0 : ℝ) 1

private def point (t : ℝ) : I := ⟨Real.sin t ^ 2, sq_nonneg _, Real.sin_sq_le_one _⟩

private def empirical {N : ℕ} (hN : 0 < N) (θ : Fin N → ℝ) : ProbabilityMeasure I := by
  refine ⟨(N : ENNReal)⁻¹ • ∑ i, Measure.dirac (point (θ i)), ⟨?_⟩⟩
  rw [Measure.smul_apply, Measure.finsetSum_apply]
  simpa using ENNReal.inv_mul_cancel (a := (N : ENNReal)) (by positivity)
    (ENNReal.natCast_ne_top N)

private def test (μ : ProbabilityMeasure I) (g : ℝ → ℝ) : ℝ :=
  ∫ x : I, g x ∂(μ : Measure I)

private theorem test_empirical {N : ℕ} (hN : 0 < N) (θ : Fin N → ℝ) (g : ℝ → ℝ) :
    test (empirical hN θ) g = (∑ i, g (Real.sin (θ i) ^ 2)) / N := by
  unfold test empirical
  rw [ProbabilityMeasure.coe_mk, integral_smul_measure,
    integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp [point, div_eq_inv_mul]

private def Converges (ν : ℕ → ProbabilityMeasure I) (μ : ProbabilityMeasure I)
    (g : ℝ → ℝ) : Prop :=
  Tendsto (fun n => test (ν n) g) atTop (𝓝 (test μ g))

variable {ν : ℕ → ProbabilityMeasure I} {μ : ProbabilityMeasure I}

/-- Every converging test has its prescribed value at a weak cluster point. -/
private theorem of_cluster (hμ : ClusterPt μ (map ν atTop)) {g : ℝ → ℝ}
    (hg : ContinuousOn g I) {a : ℝ} (ha : Tendsto (fun n => test (ν n) g) atTop (𝓝 a)) :
    Converges ν μ g := by
  have hc : Continuous (fun ρ => test ρ g) :=
    ProbabilityMeasure.continuous_integral_continuousMap
      (⟨_, continuousOn_iff_continuous_domRestrict.mp hg⟩ : C(I, ℝ))
  have ht : Tendsto (fun ρ => test ρ g) (map ν atTop) (𝓝 a) := tendsto_map'_iff.mpr ha
  have heq : test μ g = a := eq_of_nhds_neBot (hμ.map hc.continuousAt ht)
  unfold Converges
  rwa [heq]

private theorem integrable (μ : ProbabilityMeasure I) {g : ℝ → ℝ} (hg : ContinuousOn g I) :
    Integrable (fun x : I => g x) (μ : Measure I) :=
  (continuousOn_iff_continuous_domRestrict.mp hg).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem test_dist (μ : ProbabilityMeasure I) {g h : ℝ → ℝ}
    (hg : ContinuousOn g I) (hh : ContinuousOn h I) {δ : ℝ}
    (hd : ∀ x ∈ I, |g x - h x| ≤ δ) : dist (test μ g) (test μ h) ≤ δ := by
  rw [dist_eq_norm, test, test, ← integral_sub (integrable μ hg) (integrable μ hh)]
  have hb : ∀ᵐ x : I ∂(μ : Measure I), ‖g x - h x‖ ≤ δ :=
    .of_forall fun x => (Real.norm_eq_abs _).trans_le (hd x x.property)
  simpa using norm_integral_le_of_norm_le_const hb

private theorem of_approx {g : ℝ → ℝ} (hg : ContinuousOn g I)
    (hap : ∀ δ : ℝ, 0 < δ → ∃ h, ContinuousOn h I ∧ Converges ν μ h ∧
      ∀ x ∈ I, |h x - g x| ≤ δ) : Converges ν μ g := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨h, hh, hc, hd⟩ := hap (ε / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp hc (ε / 3) (by positivity)] with n hn
  have h₁ := test_dist (ν n) hh hg hd
  have h₂ := test_dist μ hh hg hd
  rw [dist_comm] at h₁
  calc
    _ ≤ dist (test (ν n) g) (test (ν n) h) + dist (test (ν n) h) (test μ g) :=
      dist_triangle _ _ _
    _ < ε := by linarith [dist_triangle (test (ν n) h) (test μ h) (test μ g)]

private def kernel (k : ℕ) (u x : ℝ) : ℝ := x ^ k / (1 + u * x)

private theorem kernel_continuous (k : ℕ) {u : ℝ} (hu : 0 < u) :
    ContinuousOn (kernel k u) I := by
  unfold kernel
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro x hx
  have hx₀ := hx.1
  positivity

private theorem kernel_zero
    (hres : ∀ z : ℝ, 0 < z → Converges ν μ (fun x => 1 / (z + x)))
    (u : ℝ) (hu : 0 < u) : Converges ν μ (kernel 0 u) := by
  have heq : kernel 0 u = fun x => 1 / u * (1 / (1 / u + x)) := by
    funext x
    rw [kernel, pow_zero, one_div_mul_one_div, mul_add, mul_one_div_cancel hu.ne']
  have h := hres (1 / u) (by positivity)
  unfold Converges test at h ⊢
  simp only [heq, integral_const_mul]
  exact h.const_mul _

private theorem kernel_near (k : ℕ) {u x : ℝ} (hu : 0 < u) (hx : x ∈ I) :
    |kernel k u x - x ^ k| ≤ u := by
  obtain ⟨hx₀, hx₁⟩ := hx
  rw [kernel, abs_sub_comm,
    show x ^ k - x ^ k / (1 + u * x) = u * x ^ (k + 1) / (1 + u * x) by
      rw [pow_succ]
      field_simp
      ring, abs_of_nonneg (by positivity)]
  exact (div_le_self (by positivity) (le_add_of_nonneg_right (mul_nonneg hu.le hx₀))).trans
    (mul_le_of_le_one_right hu.le (pow_le_one₀ hx₀ hx₁))

private theorem next_kernel (μ : ProbabilityMeasure I) (k : ℕ) {u : ℝ} (hu : 0 < u) :
    test μ (kernel (k + 1) u) = (test μ (fun x => x ^ k) - test μ (kernel k u)) / u := by
  have hc : ContinuousOn (fun x : ℝ => x ^ k) I := by fun_prop
  unfold test
  rw [← integral_sub (integrable μ hc) (integrable μ (kernel_continuous k hu)), ← integral_div]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  have hx := x.property.1
  simp only [kernel, pow_succ]
  field_simp
  ring

/-- A difference quotient raises the exponent. Its uniform limit as the
parameter tends to zero is the next monomial. -/
private theorem moments (hbase : ∀ u : ℝ, 0 < u → Converges ν μ (kernel 0 u)) (k : ℕ) :
    Converges ν μ (fun x => x ^ k) ∧ ∀ u : ℝ, 0 < u → Converges ν μ (kernel k u) := by
  induction k with
  | zero =>
    refine ⟨?_, hbase⟩
    simp [Converges, test]
  | succ k ih =>
    have hk (u : ℝ) (hu : 0 < u) : Converges ν μ (kernel (k + 1) u) := by
      unfold Converges
      simp only [next_kernel _ k hu]
      exact (ih.1.sub (ih.2 u hu)).div_const u
    refine ⟨of_approx (by fun_prop) ?_, hk⟩
    intro δ hδ
    exact ⟨kernel (k + 1) δ, kernel_continuous _ hδ, hk δ hδ,
      fun _ hx => kernel_near _ hδ hx⟩

private theorem polynomials (hbase : ∀ u : ℝ, 0 < u → Converges ν μ (kernel 0 u))
    (p : Polynomial ℝ) : Converges ν μ (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    unfold Converges test
    simp only [Polynomial.eval_add, integral_add (integrable _ p.continuous.continuousOn)
      (integrable _ q.continuous.continuousOn)]
    exact hp.add hq
  | monomial k a =>
    unfold Converges test
    simp only [Polynomial.eval_monomial, integral_const_mul]
    exact (moments hbase k).1.const_mul a

private theorem continuous_tests
    (hres : ∀ z : ℝ, 0 < z → Converges ν μ (fun x => 1 / (z + x)))
    {g : ℝ → ℝ} (hg : ContinuousOn g I) : Converges ν μ g := by
  apply of_approx hg
  intro δ hδ
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg δ hδ
  exact ⟨_, p.continuous.continuousOn, polynomials (kernel_zero hres) p,
    fun x hx => (hp x hx).le⟩

end
end ZeroLimit

open ZeroLimit

/-- Section 7.2, thermodynamic zero measure. Pointwise convergence of
the pressure derivatives determines the weak limit of the empirical zero
measures on the unit interval. No convergence of measures is assumed. -/
public theorem sec7_2_zero_limit_proof (N : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    (θ : (n : ℕ) → Fin (N n) → ℝ) (m : ℝ → ℝ)
    (hmag : ∀ h : ℝ, 0 < h → Tendsto (fun n => Real.sinh h * Real.cosh h *
      ((∑ i, 1 / (Real.sinh h ^ 2 + Real.sin (θ n i) ^ 2)) / N n)) atTop (𝓝 (m h))) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) ∧
      ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) →
        Tendsto (fun n => (∑ i, g (Real.sin (θ n i) ^ 2)) / N n) atTop (𝓝 (∫ x, g x ∂μ)) := by
  let ν : ℕ → ProbabilityMeasure I := fun n => empirical (hN n) (θ n)
  obtain ⟨μ, hμ⟩ := exists_clusterPt_of_compactSpace (map ν atTop)
  have hres (z : ℝ) (hz : 0 < z) : Converges ν μ (fun x => 1 / (z + x)) := by
    let h := Real.arsinh (Real.sqrt z)
    have hh : 0 < h := Real.arsinh_pos_iff.mpr (Real.sqrt_pos.mpr hz)
    have hsq : Real.sinh h ^ 2 = z := by
      rw [show Real.sinh h = Real.sqrt z from Real.sinh_arsinh _, Real.sq_sqrt hz.le]
    have hp := mul_pos (Real.sinh_pos_iff.mpr hh) (Real.cosh_pos h)
    refine of_cluster hμ ?_ (a := m h / (Real.sinh h * Real.cosh h)) ?_
    · refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
      exact fun x hx => (add_pos_of_pos_of_nonneg hz hx.1).ne'
    · simpa only [ν, test_empirical, mul_div_cancel_left₀ _ hp.ne', hsq] using
        (hmag h hh).div_const (Real.sinh h * Real.cosh h)
  have he : MeasurableEmbedding (Subtype.val : I → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  refine ⟨(μ : Measure I).map Subtype.val, inferInstance, he.ae_map_iff.mpr ?_, ?_⟩
  · exact .of_forall fun x => x.property
  · intro g hg
    rw [he.integral_map]
    simpa only [Converges, ν, test_empirical] using! continuous_tests hres hg

end IsingMag
