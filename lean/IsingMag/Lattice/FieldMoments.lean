-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Convergence of means under laws that converge, and the fourth cumulant of a Gaussian law

* `integrable_and_tendsto_of_sq_le`: if laws converge and the mean of `F²` stays bounded for a
  continuous function `F`, then the means of `F` converge.
* `gaussian_fourth_cumulant`: the fourth cumulant of a Gaussian law on the line vanishes.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingMag

/-! ### Uniform integrability -/

/-- The truncation of a number to the interval `[-M, M]`. -/
noncomputable def clip (M x : ℝ) : ℝ := max (-M) (min M x)

theorem continuous_clip (M : ℝ) : Continuous (clip M) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem abs_clip_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clip M x| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem abs_sub_clip_le {M : ℝ} (hM : 0 < M) (x : ℝ) : |x - clip M x| ≤ x ^ 2 / M := by
  rw [le_div_iff₀ hM]
  unfold clip
  rcases le_total x (-M) with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_left h1, abs_of_nonpos (by linarith)]
    nlinarith
  · rcases le_total x M with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero, zero_mul]
      positivity
    · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      nlinarith

section Laws

variable {Ω ι : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {l : Filter ι} [l.NeBot] {μ : ι → ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω}

omit [l.NeBot] in
theorem tendsto_integral_of_bounded (hμ : Tendsto μ l (𝓝 ν)) {F : Ω → ℝ} (hF : Continuous F)
    {M : ℝ} (hM : ∀ ω, |F ω| ≤ M) :
    Tendsto (fun i => ∫ ω, F ω ∂(μ i : Measure Ω)) l (𝓝 (∫ ω, F ω ∂(ν : Measure Ω))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
    (BoundedContinuousFunction.ofNormedAddCommGroup F hF M hM)

omit [TopologicalSpace Ω] [OpensMeasurableSpace Ω] in
theorem abs_integral_sub_clip_le (ρ : ProbabilityMeasure Ω) {F : Ω → ℝ} {C M : ℝ} (hM : 0 < M)
    (hF : Integrable F (ρ : Measure Ω)) (hc : Integrable (fun ω => clip M (F ω)) (ρ : Measure Ω))
    (hF2 : Integrable (fun ω => F ω ^ 2) (ρ : Measure Ω))
    (hC : ∫ ω, F ω ^ 2 ∂(ρ : Measure Ω) ≤ C) :
    |∫ ω, F ω ∂(ρ : Measure Ω) - ∫ ω, clip M (F ω) ∂(ρ : Measure Ω)| ≤ C / M := by
  rw [← integral_sub hF hc, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hF2.div_const M)
    (Eventually.of_forall fun ω => abs_sub_clip_le hM (F ω))).trans ?_
  rw [integral_div]
  exact div_le_div_of_nonneg_right hC hM.le

/-- If laws converge and the mean of `F²` stays bounded, then the means of `F` converge. -/
theorem integrable_and_tendsto_of_sq_le (hμ : Tendsto μ l (𝓝 ν)) {F : Ω → ℝ} (hF : Continuous F)
    {C : ℝ} (hC : ∀ᶠ i in l, Integrable (fun ω => F ω ^ 2) (μ i : Measure Ω) ∧
      ∫ ω, F ω ^ 2 ∂(μ i : Measure Ω) ≤ C) :
    Integrable F (ν : Measure Ω) ∧
      Tendsto (fun i => ∫ ω, F ω ∂(μ i : Measure Ω)) l (𝓝 (∫ ω, F ω ∂(ν : Measure Ω))) := by
  have hbdd : ∀ (ρ : ProbabilityMeasure Ω) {G : Ω → ℝ} (_ : Continuous G) {M : ℝ}
      (_ : ∀ ω, |G ω| ≤ M), Integrable G (ρ : Measure Ω) := fun ρ G hG M hM =>
    Integrable.of_bound hG.aestronglyMeasurable M (Eventually.of_forall hM)
  -- the truncated squares under the limit law
  have htrunc : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (min (F ω ^ 2) n) ∂(ν : Measure Ω)
      ≤ ENNReal.ofReal C := by
    intro n
    have hc : Continuous fun ω => min (F ω ^ 2) (n : ℝ) := by fun_prop
    have h0 : ∀ ω, 0 ≤ min (F ω ^ 2) (n : ℝ) := fun ω => le_min (sq_nonneg _) (Nat.cast_nonneg n)
    have hb : ∀ ω, |min (F ω ^ 2) (n : ℝ)| ≤ n := fun ω => by
      rw [abs_of_nonneg (h0 ω)]; exact min_le_right _ _
    rw [← ofReal_integral_eq_lintegral_ofReal (hbdd ν hc hb) (Eventually.of_forall h0)]
    refine ENNReal.ofReal_le_ofReal (le_of_tendsto (tendsto_integral_of_bounded hμ hc hb)
      (hC.mono fun i hi => ?_))
    exact (integral_mono (hbdd _ hc hb) hi.1 fun ω => min_le_left _ _).trans hi.2
  have hsup : ∀ ω, ⨆ n : ℕ, ENNReal.ofReal (min (F ω ^ 2) n) = ENNReal.ofReal (F ω ^ 2) := by
    intro ω
    refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (F ω ^ 2)
    exact le_iSup_of_le n (by rw [min_eq_left hn])
  have hlint : ∫⁻ ω, ENNReal.ofReal (F ω ^ 2) ∂(ν : Measure Ω) ≤ ENNReal.ofReal C := by
    simp only [← hsup]
    have hmeas : ∀ n : ℕ, Measurable fun ω => ENNReal.ofReal (min (F ω ^ 2) (n : ℝ)) := fun n => by
      have hc : Continuous fun ω => min (F ω ^ 2) (n : ℝ) := by fun_prop
      exact hc.measurable.ennreal_ofReal
    have hmono : Monotone fun (n : ℕ) ω => ENNReal.ofReal (min (F ω ^ 2) (n : ℝ)) :=
      fun m n hmn ω => ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by exact_mod_cast hmn))
    rw [lintegral_iSup hmeas hmono]
    exact iSup_le htrunc
  have hF2 : Integrable (fun ω => F ω ^ 2) (ν : Measure Ω) := by
    refine ⟨(hF.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg _)]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  have hF1 : ∀ ρ : ProbabilityMeasure Ω, Integrable (fun ω => F ω ^ 2) (ρ : Measure Ω) →
      Integrable F (ρ : Measure Ω) := fun ρ h2 =>
    ((integrable_const (1 : ℝ)).add h2).mono' hF.aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        simp only [Pi.add_apply, Real.norm_eq_abs]
        nlinarith [sq_nonneg (|F ω| - 1), sq_abs (F ω), abs_nonneg (F ω)])
  refine ⟨hF1 ν hF2, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  set D := max C (∫ ω, F ω ^ 2 ∂(ν : Measure Ω)) with hD
  have hD0 : 0 ≤ D := (integral_nonneg fun ω => sq_nonneg (F ω)).trans (le_max_right _ _)
  set M := 3 * (D + 1) / ε with hM
  have hM0 : 0 < M := by positivity
  have hDM : D / M < ε / 3 := by
    rw [hM, div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hcc : Continuous fun ω => clip M (F ω) := (continuous_clip M).comp hF
  have hcb : ∀ ω, |clip M (F ω)| ≤ M := fun ω => abs_clip_le hM0.le _
  have h1 := Metric.tendsto_nhds.mp (tendsto_integral_of_bounded hμ hcc hcb) (ε / 3) (by positivity)
  have h2 := abs_integral_sub_clip_le ν hM0 (hF1 ν hF2) (hbdd ν hcc hcb) hF2 (le_max_right C _)
  filter_upwards [h1, hC] with i hi1 hi2
  have h3 := abs_integral_sub_clip_le (μ i) hM0 (hF1 _ hi2.1) (hbdd _ hcc hcb) hi2.1
    (hi2.2.trans (le_max_left _ (∫ ω, F ω ^ 2 ∂(ν : Measure Ω))))
  rw [Real.dist_eq] at hi1 ⊢
  rw [abs_lt] at hi1 ⊢
  have h2' := abs_le.mp h2
  have h3' := abs_le.mp h3
  constructor <;> linarith [hi1.1, hi1.2, h2'.1, h2'.2, h3'.1, h3'.2]

end Laws

/-! ### Iterated limits -/

/-! ### The Gaussian law -/

section Gaussian

open ProbabilityTheory

variable (a : ℝ) (v : NNReal)

theorem hasDerivAt_poly_mul_exp {p : ℝ → ℝ} {p' : ℝ} {t : ℝ} (hp : HasDerivAt p p' t) :
    HasDerivAt (fun t => p t * Real.exp (a * t + v * t ^ 2 / 2))
      ((p' + p t * (a + v * t)) * Real.exp (a * t + v * t ^ 2 / 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => a * t + v * t ^ 2 / 2) (a + v * t) t := by
    have h2 := ((hasDerivAt_id t).const_mul a).add
      ((((hasDerivAt_id t).pow 2).const_mul (v : ℝ)).div_const 2)
    refine (h2.congr_deriv ?_)
    simp
    ring
  exact (hp.mul h1.exp).congr_deriv (by ring)

theorem hasDerivAt_affine (t : ℝ) : HasDerivAt (fun t : ℝ => a + v * t) v t := by
  simpa using ((hasDerivAt_id t).const_mul (v : ℝ)).const_add a

theorem integral_pow_gaussian (n : ℕ) :
    ∫ x, x ^ n ∂gaussianReal a v
      = iteratedDeriv n (fun t : ℝ => Real.exp (a * t + v * t ^ 2 / 2)) 0 := by
  rw [← mgf_fun_id_gaussianReal, iteratedDeriv_mgf_zero (by simp)]
  rfl

theorem gaussian_moments :
    ∫ x, x ^ 1 ∂gaussianReal a v = a ∧ ∫ x, x ^ 2 ∂gaussianReal a v = v + a ^ 2 ∧
      ∫ x, x ^ 3 ∂gaussianReal a v = 3 * v * a + a ^ 3 ∧
      ∫ x, x ^ 4 ∂gaussianReal a v = 3 * v ^ 2 + 6 * v * a ^ 2 + a ^ 4 := by
  let E : ℝ → ℝ := fun t => Real.exp (a * t + v * t ^ 2 / 2)
  have hE0 : E 0 = 1 := by simp [E]
  have d1 : iteratedDeriv 1 E = fun t => (a + v * t) * E t := by
    rw [iteratedDeriv_one]
    funext t
    have h := (hasDerivAt_poly_mul_exp a v (hasDerivAt_const t (1 : ℝ))).deriv
    simp only [one_mul, zero_add] at h
    exact h
  have d2 : iteratedDeriv 2 E = fun t => (v + (a + v * t) ^ 2) * E t := by
    rw [iteratedDeriv_succ, d1]
    funext t
    exact ((hasDerivAt_poly_mul_exp a v (hasDerivAt_affine a v t)).congr_deriv (by ring)).deriv
  have d3 : iteratedDeriv 3 E = fun t => (3 * v * (a + v * t) + (a + v * t) ^ 3) * E t := by
    rw [iteratedDeriv_succ, d2]
    funext t
    exact ((hasDerivAt_poly_mul_exp a v (((hasDerivAt_affine a v t).pow 2).const_add
      (v : ℝ))).congr_deriv (by simp; ring)).deriv
  have d4 : iteratedDeriv 4 E
      = fun t => (3 * v ^ 2 + 6 * v * (a + v * t) ^ 2 + (a + v * t) ^ 4) * E t := by
    rw [iteratedDeriv_succ, d3]
    funext t
    exact ((hasDerivAt_poly_mul_exp a v (((hasDerivAt_affine a v t).const_mul (3 * (v : ℝ))).add
      ((hasDerivAt_affine a v t).pow 3))).congr_deriv (by simp; ring)).deriv
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [integral_pow_gaussian]
  · change iteratedDeriv 1 E 0 = _
    rw [d1]; simp [hE0]
  · change iteratedDeriv 2 E 0 = _
    rw [d2]; simp [hE0]
  · change iteratedDeriv 3 E 0 = _
    rw [d3]; simp [hE0]
  · change iteratedDeriv 4 E 0 = _
    rw [d4]; simp [hE0]

/-- The fourth cumulant of a Gaussian law vanishes. -/
theorem gaussian_fourth_cumulant :
    ∫ x, x ^ 4 ∂gaussianReal a v
      - 4 * (∫ x, x ^ 3 ∂gaussianReal a v) * (∫ x, x ^ 1 ∂gaussianReal a v)
      - 3 * (∫ x, x ^ 2 ∂gaussianReal a v) ^ 2
      + 12 * (∫ x, x ^ 2 ∂gaussianReal a v) * (∫ x, x ^ 1 ∂gaussianReal a v) ^ 2
      - 6 * (∫ x, x ^ 1 ∂gaussianReal a v) ^ 4 = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := gaussian_moments a v
  rw [h1, h2, h3, h4]
  ring

end Gaussian

end IsingMag
