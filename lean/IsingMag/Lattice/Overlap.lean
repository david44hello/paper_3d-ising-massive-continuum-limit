-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Riemann

/-!
# The overlap of two test functions

* `overlap f g v = ∫ f(u) g(u + v) du`, a bounded continuous function of `v`.
* `tendsto_lattice_overlap`: its Riemann sums converge uniformly in `v`.
* `measure_ext_of_overlap`: a finite measure on `ℝ³` is determined by the integrals of all overlaps
  of Schwartz functions.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ContDiff

namespace IsingMag

/-- The overlap `∫ f(u) g(u + v) du`. -/
noncomputable def overlap (f g : Space → ℝ) (v : Space) : ℝ := ∫ u : Space, f u * g (u + v)

theorem exists_schwartz_bound (g : 𝓢(Space, ℝ)) : ∃ G : ℝ, 0 ≤ G ∧ ∀ x, |g x| ≤ G := by
  obtain ⟨C, hC⟩ := (test_schwartz g).bound
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC 0)) (decay_pos 0)
  exact ⟨C, hC0, fun x => (hC x).trans (mul_le_of_le_one_right hC0 (decay_le_one x))⟩

theorem uniformContinuous_schwartz (g : 𝓢(Space, ℝ)) : UniformContinuous g :=
  ZeroAtInftyContinuousMap.uniformContinuous g

theorem integrable_abs_schwartz (f : 𝓢(Space, ℝ)) : Integrable fun u => |f u| := f.integrable.abs

theorem abs_overlap_le (f g : 𝓢(Space, ℝ)) {G : ℝ} (hG : ∀ x, |g x| ≤ G) (v : Space) :
    |overlap f g v| ≤ G * ∫ u, |f u| := by
  rw [← integral_const_mul, ← Real.norm_eq_abs, overlap]
  refine norm_integral_le_of_norm_le ((integrable_abs_schwartz f).const_mul G)
    (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hG _) (abs_nonneg _)

theorem continuous_overlap (f g : 𝓢(Space, ℝ)) : Continuous (overlap f g) := by
  obtain ⟨G, -, hG⟩ := exists_schwartz_bound g
  refine continuous_of_dominated (bound := fun u => G * |f u|) (fun v => ?_)
    (fun v => Eventually.of_forall fun u => ?_) ((integrable_abs_schwartz f).const_mul G)
    (Eventually.of_forall fun u => ?_)
  · exact (f.continuous.mul
      (g.continuous.comp (continuous_id.add continuous_const))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hG _) (abs_nonneg _)
  · exact continuous_const.mul (g.continuous.comp (continuous_const.add continuous_id))

/-- The Riemann sums of the overlap converge uniformly. -/
theorem tendsto_lattice_overlap (f g : 𝓢(Space, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ v : Space,
      |(∑' x : Site, f (scaled R x) * g (scaled R x + v)) / R ^ 3 - overlap f g v| ≤ ε := by
  obtain ⟨G, hG0, hG⟩ := exists_schwartz_bound g
  obtain ⟨C, hC⟩ := (test_schwartz f).bound
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC 0)) (decay_pos 0)
  have hfr : ∀ R : ℝ, AEStronglyMeasurable (fun u => f (rounded R u)) volume := fun R =>
    (f.continuous.measurable.comp (rounded_measurable R)).aestronglyMeasurable
  -- the step functions of `f` converge in mean
  have hmean : Tendsto (fun R : ℝ => ∫ u, |f (rounded R u) - f u|) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure Space))
      (F := fun (R : ℝ) u => |f (rounded R u) - f u|) (f := fun _ => 0) (l := atTop)
      (fun u => C * 81 * decay u + C * decay u)
      (Eventually.of_forall fun R => ((hfr R).sub f.continuous.aestronglyMeasurable).norm)
      ((eventually_ge_atTop 1).mono fun R hR => Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (add_le_add (abs_rounded_le hC hR u) (hC u)))
      ((decay_integrable.const_mul _).add (decay_integrable.const_mul _))
      (Eventually.of_forall fun u => by
        have h1 := (((f.continuous.tendsto u).comp (tendsto_rounded u)).sub_const (f u)).abs
        rwa [sub_self, abs_zero] at h1)
    rwa [integral_zero] at h
  set I : ℝ := ∫ u, |f u| with hI
  have hI0 : 0 ≤ I := integral_nonneg fun u => abs_nonneg _
  set η : ℝ := ε / (2 * (I + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuous_iff.mp (uniformContinuous_schwartz g) η hη0
  have hsmall : ∀ᶠ R : ℝ in atTop, 2 / R < δ :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually_lt_const hδ
  have hG1 : Tendsto (fun R : ℝ => G * ∫ u, |f (rounded R u) - f u|) atTop (𝓝 0) := by
    simpa only [mul_zero] using hmean.const_mul G
  filter_upwards [eventually_ge_atTop 1, hsmall, hG1.eventually_lt_const (half_pos hε)]
    with R hR hRδ hRG v
  have hR0 : 0 < R := by linarith
  have htest : Test fun x => f x * g (x + v) :=
    ⟨f.continuous.mul (g.continuous.comp (continuous_id.add continuous_const)), C * G, fun x => by
      rw [abs_mul]
      calc |f x| * |g (x + v)| ≤ C * decay x * G :=
            mul_le_mul (hC x) (hG _) (abs_nonneg _) (mul_nonneg hC0 (decay_pos x).le)
        _ = C * G * decay x := by ring⟩
  have hint1 : Integrable fun u => f (rounded R u) * g (rounded R u + v) :=
    rounded_integrable htest hR
  have hint2 : Integrable fun u => f u * g (u + v) := by
    obtain ⟨D, hD⟩ := htest.bound
    exact (decay_integrable.const_mul D).mono' htest.cont.aestronglyMeasurable
      (Eventually.of_forall hD)
  have hint3 : Integrable fun u => |f (rounded R u) - f u| :=
    ((rounded_integrable (test_schwartz f) hR).sub f.integrable).abs
  rw [(hasSum_scaled htest hR).tsum_eq, mul_div_cancel_left₀ _ (by positivity), overlap,
    ← integral_sub hint1 hint2]
  have hbound : ∀ u, ‖f (rounded R u) * g (rounded R u + v) - f u * g (u + v)‖
      ≤ G * |f (rounded R u) - f u| + η * |f u| := fun u => by
    have h1 : f (rounded R u) * g (rounded R u + v) - f u * g (u + v)
        = (f (rounded R u) - f u) * g (rounded R u + v)
          + f u * (g (rounded R u + v) - g (u + v)) := by ring
    have h2 : |g (rounded R u + v) - g (u + v)| ≤ η := by
      rw [← Real.dist_eq]
      refine (hunif ?_).le
      rw [dist_add_right, dist_eq_norm]
      exact (norm_rounded_sub_le hR0 u).trans_lt hRδ
    rw [h1, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hG _) (abs_nonneg _)
    · rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hint3.const_mul G).add
    ((integrable_abs_schwartz f).const_mul η)) (Eventually.of_forall hbound)).trans ?_
  have hsplit : ∫ u, (G * |f (rounded R u) - f u| + η * |f u|)
      = G * (∫ u, |f (rounded R u) - f u|) + η * I := by
    rw [integral_add (hint3.const_mul G) ((integrable_abs_schwartz f).const_mul η),
      integral_const_mul, integral_const_mul]
  refine (le_of_eq hsplit).trans ?_
  have hηI : η * I ≤ ε / 2 := by
    rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

/-! ### Uniqueness -/

/-- A finite measure on `ℝ³` is determined by the integrals of the Schwartz functions. -/
theorem measure_ext_of_schwartz {Γ Γ' : Measure Space} [IsFiniteMeasure Γ] [IsFiniteMeasure Γ']
    (h : ∀ g : 𝓢(Space, ℝ), ∫ v, g v ∂Γ = ∫ v, g v ∂Γ') : Γ = Γ' := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure Space, μ = Γ + Γ' := ⟨_, rfl⟩
  have hfin : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  have h1 : Γ ≪ μ := by
    rw [hμ]
    exact (Measure.le_add_right le_rfl).absolutelyContinuous
  have h2 : Γ' ≪ μ := by
    rw [hμ]
    exact (Measure.le_add_left le_rfl).absolutelyContinuous
  have hd1 : Γ.HaveLebesgueDecomposition μ := Measure.haveLebesgueDecomposition_of_finiteMeasure
  have hd2 : Γ'.HaveLebesgueDecomposition μ := Measure.haveLebesgueDecomposition_of_finiteMeasure
  have hae : ∀ᵐ x ∂μ, (Γ.rnDeriv μ x).toReal - (Γ'.rnDeriv μ x).toReal = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv).locallyIntegrable
      fun g hg hg' => ?_
    let k : 𝓢(Space, ℝ) := hg'.toSchwartzMap hg
    have hk1 : Integrable k Γ := k.integrable
    have hk2 : Integrable k Γ' := k.integrable
    have e1 := (integrable_rnDeriv_smul_iff h1).mpr hk1
    have e2 := (integrable_rnDeriv_smul_iff h2).mpr hk2
    have hsplit : (fun x => g x • ((Γ.rnDeriv μ x).toReal - (Γ'.rnDeriv μ x).toReal))
        = fun x => (Γ.rnDeriv μ x).toReal • k x - (Γ'.rnDeriv μ x).toReal • k x := by
      funext x
      change g x * _ = _ * g x - _ * g x
      ring
    rw [hsplit, integral_sub e1 e2, integral_rnDeriv_smul h1, integral_rnDeriv_smul h2, h k,
      sub_self]
  have hderiv : Γ.rnDeriv μ =ᵐ[μ] Γ'.rnDeriv μ := by
    filter_upwards [hae, Measure.rnDeriv_ne_top Γ μ, Measure.rnDeriv_ne_top Γ' μ] with x hx h3 h4
    exact (ENNReal.toReal_eq_toReal_iff' h3 h4).mp (sub_eq_zero.mp hx)
  rw [← Measure.withDensity_rnDeriv_eq Γ μ h1, ← Measure.withDensity_rnDeriv_eq Γ' μ h2,
    withDensity_congr_ae hderiv]

/-- Overlaps with an approximate identity converge uniformly. -/
theorem exists_overlap_close (g : 𝓢(Space, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : 𝓢(Space, ℝ), ∀ v, |overlap f g v - g v| ≤ ε := by
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuous_iff.mp (uniformContinuous_schwartz g) ε hε
  let bump : ContDiffBump (0 : Space) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let f : 𝓢(Space, ℝ) :=
    (bump.hasCompactSupport_normed (μ := volume)).toSchwartzMap bump.contDiff_normed
  have hf : ∀ u, f u = bump.normed volume u := fun u => rfl
  have hf1 : ∫ u, f u = 1 := bump.integral_normed
  refine ⟨f, fun v => ?_⟩
  have hint : Integrable fun u => f u * g (u + v) := by
    obtain ⟨G, -, hG⟩ := exists_schwartz_bound g
    refine ((integrable_abs_schwartz f).const_mul G).mono'
      (f.continuous.mul
        (g.continuous.comp (continuous_id.add continuous_const))).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hG _) (abs_nonneg _)
  have hdiff : overlap f g v - g v = ∫ u, f u * (g (u + v) - g v) := by
    have h1 : ∫ u, f u * g v = g v := by rw [integral_mul_const, hf1, one_mul]
    rw [overlap]
    conv_lhs => rw [← h1]
    rw [← integral_sub hint (f.integrable.mul_const _)]
    exact integral_congr_ae (Eventually.of_forall fun u => by ring)
  rw [hdiff, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (f.integrable.const_mul ε)
    (Eventually.of_forall fun u => ?_)).trans (le_of_eq ?_)
  · have hf0 : 0 ≤ f u := bump.nonneg_normed u
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf0, mul_comm]
    by_cases hu : u ∈ Metric.ball (0 : Space) δ
    · refine mul_le_mul_of_nonneg_right ?_ hf0
      rw [← Real.dist_eq]
      refine (hunif ?_).le
      rw [dist_eq_norm, add_sub_cancel_right]
      rwa [Metric.mem_ball, dist_zero_right] at hu
    · have h0 : f u = 0 := by
        rw [hf]
        by_contra h
        have h2 : u ∈ Function.support (bump.normed volume) := h
        rw [bump.support_normed_eq] at h2
        exact hu h2
      rw [h0, mul_zero, mul_zero]
  · rw [integral_const_mul, hf1, mul_one]

/-- A finite measure on `ℝ³` is determined by the integrals of the overlaps. -/
theorem measure_ext_of_overlap {Γ Γ' : Measure Space} [IsFiniteMeasure Γ] [IsFiniteMeasure Γ']
    (h : ∀ f g : 𝓢(Space, ℝ), ∫ v, overlap f g v ∂Γ = ∫ v, overlap f g v ∂Γ') : Γ = Γ' := by
  refine measure_ext_of_schwartz fun g => ?_
  have hint : ∀ (Λ : Measure Space) [IsFiniteMeasure Λ] (f : 𝓢(Space, ℝ)),
      Integrable (overlap f g) Λ := fun Λ _ f => by
    obtain ⟨G, -, hG⟩ := exists_schwartz_bound g
    exact Integrable.of_bound (continuous_overlap f g).aestronglyMeasurable _
      (Eventually.of_forall (abs_overlap_le f g hG))
  have hclose : ∀ (Λ : Measure Space) [IsFiniteMeasure Λ] (f : 𝓢(Space, ℝ)) (ε : ℝ),
      (∀ v, |overlap f g v - g v| ≤ ε) → |∫ v, overlap f g v ∂Λ - ∫ v, g v ∂Λ| ≤ ε * Λ.real univ :=
    fun Λ _ f ε hf => by
      rw [← integral_sub (hint Λ f) g.integrable, ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le_const (Eventually.of_forall hf)
  set K : ℝ := Γ.real univ + Γ'.real univ + 1 with hK
  have hK0 : 0 < K := by positivity
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨f, hf⟩ := exists_overlap_close g (div_pos hε hK0)
  have h1 := abs_le.mp (hclose Γ f _ hf)
  have h2 := abs_le.mp (hclose Γ' f _ hf)
  have h3 : ε / K * Γ.real univ + ε / K * Γ'.real univ ≤ ε := by
    rw [← mul_add, div_mul_eq_mul_div, div_le_iff₀ hK0]
    exact mul_le_mul_of_nonneg_left (by linarith) hε.le
  rw [h f g] at h1
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end IsingMag
