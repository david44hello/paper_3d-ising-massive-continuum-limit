-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.SmearBounds
public import IsingMag.Lattice.OctantKernel
public import IsingMag.Lattice.FieldLaw

/-!
# Tightness of the laws of `X_R`

Every Schwartz function is the integral of the octant kernel against `kernelOp f`.  So
`|X_R(f)| ≤ p(f) G_R` with a fixed continuous seminorm `p` and the random variable
`G_R = ∫ (1 + |y|)^(-4) |X_R(κ(· - y))| dy`, whose mean is bounded.  The distributions bounded by a
multiple of `p` form a compact set, so the laws of `X_R` are tight.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap LineDeriv ENNReal

namespace IsingMag

variable {β Δ : ℝ}

/-! ### The seminorm -/

/-- The operator `1 + ∂_i` as a continuous linear map. -/
noncomputable def onePlusDerivCLM (i : Fin 3) : 𝓢(Space, ℝ) →L[ℝ] 𝓢(Space, ℝ) :=
  ContinuousLinearMap.id ℝ _
    + LineDeriv.lineDerivOpCLM ℝ 𝓢(Space, ℝ) (EuclideanSpace.single i (1 : ℝ) : Space)

/-- The operator `kernelOp` as a continuous linear map. -/
noncomputable def kernelOpCLM : 𝓢(Space, ℝ) →L[ℝ] 𝓢(Space, ℝ) :=
  (onePlusDerivCLM 0).comp ((onePlusDerivCLM 1).comp (onePlusDerivCLM 2))

theorem kernelOpCLM_apply (f : 𝓢(Space, ℝ)) : kernelOpCLM f = kernelOp f := rfl

/-- The seminorm that controls a Schwartz function by a multiple of the decay. -/
noncomputable def decaySeminorm : Seminorm ℝ 𝓢(Space, ℝ) :=
  (2 ^ 4 : NNReal) • (Finset.Iic (4, 0)).sup fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2

theorem abs_le_decaySeminorm (f : 𝓢(Space, ℝ)) (x : Space) :
    |f x| ≤ decaySeminorm f * decay x := abs_schwartz_le f x

theorem continuous_decaySeminorm : Continuous decaySeminorm := by
  have h1 : Continuous (⇑((Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℝ Space ℝ) :
      Seminorm ℝ 𝓢(Space, ℝ))) := by
    induction (Finset.Iic (4, 0) : Finset (ℕ × ℕ)) using Finset.induction_on with
    | empty => exact continuous_const
    | insert a s _ ih =>
      rw [Finset.sup_insert]
      exact ((schwartz_withSeminorms ℝ Space ℝ).continuous_seminorm a).max ih
  exact continuous_const.mul h1

/-- The seminorm `p(f) = C sup (1 + |y|)^4 |kernelOp f (y)|`. -/
noncomputable def kernelSeminorm : Seminorm ℝ 𝓢(Space, ℝ) :=
  decaySeminorm.comp kernelOpCLM.toLinearMap

theorem continuous_kernelSeminorm : Continuous kernelSeminorm :=
  continuous_decaySeminorm.comp kernelOpCLM.continuous

theorem abs_kernelOp_le (f : 𝓢(Space, ℝ)) (y : Space) :
    |kernelOp f y| ≤ kernelSeminorm f * decay y := abs_le_decaySeminorm (kernelOp f) y

/-! ### The kernel -/

theorem exists_octantKernel_le : ∃ K : ℝ, 0 < K ∧ ∀ u, octantKernel u ≤ K * decay u := by
  refine ⟨Nat.factorial 4 * Real.exp 1, by positivity, fun u => (octantKernel_le u).trans ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (x := 1 + ‖u‖) (by positivity) 4
  rw [div_le_iff₀ (by positivity)] at h1
  rw [decay_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc Real.exp (-‖u‖) * (1 + ‖u‖) ^ 4
      ≤ Real.exp (-‖u‖) * (Real.exp (1 + ‖u‖) * Nat.factorial 4) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Nat.factorial 4 * (Real.exp (-‖u‖) * Real.exp (1 + ‖u‖)) := by ring
    _ = Nat.factorial 4 * Real.exp 1 := by rw [← Real.exp_add]; congr 2; ring

/-- The coefficients of `X_R(κ(· - y))`. -/
noncomputable def kernelCoef (β R : ℝ) (y : Space) (z : Site) : ℝ :=
  smearCoef β R (fun x => octantKernel (x - y)) z

theorem exists_isSmear_kernelCoef (hβ : 0 ≤ β) : ∃ K : ℝ, 0 < K ∧ ∀ (R : ℝ) (y : Space), 1 ≤ R →
    IsSmear β R K y (kernelCoef β R y) := by
  obtain ⟨K, hK0, hK⟩ := exists_octantKernel_le
  refine ⟨K, hK0, fun R y hR => isSmear_smearCoef hβ hR fun x => ?_⟩
  rw [abs_of_nonneg (octantKernel_nonneg _)]
  exact hK _

theorem measurable_kernelCoef (R : ℝ) (z : Site) : Measurable fun y => kernelCoef β R y z := by
  unfold kernelCoef smearCoef
  exact (octantKernel_measurable.comp (measurable_const.sub measurable_id)).const_mul _

theorem measurable_spinSum_kernel (hβ : 0 ≤ β) {R : ℝ} (hR : 1 ≤ R) :
    Measurable fun p : Space × (Site → Bool) => spinSum (kernelCoef β R p.1) p.2 := by
  obtain ⟨K, -, hK⟩ := exists_isSmear_kernelCoef hβ
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (p : Space × (Site → Bool)) => linearSum (cube n) (kernelCoef β R p.1) p.2)
    (fun n => ?_) (tendsto_pi_nhds.mpr fun p =>
      tendsto_linearSum_cube ((hK R p.1 hR).summable hR) p.2)
  unfold linearSum
  exact Finset.measurable_sum _ fun z _ => ((measurable_kernelCoef R z).comp measurable_fst).mul
    ((continuous_spin_apply z).measurable.comp measurable_snd)

/-- The random variable that bounds `X_R`. -/
noncomputable def kernelBound (β R : ℝ) (σ : Site → Bool) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (decay y * |spinSum (kernelCoef β R y) σ|)

theorem decay_mul_decay_sub_le (x y : Space) :
    decay (x - y) * decay y ≤ 16 * decay x * (decay (x - y) + decay y) := by
  have key : ∀ u v : Space, ‖v‖ ≤ ‖u‖ → u + v = x → decay u * decay v ≤ 16 * decay x * decay v := by
    intro u v h1 h2
    refine mul_le_mul_of_nonneg_right ?_ (decay_pos v).le
    rw [decay_eq, decay_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    have h3 : 1 + ‖x‖ ≤ 2 * (1 + ‖u‖) := by
      rw [← h2]; linarith [norm_add_le u v, norm_nonneg u]
    calc (1 + ‖x‖) ^ 4 ≤ (2 * (1 + ‖u‖)) ^ 4 := pow_le_pow_left₀ (by positivity) h3 4
      _ = (1 + ‖u‖) ^ 4 * 16 := by ring
  have hx := decay_pos x
  have h1 := decay_pos (x - y)
  have h2 := decay_pos y
  rcases le_total ‖y‖ ‖x - y‖ with h | h
  · refine (key (x - y) y h (sub_add_cancel x y)).trans ?_
    nlinarith [mul_pos hx h1]
  · rw [mul_comm (decay (x - y))]
    refine (key y (x - y) h (add_sub_cancel y x)).trans ?_
    nlinarith [mul_pos hx h2]

/-- `X_R(f)` is the integral of `X_R(κ(· - y))` against `kernelOp f`. -/
theorem spinSum_eq_integral (hβ : 0 ≤ β) {R : ℝ} (hR : 1 ≤ R) (f : 𝓢(Space, ℝ))
    (σ : Site → Bool) :
    spinSum (smearCoef β R f) σ = ∫ y, spinSum (kernelCoef β R y) σ * kernelOp f y := by
  obtain ⟨K, hK0, hK⟩ := exists_octantKernel_le
  have hs := blockScale_pos hβ hR
  set s := blockScale (stateCorr β) R with hsdef
  set P := kernelSeminorm f
  have hP : 0 ≤ P := apply_nonneg _ _
  let F : Site → Space → ℝ := fun z y => kernelCoef β R y z * spin (σ z) * kernelOp f y
  have hmeas : ∀ z, AEStronglyMeasurable (F z) volume := fun z =>
    (((measurable_kernelCoef R z).mul_const _).mul
      (kernelOp f).continuous.measurable).aestronglyMeasurable
  have hbound : ∀ z y, ‖F z y‖ ≤ s⁻¹ * K * P * 16 * decay (scaled R z)
      * (decay (scaled R z - y) + decay y) := by
    intro z y
    have h1 : ‖F z y‖ = s⁻¹ * octantKernel (scaled R z - y) * |kernelOp f y| := by
      simp only [F, kernelCoef, smearCoef]
      rw [norm_mul, norm_mul_spin, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_pos (inv_pos.mpr hs), abs_of_nonneg (octantKernel_nonneg _)]
    rw [h1]
    have hd1 := decay_pos (scaled R z - y)
    calc s⁻¹ * octantKernel (scaled R z - y) * |kernelOp f y|
        ≤ s⁻¹ * (K * decay (scaled R z - y)) * (P * decay y) := by
          have := hK (scaled R z - y)
          have := abs_kernelOp_le f y
          have := octantKernel_nonneg (scaled R z - y)
          have := (inv_pos.mpr hs).le
          gcongr
      _ = s⁻¹ * K * P * (decay (scaled R z - y) * decay y) := by ring
      _ ≤ s⁻¹ * K * P * (16 * decay (scaled R z) * (decay (scaled R z - y) + decay y)) :=
          mul_le_mul_of_nonneg_left (decay_mul_decay_sub_le _ _)
            (by have := (inv_pos.mpr hs).le; positivity)
      _ = _ := by ring
  have hshift : ∀ x : Space, Integrable fun y => decay (x - y) := fun x =>
    decay_integrable.comp_sub_left x
  have hdom : ∀ z, Integrable fun y => s⁻¹ * K * P * 16 * decay (scaled R z)
      * (decay (scaled R z - y) + decay y) := fun z =>
    ((hshift _).add decay_integrable).const_mul _
  have hint : ∀ z, Integrable (F z) := fun z =>
    (hdom z).mono' (hmeas z) (Eventually.of_forall (hbound z))
  have hsum : Summable fun z => ∫ y, ‖F z y‖ := by
    refine Summable.of_nonneg_of_le (fun z => integral_nonneg fun y => norm_nonneg _) (fun z => ?_)
      ((hasSum_scaled test_decay hR).summable.mul_left (s⁻¹ * K * P * 16 * (2 * ∫ y, decay y)))
    refine (integral_mono (hint z).norm (hdom z) (hbound z)).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add (hshift _) decay_integrable,
      integral_sub_left_eq_self decay volume (scaled R z)]
    ring
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  have h1 : ∀ z, ∫ y, F z y = smearCoef β R f z * spin (σ z) := fun z => by
    have h2 : ∀ y, F z y = (s⁻¹ * spin (σ z)) * (octantKernel (scaled R z - y) * kernelOp f y) :=
      fun y => by simp only [F, kernelCoef, smearCoef]; ring
    simp only [h2]
    rw [integral_const_mul, ← eq_integral_octantKernel, smearCoef]
    ring
  have h3 : ∀ y, ∑' z, F z y = spinSum (kernelCoef β R y) σ * kernelOp f y := fun y => by
    simp only [F, tsum_mul_right, spinSum]
  simp only [h1, h3] at h
  exact h.tsum_eq

theorem abs_spinSum_le_kernelBound (hβ : 0 ≤ β) {R : ℝ} (hR : 1 ≤ R) (f : 𝓢(Space, ℝ))
    (σ : Site → Bool) (hσ : kernelBound β R σ ≠ ∞) :
    |spinSum (smearCoef β R f) σ| ≤ kernelSeminorm f * (kernelBound β R σ).toReal := by
  have hP : 0 ≤ kernelSeminorm f := apply_nonneg _ _
  have hm : Measurable fun y => decay y * |spinSum (kernelCoef β R y) σ| :=
    test_decay.cont.measurable.mul
      ((measurable_spinSum_kernel hβ hR).comp (measurable_id.prodMk measurable_const)).abs
  have hn : ∀ y, 0 ≤ decay y * |spinSum (kernelCoef β R y) σ| := fun y =>
    mul_nonneg (decay_pos y).le (abs_nonneg _)
  have hi : Integrable fun y => decay y * |spinSum (kernelCoef β R y) σ| := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn)]
    exact lt_top_iff_ne_top.mpr hσ
  rw [spinSum_eq_integral hβ hR, kernelBound,
    ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hm.aestronglyMeasurable,
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |spinSum (kernelCoef β R y) σ| * |kernelOp f y|
      ≤ |spinSum (kernelCoef β R y) σ| * (kernelSeminorm f * decay y) :=
        mul_le_mul_of_nonneg_left (abs_kernelOp_le f y) (abs_nonneg _)
    _ = _ := by ring

/-- The mean of the bound. -/
theorem exists_lintegral_kernelBound_le (hβ : 0 ≤ β) (hmom : ZeroFieldMoments (stateCorr β) Δ)
    (hplusb : PlusBoundaryBound (stateCorr β) (plusMean β)) (T : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (g : Site → ℝ), 1 ≤ R →
      (∀ z, |g z| ≤ T / blockScale (stateCorr β) R) →
      ∫⁻ σ, kernelBound β R σ ∂(fieldState β g : Measure (Site → Bool)) ≤ ENNReal.ofReal C := by
  obtain ⟨K, hK0, hK⟩ := exists_isSmear_kernelCoef hβ
  obtain ⟨D, hD0, hD⟩ := exists_abs_smear_le hβ hmom hplusb T hT
  have hI : 0 ≤ ∫ y, decay y := integral_nonneg fun y => (decay_pos y).le
  refine ⟨(∫ y, decay y) * (D * K) + 1, by positivity, fun R g hR hg => ?_⟩
  set μ : Measure (Site → Bool) := (fieldState β g : Measure (Site → Bool))
  have hm := measurable_spinSum_kernel hβ hR
  have hm2 : Measurable fun p : (Site → Bool) × Space =>
      ENNReal.ofReal (decay p.2 * |spinSum (kernelCoef β R p.2) p.1|) :=
    ((test_decay.cont.measurable.comp measurable_snd).mul
      (hm.comp measurable_swap).abs).ennreal_ofReal
  unfold kernelBound
  rw [lintegral_lintegral_swap (f := fun σ y =>
    ENNReal.ofReal (decay y * |spinSum (kernelCoef β R y) σ|)) hm2.aemeasurable]
  have hinner : ∀ y, ∫⁻ σ, ENNReal.ofReal (decay y * |spinSum (kernelCoef β R y) σ|) ∂μ
      ≤ ENNReal.ofReal (decay y * (D * K)) := fun y => by
    have hc := continuous_spinSum ((hK R y hR).summable hR)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous (by fun_prop) μ)
      (Eventually.of_forall fun σ => mul_nonneg (decay_pos y).le (abs_nonneg _)),
      integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (hD R K y g _ hR hK0.le hg (hK R y hR)) (decay_pos y).le)
  refine (lintegral_mono hinner).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (decay_integrable.mul_const _)
    (Eventually.of_forall fun y => mul_nonneg (decay_pos y).le (by positivity)),
    integral_mul_const]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem measurable_kernelBound (hβ : 0 ≤ β) {R : ℝ} (hR : 1 ≤ R) :
    Measurable (kernelBound β R) := by
  have hm2 : Measurable fun p : (Site → Bool) × Space =>
      ENNReal.ofReal (decay p.2 * |spinSum (kernelCoef β R p.2) p.1|) :=
    ((test_decay.cont.measurable.comp measurable_snd).mul
      ((measurable_spinSum_kernel hβ hR).comp measurable_swap).abs).ennreal_ofReal
  exact hm2.lintegral_prod_right'

/-- The probability that some `|X_R(f)|` exceeds `K p(f)` is at most `C / K`. -/
theorem exists_measure_exceed_le (hβ : 0 ≤ β) (hmom : ZeroFieldMoments (stateCorr β) Δ)
    (hplusb : PlusBoundaryBound (stateCorr β) (plusMean β)) (T : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R K : ℝ) (g : Site → ℝ), 1 ≤ R → 0 < K →
      (∀ z, |g z| ≤ T / blockScale (stateCorr β) R) →
      (fieldState β g : Measure (Site → Bool))
        {σ | ¬ ∀ f : 𝓢(Space, ℝ), |spinSum (smearCoef β R f) σ| ≤ K * kernelSeminorm f}
          ≤ ENNReal.ofReal (C / K) := by
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_kernelBound_le hβ hmom hplusb T hT
  refine ⟨C, hC0, fun R K g hR hK hg => ?_⟩
  have hK' : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.mpr hK).ne'
  refine (measure_mono (t := {σ | ENNReal.ofReal K ≤ kernelBound β R σ}) fun σ hσ => ?_).trans
    ((meas_ge_le_lintegral_div (measurable_kernelBound hβ hR).aemeasurable hK'
      ENNReal.ofReal_ne_top).trans ?_)
  · by_contra hlt
    have hlt' : kernelBound β R σ < ENNReal.ofReal K := not_le.mp hlt
    refine hσ fun f => ?_
    refine (abs_spinSum_le_kernelBound hβ hR f σ (hlt'.trans ENNReal.ofReal_lt_top).ne).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _)
    exact ENNReal.toReal_le_of_le_ofReal hK.le hlt'.le
  · rw [ENNReal.ofReal_div_of_pos hK]
    exact ENNReal.div_le_div_right (hC R g hR hg) _

end IsingMag
