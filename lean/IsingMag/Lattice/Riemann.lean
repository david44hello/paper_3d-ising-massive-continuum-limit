-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Objects
public import IsingMag.Lattice.Gauss

/-!
# Lattice sums as integrals of step functions

For a continuous function with decay `(1 + |x|)^(-4)`, the sum over the lattice of mesh `1 / R` is an
exact integral of a step function.  This gives summability and the limit of the Riemann sums.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

/-- The unit cell of a point. -/
noncomputable def cellOf (x : Space) : Site := fun i => ⌊x i⌋

theorem decay_integrable : Integrable decay :=
  integrable_one_add_norm (by simp; norm_num)

theorem decay_le_one (x : Space) : decay x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)

/-- A continuous function with the decay used here. -/
structure Test (f : Space → ℝ) : Prop where
  cont : Continuous f
  bound : ∃ C, ∀ x, |f x| ≤ C * decay x

theorem test_decay : Test decay :=
  ⟨by unfold decay
      exact (continuous_const.add continuous_norm).rpow_const fun x =>
        Or.inl (by linarith [norm_nonneg x] : (0 : ℝ) < 1 + ‖x‖).ne',
    1, fun x => by rw [one_mul, abs_of_pos (decay_pos x)]⟩

theorem test_schwartz (f : 𝓢(Space, ℝ)) : Test f := by
  refine ⟨f.continuous, ?_⟩
  obtain ⟨C₀, hC₀⟩ := f.decay 0 0
  obtain ⟨C₄, hC₄⟩ := f.decay 4 0
  refine ⟨8 * (C₀ + C₄), fun x => ?_⟩
  have h0 := hC₀.2 x
  have h4 := hC₄.2 x
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0 h4
  have hpos : 0 < (1 + ‖x‖) ^ 4 := by positivity
  have hdecay : decay x = ((1 + ‖x‖) ^ 4)⁻¹ := by
    rw [decay, Real.rpow_neg (by positivity)]
    norm_cast
  rw [hdecay, ← div_eq_mul_inv, le_div_iff₀ hpos]
  have hbinom : (1 + ‖x‖) ^ 4 ≤ 8 * (1 + ‖x‖ ^ 4) := by
    nlinarith [sq_nonneg (‖x‖ - 1), sq_nonneg (‖x‖ ^ 2 - 1), sq_nonneg (‖x‖ ^ 2 - ‖x‖),
      norm_nonneg x, sq_nonneg (‖x‖ + 1)]
  calc |f x| * (1 + ‖x‖) ^ 4 ≤ |f x| * (8 * (1 + ‖x‖ ^ 4)) :=
        mul_le_mul_of_nonneg_left hbinom (abs_nonneg _)
    _ = 8 * (|f x| + ‖x‖ ^ 4 * |f x|) := by ring
    _ ≤ 8 * (C₀ + C₄) := by linarith

/-- A Schwartz function is bounded by a fixed seminorm times `decay`. -/
theorem abs_schwartz_le (f : 𝓢(Space, ℝ)) (x : Space) :
    |f x| ≤ 2 ^ 4 * ((Finset.Iic (4, 0)).sup fun m : ℕ × ℕ =>
      SchwartzMap.seminorm ℝ m.1 m.2) f * decay x := by
  have h := norm_schwartz_mul_spin_le f x true
  rwa [spin, if_pos rfl, mul_one] at h

/-- The lattice point below `R x`, divided by `R`. -/
noncomputable def rounded (R : ℝ) (x : Space) : Space := scaled R (cellOf (R • x))

theorem norm_rounded_sub_le {R : ℝ} (hR : 0 < R) (x : Space) : ‖rounded R x - x‖ ≤ 2 / R := by
  have hcoord : ∀ i, |(rounded R x - x) i| ≤ 1 / R := by
    intro i
    have h1 := Int.floor_le (R * x i)
    have h2 := Int.lt_floor_add_one (R * x i)
    have hval : (rounded R x - x) i = ((⌊R * x i⌋ : ℝ) - R * x i) / R := by
      simp only [rounded, scaled, cellOf, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
    rw [hval, abs_div, abs_of_pos hR]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hR.le
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc ∑ i, ‖(rounded R x - x) i‖ ^ 2 ≤ ∑ _i : Fin 3, (1 / R) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
    _ = 3 * (1 / R) ^ 2 := by simp
    _ ≤ (2 / R) ^ 2 := by rw [div_pow, div_pow]; ring_nf; gcongr; norm_num

theorem tendsto_rounded (x : Space) : Tendsto (fun R => rounded R x) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_gt_atTop 0).mono fun R hR => norm_rounded_sub_le hR x) ?_
  exact tendsto_const_nhds.div_atTop tendsto_id

theorem decay_rounded_le {R : ℝ} (hR : 1 ≤ R) (x : Space) :
    decay (rounded R x) ≤ 81 * decay x := by
  have hdist : ‖rounded R x - x‖ ≤ 2 :=
    (norm_rounded_sub_le (by linarith) x).trans (by rw [div_le_iff₀ (by linarith)]; linarith)
  have htri : ‖x‖ ≤ ‖rounded R x‖ + 2 := by
    have := norm_sub_norm_le x (rounded R x)
    rw [norm_sub_rev] at this
    linarith
  have hle : (1 + ‖x‖) / 3 ≤ 1 + ‖rounded R x‖ := by linarith [norm_nonneg (rounded R x)]
  calc decay (rounded R x) ≤ ((1 + ‖x‖) / 3) ^ (-(4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)
    _ = 81 * decay x := by
        rw [Real.div_rpow (by positivity) (by norm_num), decay, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3)]
        norm_num
        ring

theorem cellOf_measurable : Measurable cellOf := by
  refine measurable_pi_iff.mpr fun i => Int.measurable_floor.comp ?_
  fun_prop

theorem rounded_measurable (R : ℝ) : Measurable (rounded R) :=
  (Measurable.of_discrete (f := scaled R)).comp (cellOf_measurable.comp (measurable_const_smul R))

/-- A test function on the lattice of mesh `1 / R`. -/
theorem abs_rounded_le {f : Space → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C * decay x) {R : ℝ} (hR : 1 ≤ R)
    (x : Space) : |f (rounded R x)| ≤ C * 81 * decay x := by
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC 0)) (decay_pos 0)
  refine (hC _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (decay_rounded_le hR x) hC0

theorem rounded_integrable {f : Space → ℝ} (hf : Test f) {R : ℝ} (hR : 1 ≤ R) :
    Integrable fun x => f (rounded R x) := by
  obtain ⟨C, hC⟩ := hf.bound
  exact (decay_integrable.const_mul (C * 81)).mono'
    (hf.cont.measurable.comp (rounded_measurable R)).aestronglyMeasurable
    (Eventually.of_forall (abs_rounded_le hC hR))

/-- The lattice sum of a test function is the integral of a step function. -/
theorem hasSum_scaled {f : Space → ℝ} (hf : Test f) {R : ℝ} (hR : 1 ≤ R) :
    HasSum (fun z : Site => f (scaled R z)) (R ^ 3 * ∫ x, f (rounded R x)) := by
  have hR0 : (0 : ℝ) < R := by linarith
  let whole : Space → ℝ := fun x => f (scaled R (cellOf x))
  have hint : Integrable whole := by
    rw [← integrable_comp_smul_iff (volume : Measure Space) whole hR0.ne']
    exact rounded_integrable hf hR
  have hchange : ∫ x, whole x = R ^ 3 * ∫ x, f (rounded R x) := by
    have h := Measure.integral_comp_smul (volume : Measure Space) whole R
    have hdim : Module.finrank ℝ Space = 3 := by simp
    rw [hdim, abs_of_pos (by positivity), smul_eq_mul] at h
    change ∫ x, f (rounded R x) = _ at h
    rw [h]
    field_simp
  let fiber : Site → Set Space := fun z => {x | cellOf x = z}
  have hmeas : ∀ z, MeasurableSet (fiber z) := fun z => cellOf_measurable (measurableSet_singleton z)
  have hdisj : Pairwise (Function.onFun Disjoint fiber) := fun z w hzw =>
    Set.disjoint_left.mpr fun p hz hw => hzw (hz.symm.trans hw)
  have hunion : ⋃ z, fiber z = univ := by
    ext p
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨_, rfl⟩
  have hvol : ∀ z, volume.real (fiber z) = 1 := by
    intro z
    have hbox : fiber z = (WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹'
        (univ.pi fun i => Ico (z i : ℝ) (z i + 1)) := by
      ext x
      simp only [fiber, mem_setOf_eq, mem_preimage, mem_univ_pi, mem_Ico, funext_iff, cellOf,
        Int.floor_eq_iff]
    have hcube : MeasurableSet (univ.pi fun i => Ico (z i : ℝ) (z i + 1)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ico
    rw [measureReal_def, hbox,
      (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hcube.nullMeasurableSet,
      Real.volume_pi_Ico]
    simp
  have hsum := hasSum_integral_iUnion (μ := (volume : Measure Space)) hmeas hdisj
    (f := whole) (by rw [hunion]; exact hint.integrableOn)
  rw [hunion, setIntegral_univ, hchange] at hsum
  refine hsum.congr_fun fun z => ?_
  have hon : ∀ x ∈ fiber z, whole x = f (scaled R z) := by
    intro x hx
    have hx' : cellOf x = z := hx
    simp only [whole, hx']
  rw [setIntegral_congr_fun (hmeas z) hon, setIntegral_const, hvol, one_smul]

/-- The Riemann sums of a test function converge to its integral. -/
theorem tendsto_riemann {f : Space → ℝ} (hf : Test f) :
    Tendsto (fun R : ℝ => (∑' z : Site, f (scaled R z)) / R ^ 3) atTop (𝓝 (∫ x, f x)) := by
  obtain ⟨C, hC⟩ := hf.bound
  have hlim : Tendsto (fun R : ℝ => ∫ x, f (rounded R x)) atTop (𝓝 (∫ x, f x)) :=
    tendsto_integral_filter_of_dominated_convergence (fun x => C * 81 * decay x)
      (Eventually.of_forall fun R =>
        (hf.cont.measurable.comp (rounded_measurable R)).aestronglyMeasurable)
      ((eventually_ge_atTop 1).mono fun R hR => Eventually.of_forall (abs_rounded_le hC hR))
      (decay_integrable.const_mul _)
      (Eventually.of_forall fun x => (hf.cont.tendsto _).comp (tendsto_rounded x))
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun R hR => ?_)
  have hR0 : (0 : ℝ) < R := by linarith
  simp only [(hasSum_scaled hf hR).tsum_eq]
  field_simp

end IsingMag
