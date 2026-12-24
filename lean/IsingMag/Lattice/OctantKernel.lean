-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Objects

/-!
# A Schwartz function as an integral over one-sided exponentials

With `L = (1 + ∂₁) (1 + ∂₂) (1 + ∂₃)` and the bounded kernel `κ(u) = exp (-(u₁ + u₂ + u₃))` on the
octant `u ≥ 0`, continued by zero, every Schwartz function on `ℝ³` is the integral of
`κ(x - y) (L f)(y)`.  So a sum of values of `f` is controlled by one seminorm of `f` and by the same
sum for the fixed kernel.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap LineDeriv

namespace IsingMag

/-- The operator `1 + ∂_i` on Schwartz functions. -/
noncomputable def onePlusDeriv (i : Fin 3) (f : 𝓢(Space, ℝ)) : 𝓢(Space, ℝ) :=
  f + ∂_{(EuclideanSpace.single i (1 : ℝ) : Space)} f

/-- The operator `(1 + ∂₁) (1 + ∂₂) (1 + ∂₃)`. -/
noncomputable def kernelOp (f : 𝓢(Space, ℝ)) : 𝓢(Space, ℝ) :=
  onePlusDeriv 0 (onePlusDeriv 1 (onePlusDeriv 2 f))

/-- The kernel `exp (-(u₁ + u₂ + u₃))` on the octant `u ≥ 0`. -/
noncomputable def octantKernel (u : Space) : ℝ :=
  if ∀ i, 0 ≤ u i then Real.exp (-∑ i, u i) else 0

theorem octantKernel_nonneg (u : Space) : 0 ≤ octantKernel u := by
  unfold octantKernel
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem octantKernel_measurable : Measurable octantKernel := by
  classical
  have hOctant : MeasurableSet {u : Space | ∀ i, 0 ≤ u i} := by
    simp only [setOf_forall]
    refine MeasurableSet.iInter fun i => ?_
    exact measurableSet_le measurable_const (by fun_prop)
  unfold octantKernel
  exact Measurable.ite hOctant (by fun_prop) measurable_const

/-- The kernel decays exponentially in the norm. -/
theorem octantKernel_le (u : Space) : octantKernel u ≤ Real.exp (-‖u‖) := by
  classical
  unfold octantKernel
  split_ifs with h
  · have hnorm : ‖u‖ ≤ ∑ i, u i := by
      calc
        ‖u‖ = ‖∑ i : Fin 3, EuclideanSpace.single i (u i)‖ := by
          congr 1
          ext j
          simp
        _ ≤ ∑ i : Fin 3, ‖EuclideanSpace.single i (u i)‖ :=
          norm_sum_le _ _
        _ = ∑ i, u i := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [Real.norm_eq_abs, abs_of_nonneg (h i)]
    exact Real.exp_le_exp.mpr (neg_le_neg hnorm)
  · exact (Real.exp_pos _).le

private theorem octantKernel_exp_neg_integrable :
    IntegrableOn (fun s : ℝ => Real.exp (-s)) (Ioi (0 : ℝ)) := by
  simpa using
    (exp_neg_integrableOn_Ioi (0 : ℝ) (by norm_num : 0 < (1 : ℝ)))

private noncomputable def octantFactor (s : ℝ) : ℝ :=
  if 0 ≤ s then Real.exp (-s) else 0

private theorem octantFactor_nonneg (s : ℝ) : 0 ≤ octantFactor s := by
  unfold octantFactor
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

private theorem octantFactor_measurable : Measurable octantFactor := by
  unfold octantFactor
  exact Measurable.ite
    (measurableSet_le measurable_const measurable_id)
    (by fun_prop) measurable_const

private theorem octantFactor_integrable : Integrable octantFactor := by
  have hmajor :
      Integrable ((Ioi (-1 : ℝ)).indicator (fun s : ℝ => Real.exp (-s))) := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    simpa using
      (exp_neg_integrableOn_Ioi (-1 : ℝ) (by norm_num : 0 < (1 : ℝ)))
  refine hmajor.mono' octantFactor_measurable.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun s => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (octantFactor_nonneg s)]
  by_cases hs : 0 ≤ s
  · have hs' : s ∈ Ioi (-1 : ℝ) := by
      change -1 < s
      linarith
    simp [octantFactor, hs, hs']
  · by_cases hs' : s ∈ Ioi (-1 : ℝ)
    · rw [octantFactor, if_neg hs, Set.indicator_of_mem hs']
      exact (Real.exp_pos _).le
    · simp [octantFactor, hs, hs']

private theorem integral_octantFactor_mul (h : ℝ → ℝ) :
    (∫ s : ℝ, octantFactor s * h s) =
      ∫ s in Ioi (0 : ℝ), Real.exp (-s) * h s := by
  calc
    (∫ s : ℝ, octantFactor s * h s) =
        ∫ s : ℝ, (Ici (0 : ℝ)).indicator
          (fun t : ℝ => Real.exp (-t) * h t) s := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun s => ?_
      by_cases hs : 0 ≤ s <;> simp [octantFactor, hs]
    _ = ∫ s in Ici (0 : ℝ), Real.exp (-s) * h s :=
      integral_indicator measurableSet_Ici
    _ = ∫ s in Ioi (0 : ℝ), Real.exp (-s) * h s :=
      integral_Ici_eq_integral_Ioi

private theorem octantKernel_eq_prod (u : Space) :
    octantKernel u = ∏ i : Fin 3, octantFactor (u i) := by
  classical
  by_cases h : ∀ i, 0 ≤ u i
  · rw [octantKernel, if_pos h]
    calc
      Real.exp (-∑ i, u i) = ∏ i : Fin 3, Real.exp (-u i) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]
      _ = ∏ i : Fin 3, octantFactor (u i) := by
        apply Finset.prod_congr rfl
        intro i hi
        simp only [octantFactor, if_pos (h i)]
  · rw [octantKernel, if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp only [octantFactor, if_neg hi])

private theorem octantKernel_integrable : Integrable octantKernel := by
  classical
  have hprod :
      Integrable (fun u : Fin 3 → ℝ => ∏ i, octantFactor (u i)) := by
    exact Integrable.fintype_prod
      (μ := fun _ : Fin 3 => (volume : Measure ℝ))
      (fun _ => octantFactor_integrable)
  have hcomp :
      Integrable (fun u : Space => ∏ i : Fin 3, octantFactor (u i)) := by
    change Integrable
      ((fun u : Fin 3 → ℝ => ∏ i, octantFactor (u i)) ∘
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm)
    rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin 3)).integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
    exact hprod
  have hkernel :
      octantKernel = (fun u : Space => ∏ i : Fin 3, octantFactor (u i)) :=
    funext octantKernel_eq_prod
  rw [hkernel]
  exact hcomp

private theorem octantKernel_mul_schwartz_integrable
    (g : 𝓢(Space, ℝ)) (x : Space) :
    Integrable (fun u : Space => octantKernel u * g (x - u)) := by
  let C : ℝ := SchwartzMap.seminorm ℝ 0 0 g
  refine (octantKernel_integrable.mul_const C).mono' ?_ ?_
  · have hg : Continuous (fun u : Space => g (x - u)) := by
      fun_prop
    exact (octantKernel_measurable.mul hg.measurable).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u => ?_
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (octantKernel_nonneg u)]
    exact mul_le_mul_of_nonneg_left
      (SchwartzMap.norm_le_seminorm ℝ g _) (octantKernel_nonneg u)

set_option backward.isDefEq.respectTransparency false in
private theorem octantPrimitive_hasDerivAt
    (i : Fin 3) (f : 𝓢(Space, ℝ)) (x : Space) (s : ℝ) :
    HasDerivAt
      (fun t : ℝ => -Real.exp (-t) *
        f (x - t • (EuclideanSpace.single i (1 : ℝ) : Space)))
      (Real.exp (-s) *
        onePlusDeriv i f (x - s • (EuclideanSpace.single i (1 : ℝ) : Space))) s := by
  let e : Space := EuclideanSpace.single i (1 : ℝ)
  have hdiff : Differentiable ℝ (fun y : Space => f y) := by
    fun_prop
  have hpath : HasDerivAt (fun t : ℝ => x - t • e) (-e) s := by
    convert! (hasDerivAt_const s x).sub
      ((hasDerivAt_id s).smul_const e) using 1 <;> simp
  have hf : HasDerivAt (fun t : ℝ => f (x - t • e))
      (fderiv ℝ f (x - s • e) (-e)) s :=
    (hdiff (x - s • e)).hasFDerivAt.comp_hasDerivAt s hpath
  have hexp : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-s)) s := by
    convert! (((hasDerivAt_id s).neg.exp).neg) using 1 <;> simp
  convert hexp.mul hf using 1 <;>
    simp [onePlusDeriv, SchwartzMap.lineDerivOp_apply_eq_fderiv, e] <;> ring

private theorem octantPrimitive_tendsto
    (i : Fin 3) (f : 𝓢(Space, ℝ)) (x : Space) :
    Tendsto
      (fun s : ℝ => -Real.exp (-s) *
        f (x - s • (EuclideanSpace.single i (1 : ℝ) : Space)))
      atTop (𝓝 0) := by
  let C : ℝ := SchwartzMap.seminorm ℝ 0 0 f
  have hbound (s : ℝ) :
      ‖-Real.exp (-s) *
        f (x - s • (EuclideanSpace.single i (1 : ℝ) : Space))‖ ≤
        Real.exp (-s) * C := by
    rw [norm_mul, norm_neg, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (SchwartzMap.norm_le_seminorm ℝ f _) (Real.exp_pos _).le
  have hexp : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  exact squeeze_zero_norm hbound (by simpa using hexp.mul_const C)

/-- One coordinate: `f(x)` is the integral of `exp (-s) ((1 + ∂_i) f)(x - s e_i)` over `s ≥ 0`. -/
theorem eq_integral_onePlusDeriv (i : Fin 3) (f : 𝓢(Space, ℝ)) (x : Space) :
    f x = ∫ s in Ioi (0 : ℝ), Real.exp (-s)
      * onePlusDeriv i f (x - s • (EuclideanSpace.single i (1 : ℝ) : Space)) := by
  let e : Space := EuclideanSpace.single i (1 : ℝ)
  let C : ℝ := SchwartzMap.seminorm ℝ 0 0 (onePlusDeriv i f)
  have hbound (s : ℝ) :
      ‖Real.exp (-s) * onePlusDeriv i f (x - s • e)‖ ≤
        Real.exp (-s) * C := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (SchwartzMap.norm_le_seminorm ℝ (onePlusDeriv i f) _) (Real.exp_pos _).le
  have hint :
      IntegrableOn
        (fun s : ℝ => Real.exp (-s) * onePlusDeriv i f (x - s • e))
        (Ioi (0 : ℝ)) := by
    refine (octantKernel_exp_neg_integrable.mul_const C).mono' ?_ ?_
    · have hc : Continuous
          (fun s : ℝ => Real.exp (-s) * onePlusDeriv i f (x - s • e)) := by
        fun_prop
      exact hc.aestronglyMeasurable
    · exact Filter.Eventually.of_forall hbound
  have hcont :
      ContinuousWithinAt
        (fun s : ℝ => -Real.exp (-s) * f (x - s • e))
        (Ici (0 : ℝ)) 0 :=
    (octantPrimitive_hasDerivAt i f x 0).continuousAt.continuousWithinAt
  have hFTC :
      (∫ s in Ioi (0 : ℝ),
        Real.exp (-s) * onePlusDeriv i f (x - s • e)) =
        (0 : ℝ) - (-Real.exp (-(0 : ℝ)) * f (x - (0 : ℝ) • e)) :=
    integral_Ioi_of_hasDerivAt_of_tendsto hcont
      (fun s _ => octantPrimitive_hasDerivAt i f x s)
      hint (octantPrimitive_tendsto i f x)
  simpa using hFTC.symm

private theorem eq_integral_onePlusDeriv_iterated
    (f : 𝓢(Space, ℝ)) (x : Space) :
    f x =
      ∫ s₂ in Ioi (0 : ℝ), Real.exp (-s₂) *
        (∫ s₁ in Ioi (0 : ℝ), Real.exp (-s₁) *
          (∫ s₀ in Ioi (0 : ℝ), Real.exp (-s₀) *
            kernelOp f
              (x - s₂ • (EuclideanSpace.single 2 (1 : ℝ) : Space)
                - s₁ • (EuclideanSpace.single 1 (1 : ℝ) : Space)
                - s₀ • (EuclideanSpace.single 0 (1 : ℝ) : Space)))) := by
  rw [eq_integral_onePlusDeriv 2 f x]
  apply integral_congr_ae
  filter_upwards [] with s₂
  apply congrArg (fun z : ℝ => Real.exp (-s₂) * z)
  rw [eq_integral_onePlusDeriv 1 (onePlusDeriv 2 f)
    (x - s₂ • (EuclideanSpace.single 2 (1 : ℝ) : Space))]
  apply integral_congr_ae
  filter_upwards [] with s₁
  apply congrArg (fun z : ℝ => Real.exp (-s₁) * z)
  exact eq_integral_onePlusDeriv 0 (onePlusDeriv 1 (onePlusDeriv 2 f))
    (x - s₂ • (EuclideanSpace.single 2 (1 : ℝ) : Space)
      - s₁ • (EuclideanSpace.single 1 (1 : ℝ) : Space))

/-- Successively integrate the last coordinate of a finite real coordinate space. -/
private noncomputable def octantIteratedIntegral :
    (n : ℕ) → ((Fin n → ℝ) → ℝ) → ℝ
  | 0, h => h (fun i => Fin.elim0 i)
  | n + 1, h =>
      ∫ s : ℝ, octantIteratedIntegral n
        (fun u : Fin n → ℝ =>
          h ((MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm (s, u)))

private theorem integral_eq_octantIteratedIntegral :
    ∀ (n : ℕ) (h : (Fin n → ℝ) → ℝ),
      Integrable h → (∫ u, h u) = octantIteratedIntegral n h := by
  intro n
  induction n with
  | zero =>
      intro h hint
      have hc :
          h = fun _ : Fin 0 → ℝ => h (fun i : Fin 0 => Fin.elim0 i) := by
        funext u
        exact congrArg h (Subsingleton.elim _ _)
      have hv : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
        change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))) univ = 1
        have hset :
            (univ : Set (Fin 0 → ℝ)) =
              Set.pi univ (fun _ : Fin 0 => (univ : Set ℝ)) := by
          ext u
          simp
        rw [hset, Measure.pi_pi] <;> simp
      rw [hc]
      simp [octantIteratedIntegral, measureReal_def, hv]
  | succ n ih =>
      intro h hint
      let e : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n + 1) → ℝ) :=
        (MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
      have he : MeasurePreserving e :=
        (volume_preserving_piFinSuccAbove
          (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
      have hint' :
          Integrable (fun p : ℝ × (Fin n → ℝ) => h (e p)) :=
        (he.integrable_comp_emb e.measurableEmbedding).mpr hint
      calc
        (∫ u, h u) =
            ∫ p : ℝ × (Fin n → ℝ), h (e p) :=
          (he.integral_comp' h).symm
        _ = ∫ s : ℝ, ∫ u : Fin n → ℝ, h (e (s, u)) :=
          integral_prod _ hint'
        _ = octantIteratedIntegral (n + 1) h := by
          change (∫ s : ℝ, ∫ u : Fin n → ℝ, h (e (s, u))) =
            ∫ s : ℝ, octantIteratedIntegral n
              (fun u : Fin n → ℝ => h (e (s, u)))
          apply integral_congr_ae
          filter_upwards [hint'.prod_right_ae] with s hs
          exact ih (fun u : Fin n → ℝ => h (e (s, u))) hs

/-- Coordinate transport and Fubini for an integrable function on Euclidean three-space. -/
private theorem space_integral_eq_iterated
    (h : Space → ℝ) (hint : Integrable h) :
    (∫ u : Space, h u) =
      ∫ s₂ : ℝ, ∫ s₁ : ℝ, ∫ s₀ : ℝ,
        h (s₂ • (EuclideanSpace.single 2 (1 : ℝ) : Space)
          + s₁ • (EuclideanSpace.single 1 (1 : ℝ) : Space)
          + s₀ • (EuclideanSpace.single 0 (1 : ℝ) : Space)) := by
  classical
  let e : (Fin 3 → ℝ) ≃ᵐ Space :=
    MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have he : MeasurePreserving e :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  have hint' : Integrable (fun u : Fin 3 → ℝ => h (e u)) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hint
  calc
    (∫ u : Space, h u) = ∫ u : Fin 3 → ℝ, h (e u) :=
      (he.integral_comp' h).symm
    _ = octantIteratedIntegral 3 (fun u : Fin 3 → ℝ => h (e u)) :=
      integral_eq_octantIteratedIntegral 3 _ hint'
    _ = _ := by
      simp only [octantIteratedIntegral]
      apply integral_congr_ae
      filter_upwards [] with s₂
      apply integral_congr_ae
      filter_upwards [] with s₁
      apply integral_congr_ae
      filter_upwards [] with s₀
      apply congrArg h
      ext j
      fin_cases j <;>
        norm_num [e, MeasurableEquiv.toLp, WithLp.equiv,
          MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv, Fin.insertNth, Fin.last,
          Fin.succAbove, Fin.predAbove, smul_eq_mul] <;> rfl

/-- The remaining measure-theoretic step, with absolute integrability supplied explicitly. -/
private theorem octantKernel_convolution_eq_iterated
    (g : Space → ℝ) (x : Space)
    (hint : Integrable (fun u : Space => octantKernel u * g (x - u))) :
    (∫ y : Space, octantKernel (x - y) * g y) =
      ∫ s₂ in Ioi (0 : ℝ), Real.exp (-s₂) *
        (∫ s₁ in Ioi (0 : ℝ), Real.exp (-s₁) *
          (∫ s₀ in Ioi (0 : ℝ), Real.exp (-s₀) *
            g (x - s₂ • (EuclideanSpace.single 2 (1 : ℝ) : Space)
                - s₁ • (EuclideanSpace.single 1 (1 : ℝ) : Space)
                - s₀ • (EuclideanSpace.single 0 (1 : ℝ) : Space)))) := by
  have hkernel (s₂ s₁ s₀ : ℝ) :
      octantKernel
        (s₂ • (EuclideanSpace.single 2 (1 : ℝ) : Space)
          + s₁ • (EuclideanSpace.single 1 (1 : ℝ) : Space)
          + s₀ • (EuclideanSpace.single 0 (1 : ℝ) : Space)) =
        octantFactor s₂ * (octantFactor s₁ * octantFactor s₀) := by
    simp [octantKernel_eq_prod, Fin.prod_univ_three, smul_eq_mul,
      mul_comm, mul_left_comm, mul_assoc]
  calc
    (∫ y : Space, octantKernel (x - y) * g y) =
        ∫ u : Space, octantKernel u * g (x - u) := by
      symm
      simpa only [sub_sub_cancel] using
        (integral_sub_left_eq_self
          (fun y : Space => octantKernel (x - y) * g y) volume x)
    _ = ∫ s₂ : ℝ, ∫ s₁ : ℝ, ∫ s₀ : ℝ,
        octantKernel
          (s₂ • (EuclideanSpace.single 2 (1 : ℝ) : Space)
            + s₁ • (EuclideanSpace.single 1 (1 : ℝ) : Space)
            + s₀ • (EuclideanSpace.single 0 (1 : ℝ) : Space)) *
          g (x -
            (s₂ • (EuclideanSpace.single 2 (1 : ℝ) : Space)
              + s₁ • (EuclideanSpace.single 1 (1 : ℝ) : Space)
              + s₀ • (EuclideanSpace.single 0 (1 : ℝ) : Space))) :=
      space_integral_eq_iterated _ hint
    _ = _ := by
      simp_rw [hkernel, sub_add_eq_sub_sub, mul_assoc,
        integral_const_mul, integral_octantFactor_mul]

/-- **The representation.**  Every Schwartz function is the integral of the kernel against
`kernelOp f`. -/
theorem eq_integral_octantKernel (f : 𝓢(Space, ℝ)) (x : Space) :
    f x = ∫ y, octantKernel (x - y) * kernelOp f y := by
  exact (eq_integral_onePlusDeriv_iterated f x).trans
    (octantKernel_convolution_eq_iterated (fun y => kernelOp f y) x
      (octantKernel_mul_schwartz_integrable (kernelOp f) x)).symm

end IsingMag
