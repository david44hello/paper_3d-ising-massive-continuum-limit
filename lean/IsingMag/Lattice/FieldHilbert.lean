-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.FieldMaps
public import IsingMag.Lattice.HilbertEvolution
public import IsingMag.Lattice.SemigroupGap

/-!
# The Hilbert space of a reflection positive law

* `IsReflectionLaw μ`: a probability law on distributions that is invariant under the reflection and
  the translations of the time coordinate, and reflection positive.
* `isPositiveEvolution`: the form `(F, G) ↦ E[(Θ F) G]` and the translations of supports satisfy the
  hypotheses of the reconstruction, so there is a time evolution (`exists_time_evolution`).
* `isSymmetricSemigroup`: the vacuum is an invariant unit vector.
* `norm_vec_sq_le`: the norm of a vector is at most the norm in `L²`.
* `exists_apply_ne_zero`: if the orthogonal complement of the vacuum is not zero, then `T 1` does
  not vanish on it.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate InnerProductSpace

namespace IsingMag

/-- A law that is invariant under the reflection and the translations of the time coordinate, and
reflection positive. -/
structure IsReflectionLaw (μ : Measure TemperedField) : Prop where
  prob : IsProbabilityMeasure μ
  reflection : μ.map (pullField timeReflection) = μ
  shift : ∀ u : ℝ, μ.map (pullField (timeShift u)) = μ
  positive : ∀ F : TemperedField → ℂ, IsHalfSpaceCylinder F →
    0 ≤ (∫ ω, conj (F (pullField timeReflection ω)) * F ω ∂μ).re

theorem cylinder_mem (F : halfSpaceCylinders) : IsHalfSpaceCylinder F.1 := F.2

/-- The form `(F, G) ↦ E[(Θ F) G]`. -/
noncomputable def fieldForm (μ : Measure TemperedField) (F G : halfSpaceCylinders) : ℂ :=
  ∫ ω, conj (F.1 (pullField timeReflection ω)) * G.1 ω ∂μ

/-- The translation of supports by `u e₁` for `u ≥ 0`. -/
noncomputable def shiftCylinder (u : ℝ) : halfSpaceCylinders →ₗ[ℂ] halfSpaceCylinders :=
  if hu : 0 ≤ u then
    { toFun := fun F => ⟨fun ω => F.1 (pullField (timeShift u) ω), (cylinder_mem F).comp_shift hu⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  else 0

theorem shiftCylinder_apply {u : ℝ} (hu : 0 ≤ u) (F : halfSpaceCylinders) (ω : TemperedField) :
    (shiftCylinder u F).1 ω = F.1 (pullField (timeShift u) ω) := by
  rw [shiftCylinder, dif_pos hu]
  rfl

theorem IsHalfSpaceCylinder.continuous_time {F : TemperedField → ℂ} (hF : IsHalfSpaceCylinder F)
    (ω : TemperedField) : Continuous fun u : ℝ => F (pullField (timeShift u) ω) := by
  obtain ⟨n, f, φ, hf, -, hφ, -, rfl⟩ := hF
  refine hφ.comp (continuous_pi fun i => ?_)
  exact (ContinuousLinearMap.continuous ω).comp (continuous_shift (hf i))

theorem continuous_form (F G : halfSpaceCylinders) :
    Continuous fun ω => conj (F.1 (pullField timeReflection ω)) * G.1 ω :=
  (Complex.continuous_conj.comp ((cylinder_mem F).continuous.comp (continuous_pullField _))).mul
    (cylinder_mem G).continuous

theorem exists_form_bound (F G : halfSpaceCylinders) :
    ∃ C : ℝ, ∀ ω ω', ‖conj (F.1 ω) * G.1 ω'‖ ≤ C := by
  obtain ⟨C, hC⟩ := (cylinder_mem F).exists_bound
  obtain ⟨D, hD⟩ := (cylinder_mem G).exists_bound
  refine ⟨C * D, fun ω ω' => ?_⟩
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul (hC _) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hC ω))

variable {μ : Measure TemperedField}

theorem integrable_form [IsFiniteMeasure μ] (F G : halfSpaceCylinders) :
    Integrable (fun ω => conj (F.1 (pullField timeReflection ω)) * G.1 ω) μ := by
  obtain ⟨C, hC⟩ := exists_form_bound F G
  exact integrable_field (continuous_form F G) (fun ω => hC _ _) μ

theorem fieldForm_conj (h : IsReflectionLaw μ) (F G : halfSpaceCylinders) :
    conj (fieldForm μ F G) = fieldForm μ G F := by
  rw [fieldForm, ← integral_conj, fieldForm,
    ← integral_map_field (continuous_pullField timeReflection) h.reflection (continuous_form G F)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [pullField_reflection_reflection, map_mul, Complex.conj_conj]
  exact mul_comm _ _

theorem fieldForm_shift (h : IsReflectionLaw μ) {u : ℝ} (hu : 0 ≤ u) (F G : halfSpaceCylinders) :
    fieldForm μ (shiftCylinder u F) G = fieldForm μ F (shiftCylinder u G) := by
  rw [fieldForm, ← integral_map_field (continuous_pullField (timeShift u)) (h.shift u)
    (continuous_form (shiftCylinder u F) G), fieldForm]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [shiftCylinder_apply hu, pullField_shift_reflection, pullField_shift_shift,
    neg_add_cancel, pullField_shift_zero]

/-- The form and the translations satisfy the hypotheses of the reconstruction. -/
theorem isPositiveEvolution (h : IsReflectionLaw μ) :
    IsPositiveEvolution (fieldForm μ) shiftCylinder := by
  have := h.prob
  refine ⟨fun F G K => ?_, fun c F G => ?_, fieldForm_conj h, fun F => h.positive _ F.2,
    fun u v hu hv => ?_, fun u hu F G => fieldForm_shift h hu F G, fun F => ?_, fun F G => ?_⟩
  · rw [fieldForm, fieldForm, fieldForm, ← integral_add (integrable_form F G) (integrable_form F K)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change conj (F.1 _) * (G.1 ω + K.1 ω) = _
    exact mul_add _ _ _
  · rw [fieldForm, fieldForm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change conj (F.1 _) * (c * G.1 ω) = c * (conj (F.1 _) * G.1 ω)
    ring
  · refine LinearMap.ext fun F => Subtype.ext (funext fun ω => ?_)
    change (shiftCylinder (u + v) F).1 ω = (shiftCylinder u (shiftCylinder v F)).1 ω
    rw [shiftCylinder_apply (add_nonneg hu hv), shiftCylinder_apply hu, shiftCylinder_apply hv,
      pullField_shift_shift, add_comm]
  · obtain ⟨C, hC⟩ := exists_form_bound F F
    refine ⟨C, fun u hu => (Complex.re_le_norm _).trans ?_⟩
    have h1 := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω =>
      conj ((shiftCylinder u F).1 (pullField timeReflection ω)) * (shiftCylinder u F).1 ω) (C := C)
      (Eventually.of_forall fun ω => by
        simp only [shiftCylinder_apply hu]
        exact hC _ _)
    rw [probReal_univ, mul_one] at h1
    exact h1
  · have hcont : Continuous fun u : ℝ =>
        ∫ ω, conj (F.1 (pullField timeReflection ω)) * G.1 (pullField (timeShift u) ω) ∂μ := by
      obtain ⟨C, hC⟩ := exists_form_bound F G
      refine continuous_of_dominated (bound := fun _ => C) (fun u => ?_)
        (fun u => Eventually.of_forall fun ω => hC _ _) (integrable_const C)
        (Eventually.of_forall fun ω => continuous_const.mul ((cylinder_mem G).continuous_time ω))
      exact ((Complex.continuous_conj.comp ((cylinder_mem F).continuous.comp
        (continuous_pullField _))).mul ((cylinder_mem G).continuous.comp
          (continuous_pullField _))).aestronglyMeasurable
    refine hcont.continuousOn.congr fun u hu => ?_
    simp only [fieldForm, shiftCylinder_apply (Set.mem_Ici.mp hu)]

/-- The Hilbert space and the time evolution of a reflection positive law. -/
theorem exists_time_evolution (h : IsReflectionLaw μ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (vec : halfSpaceCylinders →ₗ[ℂ] H) (T : ℝ → H →L[ℂ] H), IsTimeEvolution μ vec T := by
  obtain ⟨H, i₁, i₂, i₃, vec, T, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_hilbert_evolution (isPositiveEvolution h)
  refine ⟨H, i₁, i₂, i₃, vec, T, h1, h2, fun u hu F G hG => ?_, h4, h5, h6, h7⟩
  rw [h3 u hu F]
  congr 1
  refine Subtype.ext (funext fun ω => ?_)
  rw [shiftCylinder_apply hu, hG]

/-! ### The vacuum and the norm -/

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {vec : halfSpaceCylinders →ₗ[ℂ] H} {T : ℝ → H →L[ℂ] H}

theorem inner_vacuum (ht : IsTimeEvolution μ vec T) (F : halfSpaceCylinders) :
    ⟪vec oneCylinder, vec F⟫_ℂ = ∫ ω, F.1 ω ∂μ := by
  rw [ht.inner_vec]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change conj (1 : ℂ) * F.1 ω = F.1 ω
  rw [map_one, one_mul]

theorem isSymmetricSemigroup [IsProbabilityMeasure μ] (ht : IsTimeEvolution μ vec T) :
    Semigroup.IsSymmetricSemigroup T (vec oneCylinder) where
  semigroup := ht.semigroup
  symmetric := ht.symmetric
  contraction := ht.contraction
  norm_vacuum := by
    have h1 : ⟪vec oneCylinder, vec oneCylinder⟫_ℂ = 1 := by
      rw [inner_vacuum ht]
      change ∫ _, (1 : ℂ) ∂μ = 1
      simp
    have h2 : ‖vec oneCylinder‖ * ‖vec oneCylinder‖ = 1 := by
      rw [← inner_self_eq_norm_mul_norm (𝕜 := ℂ), h1]
      simp
    nlinarith [norm_nonneg (vec oneCylinder)]
  invariant u hu := ht.shift u hu _ _ fun _ => rfl

/-- The norm of a vector is at most the norm in `L²`. -/
theorem norm_vec_sq_le (h : IsReflectionLaw μ) (ht : IsTimeEvolution μ vec T)
    (F : halfSpaceCylinders) : ‖vec F‖ ^ 2 ≤ ∫ ω, ‖F.1 ω‖ ^ 2 ∂μ := by
  have := h.prob
  obtain ⟨C, hC⟩ := (cylinder_mem F).exists_bound
  have hsq : Continuous fun ω => ‖F.1 ω‖ ^ 2 := (cylinder_mem F).continuous.norm.pow 2
  have hbound : ∀ ω, ‖(‖F.1 ω‖ ^ 2 : ℝ)‖ ≤ C ^ 2 := fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2
  have hint := integrable_field hsq hbound μ
  have hint' := integrable_field (hsq.comp (continuous_pullField timeReflection))
    (fun ω => hbound (pullField timeReflection ω)) μ
  have h1 : ‖vec F‖ ^ 2 = ‖⟪vec F, vec F⟫_ℂ‖ := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  have h2 := integral_map_field (continuous_pullField timeReflection) h.reflection hsq
  rw [h1, ht.inner_vec]
  calc ‖∫ ω, conj (F.1 (pullField timeReflection ω)) * F.1 ω ∂μ‖
      ≤ ∫ ω, (‖F.1 (pullField timeReflection ω)‖ ^ 2 + ‖F.1 ω‖ ^ 2) / 2 ∂μ := by
        refine norm_integral_le_of_norm_le ((hint'.add hint).div_const 2)
          (Eventually.of_forall fun ω => ?_)
        rw [norm_mul, RCLike.norm_conj]
        change _ ≤ (‖F.1 (pullField timeReflection ω)‖ ^ 2 + ‖F.1 ω‖ ^ 2) / 2
        nlinarith [sq_nonneg (‖F.1 (pullField timeReflection ω)‖ - ‖F.1 ω‖)]
    _ = ((∫ ω, ‖F.1 (pullField timeReflection ω)‖ ^ 2 ∂μ) + ∫ ω, ‖F.1 ω‖ ^ 2 ∂μ) / 2 := by
        rw [integral_div]
        congr 1
        exact integral_add hint' hint
    _ = ∫ ω, ‖F.1 ω‖ ^ 2 ∂μ := by rw [h2]; ring

/-- `T 0` is the identity. -/
theorem evolution_zero (ht : IsTimeEvolution μ vec T) (v : H) : T 0 v = v := by
  refine ht.dense.induction_on (p := fun v => T 0 v = v) v
    (isClosed_eq (T 0).continuous continuous_id) fun F => ?_
  exact ht.shift 0 le_rfl F F fun ω => by rw [pullField_shift_zero]

/-- If the orthogonal complement of the vacuum is not zero, then `T 1` does not vanish on it. -/
theorem exists_apply_ne_zero (ht : IsTimeEvolution μ vec T)
    (hne : ∃ v, ⟪vec oneCylinder, v⟫_ℂ = 0 ∧ v ≠ 0) :
    ∃ v, ⟪vec oneCylinder, v⟫_ℂ = 0 ∧ T 1 v ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨v, hv, hv0⟩ := hne
  have hdyadic : ∀ n : ℕ, T ((1 / 2) ^ n) v = 0 := fun n => by
    induction n with
    | zero => rw [pow_zero]; exact hall v hv
    | succ n ih =>
      have hs : (0 : ℝ) ≤ (1 / 2) ^ (n + 1) := by positivity
      have h1 : T ((1 / 2) ^ n) v = T ((1 / 2) ^ (n + 1)) (T ((1 / 2) ^ (n + 1)) v) := by
        rw [← ContinuousLinearMap.comp_apply, ← ht.semigroup _ _ hs hs]
        congr 2
        ring
      have h2 : ⟪T ((1 / 2) ^ (n + 1)) v, T ((1 / 2) ^ (n + 1)) v⟫_ℂ = 0 := by
        rw [ht.symmetric _ hs, ← h1, ih, inner_zero_right]
      exact inner_self_eq_zero.mp h2
  have hlim : Tendsto (fun n : ℕ => T ((1 / 2) ^ n) v) atTop (𝓝 (T 0 v)) := by
    have h1 := ht.strongly_continuous v 0 (Set.mem_Ici.mpr le_rfl)
    refine h1.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
        Eventually.of_forall fun n => ?_⟩)
    exact Set.mem_Ici.mpr (by positivity)
  simp only [hdyadic] at hlim
  rw [evolution_zero ht] at hlim
  exact hv0 (tendsto_nhds_unique hlim tendsto_const_nhds)

/-- A cylinder that is correlated with its reflection gives a vector outside the span of the
vacuum. -/
theorem exists_orthogonal_ne_zero [IsProbabilityMeasure μ] (ht : IsTimeEvolution μ vec T)
    {F : halfSpaceCylinders}
    (hF : ∫ ω, conj (F.1 (pullField timeReflection ω)) * F.1 ω ∂μ
      ≠ conj (∫ ω, F.1 ω ∂μ) * ∫ ω, F.1 ω ∂μ) :
    ∃ v, ⟪vec oneCylinder, v⟫_ℂ = 0 ∧ v ≠ 0 := by
  have hone : ⟪vec oneCylinder, vec oneCylinder⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, (isSymmetricSemigroup ht).norm_vacuum]
    simp
  refine ⟨vec F - (∫ ω, F.1 ω ∂μ) • vec oneCylinder, ?_, fun h0 => hF ?_⟩
  · rw [inner_sub_right, inner_smul_right, hone, inner_vacuum ht, mul_one, sub_self]
  · rw [← ht.inner_vec, sub_eq_zero.mp h0, inner_smul_left, inner_smul_right, hone, mul_one]

end IsingMag
