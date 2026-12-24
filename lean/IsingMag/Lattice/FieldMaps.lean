-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Steps
public import IsingMag.Lattice.EquationOfState

/-!
# Motions of distributions, half-space cylinders and the block field

* `pullField g` is continuous, and `timeReflection` and `timeShift u` satisfy the relations of the
  reflection and the translations of a line.
* `continuous_shift`: the translates of a compactly supported test depend continuously on the
  translation, in the Schwartz topology.
* `IsHalfSpaceCylinder.comp_map`: cylinders pulled back along a map that acts on the tests.
* `blockField_eq_sum`: on a compactly supported test the distribution `X_R` is a finite sum over
  spins, and `blockField_continuous`: it depends continuously on the configuration.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate

namespace IsingMag

/-! ### Motions -/

theorem pullTest_apply (g : Space ≃ᵃⁱ[ℝ] Space) (f : 𝓢(Space, ℝ)) (x : Space) :
    pullTest g f x = f (g x) := rfl

theorem pullField_apply (g : Space ≃ᵃⁱ[ℝ] Space) (T : TemperedField) (f : 𝓢(Space, ℝ)) :
    pullField g T f = T (pullTest g f) := rfl

theorem field_ext {T T' : TemperedField} (h : ∀ f, T f = T' f) : T = T' :=
  ContinuousLinearMap.ext h

theorem continuous_eval (f : 𝓢(Space, ℝ)) : Continuous fun T : TemperedField => T f :=
  continuous_eval_const f

theorem continuous_pullField (g : Space ≃ᵃⁱ[ℝ] Space) : Continuous (pullField g) :=
  PointwiseConvergenceCLM.continuous_of_continuous_eval fun f => continuous_eval (pullTest g f)

theorem timeShift_apply (u : ℝ) (x : Space) : timeShift u x = x - EuclideanSpace.single 0 u := by
  change -(EuclideanSpace.single 0 u) + x = _
  abel

theorem timeShift_coord (u : ℝ) (x : Space) (i : Fin 3) :
    timeShift u x i = x i - if i = 0 then u else 0 := by
  rw [timeShift_apply]
  simp [PiLp.single_apply]

theorem timeReflection_coord (x : Space) (i : Fin 3) :
    timeReflection x i = if i = 0 then -x i else x i := by
  by_cases h : i = 0
  · simp [timeReflection, h]
  · simp [timeReflection, h]

theorem timeReflection_involutive (x : Space) : timeReflection (timeReflection x) = x := by
  ext i
  simp only [timeReflection_coord]
  split_ifs <;> simp

theorem reflection_shift (u : ℝ) (x : Space) :
    timeReflection (timeShift u x) = timeShift (-u) (timeReflection x) := by
  ext i
  simp only [timeReflection_coord, timeShift_coord]
  split_ifs <;> ring

theorem shift_shift (u v : ℝ) (x : Space) : timeShift u (timeShift v x) = timeShift (u + v) x := by
  ext i
  simp only [timeShift_coord]
  split_ifs <;> ring

theorem shift_zero (x : Space) : timeShift 0 x = x := by
  ext i
  simp [timeShift_coord]

theorem pullField_reflection_reflection (T : TemperedField) :
    pullField timeReflection (pullField timeReflection T) = T := by
  refine field_ext fun f => ?_
  simp only [pullField_apply]
  congr 1
  ext x
  simp only [pullTest_apply, timeReflection_involutive]

theorem pullField_shift_shift (u v : ℝ) (T : TemperedField) :
    pullField (timeShift u) (pullField (timeShift v) T) = pullField (timeShift (u + v)) T := by
  refine field_ext fun f => ?_
  simp only [pullField_apply]
  congr 1
  ext x
  simp only [pullTest_apply, shift_shift]

theorem pullField_shift_zero (T : TemperedField) : pullField (timeShift 0) T = T := by
  refine field_ext fun f => ?_
  simp only [pullField_apply]
  congr 1
  ext x
  simp only [pullTest_apply, shift_zero]

theorem pullField_shift_reflection (u : ℝ) (T : TemperedField) :
    pullField (timeShift u) (pullField timeReflection T)
      = pullField timeReflection (pullField (timeShift (-u)) T) := by
  refine field_ext fun f => ?_
  simp only [pullField_apply]
  congr 1
  ext x
  have h := reflection_shift (-u) x
  rw [neg_neg] at h
  simp only [pullTest_apply, h]

/-! ### Supports -/

theorem hasCompactSupport_pullTest (g : Space ≃ᵃⁱ[ℝ] Space) {f : 𝓢(Space, ℝ)}
    (hf : HasCompactSupport f) : HasCompactSupport (pullTest g f) :=
  hf.comp_homeomorph g.toHomeomorph

theorem tsupport_pullTest (g : Space ≃ᵃⁱ[ℝ] Space) (f : 𝓢(Space, ℝ)) :
    tsupport (pullTest g f) = g ⁻¹' tsupport f :=
  tsupport_comp_eq_preimage f g.toHomeomorph

theorem tsupport_shift_subset {u : ℝ} (hu : 0 ≤ u) {f : 𝓢(Space, ℝ)}
    (hf : tsupport f ⊆ {x | 0 < x 0}) : tsupport (pullTest (timeShift u) f) ⊆ {x | 0 < x 0} := by
  rw [tsupport_pullTest]
  intro x hx
  have h : 0 < timeShift u x 0 := hf hx
  rw [timeShift_coord, if_pos rfl] at h
  change 0 < x 0
  linarith

/-- The derivatives of the translate of a test. -/
theorem iteratedFDeriv_shift (f : 𝓢(Space, ℝ)) (n : ℕ) (u : ℝ) (x : Space) :
    iteratedFDeriv ℝ n (pullTest (timeShift u) f) x
      = iteratedFDeriv ℝ n f (x - EuclideanSpace.single 0 u) := by
  have h : ⇑(pullTest (timeShift u) f) = fun x => f (x - EuclideanSpace.single 0 u) := by
    funext y
    rw [pullTest_apply, timeShift_apply]
  rw [h, iteratedFDeriv_comp_sub]

theorem norm_time (u : ℝ) : ‖(EuclideanSpace.single 0 u : Space)‖ = |u| := by
  simp

/-- The translates of a compactly supported test depend continuously on the translation. -/
theorem continuous_shift {f : 𝓢(Space, ℝ)} (hf : HasCompactSupport f) :
    Continuous fun u : ℝ => pullTest (timeShift u) f := by
  rw [continuous_iff_continuousAt]
  intro u₀
  refine ((schwartz_withSeminorms ℝ Space ℝ).tendsto_nhds _ _).mpr ?_
  rintro ⟨k, n⟩ ε hε
  set D := iteratedFDeriv ℝ n f with hD
  have hDcont : Continuous D := (f.smooth n).continuous_iteratedFDeriv le_rfl
  have hDsupp : HasCompactSupport D := hf.iteratedFDeriv n
  obtain ⟨ρ, hρ⟩ := hDsupp.isCompact.isBounded.exists_norm_le
  have hzero : ∀ y : Space, ρ < ‖y‖ → D y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => absurd (hρ y h) (not_le.mpr hy)
  have hunif := hDsupp.uniformContinuous_of_continuous hDcont
  set M : ℝ := (|ρ| + |u₀| + 1) ^ k with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp hunif (ε / (2 * M)) (by positivity)
  filter_upwards [Metric.ball_mem_nhds u₀ (lt_min hδ one_pos)] with u hu
  rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at hu
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n _ (M := ε / 2) (by positivity)
    fun x => ?_) (by linarith)
  have hsub : iteratedFDeriv ℝ n (pullTest (timeShift u) f - pullTest (timeShift u₀) f) x
      = D (x - EuclideanSpace.single 0 u) - D (x - EuclideanSpace.single 0 u₀) := by
    have h1 : ⇑(pullTest (timeShift u) f - pullTest (timeShift u₀) f)
        = ⇑(pullTest (timeShift u) f) - ⇑(pullTest (timeShift u₀) f) := rfl
    rw [h1, iteratedFDeriv_sub_apply ((SchwartzMap.smooth _ n).contDiffAt)
      ((SchwartzMap.smooth _ n).contDiffAt), iteratedFDeriv_shift, iteratedFDeriv_shift]
  rw [hsub]
  by_cases hx : ‖x‖ ≤ |ρ| + |u₀| + 1
  · have hd : dist (x - EuclideanSpace.single 0 u : Space)
        (x - EuclideanSpace.single 0 u₀) < δ := by
      rw [dist_eq_norm, sub_sub_sub_cancel_left, ← PiLp.single_sub, norm_time, abs_sub_comm]
      exact hu.1
    have h1 := (hclose hd).le
    rw [dist_eq_norm] at h1
    calc ‖x‖ ^ k * ‖D (x - EuclideanSpace.single 0 u) - D (x - EuclideanSpace.single 0 u₀)‖
        ≤ M * (ε / (2 * M)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx k) h1 (norm_nonneg _) hM0.le
      _ = ε / 2 := by field_simp
  · rw [not_le] at hx
    have hfar : ∀ v : ℝ, |v| ≤ |u₀| + 1 → D (x - EuclideanSpace.single 0 v) = 0 := fun v hv => by
      refine hzero _ ?_
      have h1 := norm_sub_norm_le x (EuclideanSpace.single 0 v)
      rw [norm_time] at h1
      linarith [le_abs_self ρ]
    have hu' : |u| ≤ |u₀| + 1 := by
      have := abs_sub_abs_le_abs_sub u u₀
      linarith [hu.2]
    rw [hfar u hu', hfar u₀ (by linarith), sub_zero, norm_zero, mul_zero]
    positivity

/-! ### Cylinders -/

theorem IsHalfSpaceCylinder.continuous {F : TemperedField → ℂ} (hF : IsHalfSpaceCylinder F) :
    Continuous F := by
  obtain ⟨n, f, φ, -, -, hφ, -, rfl⟩ := hF
  exact hφ.comp (continuous_pi fun i => continuous_eval (f i))

theorem IsHalfSpaceCylinder.exists_bound {F : TemperedField → ℂ} (hF : IsHalfSpaceCylinder F) :
    ∃ C : ℝ, ∀ T, ‖F T‖ ≤ C := by
  obtain ⟨n, f, φ, -, -, -, ⟨C, hC⟩, rfl⟩ := hF
  exact ⟨C, fun T => hC _⟩

/-- A cylinder composed with a map of distributions that acts on the tests. -/
theorem IsHalfSpaceCylinder.comp_map {F : TemperedField → ℂ} (hF : IsHalfSpaceCylinder F)
    {Φ : TemperedField → TemperedField} {A : 𝓢(Space, ℝ) → 𝓢(Space, ℝ)} {a : ℝ}
    (hΦ : ∀ T f, Φ T f = a * T (A f))
    (hA : ∀ f : 𝓢(Space, ℝ), HasCompactSupport f → tsupport f ⊆ {x | 0 < x 0} →
      HasCompactSupport (A f) ∧ tsupport (A f) ⊆ {x | 0 < x 0}) :
    IsHalfSpaceCylinder fun T => F (Φ T) := by
  obtain ⟨n, f, φ, hf, hf', hφ, ⟨C, hC⟩, rfl⟩ := hF
  refine ⟨n, fun i => A (f i), fun y => φ fun i => a * y i, fun i => (hA _ (hf i) (hf' i)).1,
    fun i => (hA _ (hf i) (hf' i)).2, by fun_prop, ⟨C, fun y => hC _⟩, ?_⟩
  funext T
  simp only [hΦ]

theorem IsHalfSpaceCylinder.comp_shift {F : TemperedField → ℂ} (hF : IsHalfSpaceCylinder F) {u : ℝ}
    (hu : 0 ≤ u) : IsHalfSpaceCylinder fun T => F (pullField (timeShift u) T) :=
  hF.comp_map (a := 1) (A := pullTest (timeShift u))
    (fun T f => by rw [one_mul, pullField_apply])
    fun f hf hf' => ⟨hasCompactSupport_pullTest _ hf, tsupport_shift_subset hu hf'⟩

/-- Bounded continuous functions of the field are integrable. -/
theorem integrable_field {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    {G : TemperedField → E} (hG : Continuous G) {C : ℝ}
    (hC : ∀ T, ‖G T‖ ≤ C) (μ : Measure TemperedField) [IsFiniteMeasure μ] : Integrable G μ :=
  Integrable.of_bound hG.aestronglyMeasurable C (Eventually.of_forall hC)

/-- Change of variables for a law that is an image. -/
theorem integral_map_field {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] {μ ν : Measure TemperedField}
    {Φ : TemperedField → TemperedField} (hΦ : Continuous Φ) (hν : μ.map Φ = ν)
    {G : TemperedField → E} (hG : Continuous G) : ∫ T, G (Φ T) ∂μ = ∫ T, G T ∂ν := by
  rw [← hν, integral_map hΦ.measurable.aemeasurable hG.aestronglyMeasurable]

/-! ### The block field -/

theorem blockField_eq_tsum (s : ℝ) {R : ℝ} (hR : 1 ≤ R) (σ : Site → Bool) (f : 𝓢(Space, ℝ)) :
    blockField s R σ f = s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z) :=
  strongField_apply s hR σ f

theorem blockField_continuous (s R : ℝ) : Continuous (blockField s R) := by
  refine PointwiseConvergenceCLM.continuous_of_continuous_eval fun f => ?_
  by_cases hR : 1 ≤ R
  · simp only [blockField_eq_tsum s hR]
    refine continuous_const.mul (continuous_tsum (fun z => ?_)
      ((hasSum_scaled test_decay hR).summable.mul_left
        (2 ^ 4 * ((Finset.Iic (4, 0)).sup fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2) f))
      fun z σ => ?_)
    · exact continuous_const.mul ((continuous_of_discreteTopology (f := spin)).comp
        (continuous_apply z))
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_spin, mul_one]
      exact abs_schwartz_le f _
  · have h : ∀ σ, blockField s R σ f = 0 := fun σ => by
      rw [blockField, strongField_of_not s hR]
      rfl
    simp only [h]
    exact continuous_const

/-- The sites `z` whose scaled point `z / R` lies in a cube around `a`. -/
noncomputable def siteBall (a : Space) (ρ R : ℝ) : Finset Site :=
  Fintype.piFinset fun i => Finset.Icc ⌈(a i - ρ) * R⌉ ⌊(a i + ρ) * R⌋

theorem mem_siteBall {a : Space} {ρ R : ℝ} (hR : 0 < R) {z : Site} (h : ‖scaled R z - a‖ ≤ ρ) :
    z ∈ siteBall a ρ R := by
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have h1 : |(z i : ℝ) / R - a i| ≤ ρ :=
    ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (scaled R z - a) i)).trans h
  rw [abs_le] at h1
  rw [Int.ceil_le, Int.le_floor, ← le_div_iff₀ hR, ← div_le_iff₀ hR]
  constructor <;> linarith [h1.1, h1.2]

theorem finite_testSites {f : Space → ℝ} (hf : HasCompactSupport f) {R : ℝ} (hR : 0 < R) :
    {z : Site | f (scaled R z) ≠ 0}.Finite := by
  obtain ⟨ρ, hρ⟩ := hf.isCompact.isBounded.exists_norm_le
  refine (siteBall 0 ρ R).finite_toSet.subset fun z hz => ?_
  refine mem_siteBall hR ?_
  rw [sub_zero]
  exact hρ _ (subset_tsupport f hz)

open Classical in
/-- The sites at which a function does not vanish after scaling. -/
noncomputable def testSites (f : Space → ℝ) (R : ℝ) : Finset Site :=
  if h : {z : Site | f (scaled R z) ≠ 0}.Finite then h.toFinset else ∅

theorem mem_testSites {f : Space → ℝ} (hf : HasCompactSupport f) {R : ℝ} (hR : 0 < R) {z : Site} :
    z ∈ testSites f R ↔ f (scaled R z) ≠ 0 := by
  rw [testSites, dif_pos (finite_testSites hf hR), Set.Finite.mem_toFinset]
  rfl

theorem blockField_eq_sum (s : ℝ) {R : ℝ} (hR : 1 ≤ R) (σ : Site → Bool) {f : 𝓢(Space, ℝ)}
    (hf : HasCompactSupport f) {Q : Finset Site} (hQ : testSites f R ⊆ Q) :
    blockField s R σ f = ∑ z ∈ Q, s⁻¹ * f (scaled R z) * spin (σ z) := by
  rw [blockField_eq_tsum s hR, tsum_eq_sum (s := Q) fun z hz => ?_, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun z _ => by ring
  · have h : f (scaled R z) = 0 := by
      by_contra h
      exact hz (hQ ((mem_testSites hf (by linarith)).mpr h))
    rw [h, zero_mul]

end IsingMag
