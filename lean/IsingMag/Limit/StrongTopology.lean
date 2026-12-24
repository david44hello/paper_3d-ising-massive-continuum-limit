-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Objects
public import IsingMag.Limit.StrongBounded
public import IsingMag.Lattice.FieldLaw
public import IsingMag.Lattice.SchwartzSeparable

/-!
# The strong and the pointwise topology on tempered distributions

On the distributions that are bounded by a fixed continuous seminorm, the strong dual topology and
the topology of pointwise convergence coincide.  So these sets are compact in the strong topology.
The whole space is a countable union of such sets.  Hence both topologies have the same Borel sets, and
a Borel law for the strong topology is determined by its image for the pointwise topology.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

/-! ### The two identity maps -/

/-- The same distribution in the space with the strong topology. -/
noncomputable def strongOfPointwise (T : TemperedField) : StrongField :=
  ⟨⟨⟨fun f => T f, map_add T⟩, map_smul T⟩, map_continuous T⟩

@[simp] theorem toPointwise_apply (T : StrongField) (f : 𝓢(Space, ℝ)) : toPointwise T f = T f := rfl

@[simp] theorem strongOfPointwise_toPointwise (T : StrongField) :
    strongOfPointwise (toPointwise T) = T := ContinuousLinearMap.ext fun _ => rfl

@[simp] theorem toPointwise_strongOfPointwise (T : TemperedField) :
    toPointwise (strongOfPointwise T) = T := DFunLike.ext _ _ fun _ => rfl

/-- The strong topology is finer than the pointwise one. -/
theorem strong_continuous_toPointwise : Continuous toPointwise :=
  (ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) 𝓢(Space, ℝ) ℝ).continuous

theorem strong_measurable_toPointwise : Measurable toPointwise :=
  strong_continuous_toPointwise.measurable

/-- The evaluations are continuous in the strong topology. -/
theorem strong_continuous_apply (f : 𝓢(Space, ℝ)) : Continuous fun T : StrongField => T f :=
  continuous_eval_const f

/-! ### Polar sets -/

/-- The distributions bounded by a seminorm `p`, in the space with the strong topology. -/
def strongPolar (p : Seminorm ℝ 𝓢(Space, ℝ)) : Set StrongField := {T | ∀ f, |T f| ≤ p f}

theorem strongPolar_eq_image (p : Seminorm ℝ 𝓢(Space, ℝ)) :
    strongPolar p = strongOfPointwise '' polarSet p := by
  ext T
  exact ⟨fun h => ⟨toPointwise T, h, strongOfPointwise_toPointwise T⟩, by rintro ⟨S, hS, rfl⟩; exact hS⟩

theorem strong_isClosed_polar (p : Seminorm ℝ 𝓢(Space, ℝ)) : IsClosed (strongPolar p) :=
  (isClosed_polarSet p).preimage strong_continuous_toPointwise

/-- On a polar set the pointwise topology is as fine as the strong topology. -/
theorem strong_continuousOn_ofPointwise (p : Seminorm ℝ 𝓢(Space, ℝ)) (hp : Continuous p) :
    ContinuousOn strongOfPointwise (polarSet p) := by
  intro T₀ hT₀
  rw [ContinuousWithinAt, ← tendsto_sub_nhds_zero_iff]
  refine ((ContinuousLinearMap.hasBasis_nhds_zero_of_basis
    (Metric.nhds_basis_ball (x := (0 : ℝ)))).tendsto_right_iff).mpr ?_
  rintro ⟨S, ε⟩ ⟨hS, hε⟩
  change 0 < ε at hε
  obtain ⟨N, -, hN⟩ := strong_precompact hS p hp (ε := ε / 4) (by positivity)
  have h1 : ∀ᶠ T : TemperedField in 𝓝[polarSet p] T₀, ∀ g ∈ N, |T g - T₀ g| < ε / 4 := by
    refine (Finset.eventually_all N).mpr fun g _ => ?_
    have h2 : Tendsto (fun T : TemperedField => |T g - T₀ g|) (𝓝[polarSet p] T₀) (𝓝 0) := by
      have h3 : Continuous fun T : TemperedField => |T g - T₀ g| :=
        ((continuous_eval_const (F := TemperedField) g).sub continuous_const).abs
      have h4 := (h3.tendsto T₀).mono_left (nhdsWithin_le_nhds (s := polarSet p))
      simpa using h4
    exact h2.eventually_lt_const (by positivity)
  filter_upwards [h1, self_mem_nhdsWithin] with T hT hTp f hf
  obtain ⟨g, hg, hfg⟩ := hN f hf
  have h5 : (strongOfPointwise T - strongOfPointwise T₀) f = T f - T₀ f := rfl
  change (strongOfPointwise T - strongOfPointwise T₀) f ∈ Metric.ball (0 : ℝ) ε
  rw [h5, mem_ball_zero_iff, Real.norm_eq_abs]
  have h6 := (hTp (f - g)).trans hfg
  have h7 := (hT₀ (f - g)).trans hfg
  have h8 := hT g hg
  rw [map_sub] at h6 h7
  rw [abs_le] at h6 h7
  rw [abs_lt] at h8 ⊢
  constructor <;> linarith [h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]

/-- **Polar sets are compact in the strong topology.** -/
theorem strong_isCompact_polar (p : Seminorm ℝ 𝓢(Space, ℝ)) (hp : Continuous p) :
    IsCompact (strongPolar p) := by
  rw [strongPolar_eq_image]
  exact (isCompact_polarSet p hp).image_of_continuousOn (strong_continuousOn_ofPointwise p hp)

/-! ### Borel sets and laws -/

/-- The identity from the pointwise to the strong topology is a Borel map. -/
theorem strong_measurable_ofPointwise : Measurable strongOfPointwise := by
  obtain ⟨p, hp, hcover⟩ := exists_countable_polar_cover
  refine measurable_of_isOpen fun U hU => ?_
  have h : strongOfPointwise ⁻¹' U = ⋃ n, strongOfPointwise ⁻¹' U ∩ polarSet (p n) := by
    rw [← inter_iUnion, hcover, inter_univ]
  rw [h]
  refine MeasurableSet.iUnion fun n => ?_
  obtain ⟨V, hV, h1⟩ := (continuousOn_iff'.mp (strong_continuousOn_ofPointwise (p n) (hp n))) U hU
  rw [h1]
  exact hV.measurableSet.inter (isClosed_polarSet _).measurableSet

/-- The two topologies have the same Borel sets. -/
noncomputable def strongMeasurableEquiv : StrongField ≃ᵐ TemperedField where
  toFun := toPointwise
  invFun := strongOfPointwise
  left_inv := strongOfPointwise_toPointwise
  right_inv := toPointwise_strongOfPointwise
  measurable_toFun := strong_measurable_toPointwise
  measurable_invFun := strong_measurable_ofPointwise

theorem strong_measurableEmbedding : MeasurableEmbedding toPointwise :=
  strongMeasurableEquiv.measurableEmbedding

/-- A map into the distributions with the strong topology is measurable if all its evaluations are. -/
theorem strong_measurable_of_apply {Ω : Type*} [MeasurableSpace Ω] {Φ : Ω → StrongField}
    (h : ∀ f : 𝓢(Space, ℝ), Measurable fun ω => Φ ω f) : Measurable Φ := by
  have := secondCountable_schwartz
  have h1 : Measurable fun ω => toPointwise (Φ ω) := by
    refine measurable_iff_comap_le.mpr ?_
    change (borel TemperedField).comap _ ≤ _
    rw [borel_field_eq, MeasurableSpace.comap_iSup]
    refine iSup_le fun f => ?_
    rw [MeasurableSpace.comap_comp]
    exact measurable_iff_comap_le.mp ((h f).mono le_rfl (BorelSpace.measurable_eq (α := ℝ)).ge)
  have h2 : Φ = fun ω => strongOfPointwise (toPointwise (Φ ω)) :=
    funext fun ω => (strongOfPointwise_toPointwise _).symm
  rw [h2]
  exact strong_measurable_ofPointwise.comp h1

/-- **A Borel law for the strong topology is determined by its image for the pointwise topology.** -/
theorem strong_law_ext {P Q : ProbabilityMeasure StrongField}
    (h : P.map toPointwise = Q.map toPointwise) : P = Q := by
  have h1 : (P : Measure StrongField).map toPointwise = (Q : Measure StrongField).map toPointwise :=
    congrArg ProbabilityMeasure.toMeasure h
  have h2 := congrArg (fun η : Measure TemperedField => η.map strongOfPointwise) h1
  simp only [Measure.map_map strong_measurable_ofPointwise strong_measurable_toPointwise] at h2
  have h3 : strongOfPointwise ∘ toPointwise = id := funext strongOfPointwise_toPointwise
  rw [h3, Measure.map_id, Measure.map_id] at h2
  exact ProbabilityMeasure.toMeasure_injective h2

/-- Integrals against the image for the pointwise topology. -/
theorem strong_integral_map (P : ProbabilityMeasure StrongField) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (G : TemperedField → E) :
    ∫ T, G T ∂(P.map toPointwise : Measure TemperedField)
      = ∫ T, G (toPointwise T) ∂(P : Measure StrongField) :=
  strong_measurableEmbedding.integral_map G

end IsingMag
