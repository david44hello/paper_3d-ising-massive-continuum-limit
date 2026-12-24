-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.MassiveLaw

/-!
# The limit laws of the rescaled field below the critical coupling

The laws at the coupling `β` and the scale `R` converge if `(β_c - β) V(R)` converges.  The limits form a
family `Q s`, `s ≥ 0`.

* `massFilter V s`: the filter on the pairs `(β, R)` for `β ≤ β_c`, `R → ∞`, `(β_c - β) V(R) → s`.
* `exists_massFamily`: the limit laws, with convergence of all moments of Schwartz tests.
* `MassFamily.continuousOn_integral`, `MassFamily.continuousOn_moment`: continuity in `s`.
* `MassFamily.zero`: `Q 0` is the law of the critical field.
* `MassFamily.dilate`: a dilation of `Q s` is `Q (b ^ θ s)`.
* `MassFamily.euclidean`: invariance under rigid motions.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

/-! ### The filter -/

/-- The filter on the pairs `(β, R)` for `β ≤ β_c`, `R → ∞` and `(β_c - β) V(R) → s`. -/
noncomputable def massFilter (V : ℝ → ℝ) (s : ℝ) : Filter (ℝ × ℝ) :=
  (comap Prod.snd atTop ⊓ 𝓟 {p | p.1 ≤ criticalCoupling}) ⊓
    comap (fun p : ℝ × ℝ => (criticalCoupling - p.1) * V p.2) (𝓝 s)

section Filter

variable {V : ℝ → ℝ} {s : ℝ}

theorem tendsto_massFilter {ι : Type*} {l : Filter ι} {β R : ι → ℝ}
    (hβ : ∀ᶠ i in l, β i ≤ criticalCoupling) (hR : Tendsto R l atTop)
    (hs : Tendsto (fun i => (criticalCoupling - β i) * V (R i)) l (𝓝 s)) :
    Tendsto (fun i => (β i, R i)) l (massFilter V s) :=
  tendsto_inf.mpr ⟨tendsto_inf.mpr ⟨tendsto_comap_iff.mpr hR, tendsto_principal.mpr hβ⟩,
    tendsto_comap_iff.mpr hs⟩

theorem massFilter_snd : Tendsto Prod.snd (massFilter V s) atTop :=
  tendsto_comap.mono_left (inf_le_left.trans inf_le_left)

theorem massFilter_le : ∀ᶠ p in massFilter V s, p.1 ≤ criticalCoupling :=
  mem_inf_of_left (mem_inf_of_right (mem_principal_self _))

theorem massFilter_weight :
    Tendsto (fun p : ℝ × ℝ => (criticalCoupling - p.1) * V p.2) (massFilter V s) (𝓝 s) :=
  tendsto_comap.mono_left inf_le_right

theorem massFilter_neBot (hV : Tendsto V atTop atTop) (hs : 0 ≤ s) : (massFilter V s).NeBot := by
  have h : Tendsto (fun R : ℝ => (criticalCoupling - s / V R, R)) atTop (massFilter V s) := by
    refine tendsto_massFilter ?_ tendsto_id ?_
    · filter_upwards [hV.eventually_gt_atTop 0] with R hR
      have := div_nonneg hs hR.le
      linarith
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hV.eventually_gt_atTop 0] with R hR
      change s = (criticalCoupling - (criticalCoupling - s / V R)) * V R
      rw [sub_sub_cancel, div_mul_cancel₀ _ hR.ne']
  exact h.neBot

theorem massFilter_fst (hV : Tendsto V atTop atTop) :
    Tendsto Prod.fst (massFilter V s) (𝓝 criticalCoupling) := by
  have hV' : Tendsto (fun p : ℝ × ℝ => V p.2) (massFilter V s) atTop := hV.comp massFilter_snd
  have h1 := (massFilter_weight (V := V) (s := s)).div_atTop hV'
  have h2 := h1.const_sub criticalCoupling
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hV'.eventually_gt_atTop 0] with p hp
  rw [mul_div_cancel_right₀ _ hp.ne', sub_sub_cancel]

theorem massFilter_good {Δ : ℝ} (hin : CriticalInputs Δ) (hV : Tendsto V atTop atTop) :
    ∀ᶠ p in massFilter V s, 0 < p.1 ∧ p.1 ≤ criticalCoupling ∧ 1 ≤ p.2 := by
  filter_upwards [(massFilter_fst hV).eventually_const_lt (criticalCoupling_pos hin), massFilter_le,
    massFilter_snd.eventually_ge_atTop 1] with p h1 h2 h3 using ⟨h1, h2, h3⟩

/-- Limits along these filters depend continuously on `s`. -/
theorem mass_continuousOn {X : Type*} [TopologicalSpace X] [RegularSpace X] (hV : Tendsto V atTop atTop)
    {F : ℝ × ℝ → X} {m : ℝ → X} (h : ∀ s, 0 ≤ s → Tendsto F (massFilter V s) (𝓝 (m s))) :
    ContinuousOn m (Ici 0) := by
  intro s hs
  refine (closed_nhds_basis (m s)).tendsto_right_iff.mpr fun W hW => ?_
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_inf_iff.mp (h s hs hW.1)
  obtain ⟨U, hU, hUB⟩ := mem_comap.mp hB
  filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_mem_nhds_iff.mpr hU), self_mem_nhdsWithin]
    with u hu hu0
  have := massFilter_neBot hV (s := u) hu0
  refine hW.2.mem_of_tendsto (h u hu0) ?_
  change F ⁻¹' W ∈ massFilter V u
  rw [hAB]
  exact inter_mem (mem_inf_of_left hA) (mem_of_superset (mem_inf_of_right (preimage_mem_comap hu)) hUB)

end Filter

/-! ### The limit laws -/

/-- The mixed moments of compactly supported tests, written with `couplingMean`. -/
theorem mass_couplingMean_eq (β : ℝ) {R : ℝ} (hR : 1 ≤ R) {k : ℕ} (f : Fin k → CTest) :
    (couplingMean (coupling β) fun σ => ∏ j, smearAt R 0 (f j).1 σ)
      = ∫ T : StrongField, ∏ j, T (f j).1 ∂(massLaw β R : Measure StrongField) := by
  rw [couplingMean, couplingState_coupling, massLaw, mass_integral β _ R
    (continuous_finsetProd _ fun j _ => strong_continuous_apply (f j).1).measurable]
  refine integral_congr_ae (Eventually.of_forall fun σ => Finset.prod_congr rfl fun j _ => ?_)
  rw [mass_apply _ hR, smearAt]
  simp only [sub_zero]

/-- The family of limit laws: `massLaw β R` converges to `Q s` if `β ≤ β_c`, `R → ∞` and
`(β_c - β) V(R) → s`, together with all moments, and all exponential moments have a common bound. -/
structure MassFamily (V K : ℝ → ℝ) (Q : ℝ → ProbabilityMeasure StrongField) : Prop where
  lattice : ∀ β R : ℝ, 0 ≤ β → β ≤ criticalCoupling → 1 ≤ R → ExpBound K (massLaw β R)
  law : ∀ s, 0 ≤ s → Tendsto (fun p : ℝ × ℝ => massLaw p.1 p.2) (massFilter V s) (𝓝 (Q s))
  moment : ∀ s, 0 ≤ s → ∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
    Integrable (fun T : StrongField => ∏ i, T (f i)) (Q s : Measure StrongField) ∧
    Tendsto (fun p : ℝ × ℝ => ∫ T : StrongField, ∏ i, T (f i) ∂(massLaw p.1 p.2 : Measure StrongField))
      (massFilter V s) (𝓝 (∫ T : StrongField, ∏ i, T (f i) ∂(Q s : Measure StrongField)))
  expBound : ∀ s, 0 ≤ s → ExpBound K (Q s)

variable {Δ θ : ℝ} {V K : ℝ → ℝ} {M : (k : ℕ) → ℝ → (Fin k → CTest) → ℝ}
  {Q : ℝ → ProbabilityMeasure StrongField}

/-- The moments of compactly supported tests converge to `M`. -/
theorem ThermalMoments.tendsto_compact (hM : ThermalMoments θ V M) {s : ℝ} (hs : 0 ≤ s) {k : ℕ}
    (f : Fin k → CTest) :
    Tendsto (fun p : ℝ × ℝ => ∫ T : StrongField, ∏ j, T (f j).1 ∂(massLaw p.1 p.2 : Measure StrongField))
      (massFilter V s) (𝓝 (M k s f)) := by
  refine (hM.convergence (ℝ × ℝ) (massFilter V s) Prod.fst Prod.snd s hs massFilter_le massFilter_snd
    massFilter_weight k f).congr' ?_
  exact (massFilter_snd.eventually_ge_atTop 1).mono fun p hp => mass_couplingMean_eq p.1 hp f

/-- The moments of one smear converge for every Schwartz function. -/
theorem ThermalMoments.exists_pow_limit (hin : CriticalInputs Δ) (hM : ThermalMoments θ V M)
    (hK : ∀ β R : ℝ, 0 ≤ β → β ≤ criticalCoupling → 1 ≤ R → ExpBound K (massLaw β R)) {s : ℝ} (hs : 0 ≤ s)
    (f : 𝓢(Space, ℝ)) (n : ℕ) : ∃ a : ℝ,
      Tendsto (fun p : ℝ × ℝ => ∫ T : StrongField, T f ^ n ∂(massLaw p.1 p.2 : Measure StrongField))
        (massFilter V s) (𝓝 a) := by
  have := massFilter_neBot hM.weight_atTop hs
  obtain ⟨C, hC0, hC⟩ := mass_exists_pow_sub_le K (decaySeminorm f + 1) n
  refine exists_limit_of_near _ fun ε hε => ?_
  obtain ⟨g, hg⟩ := mass_exists_near f (ε := min 1 (ε / (C + 1))) (by positivity)
  have h1 := hM.tendsto_compact hs fun _ : Fin n => g
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  refine ⟨_, _, h1, (massFilter_good hin hM.weight_atTop).mono fun p hp => ?_⟩
  have h2 : decaySeminorm g.1 ≤ decaySeminorm f + 1 := by
    have h3 : g.1 = f - (f - g.1) := (sub_sub_cancel _ _).symm
    have h4 := map_sub_le_add decaySeminorm f (f - g.1)
    rw [← h3] at h4
    linarith [hg.trans (min_le_left _ _)]
  refine (hC _ (hK _ _ hp.1.le hp.2.1 hp.2.2) f g.1 (by linarith) h2).trans ?_
  calc C * decaySeminorm (f - g.1) ≤ C * (ε / (C + 1)) :=
        mul_le_mul_of_nonneg_left (hg.trans (min_le_right _ _)) hC0
    _ ≤ (C + 1) * (ε / (C + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε := by field_simp

/-- **The limit laws exist.** -/
theorem exists_massFamily (hin : CriticalInputs Δ) (hM : ThermalMoments θ V M) :
    ∃ (K : ℝ → ℝ) (Q : ℝ → ProbabilityMeasure StrongField), MassFamily V K Q := by
  obtain ⟨K, hK⟩ := mass_exists_expBound hin
  have hex : ∀ s : ℝ, ∃ Q : ProbabilityMeasure StrongField, 0 ≤ s →
      Tendsto (fun p : ℝ × ℝ => massLaw p.1 p.2) (massFilter V s) (𝓝 Q) ∧
      ∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
        Integrable (fun T : StrongField => ∏ i, T (f i)) (Q : Measure StrongField) ∧
        Tendsto (fun p : ℝ × ℝ => ∫ T : StrongField, ∏ i, T (f i)
          ∂(massLaw p.1 p.2 : Measure StrongField)) (massFilter V s)
          (𝓝 (∫ T : StrongField, ∏ i, T (f i) ∂(Q : Measure StrongField))) := by
    intro s
    by_cases hs : 0 ≤ s
    · have := massFilter_neBot hM.weight_atTop hs
      choose m hm using fun (f : 𝓢(Space, ℝ)) (n : ℕ) => hM.exists_pow_limit hin hK hs f n
      obtain ⟨Q, hQ, -, hprod⟩ := strong_exists_limit_of_moments decaySeminorm continuous_decaySeminorm
        (l := massFilter V s) (μ := fun p : ℝ × ℝ => massLaw p.1 p.2) (fun a => ⟨K a,
          (massFilter_good hin hM.weight_atTop).mono fun p hp f hf =>
            hK _ _ hp.1.le hp.2.1 hp.2.2 a f hf⟩) hm
      exact ⟨Q, fun _ => ⟨hQ, fun k f => hprod Finset.univ f⟩⟩
    · exact ⟨massLaw 0 1, fun h => absurd h hs⟩
  choose Q hQ using hex
  refine ⟨K, Q, hK, fun s hs => (hQ s hs).1, fun s hs => (hQ s hs).2, fun s hs => ?_⟩
  have := massFilter_neBot hM.weight_atTop hs
  exact ExpBound.of_tendsto ((massFilter_good hin hM.weight_atTop).mono fun p hp =>
    hK _ _ hp.1.le hp.2.1 hp.2.2) (hQ s hs).1

namespace MassFamily

/-- The moments of the limit laws are the numbers `M`. -/
theorem compact_moment (hQ : MassFamily V K Q) (hM : ThermalMoments θ V M) {s : ℝ} (hs : 0 ≤ s) {k : ℕ}
    (f : Fin k → CTest) :
    ∫ T : StrongField, ∏ j, T (f j).1 ∂(Q s : Measure StrongField) = M k s f := by
  have := massFilter_neBot hM.weight_atTop hs
  exact tendsto_nhds_unique (hQ.moment s hs k fun j => (f j).1).2 (hM.tendsto_compact hs f)

/-- Means of bounded continuous functions are continuous in `s`. -/
theorem continuousOn_integral (hQ : MassFamily V K Q) (hV : Tendsto V atTop atTop) {G : StrongField → ℝ}
    (hG : Continuous G) {C : ℝ} (hC : ∀ T, |G T| ≤ C) :
    ContinuousOn (fun s => ∫ T, G T ∂(Q s : Measure StrongField)) (Ici 0) :=
  mass_continuousOn hV (F := fun p : ℝ × ℝ => ∫ T, G T ∂(massLaw p.1 p.2 : Measure StrongField))
    fun s hs => tendsto_integral_of_bounded (hQ.law s hs) hG hC

/-- The moments are continuous in `s`. -/
theorem continuousOn_moment (hQ : MassFamily V K Q) (hV : Tendsto V atTop atTop) {k : ℕ}
    (f : Fin k → 𝓢(Space, ℝ)) :
    ContinuousOn (fun s => ∫ T : StrongField, ∏ i, T (f i) ∂(Q s : Measure StrongField)) (Ici 0) :=
  mass_continuousOn hV fun s hs => (hQ.moment s hs k f).2

/-- **At `s = 0` the limit is the critical field.** -/
theorem zero (hQ : MassFamily V K Q) (hin : CriticalInputs Δ) :
    (Q 0).map toPointwise = magneticLimit 0 := by
  have h1 : Tendsto (fun R : ℝ => (criticalCoupling, R)) atTop (massFilter V 0) :=
    tendsto_massFilter (β := fun _ => criticalCoupling) (R := fun R => R)
      (Eventually.of_forall fun _ => le_rfl) tendsto_id
      (by simp only [sub_self, zero_mul]; exact tendsto_const_nhds)
  have h2 := strong_tendsto_map ((hQ.law 0 le_rfl).comp h1)
  refine law_unique hin 0 _ (h2.congr fun R => ?_)
  change (massLaw criticalCoupling R).map toPointwise = _
  rw [mass_law_toPointwise, zeroFieldLaw, magneticLaw, zero_div]
  rfl

end MassFamily

/-! ### Dilations -/

/-- The distribution `f ↦ a T(f (· / b))`. -/
noncomputable def massDilate (a b : ℝ) (T : StrongField) : StrongField := a • T.comp (dilateTest b)

theorem massDilate_apply (a b : ℝ) (T : StrongField) (f : 𝓢(Space, ℝ)) :
    massDilate a b T f = a * T (dilateTest b f) := rfl

theorem measurable_massDilate (a b : ℝ) : Measurable (massDilate a b) :=
  strong_measurable_of_apply fun f =>
    (continuous_const.mul (strong_continuous_apply (dilateTest b f))).measurable

/-- The field at the scale `b R` is a dilation of the field at the scale `R`. -/
theorem mass_lattice_dilate {b R : ℝ} (hb : 0 < b) (hR : 1 ≤ R) (hbR : 1 ≤ b * R) (σ : Site → Bool)
    (f : 𝓢(Space, ℝ)) : strongField (criticalScale (b * R)) (b * R) σ f
      = (criticalScale (b * R) / criticalScale R)⁻¹
        * strongField (criticalScale R) R σ (dilateTest b f) := by
  have hs := criticalScale_pos hR
  rw [mass_apply _ hbR, mass_apply _ hR]
  simp only [dilateTest_eq hb, inv_smul_scaled]
  field_simp

theorem mass_dilate_moment {b R : ℝ} (hb : 0 < b) (hR : 1 ≤ R) (hbR : 1 ≤ b * R) (β : ℝ) {k : ℕ}
    (f : Fin k → 𝓢(Space, ℝ)) :
    ∫ T : StrongField, ∏ i, T (f i) ∂(massLaw β (b * R) : Measure StrongField)
      = (criticalScale (b * R) / criticalScale R)⁻¹ ^ k
        * ∫ T : StrongField, ∏ i, T (dilateTest b (f i)) ∂(massLaw β R : Measure StrongField) := by
  have hmeas : ∀ g : Fin k → 𝓢(Space, ℝ), Measurable fun T : StrongField => ∏ i, T (g i) := fun g =>
    (continuous_finsetProd _ fun i _ => strong_continuous_apply (g i)).measurable
  rw [massLaw, massLaw, mass_integral _ _ _ (hmeas f), mass_integral _ _ _ (hmeas _), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [mass_lattice_dilate hb hR hbR σ]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

namespace MassFamily

/-- The moments of a dilated limit field. -/
theorem dilate_moment (hQ : MassFamily V K Q) (hin : CriticalInputs Δ) (hM : ThermalMoments θ V M) {b s : ℝ}
    (hb : 0 < b) (hs : 0 ≤ s) {k : ℕ} (f : Fin k → 𝓢(Space, ℝ)) :
    ∫ T : StrongField, ∏ i, T (f i) ∂(Q (b ^ θ * s) : Measure StrongField)
      = (b ^ (-yh Δ)) ^ k
        * ∫ T : StrongField, ∏ i, T (dilateTest b (f i)) ∂(Q s : Measure StrongField) := by
  have := massFilter_neBot hM.weight_atTop hs
  have hsnd := massFilter_snd (V := V) (s := s)
  have hbR : Tendsto (fun p : ℝ × ℝ => b * p.2) (massFilter V s) atTop := hsnd.const_mul_atTop hb
  have hmap : Tendsto (fun p : ℝ × ℝ => (p.1, b * p.2)) (massFilter V s) (massFilter V (b ^ θ * s)) := by
    refine tendsto_massFilter massFilter_le hbR ?_
    refine (((hM.weight_ratio b hb).comp hsnd).mul massFilter_weight).congr' ?_
    filter_upwards [(hM.weight_atTop.comp hsnd).eventually_gt_atTop 0] with p hp
    have hp' : V p.2 ≠ 0 := ne_of_gt hp
    simp only [Function.comp_apply]
    field_simp
  have h1 := (hQ.moment (b ^ θ * s) (by positivity) k f).2.comp hmap
  have hscale : Tendsto (fun p : ℝ × ℝ => (criticalScale (b * p.2) / criticalScale p.2)⁻¹) (massFilter V s)
      (𝓝 (b ^ (-yh Δ))) := by
    rw [Real.rpow_neg hb.le]
    refine Tendsto.inv₀ ?_ (Real.rpow_pos_of_pos hb _).ne'
    refine tendsto_criticalScale_ratio hin hsnd hb (tendsto_const_nhds.congr' ?_)
    filter_upwards [hsnd.eventually_gt_atTop 0] with p hp
    rw [mul_div_cancel_right₀ _ hp.ne']
  refine tendsto_nhds_unique h1 (((hscale.pow k).mul
    (hQ.moment s hs k fun i => dilateTest b (f i)).2).congr' ?_)
  filter_upwards [hsnd.eventually_ge_atTop 1, hbR.eventually_ge_atTop 1] with p hp hbp
  exact (mass_dilate_moment hb hp hbp p.1 f).symm

/-- **Dilations.**  If `T` has the law `Q s`, then `f ↦ b ^ (-y_h) T(f (· / b))` has the law
`Q (b ^ θ s)`. -/
theorem dilate (hQ : MassFamily V K Q) (hin : CriticalInputs Δ) (hM : ThermalMoments θ V M) {b s : ℝ}
    (hb : 0 < b) (hs : 0 ≤ s) : (Q s).map (massDilate (b ^ (-yh Δ)) b) = Q (b ^ θ * s) := by
  have hmeas := measurable_massDilate (b ^ (-yh Δ)) b
  refine mass_law_ext (fun f => ?_) (hQ.expBound _ (by positivity)).integrable fun f n => ?_
  · refine mass_integrable_map hmeas (mass_continuous_exp f).measurable ?_
    exact mass_integrable_exp_smul (hQ.expBound s hs).integrable (b ^ (-yh Δ)) (dilateTest b f)
  · have h1 := hQ.dilate_moment hin hM hb hs fun _ : Fin n => f
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    rw [h1, mass_integral_map hmeas _ (mass_measurable_pow f n), ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun T => by
      change massDilate _ b T f ^ n = _
      rw [massDilate_apply, mul_pow])

end MassFamily

/-! ### Rigid motions -/

theorem mass_decay_motion_le (g : Space ≃ᵃⁱ[ℝ] Space) (x : Space) :
    decay (g x) ≤ (decay (g 0))⁻¹ * decay x := by
  have h1 := decay_mul_le (g x) (-g 0)
  have h2 : ‖g x + -g 0‖ = ‖x‖ := by
    rw [← sub_eq_add_neg, ← dist_eq_norm, g.dist_map, dist_zero_right]
  have h3 : decay (g x + -g 0) = decay x := by rw [decay, decay, h2]
  have h4 : decay (-g 0) = decay (g 0) := by rw [decay, decay, norm_neg]
  rw [h3, h4] at h1
  rw [inv_mul_eq_div, le_div_iff₀ (decay_pos _)]
  exact h1

theorem mass_exists_pull_le (g : Space ≃ᵃⁱ[ℝ] Space) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : 𝓢(Space, ℝ), decaySeminorm (pullTest g f) ≤ C * decaySeminorm f := by
  have h0 := decay_pos (g 0)
  refine ⟨16 * (decay (g 0))⁻¹, by positivity, fun f => ?_⟩
  have hf : 0 ≤ decaySeminorm f := apply_nonneg _ _
  refine (mass_decaySeminorm_le (a := (decay (g 0))⁻¹ * decaySeminorm f) (by positivity) fun x => ?_).trans
    (by linarith)
  rw [pullTest_apply]
  calc |f (g x)| ≤ decaySeminorm f * decay (g x) := abs_le_decaySeminorm f _
    _ ≤ decaySeminorm f * ((decay (g 0))⁻¹ * decay x) :=
        mul_le_mul_of_nonneg_left (mass_decay_motion_le g x) hf
    _ = _ := by ring

namespace MassFamily

/-- The moments of a smear are invariant under rigid motions. -/
theorem pull_moment (hQ : MassFamily V K Q) (hM : ThermalMoments θ V M) {s : ℝ} (hs : 0 ≤ s)
    (g : Space ≃ᵃⁱ[ℝ] Space) (f : 𝓢(Space, ℝ)) (n : ℕ) :
    ∫ T : StrongField, T (pullTest g f) ^ n ∂(Q s : Measure StrongField)
      = ∫ T : StrongField, T f ^ n ∂(Q s : Measure StrongField) := by
  obtain ⟨D, hD0, hD⟩ := mass_exists_pull_le g
  have hf0 : 0 ≤ decaySeminorm f := apply_nonneg _ _
  obtain ⟨C, hC0, hC⟩ := mass_exists_pow_sub_le K ((D + 1) * (decaySeminorm f + 1)) n
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨k, hk⟩ := mass_exists_near f (ε := min 1 (ε / ((C + 1) * (D + 1)))) (by positivity)
  have hk1 := hk.trans (min_le_left _ _)
  have hk2 := hk.trans (min_le_right _ _)
  have h2 : decaySeminorm k.1 ≤ decaySeminorm f + 1 := by
    have h4 := map_sub_le_add decaySeminorm f (f - k.1)
    rw [sub_sub_cancel] at h4
    linarith
  have hd0 : 0 ≤ decaySeminorm (f - k.1) := apply_nonneg _ _
  have hP := hQ.expBound s hs
  have e1 := hC _ hP f k.1 (by nlinarith) (by nlinarith [apply_nonneg decaySeminorm k.1])
  have e2 := hC _ hP (pullTest g f) (pullTest g k.1) ((hD _).trans (by nlinarith))
    ((hD _).trans (by nlinarith [apply_nonneg decaySeminorm k.1]))
  rw [← map_sub] at e2
  have e3 : ∫ T : StrongField, T (pullTest g k.1) ^ n ∂(Q s : Measure StrongField)
      = ∫ T : StrongField, T k.1 ^ n ∂(Q s : Measure StrongField) := by
    have h5 := hQ.compact_moment hM hs fun _ : Fin n => pullCTest g k
    have h6 := hQ.compact_moment hM hs fun _ : Fin n => k
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h5 h6
    exact (h5.trans (hM.euclidean s hs g n fun _ => k)).trans h6.symm
  rw [e3] at e2
  rw [Real.dist_eq]
  have e4 : C * decaySeminorm (pullTest g (f - k.1)) ≤ C * (D * decaySeminorm (f - k.1)) :=
    mul_le_mul_of_nonneg_left (hD _) hC0
  have e5 : (C + 1) * (D + 1) * decaySeminorm (f - k.1) ≤ ε := by
    calc _ ≤ (C + 1) * (D + 1) * (ε / ((C + 1) * (D + 1))) :=
          mul_le_mul_of_nonneg_left hk2 (by positivity)
      _ = ε := by field_simp
  rw [abs_sub_comm] at e1
  refine (abs_sub_le _ (∫ T : StrongField, T k.1 ^ n ∂(Q s : Measure StrongField)) _).trans ?_
  nlinarith [mul_nonneg hC0 hd0, mul_nonneg hD0 hd0]

/-- **Invariance of the limit laws under rigid motions.** -/
theorem euclidean (hQ : MassFamily V K Q) (hM : ThermalMoments θ V M) {s : ℝ} (hs : 0 ≤ s)
    (g : Space ≃ᵃⁱ[ℝ] Space) :
    (((Q s).map toPointwise : ProbabilityMeasure TemperedField) : Measure TemperedField).map (pullField g)
      = ((Q s).map toPointwise : ProbabilityMeasure TemperedField) := by
  let Θ : StrongField → StrongField := fun T => T.comp (pullTest g)
  have hΘ : Measurable Θ := strong_measurable_of_apply fun f =>
    (strong_continuous_apply (pullTest g f)).measurable
  have h1 : (Q s).map Θ = Q s := by
    refine mass_law_ext (fun f => ?_) (hQ.expBound s hs).integrable fun f n => ?_
    · exact mass_integrable_map hΘ (mass_continuous_exp f).measurable
        ((hQ.expBound s hs).integrable (pullTest g f))
    · rw [mass_integral_map hΘ _ (mass_measurable_pow f n)]
      exact hQ.pull_moment hM hs g f n
  calc _ = ((Q s : Measure StrongField).map Θ).map toPointwise := by
        rw [ProbabilityMeasure.toMeasure_map,
          Measure.map_map (continuous_pullField g).measurable strong_measurable_toPointwise,
          Measure.map_map strong_measurable_toPointwise hΘ]
        rfl
    _ = (((Q s).map Θ).map toPointwise : ProbabilityMeasure TemperedField) := by
        rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    _ = _ := by rw [h1]

end MassFamily

end IsingMag
