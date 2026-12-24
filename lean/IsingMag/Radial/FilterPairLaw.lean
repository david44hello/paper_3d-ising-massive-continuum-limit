-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.FilterPairDensity
public import IsingMag.Radial.FilterPrimary
public import IsingMag.Radial.FilterRotation

/-!
# The coupling to a pair of spins

The density of the pairing of a primary, rotation invariant vector of energy `E` with two spins is
invariant under translations and rotations and homogeneous, so it is a multiple of
`|x - y| ^ (E - 2 Δ)`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

namespace OverlapFilter

/-! ### Transitivity -/

/-- A rotation of determinant one that maps a vector to another one of the same length. -/
theorem exists_rotation {u w : Space} (hw : w ≠ 0) (h : ‖u‖ = ‖w‖) :
    ∃ g : Space ≃ₗᵢ[ℝ] Space, LinearMap.det (g.toLinearEquiv : Space →ₗ[ℝ] Space) = 1 ∧
      g u = w := by
  let g₀ : Space ≃ₗᵢ[ℝ] Space := (Submodule.span ℝ {u - w})ᗮ.reflection
  have h0 : g₀ u = w := Submodule.reflection_sub h
  rcases mul_self_eq_one_iff.mp (det_sq g₀) with h1 | h1
  · exact ⟨g₀, h1, h0⟩
  haveI : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
  have h2 : (Submodule.span ℝ {w})ᗮ ≠ ⊥ := fun h3 => by
    have h4 : Module.finrank ℝ (Submodule.span ℝ {w})ᗮ = 2 :=
      Submodule.finrank_orthogonal_span_singleton hw
    rw [h3, finrank_bot] at h4
    norm_num at h4
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
  let R : Space ≃ₗᵢ[ℝ] Space := (Submodule.span ℝ {z})ᗮ.reflection
  have hRw : R w = w := by
    refine Submodule.reflection_mem_subspace_eq_self ?_
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hz
  have hR : LinearMap.det (R.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 := by
    have h3 : LinearMap.det (Submodule.span ℝ {z})ᗮ.reflection.toLinearMap
        = (-1) ^ Module.finrank ℝ (Submodule.span ℝ {z})ᗮᗮ := Submodule.det_reflection _
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hz0, pow_one] at h3
    exact h3
  refine ⟨g₀.trans R, ?_, ?_⟩
  · have h3 : ((g₀.trans R).toLinearEquiv : Space →ₗ[ℝ] Space)
        = (R.toLinearEquiv : Space →ₗ[ℝ] Space) ∘ₗ (g₀.toLinearEquiv : Space →ₗ[ℝ] Space) := rfl
    rw [h3, LinearMap.det_comp, hR, h1]
    norm_num
  · change R (g₀ u) = w
    rw [h0, hRw]

/-! ### The symmetries of the density -/

theorem isAddHaarMeasure_pairs : (volume : Measure (Space × Space)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- Moving both points by the same vector. -/
def shiftPair (a : Space) (p : Space × Space) : Space × Space := (p.1 + a, p.2 + a)

theorem continuous_shiftPair (a : Space) : Continuous (shiftPair a) :=
  (continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)

theorem ballTest_moveTest {f : 𝓢(Space, ℝ)} (hf : BallTest f) {a : Space}
    (h : ∀ x ∈ tsupport (f : Space → ℝ), x + a ∈ puncturedBall) : BallTest (moveTest a f) := by
  refine ⟨?_, fun x hx => ?_⟩
  · refine ((show IsCompact (tsupport (f : Space → ℝ)) from hf.1).image
      (continuous_id.add continuous_const : Continuous fun x : Space => x + a)).of_isClosed_subset
      isClosed_closure fun x hx => ⟨x - a, tsupport_moveTest _ _ hx, by simp⟩
  · have h1 := h _ (tsupport_moveTest _ _ hx)
    rwa [sub_add_cancel] at h1

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H}

/-- The density of a primary vector is invariant under translations. -/
theorem density_shift {v : H} (hp : IsPrimary vec v) {K : Space × Space → ℝ}
    (hK : ContinuousOn K pairDomain)
    (h : ∀ i : TestPair, ⟪v, vec 2 ![i.1.1, i.1.2]⟫_ℝ = ∫ p, i.fn p * K p) (a : Space)
    {p : Space × Space} (hpd : p ∈ pairDomain) (hpa : shiftPair a p ∈ pairDomain) :
    K (shiftPair a p) = K p := by
  have hU : IsOpen {x : Space | x + a ∈ puncturedBall} :=
    isOpen_puncturedBall.preimage (continuous_id.add continuous_const)
  refine eq_of_integrals hU hU (φ := fun q => K (shiftPair a q)) (ψ := K)
    (hK.comp (continuous_shiftPair a).continuousOn fun q hq =>
      ⟨hq.1.1, hq.1.2, fun h1 => hq.2.2.2 (add_right_cancel h1)⟩)
    (hK.mono inter_subset_right) (fun i h1 h2 => ?_) hpd hpa.1 hpa.2.1
  let j : TestPair := ⟨(moveTest a i.1.1, moveTest a i.1.2), ballTest_moveTest i.2.1 h1,
    ballTest_moveTest i.2.2.1 h2, Set.disjoint_left.mpr fun x hx hx' =>
      Set.disjoint_left.mp i.2.2.2 (tsupport_moveTest _ _ hx) (tsupport_moveTest _ _ hx')⟩
  have h3 : ⟪v, vec 2 ![j.1.1, j.1.2]⟫_ℝ = ⟪v, vec 2 ![i.1.1, i.1.2]⟫_ℝ := by
    refine hp a 2 _ _ (Fin.forall_fin_two.mpr ⟨i.2.1, i.2.2.1⟩)
      (Fin.forall_fin_two.mpr ⟨j.2.1, j.2.2.1⟩) (Fin.forall_fin_two.mpr ⟨fun x => rfl, fun x => rfl⟩)
  rw [h j, h i] at h3
  haveI := isAddHaarMeasure_pairs
  rw [← h3, ← integral_add_right_eq_self (fun q => j.fn q * K q) ((a, a) : Space × Space)]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  change i.1.1 q.1 * i.1.2 q.2 * K (shiftPair a q)
    = i.1.1 (q.1 + a - a) * i.1.2 (q.2 + a - a) * K (q + (a, a))
  rw [add_sub_cancel_right, add_sub_cancel_right]
  rfl

/-- The density of a rotation invariant vector is invariant under rotations. -/
theorem density_rotate {v : H} (hr : IsProperRotationInvariant vec v) {K : Space × Space → ℝ}
    (hK : ContinuousOn K pairDomain)
    (h : ∀ i : TestPair, ⟪v, vec 2 ![i.1.1, i.1.2]⟫_ℝ = ∫ p, i.fn p * K p)
    (g : Space ≃ₗᵢ[ℝ] Space) (hg : LinearMap.det (g.toLinearEquiv : Space →ₗ[ℝ] Space) = 1)
    {p : Space × Space} (hpd : p ∈ pairDomain) :
    (g p.1, g p.2) ∈ pairDomain ∧ K (g p.1, g p.2) = K p := by
  have hpb (e : Space ≃ₗᵢ[ℝ] Space) {x : Space} (hx : x ∈ puncturedBall) : e x ∈ puncturedBall :=
    ⟨fun h0 => hx.1 (by simpa using h0), by rw [e.norm_map]; exact hx.2⟩
  have hdom (e : Space ≃ₗᵢ[ℝ] Space) {q : Space × Space} (hq : q ∈ pairDomain) :
      (e q.1, e q.2) ∈ pairDomain :=
    ⟨hpb e hq.1, hpb e hq.2.1, fun h0 => hq.2.2 (e.injective h0)⟩
  refine ⟨hdom g hpd, ?_⟩
  have hgc : Continuous fun q : Space × Space => (g.symm q.1, g.symm q.2) :=
    (g.symm.continuous.comp continuous_fst).prodMk (g.symm.continuous.comp continuous_snd)
  have key : ∀ q ∈ pairDomain, K (g.symm q.1, g.symm q.2) = K q := fun q hq => by
    refine eq_of_integrals isOpen_univ isOpen_univ (φ := fun q => K (g.symm q.1, g.symm q.2))
      (ψ := K) (hK.comp hgc.continuousOn fun q hq => hdom g.symm hq.2)
      (hK.mono inter_subset_right) (fun i _ _ => ?_) hq (mem_univ _) (mem_univ _)
    let f₁ := rotMap g (offTest i.1.1 i.2.1)
    let f₂ := rotMap g (offTest i.1.2 i.2.2.1)
    have hball {f : 𝓢(Space, ℝ)} (hf : BallTest f) : BallTest (rotMap g (offTest f hf)).1 := by
      refine (ballTest_iff _).mpr fun x hx => ?_
      rw [tsupport_rotMap] at hx
      have h1 : ‖g x‖ < 1 := (hf.2 hx).2
      rwa [g.norm_map] at h1
    let j : TestPair := ⟨(f₁.1, f₂.1), hball i.2.1, hball i.2.2.1, Set.disjoint_left.mpr
      fun x hx hx' => by
        rw [tsupport_rotMap] at hx hx'
        exact Set.disjoint_left.mp i.2.2.2 hx hx'⟩
    have h3 : ⟪v, vec 2 ![j.1.1, j.1.2]⟫_ℝ = ⟪v, vec 2 ![i.1.1, i.1.2]⟫_ℝ :=
      hr g hg 2 _ _ (Fin.forall_fin_two.mpr ⟨i.2.1, i.2.2.1⟩)
        (Fin.forall_fin_two.mpr ⟨rotMap_spec g _, rotMap_spec g _⟩)
    rw [h j, h i] at h3
    have hmp : MeasurePreserving (fun q : Space × Space => (g q.1, g q.2)) volume volume :=
      g.measurePreserving.prod g.measurePreserving
    have hemb : MeasurableEmbedding fun q : Space × Space => (g q.1, g q.2) :=
      (g.toHomeomorph.prodCongr g.toHomeomorph).measurableEmbedding
    rw [← h3, ← hmp.integral_comp hemb]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    change i.1.1 (g q.1) * i.1.2 (g q.2) * K (g.symm (g q.1), g.symm (g q.2))
      = f₁.1 q.1 * f₂.1 q.2 * K q
    rw [g.symm_apply_apply, g.symm_apply_apply, rotMap_spec g _ q.1, rotMap_spec g _ q.2]
    rfl
  have h4 := key (g p.1, g p.2) (hdom g hpd)
  simp only [g.symm_apply_apply] at h4
  exact h4.symm

/-- The density of a vector of energy `E` is homogeneous. -/
theorem density_scale {v : H} (hE : HasEnergy Δ vec E v) {K : Space × Space → ℝ}
    (hK : ContinuousOn K pairDomain)
    (h : ∀ i : TestPair, ⟪v, vec 2 ![i.1.1, i.1.2]⟫_ℝ = ∫ p, i.fn p * K p) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) {p : Space × Space} (hpd : p ∈ pairDomain) :
    s • p ∈ pairDomain ∧ K (s • p) = s ^ (E - 2 * Δ) * K p := by
  have hpb {x : Space} (hx : x ∈ puncturedBall) : s • x ∈ puncturedBall := by
    refine ⟨smul_ne_zero hs.ne' hx.1, ?_⟩
    have h1 : ‖x‖ < 1 := hx.2
    change ‖s • x‖ < 1
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    nlinarith [norm_nonneg x]
  have hdom {q : Space × Space} (hq : q ∈ pairDomain) : s • q ∈ pairDomain :=
    ⟨hpb hq.1, hpb hq.2.1, fun h0 => hq.2.2 (smul_right_injective Space hs.ne' h0)⟩
  refine ⟨hdom hpd, ?_⟩
  have key : s ^ (2 * Δ) * K (s • p) = s ^ E * K p := by
    refine eq_of_integrals isOpen_univ isOpen_univ (φ := fun q => s ^ (2 * Δ) * K (s • q))
      (ψ := fun q => s ^ E * K q) (continuousOn_const.mul (hK.comp
        (continuous_const_smul s).continuousOn fun q hq => hdom hq.2))
      (continuousOn_const.mul (hK.mono inter_subset_right)) (fun i _ _ => ?_) hpd
      (mem_univ _) (mem_univ _)
    let f₁ := scaleMap Δ s (offTest i.1.1 i.2.1)
    let f₂ := scaleMap Δ s (offTest i.1.2 i.2.2.1)
    have hsupp {f : OffTest} {x : Space} (hx : x ∈ tsupport ((scaleMap Δ s f).1 : Space → ℝ)) :
        s⁻¹ • x ∈ tsupport (f.1 : Space → ℝ) := by
      have hcl : IsClosed {x : Space | s⁻¹ • x ∈ tsupport (f.1 : Space → ℝ)} :=
        isClosed_closure.preimage (continuous_const_smul s⁻¹)
      have hsub : Function.support ((scaleMap Δ s f).1 : Space → ℝ)
          ⊆ {x : Space | s⁻¹ • x ∈ tsupport (f.1 : Space → ℝ)} := fun y hy => by
        refine subset_closure fun h0 => hy ?_
        rw [scaleMap_spec Δ hs f y, h0, mul_zero]
      exact closure_minimal hsub hcl hx
    have hball {f : 𝓢(Space, ℝ)} (hf : BallTest f) :
        BallTest (scaleMap Δ s (offTest f hf)).1 := by
      refine (ballTest_iff _).mpr fun x hx => ?_
      have h1 := hpb (hf.2 (hsupp hx))
      rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul] at h1
      exact h1.2
    let j : TestPair := ⟨(f₁.1, f₂.1), hball i.2.1, hball i.2.2.1, Set.disjoint_left.mpr
      fun x hx hx' => Set.disjoint_left.mp i.2.2.2 (hsupp hx) (hsupp hx')⟩
    have h3 : ⟪v, vec 2 ![j.1.1, j.1.2]⟫_ℝ = s ^ E * ⟪v, vec 2 ![i.1.1, i.1.2]⟫_ℝ :=
      hE s hs hs1 2 _ _ (Fin.forall_fin_two.mpr ⟨i.2.1, i.2.2.1⟩)
        (Fin.forall_fin_two.mpr ⟨scaleMap_spec Δ hs _, scaleMap_spec Δ hs _⟩)
    rw [h j, h i] at h3
    have h4 : ∫ q, i.fn q * (s ^ E * K q) = s ^ E * ∫ q, i.fn q * K q := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun q => by ring)
    rw [h4, ← h3]
    haveI := isAddHaarMeasure_pairs
    have h5 := Measure.integral_comp_smul (volume : Measure (Space × Space))
      (fun q => j.fn q * K q) s
    have hdim : Module.finrank ℝ (Space × Space) = 6 := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin]
    rw [hdim, abs_of_pos (by positivity), smul_eq_mul] at h5
    have h6 : ∫ q, j.fn q * K q = s ^ 6 * ∫ q, j.fn (s • q) * K (s • q) := by
      rw [h5, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [h6, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    change i.1.1 q.1 * i.1.2 q.2 * (s ^ (2 * Δ) * K (s • q))
      = s ^ 6 * (f₁.1 (s • q.1) * f₂.1 (s • q.2) * K (s • q))
    rw [scaleMap_spec Δ hs _ (s • q.1), scaleMap_spec Δ hs _ (s • q.2), smul_smul, smul_smul,
      inv_mul_cancel₀ hs.ne', one_smul, one_smul]
    have h7 : s ^ (2 * Δ) = s ^ 6 * (s ^ (Δ - 3) * s ^ (Δ - 3)) := by
      rw [← Real.rpow_natCast s 6, ← Real.rpow_add hs, ← Real.rpow_add hs]
      congr 1
      push_cast
      ring
    rw [h7]
    change _ = s ^ 6 * (s ^ (Δ - 3) * i.1.1 q.1 * (s ^ (Δ - 3) * i.1.2 q.2) * K (s • q))
    ring
  rw [Real.rpow_sub hs, div_mul_eq_mul_div, ← key, mul_div_cancel_left₀ _
    (Real.rpow_pos_of_pos hs _).ne']

/-! ### The coupling -/

/-- The pair coupling of a primary, rotation invariant vector of energy `E`. -/
theorem exists_pair_coupling {v : H} (hp : IsPrimary vec v) (hr : IsProperRotationInvariant vec v)
    (hE : HasEnergy Δ vec E v) {K : Space × Space → ℝ} (hK : ContinuousOn K pairDomain)
    (h : ∀ i : TestPair, ⟪v, vec 2 ![i.1.1, i.1.2]⟫_ℝ = ∫ p, i.fn p * K p) :
    ∃ C : ℝ, HasPairCoupling Δ vec E v C := by
  -- the density depends only on the distance
  have hdist {p q : Space × Space} (hpd : p ∈ pairDomain) (hqd : q ∈ pairDomain)
      (hpq : ‖p.1 - p.2‖ = ‖q.1 - q.2‖) : K p = K q := by
    obtain ⟨g, hg, hgu⟩ := exists_rotation (sub_ne_zero.mpr hqd.2.2) hpq
    obtain ⟨h1, h2⟩ := density_rotate hr hK h g hg hpd
    have h3 : shiftPair (q.1 - g p.1) (g p.1, g p.2) = q := by
      refine Prod.ext ?_ ?_
      · change g p.1 + (q.1 - g p.1) = q.1
        abel
      · change g p.2 + (q.1 - g p.1) = q.2
        rw [map_sub] at hgu
        have h4 : g p.2 + (q.1 - g p.1) = q.1 - (g p.1 - g p.2) := by abel
        rw [h4, hgu]
        abel
    have h4 := density_shift hp hK h (q.1 - g p.1) h1 (by rw [h3]; exact hqd)
    rw [h3] at h4
    rw [← h2, h4]
  -- a reference pair
  obtain ⟨p₀, hp₀⟩ : pairDomain.Nonempty := by
    obtain ⟨u, hu⟩ := exists_ne (0 : Space)
    have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
    obtain ⟨e, hen⟩ : ∃ e : Space, ‖e‖ = 1 / 2 := by
      refine ⟨(1 / 2 * ‖u‖⁻¹) • u, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hun.ne',
        mul_one]
    have he0 : e ≠ 0 := by rw [← norm_ne_zero_iff, hen]; norm_num
    have hee : e ≠ -e := fun h0 => by
      have h1 : e + e = 0 := by
        nth_rewrite 2 [h0]
        exact add_neg_cancel e
      rw [← two_smul ℝ] at h1
      exact he0 ((smul_eq_zero.mp h1).resolve_left two_ne_zero)
    refine ⟨(e, -e), ⟨he0, ?_⟩, ⟨neg_ne_zero.mpr he0, ?_⟩, hee⟩
    · change ‖e‖ < 1
      rw [hen]; norm_num
    · change ‖-e‖ < 1
      rw [norm_neg, hen]; norm_num
  have hd₀ : 0 < ‖p₀.1 - p₀.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp₀.2.2)
  have hsd {s : ℝ} (hs : 0 < s) (p : Space × Space) :
      ‖(s • p).1 - (s • p).2‖ = s * ‖p.1 - p.2‖ := by
    change ‖s • p.1 - s • p.2‖ = _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
  have hform {p : Space × Space} (hpd : p ∈ pairDomain) :
      K p = K p₀ * ‖p₀.1 - p₀.2‖ ^ (-(E - 2 * Δ)) * ‖p.1 - p.2‖ ^ (E - 2 * Δ) := by
    have hd : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpd.2.2)
    rcases le_total ‖p.1 - p.2‖ ‖p₀.1 - p₀.2‖ with hle | hle
    · have hs : 0 < ‖p.1 - p.2‖ / ‖p₀.1 - p₀.2‖ := div_pos hd hd₀
      obtain ⟨h1, h2⟩ := density_scale hE hK h hs ((div_le_one hd₀).mpr hle) hp₀
      rw [hdist hpd h1 (by rw [hsd hs, div_mul_cancel₀ _ hd₀.ne']), h2,
        Real.div_rpow hd.le hd₀.le, Real.rpow_neg hd₀.le]
      ring
    · have hs : 0 < ‖p₀.1 - p₀.2‖ / ‖p.1 - p.2‖ := div_pos hd₀ hd
      obtain ⟨h1, h2⟩ := density_scale hE hK h hs ((div_le_one hd).mpr hle) hpd
      rw [hdist hp₀ h1 (by rw [hsd hs, div_mul_cancel₀ _ hd.ne']), h2,
        Real.div_rpow hd₀.le hd.le, Real.rpow_neg hd₀.le]
      have h3 : ‖p₀.1 - p₀.2‖ ^ (E - 2 * Δ) ≠ 0 := (Real.rpow_pos_of_pos hd₀ _).ne'
      have h4 : ‖p.1 - p.2‖ ^ (E - 2 * Δ) ≠ 0 := (Real.rpow_pos_of_pos hd _).ne'
      field_simp
  refine ⟨K p₀ * ‖p₀.1 - p₀.2‖ ^ (-(E - 2 * Δ)), fun f g hf hg hd => ?_⟩
  let i : TestPair := ⟨(f, g), hf, hg, hd⟩
  rw [h i, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change i.fn p * K p = _ * (i.fn p * _)
  by_cases hp0 : i.fn p = 0
  · rw [hp0]; ring
  · rw [hform (i.support (subset_closure hp0))]
    ring

end OverlapFilter

end IsingMag
