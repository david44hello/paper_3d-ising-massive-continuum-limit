-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Densities of families of vectors with a continuous kernel

Vectors `V i` that belong to functions `F i` with compact support in an open set `Ω`, whose scalar
products are double integrals of `F i` and `F j` against a kernel that is continuous on `Ω × Ω`: the
pairing of every vector with `V i` is the integral of `F i` against a continuous function on `Ω`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace

namespace IsingMag

namespace OverlapFilter

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

/-- The product of a continuous function with compact support in `Ω` and a function that is continuous
on `Ω` is integrable. -/
theorem integrable_mul_on {𝓗 : Type*} [NormedAddCommGroup 𝓗] [NormedSpace ℝ 𝓗]
    [SecondCountableTopologyEither X 𝓗] {Ω : Set X} (hΩ : IsOpen Ω)
    {F : X → ℝ} (hF : Continuous F) (hFs : HasCompactSupport F) (hFΩ : tsupport F ⊆ Ω) {φ : X → 𝓗}
    (hφ : ContinuousOn φ Ω) : Integrable (fun x => F x • φ x) μ := by
  have hsub : tsupport (fun x => F x • φ x) ⊆ tsupport F :=
    closure_mono fun x hx h => hx (by simp only [h, zero_smul])
  refine Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport fun x hx => ?_)
    (hFs.of_isClosed_subset isClosed_closure hsub)
  exact hF.continuousAt.smul (hφ.continuousAt (hΩ.mem_nhds (hFΩ (hsub hx))))

/-- The average of a function near a point. -/
theorem abs_average_sub_le {F φ : X → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∫ x, F x ∂μ = 1)
    (hFi : Integrable F μ) (hFφ : Integrable (fun x => F x * φ x) μ) {c ε : ℝ}
    (h : ∀ x, F x ≠ 0 → |φ x - c| ≤ ε) : |∫ x, F x * φ x ∂μ - c| ≤ ε := by
  have h1 : ∫ x, F x * φ x ∂μ - c = ∫ x, (F x * φ x - F x * c) ∂μ := by
    rw [integral_sub hFφ (hFi.mul_const c), integral_mul_const, hF1, one_mul]
  have h2 : ε = ∫ x, F x * ε ∂μ := by rw [integral_mul_const, hF1, one_mul]
  rw [h1]
  refine (abs_integral_le_integral_abs).trans ?_
  conv_rhs => rw [h2]
  refine integral_mono (hFφ.sub (hFi.mul_const c)).abs (hFi.mul_const ε) fun x => ?_
  change |F x * φ x - F x * c| ≤ F x * ε
  rw [← mul_sub, abs_mul, abs_of_nonneg (hF0 x)]
  by_cases hx : F x = 0
  · rw [hx, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h x hx) (hF0 x)

variable [SecondCountableTopology X] {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
  [CompleteSpace 𝓗]

/-- The density of the pairings with a family of vectors with a continuous kernel. -/
theorem exists_density {Ω : Set X} (hΩ : IsOpen Ω) {N : X → X → ℝ}
    (hN : ContinuousOn (Function.uncurry N) (Ω ×ˢ Ω)) {I : Type*} {F : I → X → ℝ} {V : I → 𝓗}
    (hF : ∀ i, Continuous (F i)) (hFs : ∀ i, HasCompactSupport (F i)) (hFΩ : ∀ i, tsupport (F i) ⊆ Ω)
    (hgram : ∀ i j, ⟪V i, V j⟫_ℝ = ∫ q, F j q * ∫ p, F i p * N p q ∂μ ∂μ)
    (happ : ∀ p ∈ Ω, ∀ ε : ℝ, 0 < ε → ∃ i, (∀ x, 0 ≤ F i x) ∧ ∫ x, F i x ∂μ = 1 ∧
      ∀ x, F i x ≠ 0 → dist x p < ε) (v : 𝓗) :
    ∃ K : X → ℝ, ContinuousOn K Ω ∧ ∀ i, ⟪v, V i⟫_ℝ = ∫ p, F i p * K p ∂μ := by
  have hNl {q : X} (hq : q ∈ Ω) : ContinuousOn (fun p => N p q) Ω :=
    hN.comp (continuousOn_id.prodMk continuousOn_const) fun p hp => ⟨hp, hq⟩
  have hFi (i : I) : Integrable (F i) μ := (hF i).integrable_of_hasCompactSupport (hFs i)
  have hint (i : I) {φ : X → ℝ} (hφ : ContinuousOn φ Ω) : Integrable (fun x => F i x * φ x) μ :=
    integrable_mul_on hΩ (hF i) (hFs i) (hFΩ i) hφ
  have hmemΩ {i : I} {x : X} (hx : F i x ≠ 0) : x ∈ Ω := hFΩ i (subset_closure hx)
  -- one integration keeps continuity
  let g : I → X → ℝ := fun i q => ∫ p, F i p * N p q ∂μ
  have hg (i : I) : ContinuousOn (g i) Ω := by
    refine continuousOn_integral_of_compact_support (hFs i) (f := fun q p => F i p * N p q) ?_
      fun q p _ hp => ?_
    · rintro ⟨q, p⟩ ⟨hq, -⟩
      by_cases hp : p ∈ tsupport (F i)
      · have h1 : ContinuousAt (Function.uncurry N) (p, q) :=
          hN.continuousAt ((hΩ.prod hΩ).mem_nhds ⟨hFΩ i hp, hq⟩)
        have h2 : ContinuousAt (fun z : X × X => N z.2 z.1) (q, p) :=
          ContinuousAt.comp (f := Prod.swap) (g := Function.uncurry N) (x := (q, p)) h1
            continuous_swap.continuousAt
        exact (((hF i).comp continuous_snd).continuousAt.mul h2).continuousWithinAt
      · have h1 : (Function.uncurry fun q p => F i p * N p q) =ᶠ[𝓝 (q, p)] fun _ => 0 := by
          have h3 : ∀ᶠ y : X in 𝓝 p, y ∉ tsupport (F i) :=
            IsOpen.mem_nhds (isClosed_tsupport (F i)).isOpen_compl
              (show p ∈ (tsupport (F i))ᶜ from hp)
          have h2 : ∀ᶠ z : X × X in 𝓝 (q, p), z.2 ∉ tsupport (F i) :=
            (continuous_snd.tendsto (q, p)).eventually h3
          filter_upwards [h2] with z hz
          change F i z.2 * N z.2 z.1 = 0
          rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
        exact (continuousAt_const.congr h1.symm).continuousWithinAt
    · change F i p * N p q = 0
      rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]
  have hgram' (i j : I) : ⟪V i, V j⟫_ℝ = ∫ q, F j q * g i q ∂μ := hgram i j
  -- approximate identities
  have happ' (p : Ω) (n : ℕ) := happ p p.2 (1 / ((n : ℝ) + 1)) (by positivity)
  choose a ha0 ha1 had using happ'
  have havg (p : Ω) {φ : X → ℝ} (hφ : ContinuousOn φ Ω) :
      Tendsto (fun n => ∫ x, F (a p n) x * φ x ∂μ) atTop (𝓝 (φ p)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.mp (hφ.continuousAt (hΩ.mem_nhds p.2))
      (ε / 2) (half_pos hε)
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
    refine ⟨M, fun n hn => ?_⟩
    rw [Real.dist_eq]
    refine (abs_average_sub_le (ha0 p n) (ha1 p n) (hFi _) (hint _ hφ) fun x hx => ?_).trans_lt
      (half_lt_self hε)
    have h2 : (1 : ℝ) / (n + 1) ≤ 1 / (M + 1) := by gcongr
    exact (h1 ((had p n x hx).trans_le (h2.trans hM.le))).le
  -- the vectors of points
  have hcauchy (p : Ω) : ∃ P : 𝓗, Tendsto (fun n => V (a p n)) atTop (𝓝 P) := by
    refine cauchySeq_tendsto_of_complete ?_
    have h1 : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ M,
        |⟪V (a p m), V (a p n)⟫_ℝ - N p p| ≤ ε := by
      intro ε hε
      have h2 : ContinuousAt (Function.uncurry N) ((p : X), (p : X)) :=
        hN.continuousAt ((hΩ.prod hΩ).mem_nhds ⟨p.2, p.2⟩)
      obtain ⟨δ, hδ, h3⟩ := Metric.continuousAt_iff.mp h2 ε hε
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
      have h4 (n : ℕ) (hn : n ≥ M) (x : X) (hx : F (a p n) x ≠ 0) : dist x p < δ := by
        have h5 : (1 : ℝ) / (n + 1) ≤ 1 / (M + 1) := by gcongr
        exact (had p n x hx).trans_le (h5.trans hM.le)
      refine ⟨M, fun m hm n hn => ?_⟩
      rw [hgram']
      refine abs_average_sub_le (ha0 p n) (ha1 p n) (hFi _) (hint _ (hg _)) fun q hq => ?_
      refine abs_average_sub_le (ha0 p m) (ha1 p m) (hFi _) (hint _ (hNl (hmemΩ hq)))
        fun p' hp' => ?_
      have h5 : dist (p', q) ((p : X), (p : X)) < δ := by
        rw [Prod.dist_eq]
        exact max_lt (h4 m hm p' hp') (h4 n hn q hq)
      exact (h3 h5).le
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := h1 (ε ^ 2 / 8) (by positivity)
    refine ⟨M, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h2 : ‖V (a p m) - V (a p n)‖ ^ 2 ≤ ε ^ 2 / 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
      have h3 := abs_le.mp (hM m hm m hm)
      have h4 := abs_le.mp (hM m hm n hn)
      have h5 := abs_le.mp (hM n hn m hm)
      have h6 := abs_le.mp (hM n hn n hn)
      linarith [h3.2, h4.1, h5.1, h6.2]
    have h3 : ‖V (a p m) - V (a p n)‖ ^ 2 < ε ^ 2 := h2.trans_lt (by nlinarith)
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h3
  choose P hP using hcauchy
  have hVP (i : I) (p : Ω) : ⟪V i, P p⟫_ℝ = g i p := by
    have h1 : Tendsto (fun n => ⟪V i, V (a p n)⟫_ℝ) atTop (𝓝 ⟪V i, P p⟫_ℝ) :=
      ((continuous_const.inner continuous_id).tendsto _).comp (hP p)
    simp only [hgram'] at h1
    exact tendsto_nhds_unique h1 (havg p (hg i))
  have hPP (p q : Ω) : ⟪P p, P q⟫_ℝ = N p q := by
    have h1 : Tendsto (fun n => ⟪V (a p n), P q⟫_ℝ) atTop (𝓝 ⟪P p, P q⟫_ℝ) :=
      ((continuous_id.inner continuous_const).tendsto _).comp (hP p)
    simp only [hVP] at h1
    exact tendsto_nhds_unique h1 (havg p (hNl q.2))
  classical
  let P' : X → 𝓗 := fun p => if h : p ∈ Ω then P ⟨p, h⟩ else 0
  have hP' {p : X} (hp : p ∈ Ω) : P' p = P ⟨p, hp⟩ := dif_pos hp
  have hPc : ContinuousOn P' Ω := by
    intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : Tendsto (fun q => N p p - 2 * N p q + N q q) (𝓝 p) (𝓝 0) := by
      have h2 : ContinuousAt (Function.uncurry N) (p, p) :=
        hN.continuousAt ((hΩ.prod hΩ).mem_nhds ⟨hp, hp⟩)
      have h3 : Tendsto (fun q => N p q) (𝓝 p) (𝓝 (N p p)) :=
        Tendsto.comp (g := Function.uncurry N) (f := fun q => (p, q)) h2
          (tendsto_const_nhds.prodMk_nhds tendsto_id)
      have h4 : Tendsto (fun q => N q q) (𝓝 p) (𝓝 (N p p)) :=
        Tendsto.comp (g := Function.uncurry N) (f := fun q => (q, q)) h2
          (tendsto_id.prodMk_nhds tendsto_id)
      have h5 := ((tendsto_const_nhds (x := N p p)).sub (h3.const_mul 2)).add h4
      have h6 : N p p - 2 * N p p + N p p = 0 := by ring
      rwa [h6] at h5
    have h2 : ∀ᶠ q in 𝓝 p, ‖P' q - P' p‖ ^ 2 = N p p - 2 * N p q + N q q := by
      filter_upwards [hΩ.mem_nhds hp] with q hq
      rw [hP' hp, hP' hq, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        inner_sub_right, hPP, hPP, hPP, hPP]
      have h7 : N q p = N p q := by
        rw [← hPP ⟨q, hq⟩ ⟨p, hp⟩, ← hPP ⟨p, hp⟩ ⟨q, hq⟩, real_inner_comm]
      change N q q - N q p - (N p q - N p p) = _
      rw [h7]
      ring
    have h3 : Tendsto (fun q => ‖P' q - P' p‖ ^ 2) (𝓝 p) (𝓝 0) :=
      h1.congr' (h2.mono fun q hq => hq.symm)
    have h4 := h3.sqrt
    simp only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] at h4
    exact tendsto_iff_norm_sub_tendsto_zero.mpr h4
  refine ⟨fun p => ⟪v, P' p⟫_ℝ, continuousOn_const.inner hPc, fun i => ?_⟩
  -- the vector is the integral of the vectors of points
  have hJi : Integrable (fun p => F i p • P' p) μ :=
    integrable_mul_on hΩ (hF i) (hFs i) (hFΩ i) hPc
  set J := ∫ p, F i p • P' p ∂μ with hJ
  have hJx (x : 𝓗) : ⟪x, J⟫_ℝ = ∫ p, F i p * ⟪x, P' p⟫_ℝ ∂μ := by
    rw [hJ, ← integral_inner hJi x]
    simp only [real_inner_smul_right]
  have hVJ : ⟪V i, J⟫_ℝ = ⟪V i, V i⟫_ℝ := by
    rw [hJx, hgram']
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    change F i q * _ = F i q * _
    by_cases hq : F i q = 0
    · rw [hq, zero_mul, zero_mul]
    · rw [hP' (hmemΩ hq), hVP]
  have hJP {q : X} (hq : q ∈ Ω) : ⟪J, P' q⟫_ℝ = g i q := by
    rw [real_inner_comm, hJx]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change F i p * _ = F i p * _
    by_cases hp : F i p = 0
    · rw [hp, zero_mul, zero_mul]
    · rw [hP' (hmemΩ hp), hP' hq, real_inner_comm, hPP]
  have hJJ : ⟪J, J⟫_ℝ = ⟪V i, V i⟫_ℝ := by
    rw [hJx, hgram']
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    change F i q * _ = F i q * _
    by_cases hq : F i q = 0
    · rw [hq, zero_mul, zero_mul]
    · rw [hJP (hmemΩ hq)]
  have hV : V i = J := by
    have hJV : ⟪J, V i⟫_ℝ = ⟪V i, V i⟫_ℝ := by rw [real_inner_comm, hVJ]
    have h1 : ‖V i - J‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, hVJ, hJJ,
        hJV]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1))
  rw [hV, hJx]

end OverlapFilter

end IsingMag
