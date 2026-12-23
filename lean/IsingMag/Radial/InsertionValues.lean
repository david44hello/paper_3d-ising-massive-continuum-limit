-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.PointInsertion

/-!
# The components of an insertion along a single spin

For a vector `v` of energy `E` that pairs with two spins as `C |x - y| ^ (E - 2 Δ)`, the components of
the insertion of a smeared spin into `v` along `σ` and `P_m` are
`C s ^ E ∫ g(z) |z| ^ (-E)` and `C (2 Δ - E) s ^ E ∫ g(z) z_m |z| ^ (-E)`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

/-- The value and the derivative at zero of a function with a known first order expansion. -/
theorem value_and_deriv_of_expansion {φ : ℝ → ℝ} {φ' α β K r : ℝ} (hr : 0 < r)
    (hφ : HasDerivAt φ φ' 0) (hb : ∀ t, 0 < t → t ≤ r → |φ t - α - β * t| ≤ K * t ^ 2) :
    α = φ 0 ∧ β = φ' := by
  have ht0 := jetStep_pos hr
  have htlim := tendsto_jetStep r
  have htr : ∀ n, jetStep r n ≤ r := fun n => by linarith [two_mul_jetStep_le hr n, ht0 n]
  have hα : α = φ 0 := by
    have h1 : Tendsto (fun n => φ (jetStep r n) - α - β * jetStep r n) atTop (𝓝 (φ 0 - α - β * 0)) :=
      (((hφ.continuousAt.tendsto.comp htlim)).sub_const α).sub (htlim.const_mul β)
    have h2 : Tendsto (fun n => K * jetStep r n ^ 2) atTop (𝓝 0) := by
      simpa using (htlim.pow 2).const_mul K
    have h3 : Tendsto (fun n => φ (jetStep r n) - α - β * jetStep r n) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => (Real.norm_eq_abs _).trans_le (hb _ (ht0 n) (htr n))) h2
    have h4 := tendsto_nhds_unique h1 h3
    linarith
  refine ⟨hα, ?_⟩
  have h1 : Tendsto (jetStep r) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨htlim, Eventually.of_forall fun n => (ht0 n).ne'⟩
  have h2 := (hasDerivAt_iff_tendsto_slope_zero.mp hφ).comp h1
  refine tendsto_nhds_unique ?_ h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 : Tendsto (fun n => K * jetStep r n) atTop (𝓝 0) := by simpa using htlim.const_mul K
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h3
  have hp := ht0 n
  have h4 := hb _ hp (htr n)
  rw [Function.comp_apply, zero_add, smul_eq_mul, Real.norm_eq_abs, ← hα]
  rw [show (jetStep r n)⁻¹ * (φ (jetStep r n) - α) - β
    = (jetStep r n)⁻¹ * (φ (jetStep r n) - α - β * jetStep r n) by field_simp, abs_mul,
    abs_of_pos (inv_pos.mpr hp)]
  calc (jetStep r n)⁻¹ * |φ (jetStep r n) - α - β * jetStep r n|
      ≤ (jetStep r n)⁻¹ * (K * jetStep r n ^ 2) :=
        mul_le_mul_of_nonneg_left h4 (inv_pos.mpr hp).le
    _ = K * jetStep r n := by field_simp

/-- The integral of the scaled inverted test. -/
theorem integral_scaleTest_invTest {Δ : ℝ} (hm : TestMaps Δ) {s : ℝ} (hs : 0 < s) (g : OffTest)
    (G : Space → ℝ) : ∫ y, (scaleTest Δ s (invTest Δ g)).1 y * G y
      = s ^ Δ * ∫ z, g.1 z * (‖z‖ ^ (-(2 * Δ)) * G (s • invPoint z)) := by
  rw [← integral_invTest hm g fun y => G (s • y)]
  have h1 : ∀ y, (scaleTest Δ s (invTest Δ g)).1 y * G y
      = s ^ (Δ - 3) * ((invTest Δ g).1 (s⁻¹ • y) * G (s • s⁻¹ • y)) := fun y => by
    rw [scaleTest_apply hm hs, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    ring
  simp only [h1]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y => (invTest Δ g).1 y * G (s • y)) hs.le, finrank_euclideanSpace, Fintype.card_fin,
    smul_eq_mul, ← mul_assoc]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_add hs]
  congr 1
  push_cast
  ring

section Setup

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

namespace RadialSetup

variable {s a b : ℝ}

omit [CompleteSpace H] in
/-- The support of the scaled inverted test. -/
theorem mem_tsupport_scale_inv (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (ha : 0 < a)
    {g : OffTest} (hg : tsupport (g.1 : Space → ℝ) ⊆ closedShell a b) {y : Space}
    (hy : y ∈ tsupport ((scaleTest Δ s (invTest Δ g)).1 : Space → ℝ)) :
    s / b ≤ ‖y‖ ∧ ‖y‖ ≤ s / a := by
  obtain ⟨h0, h1⟩ := mem_tsupport_invTest h.maps (mem_tsupport_scaleTest h.maps hs hy)
  have h2 := hg h1
  have hpos : 0 < ‖s⁻¹ • y‖ := norm_pos_iff.mpr h0
  change a ≤ ‖invPoint (s⁻¹ • y)‖ ∧ ‖invPoint (s⁻¹ • y)‖ ≤ b at h2
  rw [norm_invPoint] at h2
  have hb : 0 < b := (inv_pos.mpr hpos).trans_le h2.2
  have h3 : ‖s⁻¹ • y‖ = s⁻¹ * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs).le]
  constructor
  · have h4 := (inv_le_comm₀ hpos hb).mp h2.2
    rw [h3, le_inv_mul_iff₀ hs] at h4
    rwa [div_eq_mul_inv]
  · have h4 := (le_inv_comm₀ ha hpos).mp h2.1
    rw [h3, inv_mul_le_iff₀ hs] at h4
    rwa [div_eq_mul_inv]

/-- The kernel of the pair coupling, integrated over the second point. -/
theorem inner_spinAt_spinOp (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hsa : s < a) (hab : a ≤ b)
    (hb : b < 1) {v : H} {C : ℝ} (hC : HasPairCoupling Δ vec E v C) {g : OffTest}
    (hg : tsupport (g.1 : Space → ℝ) ⊆ closedShell a b) {x : Space} (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1) :
    ⟪spinAt Ψ x, spinOp Δ Ψ s g v⟫_ℝ
      = s ^ Δ * (C * ∫ y, (scaleTest Δ s (invTest Δ g)).1 y * ‖s • x - y‖ ^ (E - 2 * Δ)) := by
  have ha : 0 < a := hs.trans hsa
  have hb0 : 0 < b := ha.trans_le hab
  have hs1 : s ≤ 1 := (hsa.trans_le (hab.trans hb.le)).le
  set g' := scaleTest Δ s (invTest Δ g) with hg'
  have hsb : s < s / b := by
    rw [lt_div_iff₀ hb0]
    exact mul_lt_of_lt_one_right hs hb
  have hg'supp : ∀ y ∈ tsupport (g'.1 : Space → ℝ), s / b ≤ ‖y‖ ∧ ‖y‖ ≤ s / a := fun y hy =>
    h.mem_tsupport_scale_inv hs ha hg hy
  have hg'ball : tsupport (g'.1 : Space → ℝ) ⊆ unitBall := fun y hy =>
    (hg'supp y hy).2.trans_lt ((div_lt_one ha).mpr hsa)
  let Γ : Space → ℝ := fun z => ∫ y, g'.1 y * ‖z - y‖ ^ (E - 2 * Δ)
  have hker : ∀ z y : Space, ‖z‖ < s / b → y ∈ tsupport (g'.1 : Space → ℝ) → ‖z - y‖ ≠ 0 :=
    fun z y hz hy => norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun hzy => by
      rw [hzy] at hz
      exact absurd (hg'supp y hy).1 (not_le.mpr hz))
  have hcont : ∀ z y : Space, ‖z‖ < s / b →
      ContinuousAt (fun p : Space × Space => g'.1 p.2 * ‖p.1 - p.2‖ ^ (E - 2 * Δ)) (z, y) := by
    intro z y hz
    by_cases hy : y ∈ tsupport (g'.1 : Space → ℝ)
    · exact ((continuous_offTest g').comp continuous_snd).continuousAt.mul
        ((continuous_fst.sub continuous_snd).norm.continuousAt.rpow_const (Or.inl (hker z y hz hy)))
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds hy)] with p hp
      rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]
  have hΓ : ContinuousAt Γ (s • x) := by
    have h1 : ContinuousOn Γ (Metric.ball 0 (s / b)) := by
      refine continuousOn_integral_of_compact_support g'.2.1.isCompact ?_ fun z y _ hy => ?_
      · rintro ⟨z, y⟩ ⟨hz, -⟩
        rw [Metric.mem_ball, dist_zero_right] at hz
        exact (hcont z y hz).continuousWithinAt
      · change g'.1 y * _ = 0
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    refine h1.continuousAt (Metric.isOpen_ball.mem_nhds ?_)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.le]
    exact (mul_lt_of_lt_one_right hs hx1).trans hsb
  have hX := const_mem_pointSet hx0 hx1
  have hconc := concentrates_pointBumps hX
  have hball := hconc.eventually_subset isOpen_puncturedBall hX.2
  have hval : ∀ f : OffTest, tsupport (f.1 : Space → ℝ) ⊆ unitBall →
      ⟪Ψ (MvPolynomial.X (0, f)), spinOp Δ Ψ s g v⟫_ℝ
        = C * ∫ z, (scaleTest Δ s f).1 z * Γ z ∧
          Integrable fun z => (scaleTest Δ s f).1 z * Γ z := by
    intro f hf
    set f₁ := scaleTest Δ s f with hf₁
    have hf₁s : ∀ z ∈ tsupport (f₁.1 : Space → ℝ), ‖z‖ < s := fun z hz => by
      have h1 : ‖s⁻¹ • z‖ < 1 := hf (mem_tsupport_scaleTest h.maps hs hz)
      rwa [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs).le, inv_mul_lt_iff₀ hs, mul_one] at h1
    have hf₁b : tsupport (f₁.1 : Space → ℝ) ⊆ unitBall := fun z hz => (hf₁s z hz).trans_le hs1
    have hdisj : Disjoint (tsupport (f₁.1 : Space → ℝ)) (tsupport (g'.1 : Space → ℝ)) :=
      Set.disjoint_left.mpr fun z hz hz' =>
        absurd ((hg'supp z hz').1) (not_le.mpr ((hf₁s z hz).trans hsb))
    have h1 := inner_shellOp_adjoint h.shell h.maps h.invariance h.one hs hsa hab hb
      (InRegion.X (i := (0 : Fin 1)) hg) (InRegion.X (i := (0 : Fin 1)) hf) v
    rw [mapTests_X, mapTests_X, mapTests_X] at h1
    have h2 : Ψ (MvPolynomial.X (0, f₁) * MvPolynomial.X (0, g')) = vec 2 ![f₁.1, g'.1] := by
      have h3 := h.vec_eq ![f₁, g'] fun i => by
        fin_cases i
        · exact hf₁b
        · exact hg'ball
      rw [spinProduct, Fin.prod_univ_two] at h3
      refine h3.symm.trans (congrArg (vec 2) ?_)
      funext i
      fin_cases i <;> rfl
    have h4 := hC f₁.1 g'.1 (ballTest_of_subset _ hf₁b) (ballTest_of_subset _ hg'ball) hdisj
    have hprodcont : Continuous fun p : Space × Space =>
        f₁.1 p.1 * g'.1 p.2 * ‖p.1 - p.2‖ ^ (E - 2 * Δ) := by
      rw [continuous_iff_continuousAt]
      rintro ⟨z, y⟩
      simp only [mul_assoc]
      by_cases hz : z ∈ tsupport (f₁.1 : Space → ℝ)
      · exact ((continuous_offTest f₁).comp continuous_fst).continuousAt.mul
          (hcont z y ((hf₁s z hz).trans hsb))
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport _).isOpen_compl.mem_nhds hz)] with p hp
        rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]
    have hprodint : Integrable (fun p : Space × Space =>
        f₁.1 p.1 * g'.1 p.2 * ‖p.1 - p.2‖ ^ (E - 2 * Δ)) (volume.prod volume) := by
      refine hprodcont.integrable_of_hasCompactSupport (HasCompactSupport.intro
        (f₁.2.1.isCompact.prod g'.2.1.isCompact) fun p hp => ?_)
      rw [mem_prod, not_and_or] at hp
      rcases hp with hp | hp
      · rw [image_eq_zero_of_notMem_tsupport hp, zero_mul, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero, zero_mul]
    have hinner : ∀ z, ∫ y, f₁.1 z * g'.1 y * ‖z - y‖ ^ (E - 2 * Δ) = f₁.1 z * Γ z := fun z => by
      simp only [Γ, mul_assoc]
      exact integral_const_mul _ _
    constructor
    · refine h1.trans ?_
      rw [h2, h4]
      congr 1
      exact (integral_prod _ hprodint).trans (integral_congr_ae (Eventually.of_forall hinner))
    · exact hprodint.integral_prod_left.congr (Eventually.of_forall hinner)
  have h1 := (tendsto_pointBumps h.inputs h.correlations h.maps h.one hX).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := spinOp Δ Ψ s g v))
  have h2 := ((hconc.scale h.maps hs).tendsto_integral_one 0 hΓ (hball.mono fun n hn =>
    (hval _ ((hn 0).trans fun x hx => hx.2)).2)).const_mul C
  rw [mul_one] at h2
  rw [show s ^ Δ * (C * ∫ y, g'.1 y * ‖s • x - y‖ ^ (E - 2 * Δ)) = C * (s ^ Δ * Γ (s • x)) by
    simp only [Γ]; ring]
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [hball] with n hn
  rw [spinProduct, Fin.prod_univ_one]
  exact (hval _ ((hn 0).trans fun x hx => hx.2)).1.symm

/-- The components of the insertion along `σ` and `P_m`. -/
theorem inner_spinStates_spinOp (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hsa : s < a)
    (hab : a ≤ b) (hb : b < 1) {v : H} {C : ℝ} (hC : HasPairCoupling Δ vec E v C) {g : OffTest}
    (hg : tsupport (g.1 : Space → ℝ) ⊆ closedShell a b) :
    ⟪h.spinZero, spinOp Δ Ψ s g v⟫_ℝ = C * s ^ E * ∫ z, g.1 z * ‖z‖ ^ (-E) ∧
      ∀ m, ⟪h.spinOne m, spinOp Δ Ψ s g v⟫_ℝ
        = C * (2 * Δ - E) * s ^ E * ∫ z, g.1 z * (z m * ‖z‖ ^ (-E)) := by
  have ha : 0 < a := hs.trans hsa
  have hb0 : 0 < b := ha.trans_le hab
  have hsb : s < s / b := by
    rw [lt_div_iff₀ hb0]
    exact mul_lt_of_lt_one_right hs hb
  set g' := scaleTest Δ s (invTest Δ g) with hg'
  have hg'supp : ∀ y ∈ tsupport (g'.1 : Space → ℝ), s / b ≤ ‖y‖ := fun y hy =>
    (h.mem_tsupport_scale_inv hs ha hg hy).1
  set p := (E - 2 * Δ) / 2 with hp
  set T := spinOp Δ Ψ s g v with hT
  obtain ⟨r, D, hr, hr1, hD, hJ⟩ := h.spinExpansion
  have hkey : ∀ m, ⟪h.spinZero, T⟫_ℝ = s ^ Δ * (C * ∫ y, g'.1 y * (‖y‖ ^ 2) ^ p) ∧
      ⟪h.spinOne m, T⟫_ℝ
        = s ^ Δ * (C * ∫ y, g'.1 y * (-(2 * p * s) * (y m * (‖y‖ ^ 2) ^ (p - 1)))) := by
    intro m
    have hdiffne : ∀ t : ℝ, |t| ≤ 1 → ∀ y ∈ tsupport (g'.1 : Space → ℝ), ‖(s * t) • axis m - y‖ ^ 2 ≠ 0 :=
      fun t ht y hy => pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h0 => by
        have h1 := hg'supp y hy
        rw [← h0, norm_smul, norm_axis, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hs] at h1
        nlinarith))
    let F : ℝ → Space → ℝ := fun t y => g'.1 y * (‖(s * t) • axis m - y‖ ^ 2) ^ p
    let F' : ℝ → Space → ℝ := fun t y => g'.1 y * (2 * ⟪(s * t) • axis m - y, s • axis m⟫_ℝ * p
      * (‖(s * t) • axis m - y‖ ^ 2) ^ (p - 1))
    have hcurve : Continuous fun q : ℝ × Space => (s * q.1) • axis m - q.2 := by fun_prop
    have hrp : ∀ e : ℝ, ContinuousOn (fun q : ℝ × Space => (‖(s * q.1) • axis m - q.2‖ ^ 2) ^ e)
        (Metric.closedBall 0 1 ×ˢ tsupport (g'.1 : Space → ℝ)) := fun e => by
      refine (hcurve.norm.pow 2).continuousOn.rpow_const fun q hq => Or.inl (hdiffne q.1 ?_ q.2 hq.2)
      have h1 := hq.1
      rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
    have hder := hasDerivAt_integral_compact (μ := (volume : Measure Space)) g'.2.1.isCompact (F := F)
      (F' := F') one_pos
      (((continuous_offTest g').comp continuous_snd).continuousOn.mul (hrp p))
      (((continuous_offTest g').comp continuous_snd).continuousOn.mul
        ((((hcurve.inner continuous_const).const_mul 2).mul_const p).continuousOn.mul (hrp (p - 1))))
      (fun t _ y hy => by
        simp only [F]
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul])
      (fun t _ y hy => by
        simp only [F']
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul])
      fun t ht y hy => by
        have h1 : HasDerivAt (fun t : ℝ => (s * t) • axis m - y) (s • axis m) t := by
          have h2 := (((hasDerivAt_id t).const_mul s).smul_const (axis m)).sub_const y
          rwa [mul_one] at h2
        exact ((h1.norm_sq).rpow_const (p := p) (Or.inl (hdiffne t ht.le y hy))).const_mul (g'.1 y)
    have hφ := (hder.const_mul C).const_mul (s ^ Δ)
    have hbound : ∀ t, 0 < t → t ≤ r → |s ^ Δ * (C * ∫ y, F t y) - ⟪h.spinZero, T⟫_ℝ
        - ⟪h.spinOne m, T⟫_ℝ * t| ≤ D * ‖T‖ * t ^ 2 := fun t ht htr => by
      have hn : ‖t • axis m‖ = t := by
        rw [norm_smul, norm_axis, mul_one, Real.norm_of_nonneg ht.le]
      have h0 : t • axis m ≠ 0 := smul_ne_zero ht.ne' (axis_ne_zero m)
      have h1 := h.inner_spinAt_spinOp hs hsa hab hb hC hg h0 (by rw [hn]; exact htr.trans_lt hr1)
      have h2 : ∫ y, F t y = ∫ y, g'.1 y * ‖s • t • axis m - y‖ ^ (E - 2 * Δ) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [F]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), smul_smul]
        congr 2
        rw [hp]
        push_cast
        ring
      rw [h2, ← h1]
      have h3 := hJ.bound (t • axis m) h0 (by rwa [hn])
      rw [sum_axis_smul, hn] at h3
      have h4 : ⟪spinAt Ψ (t • axis m), T⟫_ℝ - ⟪h.spinZero, T⟫_ℝ - ⟪h.spinOne m, T⟫_ℝ * t
          = ⟪spinAt Ψ (t • axis m) - h.spinZero - t • h.spinOne m, T⟫_ℝ := by
        rw [inner_sub_left, inner_sub_left, real_inner_smul_left]
        ring
      rw [h4]
      calc _ ≤ ‖spinAt Ψ (t • axis m) - h.spinZero - t • h.spinOne m‖ * ‖T‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ D * t ^ 2 * ‖T‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
        _ = D * ‖T‖ * t ^ 2 := by ring
    obtain ⟨h1, h2⟩ := value_and_deriv_of_expansion hr hφ hbound
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · congr 2
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [F]
      rw [mul_zero, zero_smul, zero_sub, norm_neg]
    · congr 2
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [F']
      rw [mul_zero, zero_smul, zero_sub, norm_neg, inner_neg_left, real_inner_smul_right, inner_axis]
      ring
  have hpow : ∀ (e : ℝ) (z : Space), z ≠ 0 → (‖s • invPoint z‖ ^ 2) ^ e
      = s ^ (2 * e) * ‖z‖ ^ (-(2 * e)) := fun e z hz => by
    have hz' := norm_pos_iff.mpr hz
    rw [norm_smul, Real.norm_of_nonneg hs.le, norm_invPoint, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), Real.mul_rpow hs.le (by positivity), Real.inv_rpow hz'.le,
      ← Real.rpow_neg hz'.le]
    norm_num
  constructor
  · rw [(hkey 0).1, integral_scaleTest_invTest h.maps hs g fun y => (‖y‖ ^ 2) ^ p]
    have h1 : ∫ z, g.1 z * (‖z‖ ^ (-(2 * Δ)) * (‖s • invPoint z‖ ^ 2) ^ p)
        = s ^ (2 * p) * ∫ z, g.1 z * ‖z‖ ^ (-E) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      change g.1 z * _ = s ^ (2 * p) * (g.1 z * ‖z‖ ^ (-E))
      rcases eq_or_ne z 0 with rfl | hz
      · rw [offTest_zero_apply, zero_mul, zero_mul, mul_zero]
      · have h2 : ‖z‖ ^ (-(2 * Δ)) * ‖z‖ ^ (-(2 * p)) = ‖z‖ ^ (-E) := by
          rw [← Real.rpow_add (norm_pos_iff.mpr hz)]
          congr 1
          rw [hp]
          ring
        rw [hpow p z hz, ← h2]
        ring
    have h3 : s ^ E = s ^ Δ * (s ^ Δ * s ^ (2 * p)) := by
      rw [← Real.rpow_add hs, ← Real.rpow_add hs]
      congr 1
      rw [hp]
      ring
    rw [h1, h3]
    ring
  · intro m
    rw [(hkey m).2, integral_scaleTest_invTest h.maps hs g
      fun y => -(2 * p * s) * (y m * (‖y‖ ^ 2) ^ (p - 1))]
    have h1 : ∫ z, g.1 z * (‖z‖ ^ (-(2 * Δ)) * (-(2 * p * s) * ((s • invPoint z) m
        * (‖s • invPoint z‖ ^ 2) ^ (p - 1))))
        = -(2 * p) * s ^ (2 * p) * ∫ z, g.1 z * (z m * ‖z‖ ^ (-E)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      change g.1 z * _ = -(2 * p) * s ^ (2 * p) * (g.1 z * (z m * ‖z‖ ^ (-E)))
      rcases eq_or_ne z 0 with rfl | hz
      · rw [offTest_zero_apply, zero_mul, zero_mul, mul_zero]
      · have hz' := norm_pos_iff.mpr hz
        have h2 : ‖z‖ ^ (-(2 * Δ)) * ((‖z‖ ^ 2)⁻¹ * ‖z‖ ^ (-(2 * (p - 1)))) = ‖z‖ ^ (-E) := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg hz'.le, ← Real.rpow_add hz', ← Real.rpow_add hz']
          congr 1
          rw [hp]
          push_cast
          ring
        have h3 : s * s * s ^ (2 * (p - 1)) = s ^ (2 * p) := by
          rw [← pow_two, ← Real.rpow_natCast, ← Real.rpow_add hs]
          congr 1
          push_cast
          ring
        have h4 : (s • invPoint z) m = s * ((‖z‖ ^ 2)⁻¹ * z m) := rfl
        rw [hpow (p - 1) z hz, h4, ← h2, ← h3]
        ring
    have h3 : s ^ E = s ^ Δ * (s ^ Δ * s ^ (2 * p)) := by
      rw [← Real.rpow_add hs, ← Real.rpow_add hs]
      congr 1
      rw [hp]
      ring
    have h4 : 2 * Δ - E = -(2 * p) := by
      rw [hp]
      ring
    rw [h1, h3, h4]
    ring

end RadialSetup

end Setup

end IsingMag
