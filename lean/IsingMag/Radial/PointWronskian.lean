-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.PointLimit

/-!
# The derivative of the pairings with points

Let `w` be orthogonal to `v` under an even number of overlaps.  The pairings `W` of `w` and `F` of the
vacuum with an even list of points satisfy `F ∂W = W ∂F` for the derivative in the last point, by the
orthogonality at the leading order of the short-distance expansion.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

section Setup

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

namespace RadialSetup

/-! ### Short distances -/

/-- The difference quotient of the vectors of two spins on an axis. -/
theorem tendsto_spin_quotient (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {r : ℝ} (hr : 0 < r) (m : Fin 3) :
    Tendsto (fun n => spinAt Ψ (jetStep r n • axis m)) atTop (𝓝 h.spinZero) ∧
      Tendsto (fun n => (jetStep r n)⁻¹ • (spinAt Ψ ((2 * jetStep r n) • axis m)
        - spinAt Ψ (jetStep r n • axis m))) atTop (𝓝 (h.spinOne m)) := by
  obtain ⟨r', C, hr', hr1', hC, hJ⟩ := h.spinExpansion
  have ht0 := jetStep_pos hr
  have htlim := tendsto_jetStep r
  have hbd : ∀ s : ℝ, 0 < s → s ≤ r' →
      ‖spinAt Ψ (s • axis m) - h.spinZero - s • h.spinOne m‖ ≤ C * s ^ 2 := fun s hs hsr => by
    have hn : ‖s • axis m‖ = s := by rw [norm_smul, norm_axis, mul_one, Real.norm_of_nonneg hs.le]
    have h1 := hJ.bound (s • axis m) (smul_ne_zero hs.ne' (axis_ne_zero m)) (by rwa [hn])
    rwa [sum_axis_smul, hn] at h1
  have hev : ∀ᶠ n in atTop, 2 * jetStep r n ≤ r' := by
    have h1 := htlim.const_mul 2
    rw [mul_zero] at h1
    exact h1.eventually_le_const hr'
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun n => C * jetStep r n ^ 2 + jetStep r n * ‖h.spinOne m‖) atTop (𝓝 0) := by
      have h2 := ((htlim.pow 2).const_mul C).add (htlim.mul_const ‖h.spinOne m‖)
      simpa using h2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [hev] with n hn
    have h2 := hbd _ (ht0 n) (by linarith [ht0 n])
    calc ‖spinAt Ψ (jetStep r n • axis m) - h.spinZero‖
        = ‖(spinAt Ψ (jetStep r n • axis m) - h.spinZero - jetStep r n • h.spinOne m)
            + jetStep r n • h.spinOne m‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ C * jetStep r n ^ 2 + jetStep r n * ‖h.spinOne m‖ := by
        rw [norm_smul, Real.norm_of_nonneg (ht0 n).le]
        gcongr
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun n => 5 * C * jetStep r n) atTop (𝓝 0) := by
      simpa using htlim.const_mul (5 * C)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [hev] with n hn
    have hp := ht0 n
    have h2 := hbd _ hp (by linarith)
    have h3 := hbd (2 * jetStep r n) (by linarith) hn
    have h4 : (jetStep r n)⁻¹ • (spinAt Ψ ((2 * jetStep r n) • axis m)
        - spinAt Ψ (jetStep r n • axis m)) - h.spinOne m
        = (jetStep r n)⁻¹ • ((spinAt Ψ ((2 * jetStep r n) • axis m) - h.spinZero
            - (2 * jetStep r n) • h.spinOne m)
          - (spinAt Ψ (jetStep r n • axis m) - h.spinZero - jetStep r n • h.spinOne m)) := by
      have h5 : h.spinOne m = (jetStep r n)⁻¹ • jetStep r n • h.spinOne m := by
        rw [smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
      conv_lhs => rw [h5]
      rw [← smul_sub]
      congr 1
      module
    rw [h4, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le]
    calc (jetStep r n)⁻¹ * ‖_‖ ≤ (jetStep r n)⁻¹ * (C * (2 * jetStep r n) ^ 2 + C * jetStep r n ^ 2) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h3 h2)) (inv_pos.mpr hp).le
      _ = 5 * C * jetStep r n := by
        field_simp
        ring

omit [CompleteSpace H] in
theorem pairVec_wedge_quotient (q : ℝ) (x y : H) :
    pairVec x (q • (y - x)) - pairVec (q • (y - x)) x = q • (pairVec x y - pairVec y x) := by
  rw [pairVec_smul_right, pairVec_smul_left, pairVec_sub_right, pairVec_sub_left, ← smul_sub]
  congr 1
  abel

/-- The matrix elements between the antisymmetric products of two close spins are of second order. -/
theorem tendsto_wedge_quotient (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {r : ℝ} (hr : 0 < r) (m : Fin 3)
    (T : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H))
    (ξ : UniformSpace.Completion (H ⊗[ℝ] H))
    (h0 : ⟪ξ, T (pairVec (h.spinOne m) h.spinZero - pairVec h.spinZero (h.spinOne m))⟫_ℝ = 0) :
    Tendsto (fun n => (jetStep r n)⁻¹ *
      (⟪ξ, T (pairVec (spinAt Ψ (jetStep r n • axis m)) (spinAt Ψ ((2 * jetStep r n) • axis m)))⟫_ℝ
        - ⟪ξ, T (pairVec (spinAt Ψ ((2 * jetStep r n) • axis m))
          (spinAt Ψ (jetStep r n • axis m)))⟫_ℝ)) atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := h.tendsto_spin_quotient hr m
  have h3 := (tendsto_inner_pairVec T ξ h1 h2).sub (tendsto_inner_pairVec T ξ h2 h1)
  rw [map_sub, inner_sub_right] at h0
  rw [show ⟪ξ, T (pairVec h.spinZero (h.spinOne m))⟫_ℝ - ⟪ξ, T (pairVec (h.spinOne m) h.spinZero)⟫_ℝ
    = 0 by linarith] at h3
  refine h3.congr fun n => ?_
  rw [← inner_sub_right, ← map_sub, pairVec_wedge_quotient, map_smul, real_inner_smul_right, map_sub,
    inner_sub_right]

/-! ### The identity for the derivative in the last point -/

omit [CompleteSpace H] in
theorem norm_bounds_of_radius {y : Space} {ρ : ℝ} (hρ : 0 < ρ)
    (hy : Metric.closedBall y ρ ⊆ {x | x ≠ 0 ∧ ‖x‖ < 1}) : ρ ≤ ‖y‖ ∧ ‖y‖ ≤ 1 - ρ := by
  have h1 : ρ ≤ ‖y‖ := by
    by_contra h2
    exact (hy (a := 0) (by rw [Metric.mem_closedBall, dist_zero_left]; exact (not_le.mp h2).le)).1 rfl
  refine ⟨h1, ?_⟩
  have h2 : 0 < ‖y‖ := hρ.trans_le h1
  have h3 := (hy (a := (1 + ρ / ‖y‖) • y) (by
    rw [Metric.mem_closedBall, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h2.ne'])).2
  rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul, div_mul_cancel₀ _ h2.ne'] at h3
  linarith

/-- The pairing of `u` with the points of `Y` and a last point `τ e`, all moved by `a`. -/
noncomputable def shiftedPairing (Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H) (u : H) {m : ℕ} (a e : Space) (τ : ℝ)
    (Y : Fin m → Space) : ℝ := ⟪u, pointVector Ψ fun i => addPoint Y (τ • e) i + a⟫_ℝ

/-- The derivative of the shifted pairing. -/
noncomputable def shiftedDeriv (Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H) (u : H) {m : ℕ} (a e : Space) (τ : ℝ)
    (Y : Fin m → Space) : ℝ :=
  fderiv ℝ (fun X : Fin (m + 1) → Space => ⟪u, pointVector Ψ X⟫_ℝ)
    (fun i => addPoint Y (τ • e) i + a) (addPoint 0 e)

omit [CompleteSpace H] in
theorem continuous_shift (m : ℕ) (a e : Space) : Continuous fun p : ℝ × (Fin m → Space) =>
    fun i => addPoint p.2 (p.1 • e) i + a := by
  have h1 : Continuous fun p : ℝ × (Fin m → Space) => addPoint p.2 (p.1 • e) :=
    (continuous_addPoint m).comp (continuous_snd.prodMk (continuous_fst.smul continuous_const))
  exact continuous_pi fun i => ((continuous_apply i).comp h1).add continuous_const

theorem continuousOn_shiftedPairing (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (u : H) {m : ℕ} (a e : Space) :
    ContinuousOn (fun p : ℝ × (Fin m → Space) => shiftedPairing Ψ u a e p.1 p.2)
      {p | (fun i => addPoint p.2 (p.1 • e) i + a) ∈ pointSet (m + 1)} :=
  (continuousOn_inner_pointVector h.inputs h.correlations h.maps h.one u (m + 1)).comp
    (continuous_shift m a e).continuousOn fun _ hp => hp

theorem continuousOn_shiftedDeriv (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (u : H) {m : ℕ} (a e : Space) :
    ContinuousOn (fun p : ℝ × (Fin m → Space) => shiftedDeriv Ψ u a e p.1 p.2)
      {p | (fun i => addPoint p.2 (p.1 • e) i + a) ∈ pointSet (m + 1)} := by
  have h1 : ContinuousOn (fderiv ℝ fun X : Fin (m + 1) → Space => ⟪u, pointVector Ψ X⟫_ℝ)
      (pointSet (m + 1)) := fun X hX =>
    ((contDiffAt_inner_pointVector h.inputs h.correlations h.maps h.one u hX).fderiv_right (m := 0)
      (by simp)).continuousAt.continuousWithinAt
  exact (h1.comp (continuous_shift m a e).continuousOn fun _ hp => hp).clm_apply continuousOn_const

theorem hasDerivAt_shiftedPairing (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (u : H) {m : ℕ} (a e : Space) (τ : ℝ)
    (Y : Fin m → Space) (hY : (fun i => addPoint Y (τ • e) i + a) ∈ pointSet (m + 1)) :
    HasDerivAt (fun τ => shiftedPairing Ψ u a e τ Y) (shiftedDeriv Ψ u a e τ Y) τ := by
  have h1 := ((contDiffAt_inner_pointVector h.inputs h.correlations h.maps h.one u hY).differentiableAt
    (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun τ : ℝ => fun i => addPoint Y (τ • e) i + a) (addPoint 0 e) τ := by
    refine hasDerivAt_pi.mpr fun i => HasDerivAt.add_const _ ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [addPoint, Fin.append_left]
      exact hasDerivAt_const τ (Y i)
    · simp only [addPoint, Fin.append_right]
      have h3 := (hasDerivAt_id τ).smul_const e
      rwa [one_smul] at h3
  exact h1.comp_hasDerivAt τ h2

/-- The identity `W ∂F = F ∂W` for the derivative in a last point at the origin, after a translation, for a
vector `u` about the origin and a vector `w` about `a` that give the same values: `⟪w, X⟫ = ⟪u, X + a⟫`. -/
theorem wronskian_two (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {v w u : H} {C : ℝ}
    (hve : IsSpinEven vec v) (hv : IsProperRotationInvariant vec v) (hC : HasPairCoupling Δ vec E v C)
    (hC0 : C ≠ 0) (horth : OverlapOrthogonal Δ vec Ψ₂ Q v w) {M : ℕ}
    {Y₀ : Fin (2 * M + 1) → Space} (hY₀ : Y₀ ∈ pointSet (2 * M + 1)) {a : Space}
    (hwu : ∀ X : Fin (2 * M + 1 + 1) → Space, X ∈ pointSet (2 * M + 1 + 1) →
      (fun i => X i + a) ∈ pointSet (2 * M + 1 + 1) →
        ⟪w, pointVector Ψ X⟫_ℝ = ⟪u, pointVector Ψ fun i => X i + a⟫_ℝ)
    (hX : (fun i => addPoint Y₀ 0 i + a) ∈ pointSet (2 * M + 1 + 1)) (m : Fin 3) :
    shiftedPairing Ψ u a (axis m) 0 Y₀ * shiftedDeriv Ψ (Ψ 1) a (axis m) 0 Y₀
      = shiftedDeriv Ψ u a (axis m) 0 Y₀ * shiftedPairing Ψ (Ψ 1) a (axis m) 0 Y₀ := by
  classical
  set e := axis m with he
  obtain ⟨ρ₀, hρ₀, hρU, hρd⟩ := exists_pointRadius hY₀
  have hyb : ∀ j, ρ₀ ≤ ‖Y₀ j‖ ∧ ‖Y₀ j‖ ≤ 1 - ρ₀ := fun j => norm_bounds_of_radius hρ₀ (hρU j)
  have hρ1 : ρ₀ ≤ 1 / 2 := by linarith [(hyb 0).1, (hyb 0).2]
  -- a neighbourhood on which the shifted lists consist of distinct points of the ball
  let G : Set (ℝ × (Fin (2 * M + 1) → Space)) :=
    {p | (fun i => addPoint p.2 (p.1 • e) i + a) ∈ pointSet (2 * M + 1 + 1)}
  have hG : IsOpen G := (isOpen_pointSet _).preimage (continuous_shift _ a e)
  have hG0 : ((0 : ℝ), Y₀) ∈ G := by
    change (fun i => addPoint Y₀ ((0 : ℝ) • e) i + a) ∈ pointSet (2 * M + 1 + 1)
    rwa [zero_smul]
  obtain ⟨η, hη, hηG⟩ := Metric.isOpen_iff.mp hG _ hG0
  set t := ρ₀ / 4 with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by linarith
  set r := min (ρ₀ / 800) (η / 2) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hrρ : 800 * r ≤ ρ₀ := by linarith [min_le_left (ρ₀ / 800) (η / 2)]
  have hrη : r < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  set δ := min (η / 4) (1 / 4) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδη : 2 * δ < η := by linarith [min_le_left (η / 4) (1 / 4 : ℝ)]
  have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
  let B : Set (Fin (2 * M + 1) → Space) := {Y | ∀ j, Y j ∈ Metric.closedBall (Y₀ j) r}
  have hBG : ∀ Y ∈ B, ∀ τ : ℝ, |τ| ≤ 2 * δ → (τ, Y) ∈ G := fun Y hY τ hτ => hηG (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, (dist_pi_lt_iff hη).mpr fun j => (Metric.mem_closedBall.mp (hY j)).trans_lt hrη⟩
    rw [dist_zero_right, Real.norm_eq_abs]
    exact hτ.trans_lt hδη)
  let a₁ := ρ₀ / 2
  let b₁ := 1 - ρ₀ / 2
  have hball : ∀ j, Metric.closedBall (Y₀ j) (2 * r) ⊆ closedShell a₁ b₁ := fun j z hz => by
    have h2 := norm_of_mem_closedBall hz
    exact ⟨by simp only [a₁]; linarith [(hyb j).1, h2.1], by simp only [b₁]; linarith [(hyb j).2, h2.2]⟩
  have hd2 : ∀ i j, i ≠ j →
      Disjoint (Metric.closedBall (Y₀ i) (2 * r)) (Metric.closedBall (Y₀ j) (2 * r)) := fun i j hij =>
    (hρd i j hij).mono (Metric.closedBall_subset_closedBall (by linarith))
      (Metric.closedBall_subset_closedBall (by linarith))
  have hta : t < a₁ := by simp only [a₁]; linarith
  have hab : a₁ ≤ b₁ := by simp only [a₁, b₁]; linarith
  have hb : b₁ < 1 := by simp only [b₁]; linarith
  -- the density of the derivative
  let Λ : (Fin (2 * M + 1) → Space) → ℝ := fun Y =>
    shiftedPairing Ψ u a e 0 Y * shiftedDeriv Ψ (Ψ 1) a e 0 Y
      - shiftedDeriv Ψ u a e 0 Y * shiftedPairing Ψ (Ψ 1) a e 0 Y
  have hinvΩ : ∀ X : Fin (2 * M + 1 + 1) → Space, X ∈ pointSet (2 * M + 1 + 1) →
      (fun i => X i + a) ∈ pointSet (2 * M + 1 + 1) →
        ⟪Ψ 1, pointVector Ψ X⟫_ℝ = ⟪Ψ 1, pointVector Ψ fun i => X i + a⟫_ℝ := fun X h1 h2 =>
    (h.translationInvariant_vacuum _ a X h1 h2).symm
  -- the integral against every test in small balls vanishes
  have hkey : ∀ β : Fin (2 * M + 1) → OffTest,
      (∀ j, tsupport ((β j).1 : Space → ℝ) ⊆ Metric.ball (Y₀ j) r) →
        ∫ Y : Fin (2 * M + 1) → Space, (∏ j, (β j).1 (Y j)) * Λ Y = 0 := by
    intro β hβ
    obtain ⟨T, hT⟩ := h.exists_outerOp hρ₀ hyb hρd hr0 hrρ hβ (Nat.succ_pos _)
    have hlead := h.inner_outer_leading hve hv hC hC0 horth hρ₀ hyb hρd hr0 hrρ hβ hT m
    have hbox : supportBox β ⊆ B := fun Y hY j =>
      Metric.ball_subset_closedBall (hβ j (hY j (mem_univ j)))
    have hboxs : supportBox β ⊆ shellSet t (2 * M + 1) := fun Y hY => by
      have h1 : ∀ j, Y j ∈ Metric.closedBall (Y₀ j) (2 * r) := fun j =>
        Metric.closedBall_subset_closedBall (by linarith) (hbox hY j)
      refine ⟨fun i j hij => ?_, fun j => ⟨hta.trans_le (hball j (h1 j)).1,
        (hball j (h1 j)).2.trans_lt hb⟩⟩
      by_contra hne
      exact Set.disjoint_left.mp (hd2 i j hne) (h1 i) (hij ▸ h1 j)
    let A : H → ℝ → (Fin (2 * M + 1) → Space) → ℝ := fun x τ Y => shiftedPairing Ψ x a e τ Y
    let D : H → ℝ → (Fin (2 * M + 1) → Space) → ℝ := fun x τ Y => shiftedDeriv Ψ x a e τ Y
    let F : ℝ → (Fin (2 * M + 1) → Space) → ℝ := fun τ Y => (∏ j, (β j).1 (Y j))
      * (A u τ Y * A (Ψ 1) (2 * τ) Y - A u (2 * τ) Y * A (Ψ 1) τ Y)
    let F' : ℝ → (Fin (2 * M + 1) → Space) → ℝ := fun τ Y => (∏ j, (β j).1 (Y j))
      * ((D u τ Y * A (Ψ 1) (2 * τ) Y + A u τ Y * (2 * D (Ψ 1) (2 * τ) Y))
        - (2 * D u (2 * τ) Y * A (Ψ 1) τ Y + A u (2 * τ) Y * D (Ψ 1) τ Y))
    have hrange1 : ∀ p ∈ Metric.closedBall (0 : ℝ) δ ×ˢ supportBox β, (p.1, p.2) ∈ G := fun p hp => by
      refine hBG _ (hbox hp.2) _ ?_
      have h1 := hp.1
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
      linarith
    have hrange2 : ∀ p ∈ Metric.closedBall (0 : ℝ) δ ×ˢ supportBox β, (2 * p.1, p.2) ∈ G :=
      fun p hp => by
        refine hBG _ (hbox hp.2) _ ?_
        have h1 := hp.1
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
        rw [abs_mul, abs_two]
        linarith
    have hAc1 : ∀ u, ContinuousOn (fun p : ℝ × (Fin (2 * M + 1) → Space) => A u p.1 p.2)
        (Metric.closedBall 0 δ ×ˢ supportBox β) := fun u =>
      (h.continuousOn_shiftedPairing u a e).mono hrange1
    have hAc2 : ∀ u, ContinuousOn (fun p : ℝ × (Fin (2 * M + 1) → Space) => A u (2 * p.1) p.2)
        (Metric.closedBall 0 δ ×ˢ supportBox β) := fun u =>
      ContinuousOn.comp (h.continuousOn_shiftedPairing u a e)
        (f := fun p : ℝ × (Fin (2 * M + 1) → Space) => (2 * p.1, p.2))
        ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn hrange2
    have hDc1 : ∀ u, ContinuousOn (fun p : ℝ × (Fin (2 * M + 1) → Space) => D u p.1 p.2)
        (Metric.closedBall 0 δ ×ˢ supportBox β) := fun u =>
      (h.continuousOn_shiftedDeriv u a e).mono hrange1
    have hDc2 : ∀ u, ContinuousOn (fun p : ℝ × (Fin (2 * M + 1) → Space) => D u (2 * p.1) p.2)
        (Metric.closedBall 0 δ ×ˢ supportBox β) := fun u =>
      ContinuousOn.comp (h.continuousOn_shiftedDeriv u a e)
        (f := fun p : ℝ × (Fin (2 * M + 1) → Space) => (2 * p.1, p.2))
        ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn hrange2
    have hpc : ContinuousOn (fun p : ℝ × (Fin (2 * M + 1) → Space) => ∏ j, (β j).1 (p.2 j))
        (Metric.closedBall 0 δ ×ˢ supportBox β) :=
      ((continuous_prod_test β).comp continuous_snd).continuousOn
    have hder := hasDerivAt_integral_compact (μ := (volume : Measure (Fin (2 * M + 1) → Space)))
      (isCompact_supportBox β) (F := F) (F' := F') hδ0
      (hpc.mul (((hAc1 u).mul (hAc2 (Ψ 1))).sub ((hAc2 u).mul (hAc1 (Ψ 1)))))
      (hpc.mul ((((hDc1 u).mul (hAc2 (Ψ 1))).add ((hAc1 u).mul (continuousOn_const.mul (hDc2 (Ψ 1))))).sub
        (((continuousOn_const.mul (hDc2 u)).mul (hAc1 (Ψ 1))).add ((hAc2 u).mul (hDc1 (Ψ 1))))))
      (fun τ _ Y hY => by simp only [F, prod_eq_zero_of_notMem hY, zero_mul])
      (fun τ _ Y hY => by simp only [F', prod_eq_zero_of_notMem hY, zero_mul])
      fun τ hτ Y hY => by
        have e1 : (τ, Y) ∈ G := hBG Y (hbox hY) τ (by linarith)
        have e2 : (2 * τ, Y) ∈ G := hBG Y (hbox hY) (2 * τ) (by rw [abs_mul, abs_two]; linarith)
        have h1 : ∀ u, HasDerivAt (fun τ => A u τ Y) (D u τ Y) τ := fun u =>
          h.hasDerivAt_shiftedPairing u a e τ Y e1
        have h2 : ∀ u, HasDerivAt (fun τ => A u (2 * τ) Y) (2 * D u (2 * τ) Y) τ := fun u => by
          have h3 := h.hasDerivAt_shiftedPairing u a e (2 * τ) Y e2
          have h4 : HasDerivAt (fun τ : ℝ => 2 * τ) 2 τ := by
            have h5 := (hasDerivAt_id τ).const_mul 2
            rwa [mul_one] at h5
          have h5 := HasDerivAt.scomp (h := fun τ : ℝ => 2 * τ) τ h3 h4
          rwa [smul_eq_mul] at h5
        exact (((h1 u).mul (h2 (Ψ 1))).sub ((h2 u).mul (h1 (Ψ 1)))).const_mul _
    have hF0 : ∫ Y, F 0 Y = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun Y => ?_)
      simp only [F, mul_zero, sub_self, Pi.zero_apply]
    have hF'0 : ∫ Y, F' 0 Y = ∫ Y : Fin (2 * M + 1) → Space, (∏ j, (β j).1 (Y j)) * Λ Y := by
      refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
      simp only [F', Λ, A, D, mul_zero]
      ring
    -- the values of the integral are matrix elements
    have hτ0 := jetStep_pos hδ0
    have hstep : ∀ n, 2 * jetStep δ n ≤ δ := two_mul_jetStep_le hδ0
    have hpts : ∀ n, (jetStep δ n)⁻¹ *
        (⟪wedgeVacuum vec w, T (pairVec (spinAt Ψ (jetStep δ n • e))
            (spinAt Ψ ((2 * jetStep δ n) • e)))⟫_ℝ
          - ⟪wedgeVacuum vec w, T (pairVec (spinAt Ψ ((2 * jetStep δ n) • e))
            (spinAt Ψ (jetStep δ n • e)))⟫_ℝ)
        = 2 * (t ^ Δ * t ^ Δ) * t * ((t * jetStep δ n)⁻¹ * ∫ Y, F (t * jetStep δ n) Y) := fun n => by
      have hq := hτ0 n
      have hq2 := hstep n
      set q := jetStep δ n with hqdef
      have hn1 : ‖q • e‖ = q := by rw [norm_smul, he, norm_axis, mul_one, Real.norm_of_nonneg hq.le]
      have hn2 : ‖(2 * q) • e‖ = 2 * q := by
        rw [norm_smul, he, norm_axis, mul_one, Real.norm_of_nonneg (by linarith)]
      have hz1 : q • e ≠ 0 := smul_ne_zero hq.ne' (axis_ne_zero m)
      have hz2 : (2 * q) • e ≠ 0 := smul_ne_zero (by linarith) (axis_ne_zero m)
      have hform := fun (z z' : Space) (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) (hz0' : z' ≠ 0) (hz1' : ‖z'‖ < 1)
        (x₁ x₂ : H) => h.inner_overlapOp_points ht0 hta hab hb hr0 hd2 hball hβ hT hz0 hz1 hz0' hz1' x₁ x₂
      let Same : H → H → Prop := fun x x' => ∀ X : Fin (2 * M + 1 + 1) → Space, X ∈ pointSet (2 * M + 1 + 1) →
        (fun i => X i + a) ∈ pointSet (2 * M + 1 + 1) →
          ⟪x, pointVector Ψ X⟫_ℝ = ⟪x', pointVector Ψ fun i => X i + a⟫_ℝ
      have hshift : ∀ (x x' : H), Same x x' → ∀ τ : ℝ, 0 < τ → τ ≤ 2 * q → ∀ Y,
          Y ∈ supportBox β → ⟪x, pointVector Ψ (addPoint Y (t • τ • e))⟫_ℝ = A x' (t * τ) Y := by
        intro x x' hu τ hτ hτ2 Y hY
        have h1 : addPoint Y ((t * τ) • e) ∈ pointSet (2 * M + 1 + 1) := by
          refine addPoint_mem ht0 ht1 (hboxs hY) (smul_ne_zero (by positivity) (axis_ne_zero m)) ?_
          rw [norm_smul, he, norm_axis, mul_one, Real.norm_of_nonneg (by positivity)]
          nlinarith
        have h2 : (t * τ, Y) ∈ G := hBG Y (hbox hY) _ (by
          rw [abs_of_pos (by positivity)]
          nlinarith)
        rw [smul_smul]
        exact hu _ h1 h2
      have hcongr : ∀ (x x' y y' : H), Same x x' → Same y y' →
          ∀ τ τ' : ℝ, 0 < τ → τ ≤ 2 * q → 0 < τ' → τ' ≤ 2 * q →
            ∫ Y : Fin (2 * M + 1) → Space, (∏ j, (β j).1 (Y j))
              * (⟪x, pointVector Ψ (addPoint Y (t • τ • e))⟫_ℝ
                * ⟪y, pointVector Ψ (addPoint Y (t • τ' • e))⟫_ℝ)
            = ∫ Y : Fin (2 * M + 1) → Space, (∏ j, (β j).1 (Y j))
              * (A x' (t * τ) Y * A y' (t * τ') Y) := by
        intro x x' y y' hu hu' τ τ' hτ hτ2 hτ' hτ2'
        refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
        by_cases hY : Y ∈ supportBox β
        · simp only [hshift x x' hu τ hτ hτ2 Y hY, hshift y y' hu' τ' hτ' hτ2' Y hY]
        · simp only [prod_eq_zero_of_notMem hY, zero_mul]
      have hAint : ∀ (u u' : H) (τ τ' : ℝ), |τ| ≤ 2 * δ → |τ'| ≤ 2 * δ →
          Integrable fun Y : Fin (2 * M + 1) → Space => (∏ j, (β j).1 (Y j)) * (A u τ Y * A u' τ' Y) := by
        intro u u' τ τ' hτ hτ'
        let V : Set (Fin (2 * M + 1) → Space) := {Y | (τ, Y) ∈ G} ∩ {Y | (τ', Y) ∈ G}
        have hV : IsOpen V := (hG.preimage (continuous_const.prodMk continuous_id)).inter
          (hG.preimage (continuous_const.prodMk continuous_id))
        have hcA : ∀ (u : H) (τ : ℝ), ContinuousOn (fun Y => A u τ Y)
            {Y : Fin (2 * M + 1) → Space | (τ, Y) ∈ G} := fun u τ =>
          ContinuousOn.comp (h.continuousOn_shiftedPairing u a e)
            (f := fun Y : Fin (2 * M + 1) → Space => (τ, Y))
            (continuous_const.prodMk continuous_id).continuousOn fun Y hY => hY
        exact integrable_prod_smul hV (fun Y hY => ⟨hBG Y (hbox hY) τ hτ, hBG Y (hbox hY) τ' hτ'⟩)
          (((hcA u τ).mono inter_subset_left).mul ((hcA u' τ').mono inter_subset_right))
      have hb1 : |t * q| ≤ 2 * δ := by rw [abs_of_pos (by positivity)]; nlinarith
      have hb2 : |t * (2 * q)| ≤ 2 * δ := by rw [abs_of_pos (by positivity)]; nlinarith
      have hF : ∫ Y, F (t * q) Y
          = (∫ Y : Fin (2 * M + 1) → Space, (∏ j, (β j).1 (Y j)) * (A u (t * q) Y * A (Ψ 1) (t * (2 * q)) Y))
            - ∫ Y : Fin (2 * M + 1) → Space, (∏ j, (β j).1 (Y j))
              * (A u (t * (2 * q)) Y * A (Ψ 1) (t * q) Y) := by
        rw [← integral_sub (hAint u (Ψ 1) _ _ hb1 hb2) (hAint u (Ψ 1) _ _ hb2 hb1)]
        refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
        simp only [F, show 2 * (t * q) = t * (2 * q) by ring]
        ring
      have hcomm : ∀ τ τ' : ℝ, ∫ Y : Fin (2 * M + 1) → Space, (∏ j, (β j).1 (Y j))
          * (A (Ψ 1) τ Y * A u τ' Y) = ∫ Y : Fin (2 * M + 1) → Space, (∏ j, (β j).1 (Y j))
            * (A u τ' Y * A (Ψ 1) τ Y) := fun τ τ' =>
        integral_congr_ae (Eventually.of_forall fun Y => by
          change _ * (_ * _) = _ * (_ * _)
          ring)
      have hl1 : ‖q • e‖ < 1 := by rw [hn1]; linarith
      have hl2 : ‖(2 * q) • e‖ < 1 := by rw [hn2]; linarith
      rw [h.wedgeVacuum_eq, inner_sub_left, inner_sub_left, hform _ _ hz1 hl1 hz2 hl2,
        hform _ _ hz1 hl1 hz2 hl2, hform _ _ hz2 hl2 hz1 hl1, hform _ _ hz2 hl2 hz1 hl1,
        hcongr w u (Ψ 1) (Ψ 1) hwu hinvΩ q (2 * q) hq (by linarith) (by linarith) le_rfl,
        hcongr (Ψ 1) (Ψ 1) w u hinvΩ hwu q (2 * q) hq (by linarith) (by linarith) le_rfl,
        hcongr w u (Ψ 1) (Ψ 1) hwu hinvΩ (2 * q) q (by linarith) le_rfl hq (by linarith),
        hcongr (Ψ 1) (Ψ 1) w u hinvΩ hwu (2 * q) q (by linarith) le_rfl hq (by linarith), hcomm, hcomm, hF]
      field_simp
      ring
    -- the limit
    have hlim1 := h.tendsto_wedge_quotient hδ0 m T (wedgeVacuum vec w) hlead
    have hlim2 : Tendsto (fun n => 2 * (t ^ Δ * t ^ Δ) * t *
        ((t * jetStep δ n)⁻¹ * ∫ Y, F (t * jetStep δ n) Y)) atTop
        (𝓝 (2 * (t ^ Δ * t ^ Δ) * t * ∫ Y, F' 0 Y)) := by
      refine Tendsto.const_mul _ ?_
      have h1 : Tendsto (fun n => t * jetStep δ n) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
        · have h2 := (tendsto_jetStep δ).const_mul t
          rwa [mul_zero] at h2
        · exact mul_ne_zero ht0.ne' (hτ0 n).ne'
      refine ((hasDerivAt_iff_tendsto_slope_zero.mp hder).comp h1).congr fun n => ?_
      rw [Function.comp_apply, zero_add, hF0, sub_zero, smul_eq_mul]
    have h1 := tendsto_nhds_unique (hlim1.congr hpts) hlim2
    have h2 : 2 * (t ^ Δ * t ^ Δ) * t ≠ 0 := by
      have := Real.rpow_pos_of_pos ht0 Δ
      positivity
    rw [← hF'0]
    exact (mul_eq_zero.mp h1.symm).resolve_left h2
  -- localization
  have hV : IsOpen {Y : Fin (2 * M + 1) → Space | ((0 : ℝ), Y) ∈ G} :=
    hG.preimage (continuous_const.prodMk continuous_id)
  have hcont0 : ∀ u : H, ContinuousOn (fun Y : Fin (2 * M + 1) → Space => shiftedPairing Ψ u a e 0 Y)
      {Y | ((0 : ℝ), Y) ∈ G} := fun u => ContinuousOn.comp (h.continuousOn_shiftedPairing u a e)
        (f := fun Y : Fin (2 * M + 1) → Space => ((0 : ℝ), Y))
        (continuous_const.prodMk continuous_id).continuousOn fun Y hY => hY
  have hcont1 : ∀ u : H, ContinuousOn (fun Y : Fin (2 * M + 1) → Space => shiftedDeriv Ψ u a e 0 Y)
      {Y | ((0 : ℝ), Y) ∈ G} := fun u => ContinuousOn.comp (h.continuousOn_shiftedDeriv u a e)
        (f := fun Y : Fin (2 * M + 1) → Space => ((0 : ℝ), Y))
        (continuous_const.prodMk continuous_id).continuousOn fun Y hY => hY
  have hΛ : ContinuousOn Λ {Y | ((0 : ℝ), Y) ∈ G} :=
    ((hcont0 u).mul (hcont1 (Ψ 1))).sub ((hcont1 u).mul (hcont0 (Ψ 1)))
  have hconc := concentrates_pointBumps hY₀
  have hsmall : ∀ᶠ n in atTop, ∀ j, tsupport ((pointBumps Y₀ n j).1 : Space → ℝ)
      ⊆ Metric.ball (Y₀ j) r := (hconc.supp (r / 2) (by positivity)).mono fun n hn j =>
    (hn j).trans (Metric.closedBall_subset_ball (half_lt_self hr0))
  have hlim := hconc.tendsto_integral (Γ := Λ) (hΛ.continuousAt (hV.mem_nhds hG0))
    (hsmall.mono fun n hn => integrable_prod_smul hV (fun Y hY => hBG Y (fun j =>
      Metric.ball_subset_closedBall (hn j (hY j (mem_univ j)))) 0 (by rw [abs_zero]; linarith)) hΛ)
  rw [Finset.prod_const_one, one_mul] at hlim
  have hzero : Λ Y₀ = 0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (by
    filter_upwards [hsmall] with n hn
    exact (hkey _ hn).symm))
  exact sub_eq_zero.mp hzero

/-- The identity `W ∂F = F ∂W` for the derivative in a last point at the origin, after a translation. -/
theorem wronskian_origin (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {v w : H} {C : ℝ}
    (hve : IsSpinEven vec v) (hv : IsProperRotationInvariant vec v) (hC : HasPairCoupling Δ vec E v C)
    (hC0 : C ≠ 0) (hwp : IsPrimary vec w) (horth : OverlapOrthogonal Δ vec Ψ₂ Q v w) {M : ℕ}
    {Y₀ : Fin (2 * M + 1) → Space} (hY₀ : Y₀ ∈ pointSet (2 * M + 1)) {a : Space}
    (hX : (fun i => addPoint Y₀ 0 i + a) ∈ pointSet (2 * M + 1 + 1)) (m : Fin 3) :
    shiftedPairing Ψ w a (axis m) 0 Y₀ * shiftedDeriv Ψ (Ψ 1) a (axis m) 0 Y₀
      = shiftedDeriv Ψ w a (axis m) 0 Y₀ * shiftedPairing Ψ (Ψ 1) a (axis m) 0 Y₀ :=
  h.wronskian_two hve hv hC hC0 horth hY₀
    (fun X h1 h2 => (h.translationInvariant_of_primary hwp _ a X h1 h2).symm) hX m

end RadialSetup

end Setup

end IsingMag
