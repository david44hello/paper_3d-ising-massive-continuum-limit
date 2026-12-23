-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.LeadingOrthogonality
public import IsingMag.Radial.PointPositive

/-!
# Overlaps between single spins at points

The matrix elements of a product of overlaps between products of single spins at points, and the
transformation of the pairings with points under translations and scalings.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

theorem tendsto_inner_clm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : F →L[ℝ] F)
    (ξ : F) {f : ℕ → F} {x : F} (hf : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun n => ⟪ξ, T (f n)⟫_ℝ) atTop (𝓝 ⟪ξ, T x⟫_ℝ) :=
  tendsto_const_nhds.inner ((T.continuous.tendsto x).comp hf)

theorem tendsto_bilinear {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {f : ℕ → E} {g : ℕ → F} {x : E} {y : F} (hf : Tendsto f atTop (𝓝 x))
    (hg : Tendsto g atTop (𝓝 y)) : Tendsto (fun n => B (f n) (g n)) atTop (𝓝 (B x y)) :=
  (B.continuous₂.tendsto (x, y)).comp (hf.prodMk_nhds hg)

theorem tendsto_pairVec {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g : ℕ → H}
    {x y : H} (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) :
    Tendsto (fun n => pairVec (f n) (g n)) atTop (𝓝 (pairVec x y)) := tendsto_bilinear pairVecL hf hg

section Setup

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

namespace RadialSetup

/-- The list `Y` with the point `z` added at the end. -/
def addPoint {m : ℕ} (Y : Fin m → Space) (z : Space) : Fin (m + 1) → Space :=
  Fin.append Y fun _ : Fin 1 => z

omit [CompleteSpace H] in
theorem continuous_addPoint (m : ℕ) :
    Continuous fun p : (Fin m → Space) × Space => addPoint p.1 p.2 :=
  (continuous_append m 1).comp (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd))

omit [CompleteSpace H] in
theorem addPoint_mem {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {m : ℕ} {Y : Fin m → Space}
    (hY : Y ∈ shellSet t m) {z : Space} (hz0 : z ≠ 0) (hz : ‖z‖ < t) : addPoint Y z ∈ pointSet (m + 1) := by
  refine ⟨?_, fun i => ?_⟩
  · rw [addPoint, Fin.append_injective_iff]
    exact ⟨hY.1, fun i j _ => Subsingleton.elim i j, fun i _ hij =>
      absurd (hY.2 i).1 (not_lt.mpr (hij ▸ hz.le))⟩
  · rw [addPoint]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact ⟨norm_pos_iff.mp (ht.trans (hY.2 i).1), (hY.2 i).2⟩
    · rw [Fin.append_right]
      exact ⟨hz0, hz.trans_le ht1⟩

/-- The pairings with spins at the points of `Y` and a smeared spin that concentrates at `z`. -/
theorem tendsto_mixed_bumps (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {m : ℕ}
    {z : Space} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) (u : H) {K : Set (Fin m → Space)} (hK : IsCompact K)
    (hKs : K ⊆ shellSet t m) :
    (∀ Y ∈ K, Tendsto (fun n => ⟪u, mixedVec Δ Ψ t (pointBumps (fun _ : Fin 1 => z) n) Y⟫_ℝ) atTop
      (𝓝 (t ^ Δ * ⟪u, pointVector Ψ (addPoint Y (t • z))⟫_ℝ))) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ Y ∈ K,
      |⟪u, mixedVec Δ Ψ t (pointBumps (fun _ : Fin 1 => z) n) Y⟫_ℝ| ≤ B := by
  have hX := const_mem_pointSet hz0 hz1
  have hconc := concentrates_pointBumps hX
  have hsc := hconc.scale h.maps ht
  have hdis : ∀ᶠ n in atTop, IsDisjointList (pointBumps (fun _ : Fin 1 => z) n) :=
    (hconc.eventually_subset isOpen_puncturedBall hX.2).mono fun n hn =>
      ⟨fun i => (hn i).trans fun x hx => hx.2, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  have hcu := continuousOn_inner_pointVector h.inputs h.correlations h.maps h.one u (m + 1)
  have htz : ‖t • z‖ < t := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_lt_of_lt_one_right ht hz1
  have htz0 : t • z ≠ 0 := smul_ne_zero ht.ne' hz0
  constructor
  · intro Y hY
    have hYs := hKs hY
    have hmem := addPoint_mem ht ht1 hYs htz0 htz
    let U : Set (Fin 1 → Space) := (fun A => Fin.append Y A) ⁻¹' pointSet (m + 1)
    have hca : Continuous fun A : Fin 1 → Space => Fin.append Y A :=
      (continuous_append m 1).comp (continuous_const.prodMk continuous_id)
    have hU : IsOpen U := (isOpen_pointSet _).preimage hca
    have hcU : ContinuousOn (fun A : Fin 1 → Space => ⟪u, pointVector Ψ (Fin.append Y A)⟫_ℝ) U :=
      hcu.comp hca.continuousOn fun A hA => hA
    have h1 := hsc.tendsto_integral (Γ := fun A => ⟪u, pointVector Ψ (Fin.append Y A)⟫_ℝ)
      (hcU.continuousAt (hU.mem_nhds hmem))
      (hdis.mono fun n hn => integrable_prod_smul hU
        (fun A hA => h.append_mem_pointSet ht ht1 hn hYs hA) hcU)
    rw [Fin.prod_univ_one, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [hdis] with n hn
    exact (h.inner_mixedVec ht ht1 hn hYs u).symm
  · have hopen : IsOpen {x : Space | x ≠ 0 ∧ ‖x‖ < t} :=
      isOpen_compl_singleton.inter (isOpen_lt continuous_norm continuous_const)
    obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hopen.mem_nhds ⟨htz0, htz⟩)
    let D : Set (Fin 1 → Space) := Set.pi univ fun _ => Metric.closedBall (t • z) ε
    have hD : IsCompact D := isCompact_univ_pi fun _ => isCompact_closedBall _ _
    have hcont : ContinuousOn (fun p : (Fin m → Space) × (Fin 1 → Space) =>
        ⟪u, pointVector Ψ (Fin.append p.1 p.2)⟫_ℝ) (K ×ˢ D) := by
      refine hcu.comp (continuous_append m 1).continuousOn fun p hp => ?_
      have h2 : p.2 = fun _ => p.2 0 := funext fun i => congrArg p.2 (Subsingleton.elim i 0)
      rw [h2]
      have h3 := hεU (hp.2 0 (mem_univ 0))
      exact addPoint_mem ht ht1 (hKs hp.1) h3.1 h3.2
    obtain ⟨B, hB⟩ := (hK.prod hD).exists_bound_of_continuousOn hcont
    refine ⟨|B| * (t ^ Δ + 1), by positivity, ?_⟩
    have hmass := (hsc.mass 0).eventually_le_const (show t ^ Δ * 1 < t ^ Δ + 1 by linarith)
    filter_upwards [hdis, hsc.nonneg, hsc.supp ε hε, hmass] with n h1 h2 h3 h4 Y hY
    rw [h.inner_mixedVec ht ht1 h1 (hKs hY)]
    have hint : Integrable fun A : Fin 1 → Space =>
        ∏ i, (scaleTest Δ t (pointBumps (fun _ : Fin 1 => z) n i)).1 (A i) :=
      Integrable.fintype_prod fun i => integrable_offTest _
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hint.mul_const |B|) (Eventually.of_forall fun A => ?_)).trans ?_
    · have h5 : 0 ≤ ∏ i, (scaleTest Δ t (pointBumps (fun _ : Fin 1 => z) n i)).1 (A i) :=
        Finset.prod_nonneg fun i _ => h2 i _
      rw [norm_mul, Real.norm_of_nonneg h5]
      by_cases hA : A ∈ D
      · exact mul_le_mul_of_nonneg_left ((hB (Y, A) ⟨hY, hA⟩).trans (le_abs_self B)) h5
      · have h6 : ∏ i, (scaleTest Δ t (pointBumps (fun _ : Fin 1 => z) n i)).1 (A i) = 0 :=
          prod_eq_zero_of_notMem (f := fun i => scaleTest Δ t (pointBumps (fun _ : Fin 1 => z) n i))
            fun hA' => hA fun i _ => h3 i (hA' i (mem_univ i))
        rw [h6, zero_mul, zero_mul]
    · rw [integral_mul_const, integral_fintype_prod_volume_eq_prod
        (fun i y => (scaleTest Δ t (pointBumps (fun _ : Fin 1 => z) n i)).1 y), Fin.prod_univ_one,
        mul_comm]
      exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)

omit [CompleteSpace H] in
theorem tendsto_inner_pairVec
    (T : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H))
    (ξ : UniformSpace.Completion (H ⊗[ℝ] H)) {f g : ℕ → H} {x y : H} (hf : Tendsto f atTop (𝓝 x))
    (hg : Tendsto g atTop (𝓝 y)) :
    Tendsto (fun n => ⟪ξ, T (pairVec (f n) (g n))⟫_ℝ) atTop (𝓝 ⟪ξ, T (pairVec x y)⟫_ℝ) :=
  tendsto_inner_clm T ξ (tendsto_pairVec hf hg)

set_option maxHeartbeats 400000 in
/-- The matrix elements of a product of overlaps between products of single spins at points. -/
theorem inner_overlapOp_points (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {t a b : ℝ} (ht : 0 < t) (hta : t < a)
    (hab : a ≤ b) (hb : b < 1) {m : ℕ} {x : Fin m → Space} {r : ℝ} (hr : 0 < r)
    (hd : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (x i) (2 * r)) (Metric.closedBall (x j) (2 * r)))
    (hx : ∀ j, Metric.closedBall (x j) (2 * r) ⊆ closedShell a b) {φ : Fin m → OffTest}
    (hφ : ∀ j, tsupport ((φ j).1 : Space → ℝ) ⊆ Metric.ball (x j) r)
    {T : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
    (hT : IsMeanOperator Δ Ψ₂ t (fun ω => ∏ j, Q (φ j) ω) T) {z z' : Space} (hz0 : z ≠ 0)
    (hz1 : ‖z‖ < 1) (hz0' : z' ≠ 0) (hz1' : ‖z'‖ < 1) (x₁ x₂ : H) :
    ⟪pairVec x₁ x₂, T (pairVec (spinAt Ψ z) (spinAt Ψ z'))⟫_ℝ
      = t ^ Δ * t ^ Δ * ∫ Y : Fin m → Space, (∏ j, (φ j).1 (Y j))
        * (⟪x₁, pointVector Ψ (addPoint Y (t • z))⟫_ℝ
          * ⟪x₂, pointVector Ψ (addPoint Y (t • z'))⟫_ℝ) := by
  have ht1 : t ≤ 1 := (hta.trans_le (hab.trans hb.le)).le
  have hbox : supportBox φ ⊆ shellSet t m := fun Y hY => by
    have h1 : ∀ j, Y j ∈ Metric.closedBall (x j) (2 * r) := fun j =>
      Metric.closedBall_subset_closedBall (by linarith)
        (Metric.ball_subset_closedBall (hφ j (hY j (mem_univ j))))
    refine ⟨fun i j hij => ?_, fun j => ⟨hta.trans_le (hx j (h1 j)).1, (hx j (h1 j)).2.trans_lt hb⟩⟩
    by_contra hne
    exact Set.disjoint_left.mp (hd i j hne) (h1 i) (hij ▸ h1 j)
  have hK := isCompact_supportBox φ
  have hX := const_mem_pointSet hz0 hz1
  have hX' := const_mem_pointSet hz0' hz1'
  have hdis : ∀ {y : Space}, (fun _ : Fin 1 => y) ∈ pointSet 1 → ∀ᶠ n in atTop,
      IsDisjointList (pointBumps (fun _ : Fin 1 => y) n) := fun {y} hy =>
    ((concentrates_pointBumps hy).eventually_subset isOpen_puncturedBall hy.2).mono fun n hn =>
      ⟨fun i => (hn i).trans fun x hx => hx.2, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨h1, B, hB0, hB⟩ := h.tendsto_mixed_bumps ht ht1 hz0 hz1 x₁ hK hbox
  obtain ⟨h1', B', hB0', hB'⟩ := h.tendsto_mixed_bumps ht ht1 hz0' hz1' x₂ hK hbox
  -- the left side
  have hleft : Tendsto (fun n => ⟪pairVec x₁ x₂,
      T (pairVec (Ψ (spinProduct (pointBumps (fun _ : Fin 1 => z) n)))
        (Ψ (spinProduct (pointBumps (fun _ : Fin 1 => z') n))))⟫_ℝ) atTop
      (𝓝 ⟪pairVec x₁ x₂, T (pairVec (spinAt Ψ z) (spinAt Ψ z'))⟫_ℝ) :=
    tendsto_inner_pairVec T _ (tendsto_pointBumps h.inputs h.correlations h.maps h.one hX)
      (tendsto_pointBumps h.inputs h.correlations h.maps h.one hX')
  refine tendsto_nhds_unique hleft ?_
  have hright : Tendsto (fun n => ∫ Y : Fin m → Space, (∏ j, (φ j).1 (Y j))
      * (⟪x₁, mixedVec Δ Ψ t (pointBumps (fun _ : Fin 1 => z) n) Y⟫_ℝ
        * ⟪x₂, mixedVec Δ Ψ t (pointBumps (fun _ : Fin 1 => z') n) Y⟫_ℝ)) atTop
      (𝓝 (∫ Y : Fin m → Space, (∏ j, (φ j).1 (Y j))
        * ((t ^ Δ * ⟪x₁, pointVector Ψ (addPoint Y (t • z))⟫_ℝ)
          * (t ^ Δ * ⟪x₂, pointVector Ψ (addPoint Y (t • z'))⟫_ℝ)))) := by
    have hφi : Integrable fun Y : Fin m → Space => |∏ j, (φ j).1 (Y j)| * (B * B') :=
      (Integrable.fintype_prod fun j => integrable_offTest (φ j)).abs.mul_const _
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hφi ?_
    · filter_upwards [hdis hX, hdis hX'] with n hn hn'
      exact (integrable_prod_smul (isOpen_shellSet t m) hbox
        ((continuousOn_const.inner (h.continuousOn_mixedVec ht ht1 hn)).mul
          (continuousOn_const.inner (h.continuousOn_mixedVec ht ht1 hn')))).aestronglyMeasurable
    · filter_upwards [hB, hB'] with n hn hn'
      refine Eventually.of_forall fun Y => ?_
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hY : Y ∈ supportBox φ
      · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_mul]
        exact mul_le_mul (hn Y hY) (hn' Y hY) (abs_nonneg _) hB0
      · rw [prod_eq_zero_of_notMem hY, abs_zero, zero_mul, zero_mul]
    · refine Eventually.of_forall fun Y => ?_
      by_cases hY : Y ∈ supportBox φ
      · exact ((h1 Y hY).mul (h1' Y hY)).const_mul _
      · simp only [prod_eq_zero_of_notMem hY, zero_mul]
        exact tendsto_const_nhds
  have hval : ∫ Y : Fin m → Space, (∏ j, (φ j).1 (Y j))
        * ((t ^ Δ * ⟪x₁, pointVector Ψ (addPoint Y (t • z))⟫_ℝ)
          * (t ^ Δ * ⟪x₂, pointVector Ψ (addPoint Y (t • z'))⟫_ℝ))
      = t ^ Δ * t ^ Δ * ∫ Y : Fin m → Space, (∏ j, (φ j).1 (Y j))
        * (⟪x₁, pointVector Ψ (addPoint Y (t • z))⟫_ℝ
          * ⟪x₂, pointVector Ψ (addPoint Y (t • z'))⟫_ℝ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    change _ * (_ * _ * (_ * _)) = _ * _ * (_ * (_ * _))
    ring
  rw [hval] at hright
  refine hright.congr' ?_
  filter_upwards [hdis hX, hdis hX'] with n hn hn'
  exact (h.inner_overlapOp ht hta hab hb hr hd hx hφ hT hn hn' x₁ x₂).symm

/-! ### Translations and scalings of the pairings with points -/

/-- A vector whose pairings with products do not change under translations inside the ball. -/
def IsTranslationInvariant (Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H) (u : H) : Prop :=
  ∀ (k : ℕ) (a : Space) (X : Fin k → Space), X ∈ pointSet k → (fun i => X i + a) ∈ pointSet k →
    ⟪u, pointVector Ψ fun i => X i + a⟫_ℝ = ⟪u, pointVector Ψ X⟫_ℝ

theorem translationInvariant_of_primary (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {u : H}
    (hu : IsPrimary vec u) : IsTranslationInvariant Ψ u := fun k a X hX hX' =>
  inner_pointVector_shift h.inputs h.correlations h.maps h.one (fun f f' hf hf' hff' => by
    rw [← h.vec_eq f hf, ← h.vec_eq f' hf']
    exact hu a k _ _ (fun i => ballTest_of_subset _ (hf i)) (fun i => ballTest_of_subset _ (hf' i)) hff')
    hX hX'

theorem translationInvariant_vacuum (h : RadialSetup Δ E vec Ψ Ψ₂ Q) :
    IsTranslationInvariant Ψ (Ψ 1) := fun k a X hX hX' =>
  inner_pointVector_shift h.inputs h.correlations h.maps h.one (fun f f' hf hf' hff' => by
    rw [inner_realization h.maps h.one InRegion.one (inRegion_spinProduct hf),
      inner_realization h.maps h.one InRegion.one (inRegion_spinProduct hf'), map_one, one_mul, one_mul,
      fieldMean_spinProduct h.inputs, fieldMean_spinProduct h.inputs]
    obtain ⟨L, hL⟩ := h.inputs.limit.moments k fun i => (f i).1
    have h1 := h.inputs.limit.euclidean (translation a) k (fun i => (f i).1) (fun i => (f' i).1)
      (fun i x => by rw [translation_apply, hff']) L hL
    exact h1.limUnder_eq.trans hL.limUnder_eq.symm) hX hX'

theorem energy_vacuum (h : RadialSetup Δ E vec Ψ Ψ₂ Q) : HasEnergy Δ vec 0 (Ψ 1) :=
  h.energy_of_scaleOp fun s hs hs1 => by
    rw [(scaleOp_spec h.scaling h.maps h.one hs hs1).2.2 1 InRegion.one, map_one, Real.rpow_zero,
      one_smul]

/-- The pairing of a vector of energy `l` with points is homogeneous. -/
theorem inner_pointVector_smul (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {l : ℝ} {u : H}
    (hu : HasEnergy Δ vec l u) {k : ℕ} {X : Fin k → Space} (hX : X ∈ pointSet k) {s : ℝ} (hs : 0 < s)
    (hsX : s • X ∈ pointSet k) :
    ⟪u, pointVector Ψ (s • X)⟫_ℝ = s ^ (l - k * Δ) * ⟪u, pointVector Ψ X⟫_ℝ := by
  have hkey : ∀ {q : ℝ} {Z : Fin k → Space}, 0 < q → q ≤ 1 → Z ∈ pointSet k →
      ⟪u, pointVector Ψ (q • Z)⟫_ℝ = q ^ (l - k * Δ) * ⟪u, pointVector Ψ Z⟫_ℝ := fun {q Z} hq hq1 hZ => by
    have h1 := h.scaleOp_symm hq hq1 u (pointVector Ψ Z)
    rw [h.scaleOp_of_energy hu hq hq1, h.scaleOp_pointVector hq hq1 hZ, real_inner_smul_left,
      real_inner_smul_right] at h1
    change _ = (q ^ Δ) ^ k * ⟪u, pointVector Ψ (q • Z)⟫_ℝ at h1
    have h2 : (q ^ Δ) ^ k = q ^ (k * Δ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, mul_comm]
    have h3 : 0 < q ^ (k * Δ) := Real.rpow_pos_of_pos hq _
    rw [h2] at h1
    rw [Real.rpow_sub hq, div_mul_eq_mul_div, h1]
    field_simp
  rcases le_total s 1 with hs1 | hs1
  · exact hkey hs hs1 hX
  · have h1 := hkey (inv_pos.mpr hs) (inv_le_one_of_one_le₀ hs1) hsX
    rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul, Real.inv_rpow hs.le] at h1
    rw [h1, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hs _).ne', one_mul]

/-- Euler's identity for the pairing with points. -/
theorem fderiv_inner_pointVector_self (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {l : ℝ} {u : H}
    (hu : HasEnergy Δ vec l u) {k : ℕ} {X : Fin k → Space} (hX : X ∈ pointSet k) :
    fderiv ℝ (fun Y : Fin k → Space => ⟪u, pointVector Ψ Y⟫_ℝ) X X
      = (l - k * Δ) * ⟪u, pointVector Ψ X⟫_ℝ := by
  have h1 : HasFDerivAt (fun Y : Fin k → Space => ⟪u, pointVector Ψ Y⟫_ℝ)
      (fderiv ℝ (fun Y : Fin k → Space => ⟪u, pointVector Ψ Y⟫_ℝ) X) ((1 : ℝ) • X) := by
    rw [one_smul]
    exact ((contDiffAt_inner_pointVector h.inputs h.correlations h.maps h.one u hX).differentiableAt
      (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => s • X) X 1 := by
    have h3 := (hasDerivAt_id (1 : ℝ)).smul_const X
    rwa [one_smul] at h3
  have h3 := h1.comp_hasDerivAt (1 : ℝ) h2
  have h4 : HasDerivAt (fun s : ℝ => s ^ (l - k * Δ) * ⟪u, pointVector Ψ X⟫_ℝ)
      ((l - k * Δ) * ⟪u, pointVector Ψ X⟫_ℝ) 1 := by
    have h5 := (Real.hasDerivAt_rpow_const (x := 1) (p := l - k * Δ) (Or.inl one_ne_zero)).mul_const
      ⟪u, pointVector Ψ X⟫_ℝ
    rwa [Real.one_rpow, mul_one] at h5
  refine h3.unique (h4.congr_of_eventuallyEq ?_)
  have hcs : ContinuousAt (fun s : ℝ => s • X) 1 := h2.continuousAt
  have hmem : ∀ᶠ s : ℝ in 𝓝 1, s • X ∈ pointSet k :=
    hcs.eventually_mem ((isOpen_pointSet k).mem_nhds (by rwa [one_smul]))
  filter_upwards [hmem, lt_mem_nhds one_pos] with s hs hs0
  exact h.inner_pointVector_smul hu hX hs0 hs

end RadialSetup

end Setup

end IsingMag
