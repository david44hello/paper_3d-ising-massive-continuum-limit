-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.PointDense

/-!
# Pairings with the vectors of points

The vector of a product of tests with disjoint supports is the integral of the vectors of the points.
The pairing of a fixed vector with the vector of the points is continuously differentiable in the
points.  Scalings, rotations, translations and permutations act on the points.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace

namespace IsingMag

/-! ### Integrals over lists with disjoint supports -/

/-- The product of the supports of a list. -/
def supportBox {k : ℕ} (f : Fin k → OffTest) : Set (Fin k → Space) :=
  Set.pi univ fun i => tsupport ((f i).1 : Space → ℝ)

theorem isCompact_supportBox {k : ℕ} (f : Fin k → OffTest) : IsCompact (supportBox f) :=
  isCompact_univ_pi fun i => (f i).2.1

theorem prod_eq_zero_of_notMem {k : ℕ} {f : Fin k → OffTest} {X : Fin k → Space}
    (hX : X ∉ supportBox f) : ∏ i, (f i).1 (X i) = 0 := by
  simp only [supportBox, Set.mem_pi, mem_univ, true_imp_iff, not_forall] at hX
  obtain ⟨i, hi⟩ := hX
  exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hi)

theorem supportBox_subset {k : ℕ} {f : Fin k → OffTest} (hf : IsDisjointList f) :
    supportBox f ⊆ pointSet k := fun X hX => by
  refine ⟨fun i j hij => ?_, fun i => ⟨fun h0 => ?_, hf.1 i (hX i (mem_univ i))⟩⟩
  · by_contra hne
    exact Set.disjoint_left.mp (hf.2 i j hne) (hX i (mem_univ i)) (hij ▸ hX j (mem_univ j))
  · have h := hX i (mem_univ i)
    rw [h0] at h
    exact (f i).2.2 h

theorem continuous_prod_test {k : ℕ} (f : Fin k → OffTest) :
    Continuous fun X : Fin k → Space => ∏ i, (f i).1 (X i) :=
  continuous_finsetProd _ fun i _ => (continuous_offTest (f i)).comp (continuous_apply i)

section General

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : Fin k → OffTest}
  {G : (Fin k → Space) → F}

theorem continuous_prod_smul {U : Set (Fin k → Space)} (hU : IsOpen U) (hf : supportBox f ⊆ U)
    (hG : ContinuousOn G U) : Continuous fun X => (∏ i, (f i).1 (X i)) • G X := by
  rw [continuous_iff_continuousAt]
  intro X
  by_cases hX : X ∈ supportBox f
  · exact (continuous_prod_test f).continuousAt.smul (hG.continuousAt (hU.mem_nhds (hf hX)))
  · refine (continuousAt_const (y := (0 : F))).congr ?_
    filter_upwards [(isCompact_supportBox f).isClosed.isOpen_compl.mem_nhds hX] with Y hY
    rw [prod_eq_zero_of_notMem hY, zero_smul]

theorem integrable_prod_smul {U : Set (Fin k → Space)} (hU : IsOpen U) (hf : supportBox f ⊆ U)
    (hG : ContinuousOn G U) : Integrable fun X => (∏ i, (f i).1 (X i)) • G X :=
  (continuous_prod_smul hU hf hG).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_supportBox f) fun X hX => by
      rw [prod_eq_zero_of_notMem hX, zero_smul])

end General

/-! ### The kernel is smooth -/

theorem contDiffAt_invPoint {x : Space} (hx : x ≠ 0) {n : WithTop ℕ∞} : ContDiffAt ℝ n invPoint x := by
  have h : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  exact (((contDiffAt_norm ℝ hx).pow 2).inv h).smul contDiffAt_id

theorem contDiffAt_pointKernel {Δ : ℝ} (hc : CriticalCorrelations Δ) {k l : ℕ} {Y : Fin k → Space}
    {X : Fin l → Space} (hY : Y ∈ pointSet k) (hX : X ∈ pointSet l) :
    ContDiffAt ℝ 2 (fun p : (Fin k → Space) × (Fin l → Space) => pointKernel Δ p.1 p.2) (Y, X) := by
  have hcoord : ∀ i, ContDiffAt ℝ 2 (fun p : (Fin k → Space) × (Fin l → Space) => p.1 i) (Y, X) :=
    fun i => (contDiffAt_pi.mp contDiffAt_fst) i
  have hcoord' : ∀ i, ContDiffAt ℝ 2 (fun p : (Fin k → Space) × (Fin l → Space) => p.2 i) (Y, X) :=
    fun i => (contDiffAt_pi.mp contDiffAt_snd) i
  refine ContDiffAt.mul (contDiffAt_prod fun i _ => ?_) ?_
  · exact ((contDiffAt_norm ℝ (hY.2 i).1).comp (Y, X) (hcoord i)).rpow_const_of_ne
      (norm_ne_zero_iff.mpr (hY.2 i).1)
  · refine ContDiffAt.comp (Y, X) (f := fun p : (Fin k → Space) × (Fin l → Space) =>
      Fin.append (fun i => invPoint (p.1 i)) p.2) (g := pointCorr Δ (k + l))
      (pointCorr_analytic hc _ (injective_append_invPoint hY hX)).contDiffAt ?_
    refine contDiffAt_pi.mpr fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      exact ContDiffAt.comp (Y, X) (f := fun p : (Fin k → Space) × (Fin l → Space) => p.1 i)
        (g := invPoint) (contDiffAt_invPoint (hY.2 i).1) (hcoord i)
    · simp only [Fin.append_right]
      exact hcoord' i

section Pairing

variable {Δ : ℝ} (hin : CriticalInputs Δ) (hc : CriticalCorrelations Δ) (hm : TestMaps Δ)
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  (hR : IsRealization Δ 1 Ψ)

/-- The density of the pairing of a product of tests with points of the ball. -/
noncomputable def pairDensity (Δ : ℝ) {k l : ℕ} (g : Fin l → OffTest) (X : Fin k → Space) : ℝ :=
  ∫ Y : Fin l → Space, (∏ i, (invTest Δ (g i)).1 (Y i)) * pointCorr Δ (l + k) (Fin.append Y X)

include hc hm in
theorem continuousOn_pairDensity {k l : ℕ} {g : Fin l → OffTest} (hg : IsDisjointList g) :
    ContinuousOn (pairDensity Δ g) (pointSet k) := by
  refine continuousOn_integral_of_compact_support
    (isCompact_supportBox fun i => invTest Δ (g i)) ?_ fun X Y _ hY => ?_
  · rintro ⟨X, Y⟩ ⟨hX, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    change ContinuousAt (fun p : (Fin k → Space) × (Fin l → Space) =>
      (∏ i, (invTest Δ (g i)).1 (p.2 i)) * pointCorr Δ (l + k) (Fin.append p.2 p.1)) (X, Y)
    by_cases hY : Y ∈ supportBox fun i => invTest Δ (g i)
    · have hinj : Function.Injective (Fin.append Y X) := by
        have h1 : ∀ i, Y i ≠ 0 ∧ invPoint (Y i) ∈ tsupport ((g i).1 : Space → ℝ) := fun i =>
          mem_tsupport_invTest hm (hY i (mem_univ i))
        refine injective_append (fun i j hij => ?_) hX.1 (fun i => ?_) fun i => (hX.2 i).2
        · by_contra hne
          exact Set.disjoint_left.mp (hg.2 i j hne) (h1 i).2 (hij ▸ (h1 j).2)
        · have h2 := one_lt_norm_invPoint (invPoint_ne_zero (h1 i).1) (hg.1 i (h1 i).2)
          rwa [invPoint_invPoint] at h2
      refine ContinuousAt.mul ?_ ?_
      · exact ((continuous_prod_test _).comp continuous_snd).continuousAt
      · exact ContinuousAt.comp (f := fun p : (Fin k → Space) × (Fin l → Space) =>
          Fin.append p.2 p.1) (g := pointCorr Δ (l + k)) (x := (X, Y))
          (pointCorr_analytic hc _ hinj).continuousAt
          ((continuous_append l k).comp continuous_swap).continuousAt
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      have h1 := (isCompact_supportBox fun i => invTest Δ (g i)).isClosed.isOpen_compl.mem_nhds hY
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds h1] with p hp
      rw [prod_eq_zero_of_notMem hp, zero_mul]
  · change (∏ i, (invTest Δ (g i)).1 (Y i)) * _ = 0
    rw [prod_eq_zero_of_notMem hY, zero_mul]

include hin hc hm hR

theorem inner_spinProduct_eq_pairDensity {k l : ℕ} {g : Fin l → OffTest} {f : Fin k → OffTest}
    (hg : ∀ i, tsupport ((g i).1 : Space → ℝ) ⊆ unitBall)
    (hf : ∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) :
    Integrable (fun X : Fin k → Space => (∏ i, (f i).1 (X i)) * pairDensity Δ g X) ∧
      ⟪Ψ (spinProduct g), Ψ (spinProduct f)⟫_ℝ
        = ∫ X : Fin k → Space, (∏ i, (f i).1 (X i)) * pairDensity Δ g X := by
  have hint := integrable_append.mpr (pointCorr_spec hc (Fin.append (fun i => invTest Δ (g i)) f)).1
  have heq : ∀ X : Fin k → Space, ∫ Y : Fin l → Space,
      (∏ i, (Fin.append (fun i => invTest Δ (g i)) f i).1 (Fin.append Y X i))
        * pointCorr Δ (l + k) (Fin.append Y X) = (∏ i, (f i).1 (X i)) * pairDensity Δ g X :=
    fun X => by
      rw [pairDensity, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
      change (∏ i, _) * _ = _
      rw [Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      ring
  constructor
  · exact hint.integral_prod_right.congr (Eventually.of_forall heq)
  · rw [inner_spinProduct hin hc hm hR hg hf, integral_append]
    exact (integral_prod_symm _ hint).trans (integral_congr_ae (Eventually.of_forall heq))

variable [CompleteSpace H]

theorem inner_spinProduct_pointVector {k l : ℕ} {g : Fin l → OffTest} (hg : IsDisjointList g)
    {X : Fin k → Space} (hX : X ∈ pointSet k) :
    ⟪Ψ (spinProduct g), pointVector Ψ X⟫_ℝ = pairDensity Δ g X := by
  have h1 := (tendsto_const_nhds (x := Ψ (spinProduct g))).inner (𝕜 := ℝ)
    (tendsto_pointBumps hin hc hm hR hX)
  have hb : ∀ᶠ n in atTop, ∀ i, tsupport ((pointBumps X n i).1 : Space → ℝ) ⊆ unitBall :=
    ((concentrates_pointBumps hX).eventually_subset isOpen_puncturedBall hX.2).mono
      fun n hn i => (hn i).trans fun x hx => hx.2
  have h2 := (concentrates_pointBumps hX).tendsto_integral
    ((continuousOn_pairDensity hc hm hg).continuousAt ((isOpen_pointSet k).mem_nhds hX))
    (hb.mono fun n hn => (inner_spinProduct_eq_pairDensity hin hc hm hR hg.1 hn).1)
  rw [Finset.prod_const_one, one_mul] at h2
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [hb] with n hn
  exact (inner_spinProduct_eq_pairDensity hin hc hm hR hg.1 hn).2.symm

theorem continuousOn_pointVector (k : ℕ) :
    ContinuousOn (fun X : Fin k → Space => pointVector Ψ X) (pointSet k) := by
  intro X hX
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hK : ContinuousAt (fun p : (Fin k → Space) × (Fin k → Space) => pointKernel Δ p.1 p.2)
      (X, X) := (contDiffAt_pointKernel hc hX hX).continuousAt
  have h1 : Tendsto (fun Y : Fin k → Space => pointKernel Δ Y Y - 2 * pointKernel Δ Y X
      + pointKernel Δ X X) (𝓝 X) (𝓝 0) := by
    have h2 : Tendsto (fun Y : Fin k → Space => pointKernel Δ Y Y) (𝓝 X)
        (𝓝 (pointKernel Δ X X)) :=
      ContinuousAt.comp (f := fun Y : Fin k → Space => (Y, Y))
        (g := fun p : (Fin k → Space) × (Fin k → Space) => pointKernel Δ p.1 p.2) (x := X) hK
        (continuous_id.prodMk continuous_id).continuousAt
    have h3 : Tendsto (fun Y : Fin k → Space => pointKernel Δ Y X) (𝓝 X)
        (𝓝 (pointKernel Δ X X)) :=
      ContinuousAt.comp (f := fun Y : Fin k → Space => (Y, X))
        (g := fun p : (Fin k → Space) × (Fin k → Space) => pointKernel Δ p.1 p.2) (x := X) hK
        (continuous_id.prodMk continuous_const).continuousAt
    have h4 := (h2.sub (h3.const_mul 2)).add_const (pointKernel Δ X X)
    rwa [show pointKernel Δ X X - 2 * pointKernel Δ X X + pointKernel Δ X X = 0 by ring] at h4
  have h5 := (Real.continuous_sqrt.tendsto 0).comp h1
  rw [Real.sqrt_zero] at h5
  refine h5.congr' ?_
  filter_upwards [(isOpen_pointSet k).mem_nhds hX] with Y hY
  rw [Function.comp_apply, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (_ - _)), norm_sub_sq_real,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_pointVector hin hc hm hR hY hY, inner_pointVector hin hc hm hR hY hX,
    inner_pointVector hin hc hm hR hX hX]

theorem integrable_pointVector {k : ℕ} {f : Fin k → OffTest} (hf : IsDisjointList f) :
    Integrable fun X : Fin k → Space => (∏ i, (f i).1 (X i)) • pointVector Ψ X :=
  integrable_prod_smul (isOpen_pointSet k) (supportBox_subset hf)
    (continuousOn_pointVector hin hc hm hR k)

/-- The vector of a product of tests with disjoint supports is the integral of the vectors of the
points. -/
theorem spinProduct_eq_integral {k : ℕ} {f : Fin k → OffTest} (hf : IsDisjointList f) :
    Ψ (spinProduct f) = ∫ X : Fin k → Space, (∏ i, (f i).1 (X i)) • pointVector Ψ X := by
  refine ext_disjointList hin hc hm hR fun l g hg => ?_
  rw [← integral_inner (integrable_pointVector hin hc hm hR hf),
    (inner_spinProduct_eq_pairDensity hin hc hm hR hg.1 hf.1).2]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  change (∏ i, (f i).1 (X i)) * pairDensity Δ g X
    = ⟪Ψ (spinProduct g), (∏ i, (f i).1 (X i)) • pointVector Ψ X⟫_ℝ
  rw [real_inner_smul_right]
  by_cases hX : X ∈ supportBox f
  · rw [inner_spinProduct_pointVector hin hc hm hR hg (supportBox_subset hf hX)]
  · rw [prod_eq_zero_of_notMem hX, zero_mul, zero_mul]

theorem continuousOn_inner_pointVector (u : H) (k : ℕ) :
    ContinuousOn (fun X : Fin k → Space => ⟪u, pointVector Ψ X⟫_ℝ) (pointSet k) :=
  continuousOn_const.inner (continuousOn_pointVector hin hc hm hR k)

/-- The pairing of a vector with a product of tests with disjoint supports. -/
theorem inner_spinProduct_eq_integral (u : H) {k : ℕ} {f : Fin k → OffTest} (hf : IsDisjointList f) :
    ⟪u, Ψ (spinProduct f)⟫_ℝ
      = ∫ X : Fin k → Space, (∏ i, (f i).1 (X i)) * ⟪u, pointVector Ψ X⟫_ℝ := by
  rw [spinProduct_eq_integral hin hc hm hR hf, ← integral_inner
    (integrable_pointVector hin hc hm hR hf)]
  simp only [real_inner_smul_right]

/-- A vector that is orthogonal to the vectors of all lists of points vanishes. -/
theorem ext_pointVector {x y : H} (h : ∀ (k : ℕ) (X : Fin k → Space), X ∈ pointSet k →
    ⟪x, pointVector Ψ X⟫_ℝ = ⟪y, pointVector Ψ X⟫_ℝ) : x = y := by
  refine ext_disjointList hin hc hm hR fun k f hf => ?_
  rw [real_inner_comm, real_inner_comm y, inner_spinProduct_eq_integral hin hc hm hR x hf,
    inner_spinProduct_eq_integral hin hc hm hR y hf]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  by_cases hX : X ∈ supportBox f
  · simp only [h k X (supportBox_subset hf hX)]
  · simp only [prod_eq_zero_of_notMem hX, zero_mul]

/-! ### Maps of the points -/

/-- An operator that acts on products by a map of tests acts on the vectors of points. -/
theorem map_pointVector {k : ℕ} {τ : OffTest → OffTest} {A : H →L[ℝ] H}
    (hA : ∀ f : Fin k → OffTest, (∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) →
      A (Ψ (spinProduct f)) = Ψ (spinProduct fun i => τ (f i)))
    {X X' : Fin k → Space} {c : Fin k → ℝ} (hX : X ∈ pointSet k) (hX' : X' ∈ pointSet k)
    (hτ : Concentrates atTop (fun n i => τ (pointBumps X n i)) X' c) :
    A (pointVector Ψ X) = (∏ i, c i) • pointVector Ψ X' := by
  have h1 := (A.continuous.tendsto _).comp (tendsto_pointBumps hin hc hm hR hX)
  refine tendsto_nhds_unique h1 ((hτ.tendsto_pointVector hin hc hm hR hX').congr' ?_)
  filter_upwards [(concentrates_pointBumps hX).eventually_subset isOpen_puncturedBall hX.2] with n hn
  exact (hA _ fun i => (hn i).trans fun x hx => hx.2).symm

theorem pointVector_perm {k : ℕ} (π : Equiv.Perm (Fin k)) {X : Fin k → Space} (hX : X ∈ pointSet k) :
    pointVector Ψ (fun i => X (π i)) = pointVector Ψ X := by
  have hX' : (fun i => X (π i)) ∈ pointSet k := ⟨hX.1.comp π.injective, fun i => hX.2 (π i)⟩
  have h1 := ((concentrates_pointBumps hX).perm π).tendsto_pointVector hin hc hm hR hX'
  simp only [Finset.prod_const_one, one_smul] at h1
  refine tendsto_nhds_unique h1 ((tendsto_pointBumps hin hc hm hR hX).congr fun n => ?_)
  rw [spinProduct, spinProduct]
  exact congrArg Ψ (Equiv.prod_comp π fun i => (MvPolynomial.X (0, pointBumps X n i) :
    FieldPoly (Fin 1))).symm

/-- A vector with translation invariant pairings has translation invariant pairings with points. -/
theorem inner_pointVector_shift {k : ℕ} {u : H} {a : Space}
    (hu : ∀ f f' : Fin k → OffTest, (∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) →
      (∀ i, tsupport ((f' i).1 : Space → ℝ) ⊆ unitBall) → (∀ i x, (f' i).1 x = (f i).1 (x - a)) →
        ⟪u, Ψ (spinProduct f')⟫_ℝ = ⟪u, Ψ (spinProduct f)⟫_ℝ)
    {X : Fin k → Space} (hX : X ∈ pointSet k) (hX' : (fun i => X i + a) ∈ pointSet k) :
    ⟪u, pointVector Ψ fun i => X i + a⟫_ℝ = ⟪u, pointVector Ψ X⟫_ℝ := by
  obtain ⟨f', hf', heq⟩ := (concentrates_pointBumps hX).exists_shift a fun i => (hX'.2 i).1
  have h1 := (tendsto_const_nhds (x := u)).inner (𝕜 := ℝ)
    (hf'.tendsto_pointVector hin hc hm hR hX')
  have h2 := (tendsto_const_nhds (x := u)).inner (𝕜 := ℝ) (tendsto_pointBumps hin hc hm hR hX)
  rw [Finset.prod_const_one, one_smul] at h1
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [heq, hf'.eventually_subset isOpen_puncturedBall hX'.2,
    (concentrates_pointBumps hX).eventually_subset isOpen_puncturedBall hX.2] with n h3 h4 h5
  exact (hu _ _ (fun i => (h5 i).trans fun x hx => hx.2) (fun i => (h4 i).trans fun x hx => hx.2)
    h3).symm

end Pairing

end IsingMag
