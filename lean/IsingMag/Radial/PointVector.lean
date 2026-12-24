-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.PointConcentrate
public import IsingMag.Radial.PointRealization

/-!
# The vectors of products of spins at distinct points

For distinct points of the unit ball off the origin the products of concentrating smeared spins converge
in the radial space.  The limits have the scalar products that the correlation functions give.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

/-! ### Correlation functions -/

open Classical in
/-- The density of the moments of `k` tests. -/
noncomputable def pointCorr (Δ : ℝ) (k : ℕ) : (Fin k → Space) → ℝ :=
  if h : CriticalCorrelations Δ then (h.density k).choose else 0

section Corr

variable {Δ : ℝ} (hc : CriticalCorrelations Δ) {k : ℕ}
include hc

theorem pointCorr_analytic : AnalyticOnNhd ℝ (pointCorr Δ k) {x | Function.Injective x} := by
  rw [pointCorr, dif_pos hc]
  exact (hc.density k).choose_spec.1

theorem pointCorr_spec (f : Fin k → OffTest) :
    Integrable (fun x : Fin k → Space => (∏ i, (f i).1 (x i)) * pointCorr Δ k x) ∧
      criticalMoment (fun i => (f i).1)
        = ∫ x : Fin k → Space, (∏ i, (f i).1 (x i)) * pointCorr Δ k x := by
  rw [pointCorr, dif_pos hc]
  exact (hc.density k).choose_spec.2 (fun i => (f i).1) fun i => (f i).2.1

end Corr

theorem criticalMoment_eq_integral {Δ : ℝ} (hin : CriticalInputs Δ) {k : ℕ}
    (f : Fin k → 𝓢(Space, ℝ)) :
    criticalMoment f = ∫ ω : TemperedField, ∏ i, ω (f i) ∂criticalFieldLaw :=
  (zero_field_moments hin k f).limUnder_eq

/-- The mean over one copy. -/
theorem fieldMean_one_copy (p : FieldPoly (Fin 1)) :
    fieldMean p = ∫ ω, fieldEval p (fun _ => ω) ∂criticalFieldLaw := by
  have h := measurePreserving_funUnique criticalFieldLaw (Fin 1)
  rw [fieldMean, copiesLaw, ← h.integral_comp
    (MeasurableEquiv.funUnique (Fin 1) TemperedField).measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change fieldEval p ω = fieldEval p fun _ => ω default
  congr 1
  funext i
  rw [Subsingleton.elim i default]

/-- The product of the smeared spins with the tests `f i`. -/
noncomputable def spinProduct {k : ℕ} (f : Fin k → OffTest) : FieldPoly (Fin 1) :=
  ∏ i, MvPolynomial.X (0, f i)

theorem fieldMean_spinProduct {Δ : ℝ} (hin : CriticalInputs Δ) {k : ℕ} (f : Fin k → OffTest) :
    fieldMean (spinProduct f) = criticalMoment fun i => (f i).1 := by
  rw [criticalMoment_eq_integral hin, fieldMean_one_copy]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change fieldEval _ _ = _
  rw [spinProduct, point_fieldEval_prod]
  simp only [point_fieldEval_X]

theorem mapTests_spinProduct {k : ℕ} (θ : OffTest → OffTest) (f : Fin k → OffTest) :
    mapTests θ (spinProduct f) = spinProduct fun i => θ (f i) := by
  rw [spinProduct, map_prod]
  simp only [mapTests_X]
  rfl

theorem spinProduct_append {k l : ℕ} (f : Fin k → OffTest) (g : Fin l → OffTest) :
    spinProduct (Fin.append f g) = spinProduct f * spinProduct g := by
  rw [spinProduct, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl

theorem inRegion_spinProduct {k : ℕ} {f : Fin k → OffTest} {U : Set Space}
    (h : ∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ U) : InRegion U (spinProduct f) :=
  InRegion.prod fun i _ => InRegion.X (h i)

/-! ### Lists of distinct points of the punctured ball -/

/-- The lists of distinct points of the open unit ball off the origin. -/
def pointSet (k : ℕ) : Set (Fin k → Space) :=
  {X | Function.Injective X ∧ ∀ i, X i ≠ 0 ∧ ‖X i‖ < 1}

theorem isOpen_injective (k : ℕ) : IsOpen {X : Fin k → Space | Function.Injective X} := by
  have h : {X : Fin k → Space | Function.Injective X}
      = ⋂ (i : Fin k) (j : Fin k) (_ : i ≠ j), {X | X i ≠ X j} := by
    ext X
    simp only [mem_setOf_eq, mem_iInter]
    exact ⟨fun h i j hij h' => hij (h h'), fun h i j hij => by_contra fun h' => h i j h' hij⟩
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)

theorem isOpen_puncturedBall : IsOpen {x : Space | x ≠ 0 ∧ ‖x‖ < 1} :=
  isOpen_compl_singleton.inter (isOpen_lt continuous_norm continuous_const)

theorem isOpen_pointSet (k : ℕ) : IsOpen (pointSet k) := by
  have h : pointSet k = {X | Function.Injective X}
      ∩ ⋂ i : Fin k, (fun X : Fin k → Space => X i) ⁻¹' {x | x ≠ 0 ∧ ‖x‖ < 1} := by
    ext X
    simp only [pointSet, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_preimage]
  rw [h]
  exact (isOpen_injective k).inter
    (isOpen_iInter_of_finite fun i => isOpen_puncturedBall.preimage (continuous_apply i))

/-- Points outside the ball and points inside are distinct. -/
theorem injective_append {k l : ℕ} {Y : Fin k → Space} {X : Fin l → Space}
    (hY : Function.Injective Y) (hX : Function.Injective X) (h1 : ∀ i, 1 < ‖Y i‖)
    (h2 : ∀ i, ‖X i‖ < 1) : Function.Injective (Fin.append Y X) := by
  rw [Fin.append_injective_iff]
  exact ⟨hY, hX, fun i j h => absurd (h1 i) (not_lt.mpr (h ▸ (h2 j).le))⟩

theorem one_lt_norm_invPoint {x : Space} (h0 : x ≠ 0) (h1 : ‖x‖ < 1) : 1 < ‖invPoint x‖ := by
  rw [norm_invPoint]
  exact (one_lt_inv₀ (norm_pos_iff.mpr h0)).mpr h1

theorem injective_append_invPoint {k l : ℕ} {Y : Fin k → Space} {X : Fin l → Space}
    (hY : Y ∈ pointSet k) (hX : X ∈ pointSet l) :
    Function.Injective (Fin.append (fun i => invPoint (Y i)) X) :=
  injective_append (fun i j h => hY.1 (by
    have h1 := congrArg invPoint h
    simpa only [invPoint_invPoint] using h1)) hX.1
    (fun i => one_lt_norm_invPoint (hY.2 i).1 (hY.2 i).2) fun i => (hX.2 i).2

section Vectors

variable {Δ : ℝ} (hin : CriticalInputs Δ) (hc : CriticalCorrelations Δ) (hm : TestMaps Δ)
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  (hR : IsRealization Δ 1 Ψ)

/-- The scalar product of the vectors at the lists `Y` and `X`. -/
noncomputable def pointKernel (Δ : ℝ) {k l : ℕ} (Y : Fin k → Space) (X : Fin l → Space) : ℝ :=
  (∏ i, ‖Y i‖ ^ (-(2 * Δ))) * pointCorr Δ (k + l) (Fin.append (fun i => invPoint (Y i)) X)

include hin hc hm hR

theorem inner_spinProduct {k l : ℕ} {f : Fin k → OffTest} {g : Fin l → OffTest}
    (hf : ∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall)
    (hg : ∀ i, tsupport ((g i).1 : Space → ℝ) ⊆ unitBall) :
    ⟪Ψ (spinProduct f), Ψ (spinProduct g)⟫_ℝ
      = ∫ Z : Fin (k + l) → Space, (∏ i, (Fin.append (fun i => invTest Δ (f i)) g i).1 (Z i))
        * pointCorr Δ (k + l) Z := by
  rw [inner_realization hm hR (inRegion_spinProduct hf) (inRegion_spinProduct hg),
    mapTests_spinProduct, ← spinProduct_append, fieldMean_spinProduct hin, (pointCorr_spec hc _).2]

/-- The scalar products of concentrating products converge. -/
theorem tendsto_inner_concentrate {κ : Type*} {F : Filter κ} {k l : ℕ} {f : κ → Fin k → OffTest}
    {g : κ → Fin l → OffTest} {Y : Fin k → Space} {X : Fin l → Space} {c : Fin k → ℝ}
    {d : Fin l → ℝ} (hY : Y ∈ pointSet k) (hX : X ∈ pointSet l) (hf : Concentrates F f Y c)
    (hg : Concentrates F g X d) :
    Tendsto (fun n => ⟪Ψ (spinProduct (f n)), Ψ (spinProduct (g n))⟫_ℝ) F
      (𝓝 ((∏ i, c i) * (∏ i, d i) * pointKernel Δ Y X)) := by
  have h1 := (hf.inv hm fun i => (hY.2 i).1).append hg
  have h2 := h1.tendsto_integral (Γ := pointCorr Δ (k + l))
    (pointCorr_analytic hc _ (injective_append_invPoint hY hX)).continuousAt
    (Eventually.of_forall fun n => (pointCorr_spec hc _).1)
  have h3 : (∏ i, Fin.append (fun i => c i * ‖Y i‖ ^ (-(2 * Δ))) d i)
      * pointCorr Δ (k + l) (Fin.append (fun i => invPoint (Y i)) X)
      = (∏ i, c i) * (∏ i, d i) * pointKernel Δ Y X := by
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [Finset.prod_mul_distrib, pointKernel]
    ring
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [hf.eventually_subset isOpen_puncturedBall hY.2,
    hg.eventually_subset isOpen_puncturedBall hX.2] with n h4 h5
  exact (inner_spinProduct hin hc hm hR (fun i => (h4 i).trans fun x hx => hx.2)
    fun i => (h5 i).trans fun x hx => hx.2).symm

theorem tendsto_dist_concentrate {κ : Type*} {F : Filter κ} {k : ℕ} {f g : κ → Fin k → OffTest}
    {X : Fin k → Space} {c : Fin k → ℝ} (hX : X ∈ pointSet k) (hf : Concentrates F f X c)
    (hg : Concentrates F g X fun _ => 1) :
    Tendsto (fun n => dist (Ψ (spinProduct (f n))) ((∏ i, c i) • Ψ (spinProduct (g n)))) F
      (𝓝 0) := by
  have h1 := ((tendsto_inner_concentrate hin hc hm hR hX hX hf hf).sub
    ((tendsto_inner_concentrate hin hc hm hR hX hX hf hg).const_mul (2 * ∏ i, c i))).add
    ((tendsto_inner_concentrate hin hc hm hR hX hX hg hg).const_mul ((∏ i, c i) ^ 2))
  simp only [Finset.prod_const_one, one_mul, mul_one] at h1
  rw [show (∏ i, c i) * (∏ i, c i) * pointKernel Δ X X
    - 2 * (∏ i, c i) * ((∏ i, c i) * pointKernel Δ X X)
    + (∏ i, c i) ^ 2 * pointKernel Δ X X = 0 by ring] at h1
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
  rw [Real.sqrt_zero] at h2
  refine h2.congr fun n => ?_
  rw [Function.comp_apply, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (_ - _)), norm_sub_sq_real,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  congr 1
  ring

omit hin hc hm hR in
/-- Radii of closed balls about the points of a list that lie in the punctured ball and are disjoint. -/
theorem exists_pointRadius {k : ℕ} {X : Fin k → Space} (hX : X ∈ pointSet k) : ∃ ρ : ℝ, 0 < ρ ∧
    (∀ i, Metric.closedBall (X i) ρ ⊆ {x | x ≠ 0 ∧ ‖x‖ < 1}) ∧
      ∀ i j, i ≠ j → Disjoint (Metric.closedBall (X i) ρ) (Metric.closedBall (X j) ρ) := by
  have h1 : ∀ i, ∃ ε : ℝ, 0 < ε ∧ Metric.closedBall (X i) ε ⊆ {x | x ≠ 0 ∧ ‖x‖ < 1} := fun i =>
    Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_puncturedBall.mem_nhds (hX.2 i))
  choose ε hε hεU using h1
  have h2 : ∀ p : Fin k × Fin k, ∃ δ : ℝ, 0 < δ ∧ (p.1 ≠ p.2 → 2 * δ < dist (X p.1) (X p.2)) :=
    fun p => by
      by_cases hp : p.1 = p.2
      · exact ⟨1, one_pos, fun h => absurd hp h⟩
      · have h3 : 0 < dist (X p.1) (X p.2) := dist_pos.mpr fun h => hp (hX.1 h)
        exact ⟨dist (X p.1) (X p.2) / 3, by positivity, fun _ => by linarith⟩
  choose δ hδ hδX using h2
  obtain ⟨ρ₁, h4, h3⟩ : ∃ ρ : ℝ, (∀ i, ρ ≤ ε i) ∧ 0 < ρ :=
    ((eventually_all.mpr fun i => (Ioc_mem_nhdsGT (hε i))).and self_mem_nhdsWithin).exists.imp
      fun ρ h => ⟨fun i => (h.1 i).2, h.2⟩
  obtain ⟨ρ₂, h6, h5⟩ : ∃ ρ : ℝ, (∀ p, ρ ≤ δ p) ∧ 0 < ρ :=
    ((eventually_all.mpr fun p => (Ioc_mem_nhdsGT (hδ p))).and self_mem_nhdsWithin).exists.imp
      fun ρ h => ⟨fun p => (h.1 p).2, h.2⟩
  refine ⟨min ρ₁ ρ₂, lt_min h3 h5, fun i => (Metric.closedBall_subset_closedBall
    ((min_le_left _ _).trans (h4 i))).trans (hεU i), fun i j hij => ?_⟩
  refine Metric.closedBall_disjoint_closedBall ?_
  have h7 := hδX (i, j) hij
  have h8 := (min_le_right ρ₁ ρ₂).trans (h6 (i, j))
  simp only at h7
  linarith

open Classical in
/-- Bumps that concentrate at the points of a list. -/
noncomputable def pointBumps {k : ℕ} (X : Fin k → Space) (n : ℕ) (i : Fin k) : OffTest :=
  if hX : X ∈ pointSet k then pointBump (X i) ((exists_pointRadius hX).choose / (n + 2)) else 0

omit hin hc hm hR in
theorem concentrates_pointBumps {k : ℕ} {X : Fin k → Space} (hX : X ∈ pointSet k) :
    Concentrates atTop (pointBumps X) X fun _ => 1 := by
  obtain ⟨h1, h2, -⟩ := (exists_pointRadius hX).choose_spec
  have h3 : pointBumps X = fun (n : ℕ) i =>
      pointBump (X i) ((exists_pointRadius hX).choose / (n + 2)) := by
    funext n i
    rw [pointBumps, dif_pos hX]
  rw [h3]
  refine concentrates_pointBump h1 fun i => ?_
  by_contra h
  exact (h2 i (a := 0) (by rw [Metric.mem_closedBall, dist_zero_left]; exact not_lt.mp h)).1 rfl

/-- The vector of the product of the spins at the points of a list. -/
noncomputable def pointVector (Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H) {k : ℕ} (X : Fin k → Space) : H :=
  haveI : Nonempty H := ⟨0⟩
  limUnder atTop fun n => Ψ (spinProduct (pointBumps X n))

variable [CompleteSpace H]

theorem tendsto_pointBumps {k : ℕ} {X : Fin k → Space} (hX : X ∈ pointSet k) :
    Tendsto (fun n => Ψ (spinProduct (pointBumps X n))) atTop (𝓝 (pointVector Ψ X)) := by
  have h : CauchySeq fun n => Ψ (spinProduct (pointBumps X n)) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    have h1 := tendsto_dist_concentrate hin hc hm hR hX
      ((concentrates_pointBumps hX).comp (tendsto_fst (f := atTop) (g := atTop)))
      ((concentrates_pointBumps hX).comp (tendsto_snd (f := atTop) (g := atTop)))
    simpa only [Finset.prod_const_one, one_smul] using h1
  exact h.tendsto_limUnder

/-- Products of concentrating tests converge to the vector of the points. -/
theorem Concentrates.tendsto_pointVector {κ : Type*} {F : Filter κ} {k : ℕ}
    {f : κ → Fin k → OffTest} {X : Fin k → Space} {c : Fin k → ℝ} (hX : X ∈ pointSet k)
    (hf : Concentrates F f X c) :
    Tendsto (fun n => Ψ (spinProduct (f n))) F (𝓝 ((∏ i, c i) • pointVector Ψ X)) := by
  have h1 := tendsto_dist_concentrate hin hc hm hR hX
    (hf.comp (tendsto_fst (f := F) (g := (atTop : Filter ℕ))))
    ((concentrates_pointBumps hX).comp (tendsto_snd (f := F) (g := (atTop : Filter ℕ))))
  have h2 : Tendsto (fun p : κ × ℕ => dist ((∏ i, c i) • Ψ (spinProduct (pointBumps X p.2)))
      ((∏ i, c i) • pointVector Ψ X)) (F ×ˢ atTop) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp
      (((tendsto_pointBumps hin hc hm hR hX).const_smul _).comp tendsto_snd)
  have h3 : Tendsto (fun p : κ × ℕ => dist (Ψ (spinProduct (f p.1)))
      ((∏ i, c i) • pointVector Ψ X)) (F ×ˢ atTop) (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => dist_triangle _
      ((∏ i, c i) • Ψ (spinProduct (pointBumps X p.2))) _) ?_
    simpa only [add_zero] using h1.add h2
  rw [tendsto_iff_dist_tendsto_zero]
  have h4 := (tendsto_map'_iff (f := fun n => dist (Ψ (spinProduct (f n)))
    ((∏ i, c i) • pointVector Ψ X)) (g := (Prod.fst : κ × ℕ → κ))).mpr h3
  rwa [map_fst_prod] at h4

theorem inner_pointVector {k l : ℕ} {Y : Fin k → Space} {X : Fin l → Space} (hY : Y ∈ pointSet k)
    (hX : X ∈ pointSet l) : ⟪pointVector Ψ Y, pointVector Ψ X⟫_ℝ = pointKernel Δ Y X := by
  have h1 := (tendsto_pointBumps hin hc hm hR hY).inner (𝕜 := ℝ) (tendsto_pointBumps hin hc hm hR hX)
  have h2 := tendsto_inner_concentrate hin hc hm hR hY hX (concentrates_pointBumps hY)
    (concentrates_pointBumps hX)
  simp only [Finset.prod_const_one, one_mul] at h2
  exact tendsto_nhds_unique h1 h2

end Vectors

end IsingMag
