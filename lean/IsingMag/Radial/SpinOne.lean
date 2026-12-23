-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.PlaneRotation
public import IsingMag.Radial.SpinState

/-!
# The spin-one lemma

Three odd vectors of one energy `l`, `Δ < l ≤ Δ + 1`, that rotate as the components of a vector and are
orthogonal to the first descendants of the state of a single spin vanish.  The special conformal
generators annihilate them, so the squared norm of `∑ P_j u_j` is `2 (l - 2) ∑ |u_j|²`, and `l < 2`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

/-! ### Derivatives along rotations -/

/-- The integral of a product of tests along a rotation has the expected derivative. -/
theorem hasDerivAt_integral_rotation {i j : Fin 3} (hij : i ≠ j) {k : ℕ} {f f' : Fin k → OffTest}
    (hf : IsDisjointList f) (hf' : ∀ l, IsRotationDerivative i j (f l).1 (f' l).1)
    (hsub : ∀ l, tsupport ((f' l).1 : Space → ℝ) ⊆ tsupport ((f l).1 : Space → ℝ))
    {W : (Fin k → Space) → ℝ} (hW : ContinuousOn W (pointSet k)) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ t : ℝ, |t| < δ → ∀ l x, (f l).1 (planePoint i j t x) ≠ 0 →
        x ∈ Metric.cthickening (2 * δ) (tsupport ((f l).1 : Space → ℝ))) ∧
      (∀ l, Metric.cthickening (2 * δ) (tsupport ((f l).1 : Space → ℝ)) ⊆ {x | x ≠ 0 ∧ ‖x‖ < 1}) ∧
      (∀ l m, l ≠ m → Disjoint (Metric.cthickening (2 * δ) (tsupport ((f l).1 : Space → ℝ)))
        (Metric.cthickening (2 * δ) (tsupport ((f m).1 : Space → ℝ)))) ∧
      HasDerivAt (fun t => ∫ X : Fin k → Space, (∏ l, (f l).1 (planePoint i j t (X l))) * W X)
        (∑ l, ∫ X : Fin k → Space, (∏ m, (Function.update f l (f' l) m).1 (X m)) * W X) 0 := by
  classical
  have hU : ∀ l, tsupport ((f l).1 : Space → ℝ) ⊆ {x | x ≠ 0 ∧ ‖x‖ < 1} := fun l x hx =>
    ⟨fun h0 => (f l).2.2 (h0 ▸ hx), hf.1 l hx⟩
  have h1 : ∀ l, ∃ δ : ℝ, 0 < δ ∧ Metric.cthickening δ (tsupport ((f l).1 : Space → ℝ))
      ⊆ {x | x ≠ 0 ∧ ‖x‖ < 1} := fun l =>
    (f l).2.1.isCompact.exists_cthickening_subset_open isOpen_puncturedBall (hU l)
  choose ε hε hεU using h1
  have h2 : ∀ p : Fin k × Fin k, ∃ δ : ℝ, 0 < δ ∧ (p.1 ≠ p.2 →
      Disjoint (Metric.cthickening δ (tsupport ((f p.1).1 : Space → ℝ)))
        (Metric.cthickening δ (tsupport ((f p.2).1 : Space → ℝ)))) := fun p => by
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, fun h => absurd hp h⟩
    · obtain ⟨δ, hδ, h3⟩ := (hf.2 _ _ hp).exists_cthickenings (f p.1).2.1.isCompact
        (isClosed_tsupport _)
      exact ⟨δ, hδ, fun _ => h3⟩
  choose η hη hηd using h2
  obtain ⟨δ, ⟨h3, h4⟩, hδ⟩ : ∃ δ : ℝ, ((∀ l, 2 * δ ≤ ε l) ∧ ∀ p, 2 * δ ≤ η p) ∧ 0 < δ := by
    have ha : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ l, 2 * δ ≤ ε l := eventually_all.mpr fun l => by
      filter_upwards [Ioc_mem_nhdsGT (half_pos (hε l))] with δ hδ
      linarith [hδ.2]
    have hb : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ p, 2 * δ ≤ η p := eventually_all.mpr fun p => by
      filter_upwards [Ioc_mem_nhdsGT (half_pos (hη p))] with δ hδ
      linarith [hδ.2]
    exact ((ha.and hb).and self_mem_nhdsWithin).exists
  let K : Fin k → Set Space := fun l => Metric.cthickening (2 * δ) (tsupport ((f l).1 : Space → ℝ))
  have hKU : ∀ l, K l ⊆ {x | x ≠ 0 ∧ ‖x‖ < 1} := fun l =>
    (Metric.cthickening_mono (h3 l) _).trans (hεU l)
  have hKd : ∀ l m, l ≠ m → Disjoint (K l) (K m) := fun l m hlm =>
    (hηd (l, m) hlm).mono (Metric.cthickening_mono (h4 (l, m)) _)
      (Metric.cthickening_mono (h4 (l, m)) _)
  have hKc : ∀ l, IsCompact (K l) := fun l => (f l).2.1.isCompact.cthickening
  -- the rotated point is close
  have hclose : ∀ t : ℝ, |t| < δ → ∀ l x, planePoint i j t x ∈ tsupport ((f l).1 : Space → ℝ) →
      x ∈ K l := fun t ht l x hx => by
    refine Metric.mem_cthickening_of_dist_le _ _ _ _ hx ?_
    rw [dist_comm, dist_eq_norm]
    have h5 : ‖x‖ < 1 := by
      have := (hU l hx).2
      rwa [norm_planePoint hij] at this
    have h6 := norm_planePoint_sub_le hij t x
    nlinarith [norm_nonneg x, abs_nonneg t]
  refine ⟨δ, hδ, fun t ht l x hx => hclose t ht l x (subset_tsupport _ hx), hKU, hKd, ?_⟩
  let B : Set (Fin k → Space) := Set.pi univ K
  have hBc : IsCompact B := isCompact_univ_pi hKc
  have hBU : B ⊆ pointSet k := fun X hX => by
    refine ⟨fun l m hlm => ?_, fun l => hKU l (hX l (mem_univ l))⟩
    by_contra hne
    exact Set.disjoint_left.mp (hKd l m hne) (hX l (mem_univ l)) (hlm ▸ hX m (mem_univ m))
  have hplane : ∀ l, Continuous fun p : ℝ × (Fin k → Space) => planePoint i j p.1 (p.2 l) :=
    fun l => by
      unfold planePoint
      fun_prop
  let F' : ℝ → (Fin k → Space) → ℝ := fun t X =>
    (∑ l, (∏ m ∈ Finset.univ.erase l, (f m).1 (planePoint i j t (X m)))
      • (f' l).1 (planePoint i j t (X l))) * W X
  have hF'c : ContinuousOn (fun p : ℝ × (Fin k → Space) => F' p.1 p.2) (Metric.closedBall 0 δ ×ˢ B) := by
    refine ContinuousOn.mul (Continuous.continuousOn ?_) ?_
    · exact continuous_finsetSum _ fun l _ => (continuous_finsetProd _ fun m _ =>
        (continuous_offTest (f m)).comp (hplane m)).smul ((continuous_offTest (f' l)).comp (hplane l))
    · exact (hW.mono hBU).comp continuousOn_snd fun p hp => hp.2
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) δ).prod hBc).exists_bound_of_continuousOn hF'c
  have hzero : ∀ t : ℝ, |t| < δ → ∀ X, X ∉ B → F' t X = 0 := fun t ht X hX => by
    simp only [B, Set.mem_pi, mem_univ, true_imp_iff, not_forall] at hX
    obtain ⟨n, hn⟩ := hX
    have h5 : (f n).1 (planePoint i j t (X n)) = 0 := by
      by_contra h
      exact hn (hclose t ht n _ (subset_tsupport _ h))
    have h6 : (f' n).1 (planePoint i j t (X n)) = 0 := by
      by_contra h
      exact hn (hclose t ht n _ (hsub n (subset_tsupport _ h)))
    simp only [F']
    rw [Finset.sum_eq_zero fun l _ => ?_, zero_mul]
    by_cases hl : n = l
    · rw [← hl, h6, smul_zero]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ n⟩) h5, zero_smul]
  have hFint : ∀ t : ℝ, |t| < δ → Integrable fun X : Fin k → Space =>
      (∏ l, (f l).1 (planePoint i j t (X l))) * W X := fun t ht => by
    have hc : Continuous fun X : Fin k → Space => (∏ l, (f l).1 (planePoint i j t (X l))) * W X := by
      rw [continuous_iff_continuousAt]
      intro X
      have h7 : Continuous fun X : Fin k → Space => ∏ l, (f l).1 (planePoint i j t (X l)) :=
        continuous_finsetProd _ fun l _ => (continuous_offTest (f l)).comp
          ((hplane l).comp (continuous_const.prodMk continuous_id))
      by_cases hX : X ∈ B
      · exact h7.continuousAt.mul (hW.continuousAt ((isOpen_pointSet k).mem_nhds (hBU hX)))
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hBc.isClosed.isOpen_compl.mem_nhds hX] with Y hY
        simp only [B, mem_compl_iff, Set.mem_pi, mem_univ, true_imp_iff, not_forall] at hY
        obtain ⟨n, hn⟩ := hY
        have h5 : (f n).1 (planePoint i j t (Y n)) = 0 := by
          by_contra h
          exact hn (hclose t ht n _ (subset_tsupport _ h))
        rw [Finset.prod_eq_zero (Finset.mem_univ n) h5, zero_mul]
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hBc fun Y hY => ?_)
    simp only [B, Set.mem_pi, mem_univ, true_imp_iff, not_forall] at hY
    obtain ⟨n, hn⟩ := hY
    have h5 : (f n).1 (planePoint i j t (Y n)) = 0 := by
      by_contra h
      exact hn (hclose t ht n _ (subset_tsupport _ h))
    rw [Finset.prod_eq_zero (Finset.mem_univ n) h5, zero_mul]
  -- the derivative at zero
  have hbox : ∀ l, supportBox (Function.update f l (f' l)) ⊆ pointSet k := fun l X hX => by
    refine supportBox_subset hf fun m _ => ?_
    have h5 : X m ∈ tsupport ((Function.update f l (f' l) m).1 : Space → ℝ) := hX m (mem_univ m)
    change X m ∈ tsupport ((f m).1 : Space → ℝ)
    by_cases hml : m = l
    · subst hml
      rw [Function.update_self] at h5
      exact hsub m h5
    · rwa [Function.update_of_ne hml] at h5
  have hterm : ∀ l, Integrable fun X : Fin k → Space =>
      (∏ m, (Function.update f l (f' l) m).1 (X m)) * W X := fun l =>
    integrable_prod_smul (isOpen_pointSet k) (hbox l) hW
  have hF'0 : ∀ X, F' 0 X = ∑ l, (∏ m, (Function.update f l (f' l) m).1 (X m)) * W X := fun X => by
    simp only [F']
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ l), Function.update_self, smul_eq_mul]
    simp only [planePoint_zero]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  have hF'int : Integrable (F' 0) :=
    (integrable_finset_sum _ fun l _ => hterm l).congr (Eventually.of_forall fun X => (hF'0 X).symm)
  have habs : ∀ t ∈ Metric.ball (0 : ℝ) δ, |t| < δ := fun t ht => by
    rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t (X : Fin k → Space) => (∏ l, (f l).1 (planePoint i j t (X l))) * W X) (F' := F')
    (x₀ := 0) (bound := B.indicator fun _ => C) (Metric.ball_mem_nhds 0 hδ)
    (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
      exact (hFint t (habs t ht)).aestronglyMeasurable)
    (hFint 0 (by rwa [abs_zero])) hF'int.aestronglyMeasurable
    (Eventually.of_forall fun X t ht => by
      by_cases hX : X ∈ B
      · rw [indicator_of_mem hX]
        exact hC (t, X) ⟨Metric.ball_subset_closedBall ht, hX⟩
      · rw [indicator_of_notMem hX, hzero t (habs t ht) X hX, norm_zero])
    ((integrable_indicator_iff hBc.measurableSet).mpr (integrableOn_const hBc.measure_ne_top))
    (Eventually.of_forall fun X t _ => (HasDerivAt.fun_finsetProd fun l _ =>
      hasDerivAt_test_planePoint hij (hf' l) t (X l)).mul_const (W X))
  refine hmain.2.congr_deriv ?_
  rw [← integral_finset_sum _ fun l _ => hterm l]
  exact integral_congr_ae (Eventually.of_forall hF'0)

section Setup

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

namespace RadialSetup

/-- The pairing with a rotated product of tests is differentiable in the angle. -/
theorem hasDerivAt_inner_rotOp (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (u : H) {i j : Fin 3} (hij : i ≠ j)
    {k : ℕ} {f f' : Fin k → OffTest} (hf : IsDisjointList f)
    (hf' : ∀ l, IsRotationDerivative i j (f l).1 (f' l).1)
    (hsub : ∀ l, tsupport ((f' l).1 : Space → ℝ) ⊆ tsupport ((f l).1 : Space → ℝ)) :
    HasDerivAt (fun t => ⟪u, h.rotOp (planeRotation hij t) (Ψ (spinProduct f))⟫_ℝ)
      (∑ l, ⟪u, Ψ (spinProduct (Function.update f l (f' l)))⟫_ℝ) 0 := by
  classical
  obtain ⟨δ, hδ, h1, h2, h3, h4⟩ := hasDerivAt_integral_rotation hij hf hf' hsub
    (continuousOn_inner_pointVector h.inputs h.correlations h.maps h.one u k)
  have hdis : ∀ l, IsDisjointList (Function.update f l (f' l)) := fun l => by
    have h5 : ∀ m, tsupport ((Function.update f l (f' l) m).1 : Space → ℝ)
        ⊆ tsupport ((f m).1 : Space → ℝ) := fun m => by
      by_cases hml : m = l
      · subst hml
        rw [Function.update_self]
        exact hsub m
      · rw [Function.update_of_ne hml]
    exact ⟨fun m => (h5 m).trans (hf.1 m), fun m n hmn => (hf.2 m n hmn).mono (h5 m) (h5 n)⟩
  have hval : ∑ l, ⟪u, Ψ (spinProduct (Function.update f l (f' l)))⟫_ℝ
      = ∑ l, ∫ X : Fin k → Space, (∏ m, (Function.update f l (f' l) m).1 (X m))
        * ⟪u, pointVector Ψ X⟫_ℝ := Finset.sum_congr rfl fun l _ =>
    inner_spinProduct_eq_integral h.inputs h.correlations h.maps h.one u (hdis l)
  rw [hval]
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  have hrot : ∀ l, tsupport ((rotTest (planeRotation hij t) (f l)).1 : Space → ℝ)
      ⊆ Metric.cthickening (2 * δ) (tsupport ((f l).1 : Space → ℝ)) := fun l => by
    refine tsupport_subset_of_eq_zero Metric.isClosed_cthickening fun x hx => ?_
    rw [rotTest_apply h.maps]
    by_contra hne
    exact hx (h1 t ht l x hne)
  have hrd : IsDisjointList fun l => rotTest (planeRotation hij t) (f l) :=
    ⟨fun l => ((hrot l).trans (h2 l)).trans fun x hx => hx.2, fun l m hlm =>
      (h3 l m hlm).mono (hrot l) (hrot m)⟩
  rw [h.rotOp_product _ hf.1, inner_spinProduct_eq_integral h.inputs h.correlations h.maps h.one u hrd]
  simp only [rotTest_apply h.maps]
  rfl

/-- A vector whose pairings with a single spin are derivatives of those of `u` pairs with `σ` as `u`
pairs with the derivative of the spin at the origin. -/
theorem inner_spinZero_of_derivative (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {l : ℝ} (hl : l < Δ + 2)
    {u w : H} (hu : HasEnergy Δ vec l u) (i : Fin 3)
    (hw : ∀ f f' : OffTest, tsupport (f.1 : Space → ℝ) ⊆ unitBall →
      tsupport (f'.1 : Space → ℝ) ⊆ unitBall → IsDerivative i f.1 f'.1 →
        ⟪w, Ψ (MvPolynomial.X (0, f))⟫_ℝ = -⟪u, Ψ (MvPolynomial.X (0, f'))⟫_ℝ) :
    ⟪w, h.spinZero⟫_ℝ = ⟪u, h.spinOne i⟫_ℝ := by
  have hz : ∀ z : Space, z ≠ 0 → ‖z‖ < 1 → ⟪w, spinAt Ψ z⟫_ℝ = ⟪u, h.spinOne i⟫_ℝ := by
    intro z hz0 hz1
    have hX := const_mem_pointSet hz0 hz1
    have hconc := concentrates_pointBumps hX
    have hball := hconc.eventually_subset isOpen_puncturedBall hX.2
    have h1 := (tendsto_const_nhds (x := w)).inner (𝕜 := ℝ)
      (tendsto_pointBumps h.inputs h.correlations h.maps h.one hX)
    refine tendsto_nhds_unique h1 (Tendsto.congr' ?_ ((hconc.mass 0).mul_const ⟪u, h.spinOne i⟫_ℝ |>.trans
      (by rw [one_mul])))
    filter_upwards [hball] with n hn
    set f := pointBumps (fun _ : Fin 1 => z) n 0
    have hfb : tsupport (f.1 : Space → ℝ) ⊆ unitBall := (hn 0).trans fun x hx => hx.2
    obtain ⟨f', hf', hsub⟩ := exists_isDerivative i f
    rw [spinProduct, Fin.prod_univ_one, hw f f' hfb (hsub.trans hfb) hf',
      h.inner_spin_eq_integral u (hsub.trans hfb)]
    let L : Space →L[ℝ] ℝ := ∑ m, ⟪u, h.spinOne m⟫_ℝ • EuclideanSpace.proj (𝕜 := ℝ) m
    let G : Space → ℝ := fun y => ⟪u, h.spinZero⟫_ℝ + L y
    have hL : ∀ y, L y = ∑ m, y m * ⟪u, h.spinOne m⟫_ℝ := fun y => by
      simp only [L, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun m _ => mul_comm _ _
    have hGd : ∀ y, HasFDerivAt G L y := fun y => L.hasFDerivAt.const_add _
    have hLi : L (EuclideanSpace.single i 1) = ⟪u, h.spinOne i⟫_ℝ := by
      rw [hL]
      have h2 := sum_axis_smul i 1 fun m => ⟪u, h.spinOne m⟫_ℝ
      rw [one_smul, one_smul] at h2
      exact h2
    have hGc : Continuous G := continuous_const.add L.continuous
    have h2 : ∫ y, f'.1 y * ⟪u, spinAt Ψ y⟫_ℝ
        = ∫ y, fderiv ℝ (f.1 : Space → ℝ) y (EuclideanSpace.single i 1) * G y := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      change f'.1 y * _ = fderiv ℝ (f.1 : Space → ℝ) y (EuclideanSpace.single i 1) * G y
      rw [← hf' y]
      by_cases hy : y ∈ tsupport (f'.1 : Space → ℝ)
      · have hy1 := hfb (hsub hy)
        have hy0 : y ≠ 0 := fun h0 => f'.2.2 (h0 ▸ hy)
        rw [h.inner_spinAt_of_energy hl hu hy0 hy1]
        simp only [G, hL]
      · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]
    have h3 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := (f.1 : Space → ℝ)) (g := G) (v := EuclideanSpace.single i 1)
      (by
        have h4 : (fun x => fderiv ℝ (f.1 : Space → ℝ) x (EuclideanSpace.single i 1) * G x)
            = fun x => f'.1 x * G x := funext fun x => by rw [← hf' x]
        rw [h4]
        exact ((continuous_offTest f').mul hGc).integrable_of_hasCompactSupport f'.2.1.mul_right)
      (by
        simp only [(hGd _).fderiv]
        exact (integrable_offTest f).mul_const _)
      (((continuous_offTest f).mul hGc).integrable_of_hasCompactSupport f.2.1.mul_right)
      (fun x _ => (contDiff_offTest f).differentiable (by simp) x) fun y _ => (hGd y).differentiableAt
    rw [h2, ← h3]
    simp only [(hGd _).fderiv, hLi]
    rw [integral_mul_const]
  have h1 := (tendsto_const_nhds (x := w)).inner (𝕜 := ℝ)
    (h.tendsto_spinAt (r := 1 / 2) (by norm_num) (by norm_num))
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => (hz _ ?_ ?_).symm)
  · exact smul_ne_zero (jetStep_pos (by norm_num) n).ne' (axis_ne_zero 0)
  · have h2 := two_mul_jetStep_le (r := 1 / 2) (by norm_num) n
    have h3 := jetStep_pos (r := 1 / 2) (by norm_num) n
    rw [norm_smul, norm_axis, mul_one, Real.norm_of_nonneg h3.le]
    linarith

omit [CompleteSpace H] in
theorem update_val {k : ℕ} (f : Fin k → OffTest) (l : Fin k) (f' : OffTest) :
    Function.update (fun m => (f m).1) l f'.1 = fun m => (Function.update f l f' m).1 := by
  funext m
  by_cases hml : m = l
  · subst hml
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hml, Function.update_of_ne hml]

theorem spinZero_ne_zero (h : RadialSetup Δ E vec Ψ Ψ₂ Q) : h.spinZero ≠ 0 := fun h0 => by
  obtain ⟨r, C, -, -, -, hJ⟩ := h.spinExpansion
  have h1 := hJ.zero_zero
  rw [h0, inner_zero_left] at h1
  exact (pairConst_pos Δ).ne h1

/-- An odd vector of energy at most `Δ` that is orthogonal to `σ` vanishes. -/
theorem eq_zero_of_low_energy (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {l : ℝ} (hl : l ≤ Δ) {u : H}
    (hu : HasEnergy Δ vec l u) (hodd : IsSpinOdd vec u) (h0 : ⟪u, h.spinZero⟫_ℝ = 0) : u = 0 := by
  obtain ⟨σ', c, hc, hσ', -, -, hall⟩ := h.first.odd
  by_contra hne
  rcases hall l u hne hu hodd with ⟨-, a, ha⟩ | h1
  · have hσodd : IsSpinOdd vec h.spinZero := h.spinOdd_iff.mpr h.flipOp_spinStates.1
    rcases hall Δ h.spinZero h.spinZero_ne_zero h.energy_spinZero hσodd with ⟨-, b, hb⟩ | h2
    · rw [ha, hb, real_inner_smul_left, real_inner_smul_right] at h0
      have h3 : a ≠ 0 := fun h3 => hne (by rw [ha, h3, zero_smul])
      have h4 : b ≠ 0 := fun h4 => h.spinZero_ne_zero (by rw [hb, h4, zero_smul])
      have h5 : ⟪σ', σ'⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hσ'
      exact (mul_ne_zero h3 (mul_ne_zero h4 h5)) h0
    · linarith
  · linarith

/-- The spin-one lemma: three odd vectors of one energy `l`, `Δ < l ≤ Δ + 1`, that rotate as the
components of a vector and are orthogonal to the vectors `P_k` vanish. -/
theorem spin_one (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {l : ℝ} (hl1 : l ≤ Δ + 1) {u : Fin 3 → H}
    (hE : ∀ m, HasEnergy Δ vec l (u m)) (hodd : ∀ m, IsSpinOdd vec (u m))
    (hP : ∀ m k, ⟪u m, h.spinOne k⟫_ℝ = 0)
    (hrot : ∀ (i j : Fin 3) (hij : i ≠ j) (t : ℝ) (m : Fin 3),
      h.rotOp (planeRotation hij t) (u m) = ∑ k, (planePoint i j t (axis k)) m • u k) (m : Fin 3) :
    u m = 0 := by
  classical
  obtain ⟨P', K, J, hPK, -, hadj, hcomm, hK, hJ⟩ := h.generators
  have hΔ := h.inputs.limit.upper
  -- the special conformal generators annihilate the vectors
  have hK0 : ∀ i m, K i (u m) = 0 := fun i m => by
    have h1 := (hPK i l (u m) (hE m)).2
    refine h.eq_zero_of_low_energy (by linarith) h1 (fun k f hk hf => ?_) ?_
    · let F : Fin k → OffTest := fun n => ballOff (f n) (hf n)
      choose F' hF' hsub using fun n => exists_isDerivative i (F n)
      have h2 := hK i l (u m) (hE m) k (fun n => (F n).1) (fun n => (F' n).1) hf hF'
      refine h2.trans ?_
      rw [Finset.sum_eq_zero fun n _ => ?_, neg_zero]
      rw [update_val]
      refine hodd m k _ hk fun q => ?_
      by_cases hqn : q = n
      · subst hqn
        rw [Function.update_self]
        exact ballTest_of_subset _ ((hsub q).trans (tsupport_ballOff (hf q)))
      · rw [Function.update_of_ne hqn]
        exact hf q
    · rw [h.inner_spinZero_of_derivative (l := l) (by linarith) (hE m) i fun f f' hfb hfb' hff' => ?_]
      · exact hP m i
      · have h2 := hK i l (u m) (hE m) 1 (fun _ => f.1) (fun _ => f'.1)
          (fun _ => ballTest_of_subset _ hfb) fun _ => hff'
        rw [Fin.sum_univ_one] at h2
        have h3 : Function.update (fun _ : Fin 1 => f.1) 0 f'.1 = fun _ => f'.1 := by
          funext q
          rw [Subsingleton.elim q 0, Function.update_self]
        rw [h3, h.vec_eq (fun _ : Fin 1 => f) fun _ => hfb,
          h.vec_eq (fun _ : Fin 1 => f') fun _ => hfb'] at h2
        simpa only [spinProduct, Fin.prod_univ_one] using h2
  -- the rotation generators act as on the components of a vector
  have hJij : ∀ i j, i ≠ j → J i j (u j) = u i := fun i j hij => by
    refine h.ext fun k f hf => ?_
    choose f' hf' hsub using fun n => exists_isRotationDerivative i j (f n)
    have h1 := hJ i j l (u j) (hE j) k (fun n => (f n).1) (fun n => (f' n).1)
      (fun n => ballTest_of_subset _ (hf.1 n)) hf'
    rw [h.vec_eq f hf.1] at h1
    rw [h1]
    have h2 := h.hasDerivAt_inner_rotOp (u j) hij hf hf' hsub
    have h3 : (fun t => ⟪u j, h.rotOp (planeRotation hij t) (Ψ (spinProduct f))⟫_ℝ)
        = fun t => ∑ n, (planePoint i j (-t) (axis n)) j * ⟪u n, Ψ (spinProduct f)⟫_ℝ := by
      funext t
      have h4 := h.rotOp_adjoint (planeRotation hij t).symm (u j) (Ψ (spinProduct f))
      rw [LinearIsometryEquiv.symm_symm] at h4
      rw [← h4, planeRotation_symm, hrot, sum_inner]
      simp only [real_inner_smul_left]
    have h4 : HasDerivAt (fun t => ∑ n, (planePoint i j (-t) (axis n)) j * ⟪u n, Ψ (spinProduct f)⟫_ℝ)
        (∑ n, (-(planeVelocity i j (axis n)) j) * ⟪u n, Ψ (spinProduct f)⟫_ℝ) 0 := by
      refine HasDerivAt.fun_sum fun n _ => HasDerivAt.mul_const ?_ _
      have h5 := hasDerivAt_planePoint_zero (i := i) (j := j) (axis n)
      have h6 : HasDerivAt (fun t => planePoint i j t (axis n) j) (planeVelocity i j (axis n) j) (-0) := by
        rw [neg_zero]
        exact ((EuclideanSpace.proj (𝕜 := ℝ) j : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 h5)
      have h7 := HasDerivAt.scomp (h := fun t : ℝ => -t) 0 h6 (hasDerivAt_neg 0)
      rw [neg_one_smul] at h7
      exact h7
    rw [h3] at h2
    have h5 := h2.unique h4
    have hvel : ∀ n, -(planeVelocity i j (axis n)) j = if i = n then 1 else 0 := fun n => by
      simp only [planeVelocity, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, axis_apply,
        if_neg hij.symm, if_true, mul_zero, mul_one, zero_sub, neg_neg]
    simp only [hvel, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h5
    rw [← h5]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [update_val, h.vec_eq]
    intro q
    by_cases hqn : q = n
    · subst hqn
      rw [Function.update_self]
      exact (hsub q).trans (hf.1 q)
    · rw [Function.update_of_ne hqn]
      exact hf.1 q
  have hJii : ∀ i, J i i (u i) = 0 := fun i => by
    refine h.ext fun k f hf => ?_
    have h1 := hJ i i l (u i) (hE i) k (fun n => (f n).1) (fun _ => (0 : OffTest).1)
      (fun n => ballTest_of_subset _ (hf.1 n)) fun n x => by
        rw [sub_self]
        rfl
    rw [h.vec_eq f hf.1] at h1
    rw [h1, inner_zero_left]
    refine Finset.sum_eq_zero fun n _ => ?_
    have hb : ∀ q, tsupport ((Function.update f n (0 : OffTest) q).1 : Space → ℝ) ⊆ unitBall := by
      intro q
      by_cases hqn : q = n
      · subst hqn
        rw [Function.update_self]
        have h2 : tsupport (((0 : OffTest).1 : 𝓢(Space, ℝ)) : Space → ℝ) = ∅ :=
          tsupport_eq_empty_iff.mpr rfl
        rw [h2]
        exact empty_subset _
      · rw [Function.update_of_ne hqn]
        exact hf.1 q
    rw [update_val, h.vec_eq _ hb]
    have h2 : Ψ (spinProduct (Function.update f n (0 : OffTest))) = Ψ 0 :=
      realization_congr h.maps h.one (inRegion_spinProduct hb) (Subalgebra.zero_mem _) fun ω => by
        rw [spinProduct, point_fieldEval_prod, Finset.prod_eq_zero (Finset.mem_univ n)]
        · exact (map_zero _).symm
        · rw [point_fieldEval_X, Function.update_self]
          exact map_zero (ω 0)
    rw [h2, map_zero, inner_zero_right]
  -- the norm of the divergence
  have hP'0 : ∀ j, P' j 0 = 0 := fun j => by
    have h0 : HasEnergy Δ vec 0 (0 : H) := fun s _ _ k f f' _ _ => by
      rw [inner_zero_left, inner_zero_left, mul_zero]
    have h1 := hadj j 0 (0 + 1) 0 (P' j 0) h0 (hPK j 0 0 h0).1
    rw [inner_zero_left] at h1
    exact inner_self_eq_zero.mp h1
  have hterm : ∀ i j, ⟪P' i (u i), P' j (u j)⟫_ℝ = if i = j then 2 * l * ⟪u i, u i⟫_ℝ
      else -2 * ⟪u i, u i⟫_ℝ := fun i j => by
    have h1 := hcomm i j l (u j) (hE j)
    rw [hK0, hP'0, sub_zero] at h1
    rw [hadj i l (l + 1) (u i) (P' j (u j)) (hE i) (hPK j l (u j) (hE j)).1, h1]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl, hJii, smul_zero, sub_zero, real_inner_smul_right]
    · rw [if_neg hij, if_neg hij, hJij i j hij, zero_sub, inner_neg_right, real_inner_smul_right]
      ring
  have hsum : ⟪∑ i, P' i (u i), ∑ j, P' j (u j)⟫_ℝ = (2 * l - 4) * ∑ i, ⟪u i, u i⟫_ℝ := by
    simp only [Fin.sum_univ_three, inner_add_left, inner_add_right, hterm]
    simp
    ring
  have h1 : 0 ≤ (2 * l - 4) * ∑ i, ⟪u i, u i⟫_ℝ := by
    rw [← hsum]
    exact real_inner_self_nonneg
  have h2 : 0 ≤ ∑ i, ⟪u i, u i⟫_ℝ := Finset.sum_nonneg fun i _ => real_inner_self_nonneg
  have h3 : ∑ i, ⟪u i, u i⟫_ℝ = 0 := by
    refine le_antisymm ?_ h2
    nlinarith
  exact inner_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => real_inner_self_nonneg).mp h3 m (Finset.mem_univ m))

end RadialSetup

end Setup

end IsingMag
