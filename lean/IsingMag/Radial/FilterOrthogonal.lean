-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.FilterEigen

/-!
# Products of overlaps between orthogonal vectors

A product of an even number of overlaps in disjoint balls is a limit in mean of even bounded filters, by
clipping every overlap.  So its matrix elements between a common eigenvector of the filters and an
orthogonal vector of the first even energy vanish.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

namespace OverlapFilter

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

/-- The clipped value, between `-R` and `R`. -/
noncomputable def clipAt (R x : ℝ) : ℝ := max (-R) (min R x)

theorem clipAt_neg {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : clipAt R (-x) = -clipAt R x := by
  unfold clipAt
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem abs_clipAt_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clipAt R x| ≤ R := by
  unfold clipAt
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem abs_clipAt_le_abs {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clipAt R x| ≤ |x| := by
  unfold clipAt
  rw [abs_le]
  constructor
  · refine le_trans ?_ (le_max_right _ _)
    exact le_min (by linarith [abs_nonneg x]) (neg_abs_le x)
  · exact max_le (by linarith [abs_nonneg x]) ((min_le_right _ _).trans (le_abs_self x))

theorem clipAt_eq {R x : ℝ} (h : |x| ≤ R) : clipAt R x = x := by
  unfold clipAt
  rw [min_eq_right ((le_abs_self x).trans h), max_eq_right (abs_le.mp h).1]

theorem continuous_clipAt (R : ℝ) : Continuous (clipAt R) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem orthogonal_filters (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) {v w : firstSpace Δ E vec}
    (hv : ∀ M, IsFilterMatrix Δ E vec Ψ₂ Q M → ∃ m : ℝ, M v = m • v) (hvw : ⟪w, v⟫_ℝ = 0) {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (f : Filt s)
    {T : UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
    (hT : IsOp Δ Ψ₂ s (f.val Q) T) : ⟪iotaL Δ E vec w, T (iotaL Δ E vec v)⟫_ℝ = 0 := by
  obtain ⟨o⟩ := exists_ops hS
  obtain ⟨C₀, hC₀⟩ := f.bdd
  set C := |C₀| + 1 with hC
  have hCpos : 0 < C := by positivity
  have hfC (y) : |f.Θ y| ≤ C := (hC₀ y).trans (by linarith [le_abs_self C₀])
  let g : Filt s :=
    { m := f.m, φ := f.φ, Θ := fun y => (2 * C)⁻¹ * f.Θ y + 1 / 2, a := f.a, b := f.b
      cont := (continuous_const.mul f.cont).add continuous_const
      bdd := ⟨(2 * C)⁻¹ * C + 1 / 2, fun y => by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * C)⁻¹), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have := hfC y
        gcongr⟩
      even := fun y => by rw [f.even]
      lt_a := f.lt_a, a_le_b := f.a_le_b, b_lt := f.b_lt, supp := f.supp }
  have hg (y) : 0 ≤ g.Θ y ∧ g.Θ y ≤ 1 := by
    have h1 := abs_le.mp (hfC y)
    have h2 : (2 * C)⁻¹ * C = 1 / 2 := by field_simp
    have h3 : (2 * C)⁻¹ * (-C) ≤ (2 * C)⁻¹ * f.Θ y :=
      mul_le_mul_of_nonneg_left h1.1 (by positivity)
    have h4 : (2 * C)⁻¹ * f.Θ y ≤ (2 * C)⁻¹ * C := mul_le_mul_of_nonneg_left h1.2 (by positivity)
    change 0 ≤ (2 * C)⁻¹ * f.Θ y + 1 / 2 ∧ (2 * C)⁻¹ * f.Θ y + 1 / 2 ≤ 1
    constructor <;> linarith
  have hop : IsOp Δ Ψ₂ s (g.val Q) ((2 * C)⁻¹ • T + (1 / 2 : ℝ) • o.S₂ s) := by
    have h1 := hT.linear (isOp_one hS.integrable hS.two hs hs1.le (o.S₂_apply s hs hs1.le))
      (2 * C)⁻¹ (1 / 2)
    have h2 : (fun ω => (2 * C)⁻¹ * f.val Q ω + 1 / 2 * 1) = g.val Q := by
      funext ω
      change _ = (2 * C)⁻¹ * f.Θ _ + 1 / 2
      rw [mul_one]
      rfl
    rwa [h2] at h1
  have h1 := eigen_orthogonal hS hv hvw hs hs1 hg hop
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    S₂_iotaL hS o hs hs1.le, real_inner_smul_right, inner_iotaL hS, hvw, mul_zero, mul_zero,
    add_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left (by positivity)

/-- The clipped product of an even number of overlaps. -/
noncomputable def clipFilt {s a b : ℝ} (hsa : s < a) (hab : a ≤ b) (hb : b < 1) {m : ℕ}
    (φ : Fin (2 * m) → OffTest) (hφ : ∀ j, tsupport ((φ j).1 : Space → ℝ) ⊆ closedShell a b) (R : ℕ) :
    Filt s where
  m := 2 * m
  φ := φ
  Θ := fun y => ∏ j, clipAt R (y j)
  a := a
  b := b
  cont := continuous_finsetProd _ fun j _ => (continuous_clipAt R).comp (continuous_apply j)
  bdd := ⟨∏ _j : Fin (2 * m), (R : ℝ), fun y => by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun j _ => abs_nonneg _)
      fun j _ => abs_clipAt_le (Nat.cast_nonneg R) _⟩
  even := fun y => by
    simp only [Pi.neg_apply, clipAt_neg (Nat.cast_nonneg R)]
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, pow_mul]
    simp
  lt_a := hsa
  a_le_b := hab
  b_lt := hb
  supp := hφ

/-- The matrix elements of an even number of overlaps vanish. -/
theorem overlapOrthogonal_of_eigen (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) {v w : firstSpace Δ E vec}
    (hv : ∀ M, IsFilterMatrix Δ E vec Ψ₂ Q M → ∃ m : ℝ, M v = m • v) (hvw : ⟪w, v⟫_ℝ = 0) :
    OverlapOrthogonal Δ vec Ψ₂ Q (v : H) (w : H) := by
  intro m x r s a b φ θ hr hs hsa hab hb hθ hdisj hsub hφ p T hp hlim hT
  have hs1 : s < 1 := hsa.trans_le (hab.trans hb.le)
  rw [eq_scaleMap hs hθ] at hT
  set μ := copiesLaw (Fin 2) with hμ
  let q : (Fin 2 → TemperedField) → ℝ := fun ω => ∏ j, Q (φ j) ω
  have hball : (⋃ j, Metric.ball (x j) r) ⊆ closedShell a b :=
    iUnion_subset fun j => Metric.ball_subset_closedBall.trans (hsub j)
  have hφs (j) : tsupport ((φ j).1 : Space → ℝ) ⊆ closedShell a b :=
    (hφ j).trans (Metric.ball_subset_closedBall.trans (hsub j))
  have hq : InMeanClosure 2 (closedShell a b) q :=
    closure_mono hball (hS.overlap.separated (2 * m) x r φ hr hdisj hφ).1
  let f : ℕ → Filt s := fun R => clipFilt hsa hab hb φ hφs R
  have hfcl (R : ℕ) : InMeanClosure 2 (closedShell a b) ((f R).val Q) :=
    closure_mono hball (hS.overlap.filter (2 * m) φ (f R).Θ _
      (isOpen_iUnion fun j => Metric.isOpen_ball)
      (fun j => (hφ j).trans (subset_iUnion (fun j => Metric.ball (x j) r) j)) (f R).cont (f R).bdd)
  obtain ⟨C, hC, hop⟩ := exists_op hS.integrable hS.mixing hS.shell hS.two hs hsa hab hb
  have hclip : Tendsto (fun R : ℕ => ∫ ω, |(f R).val Q ω - q ω| ∂μ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℕ => ∫ ω, |(f R).val Q ω - q ω| ∂μ) atTop
        (𝓝 (∫ _ω : Fin 2 → TemperedField, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun ω => 2 * |q ω|)
        (fun R => ((hfcl R).1.sub hq.1).abs.aestronglyMeasurable) (hq.1.abs.const_mul 2)
        (fun R => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
      · rw [Real.norm_eq_abs, abs_abs]
        refine (abs_sub _ _).trans ?_
        have h2 : |(f R).val Q ω| ≤ |q ω| := by
          change |∏ j, clipAt R (Q (φ j) ω)| ≤ |∏ j, Q (φ j) ω|
          rw [Finset.abs_prod, Finset.abs_prod]
          exact Finset.prod_le_prod₀ (fun j _ => abs_nonneg _)
            fun j _ => abs_clipAt_le_abs (Nat.cast_nonneg R) _
        linarith
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_ge (∑ j, |Q (φ j) ω|)
        filter_upwards [eventually_ge_atTop N] with R hR
        have h2 : (f R).val Q ω = q ω := by
          change ∏ j, clipAt R (Q (φ j) ω) = ∏ j, Q (φ j) ω
          refine Finset.prod_congr rfl fun j _ => clipAt_eq ?_
          have h3 : |Q (φ j) ω| ≤ ∑ j, |Q (φ j) ω| :=
            Finset.single_le_sum (f := fun j => |Q (φ j) ω|) (fun j _ => abs_nonneg _)
              (Finset.mem_univ j)
          have h4 : (N : ℝ) ≤ R := Nat.cast_le.mpr hR
          linarith
        rw [h2, sub_self, abs_zero]
    simpa using h1
  -- the bound for one approximation and one clipped product
  have hbound (k R : ℕ) : |⟪iotaL Δ E vec w, T k (iotaL Δ E vec v)⟫_ℝ|
      ≤ ‖w‖ * ‖v‖ * C * (∫ ω, |q ω - fieldEval (p k) ω| ∂μ + ∫ ω, |(f R).val Q ω - q ω| ∂μ) := by
    obtain ⟨S, hS', -⟩ := hop _ (hfcl R)
    obtain ⟨D, hD, hDn⟩ := hop _ (closure_sub hS.integrable (closure_poly hS.integrable (hp k)) (hfcl R))
    have h1 := isOp_poly hS.integrable hS.two hs hs1.le
      (region_mono (shell_subset_ball hb) (hp k)) (hT k)
    have h2 : D = T k - S := by
      refine hD.unique hS.two ?_
      have h3 := h1.linear hS' 1 (-1)
      have h4 : (fun ω => 1 * fieldEval (p k) ω + -1 * (f R).val Q ω)
          = fun ω => fieldEval (p k) ω - (f R).val Q ω := by funext ω; ring
      have h5 : (1 : ℝ) • T k + (-1 : ℝ) • S = T k - S := by
        rw [one_smul, neg_one_smul, sub_eq_add_neg]
      rwa [h4, h5] at h3
    have h3 := orthogonal_filters hS hv hvw hs hs1 (f R) hS'
    have h4 : ⟪iotaL Δ E vec w, T k (iotaL Δ E vec v)⟫_ℝ
        = ⟪iotaL Δ E vec w, D (iotaL Δ E vec v)⟫_ℝ := by
      rw [h2, ContinuousLinearMap.sub_apply, inner_sub_right, h3, sub_zero]
    rw [h4]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h5 := D.le_opNorm (iotaL Δ E vec v)
    rw [norm_iotaL hS] at h5 ⊢
    have h6 : ∫ ω, |fieldEval (p k) ω - (f R).val Q ω| ∂μ
        ≤ ∫ ω, |q ω - fieldEval (p k) ω| ∂μ + ∫ ω, |(f R).val Q ω - q ω| ∂μ := by
      have hi : Integrable (fun ω => |(f R).val Q ω - q ω|) μ := ((hfcl R).1.sub hq.1).abs
      rw [← integral_add (error_integrable hS.integrable hq.1 (p k)) hi]
      refine integral_mono ((poly_integrable' hS.integrable (p k)).sub (hfcl R).1).abs
        ((error_integrable hS.integrable hq.1 (p k)).add hi) fun ω => ?_
      change |fieldEval (p k) ω - (f R).val Q ω|
        ≤ |q ω - fieldEval (p k) ω| + |(f R).val Q ω - q ω|
      rw [abs_sub_comm (q ω), abs_sub_comm ((f R).val Q ω)]
      exact abs_sub_le _ _ _
    calc ‖w‖ * ‖D (iotaL Δ E vec v)‖ ≤ ‖w‖ * (‖D‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
      _ ≤ ‖w‖ * ((C * (∫ ω, |q ω - fieldEval (p k) ω| ∂μ + ∫ ω, |(f R).val Q ω - q ω| ∂μ)) * ‖v‖) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hDn.trans ?_)
            (norm_nonneg _)) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left h6 hC.le
      _ = _ := by ring
  have hzero : Tendsto (fun k => ⟪iotaL Δ E vec w, T k (iotaL Δ E vec v)⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k => ‖w‖ * ‖v‖ * C * ∫ ω, |q ω - fieldEval (p k) ω| ∂μ)
      (fun k => ?_) (by simpa using hlim.const_mul (‖w‖ * ‖v‖ * C))
    have h1 := (hclip.const_add (∫ ω, |q ω - fieldEval (p k) ω| ∂μ)).const_mul (‖w‖ * ‖v‖ * C)
    rw [add_zero] at h1
    exact ge_of_tendsto' h1 fun R => hbound k R
  have hwedge (u : firstSpace Δ E vec) : wedgeVacuum vec (u : H) = √2 • iotaL Δ E vec u := by
    change _ = √2 • ((√2)⁻¹ • (pair (u : H) (vacuum vec) - pair (vacuum vec) (u : H)))
    rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    unfold wedgeVacuum pair
    rw [UniformSpace.Completion.coe_sub]
  have h2 := hzero.const_mul (√2 * √2)
  rw [mul_zero] at h2
  refine h2.congr fun k => ?_
  rw [hwedge, hwedge, map_smul, real_inner_smul_left, real_inner_smul_right, mul_assoc]

end OverlapFilter

end IsingMag
