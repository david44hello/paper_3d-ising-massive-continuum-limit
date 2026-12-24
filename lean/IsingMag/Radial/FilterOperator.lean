-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.FilterMixing

/-!
# The operator of a function of a shell

A limit in mean `q` of polynomials of a shell acts on a realization: scale by `s`, then multiply by `q`.
The operator is determined by its matrix elements between polynomials, which are means of `q` times the
inverted left polynomial and the scaled right polynomial.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace

namespace IsingMag

namespace OverlapFilter

variable {Δ : ℝ} {n : ℕ} {𝓗 : Type} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
  {Ψ : FieldPoly (Fin n) →ₗ[ℝ] 𝓗}

/-- `T` is the operator of `q` after scaling by `s`. -/
def IsOp (Δ : ℝ) (Ψ : FieldPoly (Fin n) →ₗ[ℝ] 𝓗) (s : ℝ) (q : (Fin n → TemperedField) → ℝ)
    (T : 𝓗 →L[ℝ] 𝓗) : Prop :=
  ∀ U W, InRegion unitBall U → InRegion unitBall W →
    Integrable (fun ω => fieldEval (mapTests (invMap Δ) W) ω * q ω *
      fieldEval (mapTests (scaleMap Δ s) U) ω) (copiesLaw (Fin n)) ∧
    ⟪Ψ W, T (Ψ U)⟫_ℝ = ∫ ω, fieldEval (mapTests (invMap Δ) W) ω * q ω *
      fieldEval (mapTests (scaleMap Δ s) U) ω ∂copiesLaw (Fin n)

theorem IsOp.unique (hΨ : IsRealization Δ n Ψ) {s : ℝ} {q : (Fin n → TemperedField) → ℝ}
    {S T : 𝓗 →L[ℝ] 𝓗} (hS : IsOp Δ Ψ s q S) (hT : IsOp Δ Ψ s q T) : S = T :=
  operator_ext hΨ fun U hU => vector_ext hΨ fun W hW =>
    (hS U W hU hW).2.trans (hT U W hU hW).2.symm

theorem IsOp.linear {s : ℝ} {q q' : (Fin n → TemperedField) → ℝ} {S T : 𝓗 →L[ℝ] 𝓗}
    (hS : IsOp Δ Ψ s q S) (hT : IsOp Δ Ψ s q' T) (c c' : ℝ) :
    IsOp Δ Ψ s (fun ω => c * q ω + c' * q' ω) (c • S + c' • T) := by
  intro U W hU hW
  obtain ⟨h1, h2⟩ := hS U W hU hW
  obtain ⟨h3, h4⟩ := hT U W hU hW
  have h5 : (fun ω => fieldEval (mapTests (invMap Δ) W) ω * (c * q ω + c' * q' ω) *
      fieldEval (mapTests (scaleMap Δ s) U) ω)
      = fun ω => c * (fieldEval (mapTests (invMap Δ) W) ω * q ω *
          fieldEval (mapTests (scaleMap Δ s) U) ω)
        + c' * (fieldEval (mapTests (invMap Δ) W) ω * q' ω *
          fieldEval (mapTests (scaleMap Δ s) U) ω) := by
    funext ω; ring
  rw [h5]
  refine ⟨(h1.const_mul c).add (h3.const_mul c'), ?_⟩
  rw [integral_add (h1.const_mul c) (h3.const_mul c'), integral_const_mul, integral_const_mul,
    ← h2, ← h4]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right,
    real_inner_smul_right]

/-- The operator that multiplies by a polynomial. -/
theorem isOp_poly (hint : PolyIntegrable) (hΨ : IsRealization Δ n Ψ) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) {p : FieldPoly (Fin n)} (hp : InRegion unitBall p) {T : 𝓗 →L[ℝ] 𝓗}
    (hT : ∀ U, InRegion unitBall U → T (Ψ U) = Ψ (p * mapTests (scaleMap Δ s) U)) :
    IsOp Δ Ψ s (fieldEval p) T := by
  intro U W hU hW
  have h : (fun ω => fieldEval (mapTests (invMap Δ) W) ω * fieldEval p ω *
      fieldEval (mapTests (scaleMap Δ s) U) ω)
      = fieldEval (mapTests (invMap Δ) W * (p * mapTests (scaleMap Δ s) U)) := by
    funext ω; rw [eval_mul, eval_mul]; ring
  rw [h, hT U hU, hΨ.inner_eq _ (invMap_spec Δ) W _ hW (region_mul hp (scale_ball hs hs1 hU))]
  exact ⟨poly_integrable' hint _, rfl⟩

theorem isOp_one (hint : PolyIntegrable) (hΨ : IsRealization Δ n Ψ) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) {T : 𝓗 →L[ℝ] 𝓗}
    (hT : ∀ U, InRegion unitBall U → T (Ψ U) = Ψ (mapTests (scaleMap Δ s) U)) :
    IsOp Δ Ψ s (fun _ => 1) T := by
  have h := isOp_poly hint hΨ hs hs1 (region_one (U := unitBall)) (T := T)
    fun U hU => by rw [one_mul, hT U hU]
  have h2 : (fieldEval (1 : FieldPoly (Fin n))) = fun _ => 1 := funext fun ω => eval_one ω
  rwa [h2] at h

/-- The outer and inner polynomials of a matrix element, with their mixing constant. -/
theorem matrix_mixing (hmix : FieldMixing) {s a b : ℝ} (hs : 0 < s) (hsa : s < a) (hab : a ≤ b)
    (hb : b < 1) {U W : FieldPoly (Fin n)} (hU : InRegion unitBall U) (hW : InRegion unitBall W) :
    ∃ K : ℝ, 0 < K ∧ ∀ p : FieldPoly (Fin n), InRegion (closedShell a b) p →
      absMean (mapTests (invMap Δ) W * p * mapTests (scaleMap Δ s) U)
        ≤ K * (absMean (mapTests (invMap Δ) W) * absMean (mapTests (scaleMap Δ s) U))
          * absMean p := by
  obtain ⟨β, hβ, hβ1, hWβ⟩ := ball_radius hW
  obtain ⟨γ, hγ, hγ1, hUγ⟩ := ball_radius hU
  obtain ⟨K, hK, h⟩ := three_mixing hmix n (mul_pos hs hγ)
    (lt_trans (mul_lt_of_lt_one_right hs hγ1) hsa) hab (hb.trans ((one_lt_inv₀ hβ).mpr hβ1))
  exact ⟨K, hK, fun p hp => h _ p _ (inv_region hWβ) hp (scale_region hs hUγ)⟩

/-- Every limit in mean of polynomials of a shell has an operator, with norm at most a constant times
the absolute mean. -/
theorem exists_op [CompleteSpace 𝓗] (hint : PolyIntegrable) (hmix : FieldMixing)
    (hshell : ShellOperators Δ) (hΨ : IsRealization Δ n Ψ) {s a b : ℝ} (hs : 0 < s) (hsa : s < a)
    (hab : a ≤ b) (hb : b < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ q, InMeanClosure n (closedShell a b) q →
      ∃ T : 𝓗 →L[ℝ] 𝓗, IsOp Δ Ψ s q T ∧ ‖T‖ ≤ C * ∫ ω, |q ω| ∂copiesLaw (Fin n) := by
  obtain ⟨C, hC, h⟩ := hshell n s a b hs hsa hab hb
  have hs1 : s ≤ 1 := (hsa.trans_le (hab.trans hb.le)).le
  replace h := h 𝓗 Ψ hΨ (scaleMap Δ s) (scaleMap_spec Δ hs)
  refine ⟨C, hC, fun q hq => ?_⟩
  obtain ⟨p, hp, hpk, hp0⟩ := closure_seq hq
  choose T hT hTU using fun k => h (p k) (hp k)
  have herr (k l : ℕ) : absMean (p k - p l) ≤ 1 / ((k : ℝ) + 1) + 1 / ((l : ℝ) + 1) := by
    have h1 : absMean (p k - p l) ≤ ∫ ω, (|q ω - fieldEval (p k) ω| + |q ω - fieldEval (p l) ω|)
        ∂copiesLaw (Fin n) := by
      refine integral_mono (poly_integrable' hint _).abs ((error_integrable hint hq.1 _).add
        (error_integrable hint hq.1 _)) fun ω => ?_
      change |fieldEval (p k - p l) ω| ≤ _
      rw [eval_sub, abs_sub_comm (q ω) (fieldEval (p k) ω)]
      exact abs_sub_le _ _ _
    rw [integral_add (error_integrable hint hq.1 _) (error_integrable hint hq.1 _)] at h1
    linarith [hpk k, hpk l]
  have hdiff (k l : ℕ) : ‖T k - T l‖ ≤ C * absMean (p k - p l) := by
    obtain ⟨S, hS, hSU⟩ := h (p k - p l) (region_sub (hp k) (hp l))
    have h1 : T k - T l = S := operator_ext hΨ fun U hU => by
      rw [ContinuousLinearMap.sub_apply, hTU k U hU, hTU l U hU, hSU U hU, ← map_sub, sub_mul]
    rwa [h1]
  have hcauchy : CauchySeq T := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => C * (2 * (1 / ((N : ℝ) + 1)))) (fun k l N hk hl => ?_) ?_
    · rw [dist_eq_norm]
      refine (hdiff k l).trans (mul_le_mul_of_nonneg_left ((herr k l).trans ?_) hC.le)
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      have h2 : 1 / ((l : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      linarith
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2).const_mul C
  obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨S, fun U W hU hW => ?_, ?_⟩
  · obtain ⟨K, hK, hKp⟩ := matrix_mixing (Δ := Δ) hmix hs hsa hab hb hU hW
    refine ⟨(closure_mixing hint hK hKp hq).1, ?_⟩
    have h1 : Tendsto (fun k => ⟪Ψ W, T k (Ψ U)⟫_ℝ) atTop (𝓝 ⟪Ψ W, S (Ψ U)⟫_ℝ) :=
      ((continuous_const.inner (ContinuousLinearMap.apply ℝ 𝓗 (Ψ U)).continuous).tendsto S).comp hS
    refine tendsto_nhds_unique h1 ?_
    have h2 (k : ℕ) := (isOp_poly hint hΨ hs hs1 (region_mono (shell_subset_ball hb) (hp k))
      (hTU k) U W hU hW)
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
      (by simpa using hp0.const_mul (K * (absMean (mapTests (invMap Δ) W : FieldPoly (Fin n))
        * absMean (mapTests (scaleMap Δ s) U : FieldPoly (Fin n))))))
    have h3 := closure_mixing hint hK hKp (closure_sub hint hq (closure_poly hint (hp k)))
    rw [dist_comm, Real.dist_eq, (h2 k).2,
      ← integral_sub (closure_mixing hint hK hKp hq).1 (h2 k).1]
    refine (abs_integral_le_integral_abs).trans (le_trans (le_of_eq ?_) h3.2)
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change |_| = |_|
    congr 1
    ring
  · have h4 : Tendsto (fun k : ℕ => C * (∫ ω, |q ω| ∂copiesLaw (Fin n) + 1 / ((k : ℝ) + 1))) atTop
        (𝓝 (C * ∫ ω, |q ω| ∂copiesLaw (Fin n))) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_add
        (∫ ω, |q ω| ∂copiesLaw (Fin n))).const_mul C
    refine le_of_tendsto_of_tendsto' hS.norm h4 fun k => ?_
    · refine (hT k).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      have h1 : absMean (p k) ≤ ∫ ω, (|q ω| + |q ω - fieldEval (p k) ω|) ∂copiesLaw (Fin n) := by
        refine integral_mono (poly_integrable' hint _).abs ((abs_integrable hq.1).add
          (error_integrable hint hq.1 _)) fun ω => ?_
        have h2 := abs_sub (q ω) (q ω - fieldEval (p k) ω)
        rwa [sub_sub_cancel] at h2
      rw [integral_add (abs_integrable hq.1) (error_integrable hint hq.1 _)] at h1
      linarith [hpk k]

/-- An operator with matrix elements `∫ (W inverted) q (U scaled)` followed by the operator of a
bounded function: the product rule. -/
theorem isOp_comp [CompleteSpace 𝓗] (hint : PolyIntegrable) (hmix : FieldMixing)
    (hshell : ShellOperators Δ) (hΨ : IsRealization Δ n Ψ) {s₁ s₂ a b : ℝ} (hs₁ : 0 < s₁)
    (hs₁1 : s₁ < 1) (hs₂ : 0 < s₂) (hsa : s₂ < a) (hab : a ≤ b) (hb : b < 1)
    {q₁ q₂ q₂' : (Fin n → TemperedField) → ℝ} {T₁ T₂ : 𝓗 →L[ℝ] 𝓗} (h₁ : IsOp Δ Ψ s₁ q₁ T₁)
    (h₂ : IsOp Δ Ψ s₂ q₂ T₂) {C₁ : ℝ} (hq₁ : ∀ ω, |q₁ ω| ≤ C₁)
    (hq₁m : AEStronglyMeasurable q₁ (copiesLaw (Fin n)))
    (hq₂ : InMeanClosure n (closedShell a b) q₂) (hq₂' : Integrable q₂' (copiesLaw (Fin n)))
    (htr : ∀ p : FieldPoly (Fin n),
      ∫ ω, |q₂' ω - fieldEval (mapTests (scaleMap Δ s₁) p) ω| ∂copiesLaw (Fin n)
        = ∫ ω, |q₂ ω - fieldEval p ω| ∂copiesLaw (Fin n)) :
    IsOp Δ Ψ (s₁ * s₂) (fun ω => q₁ ω * q₂' ω) (T₁ ∘L T₂) := by
  intro U W hU hW
  set A : FieldPoly (Fin n) := mapTests (invMap Δ) W with hA
  set B : FieldPoly (Fin n) := mapTests (scaleMap Δ (s₁ * s₂)) U with hB
  have hB' : mapTests (scaleMap Δ s₁) (mapTests (scaleMap Δ s₂) U) = B := by
    rw [hB]
    unfold mapTests
    rw [MvPolynomial.rename_rename]
    congr 1
    congr 1
    funext x
    exact congrArg (Prod.mk x.1) (scaleMap_mul hs₁ hs₂ x.2)
  have hs₂1 : s₂ < 1 := hsa.trans_le (hab.trans hb.le)
  obtain ⟨p, hp, hpk, hp0⟩ := closure_seq hq₂
  have hcl : InMeanClosure n (closedShell (s₁ * a) (s₁ * b)) q₂' := by
    refine ⟨hq₂', fun ε hε => ?_⟩
    obtain ⟨r, hr, hr2⟩ := hq₂.2 ε hε
    exact ⟨_, scale_shell hs₁ hr, by rw [htr]; exact hr2⟩
  have hb0 : 0 < b := hs₂.trans (hsa.trans_le hab)
  obtain ⟨K, hK, hKp⟩ := matrix_mixing (Δ := Δ) hmix (mul_pos hs₁ hs₂)
    (mul_lt_mul_of_pos_left hsa hs₁) (mul_le_mul_of_nonneg_left hab hs₁.le)
    (show s₁ * b < 1 by nlinarith) hU hW
  have hmain := closure_mixing hint hK hKp hcl
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (hq₁ fun _ => 0)
  have hrw (r : (Fin n → TemperedField) → ℝ) (ω) : fieldEval A ω * (q₁ ω * r ω) * fieldEval B ω
      = q₁ ω * (fieldEval A ω * r ω * fieldEval B ω) := by ring
  have hbd {r : (Fin n → TemperedField) → ℝ}
      (hr : Integrable (fun ω => fieldEval A ω * r ω * fieldEval B ω) (copiesLaw (Fin n))) :
      Integrable (fun ω => q₁ ω * (fieldEval A ω * r ω * fieldEval B ω)) (copiesLaw (Fin n)) :=
    hr.bdd_mul hq₁m (Eventually.of_forall hq₁)
  simp only [hrw]
  refine ⟨hbd hmain.1, ?_⟩
  obtain ⟨C, hC, hop⟩ := exists_op hint hmix hshell hΨ hs₂ hsa hab hb
  -- the vectors of the approximations converge
  have hvec : Tendsto (fun k => Ψ (p k * mapTests (scaleMap Δ s₂) U)) atTop (𝓝 (T₂ (Ψ U))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hle (k : ℕ) : ‖Ψ (p k * mapTests (scaleMap Δ s₂) U) - T₂ (Ψ U)‖
        ≤ (C * ∫ ω, |q₂ ω - fieldEval (p k) ω| ∂copiesLaw (Fin n)) * ‖Ψ U‖ := by
      obtain ⟨S, hS, hSn⟩ := hop _ (closure_sub hint hq₂ (closure_poly hint (hp k)))
      have h1 : S (Ψ U) = T₂ (Ψ U) - Ψ (p k * mapTests (scaleMap Δ s₂) U) := by
        refine vector_ext hΨ fun X hX => ?_
        have h2 := h₂ U X hU hX
        have h3 := hΨ.inner_eq _ (invMap_spec Δ) X (p k * mapTests (scaleMap Δ s₂) U) hX
          (region_mul (region_mono (shell_subset_ball hb) (hp k)) (scale_ball hs₂ hs₂1.le hU))
        have h4 := poly_integrable' hint
          (mapTests (invMap Δ) X * (p k * mapTests (scaleMap Δ s₂) U))
        rw [inner_sub_right, h3, h2.2, (hS U X hU hX).2]
        unfold fieldMean
        rw [← integral_sub h2.1 h4]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only [eval_mul]
        ring
      rw [norm_sub_rev, ← h1]
      exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_right hSn (norm_nonneg _))
    refine squeeze_zero (fun _ => norm_nonneg _) hle ?_
    simpa using (hp0.const_mul C).mul_const ‖Ψ U‖
  have h5 : Tendsto (fun k => ⟪Ψ W, T₁ (Ψ (p k * mapTests (scaleMap Δ s₂) U))⟫_ℝ) atTop
      (𝓝 ⟪Ψ W, (T₁ ∘L T₂) (Ψ U)⟫_ℝ) :=
    ((continuous_const.inner T₁.continuous).tendsto _).comp hvec
  refine tendsto_nhds_unique h5 ?_
  have h6 (k : ℕ) : ⟪Ψ W, T₁ (Ψ (p k * mapTests (scaleMap Δ s₂) U))⟫_ℝ
      = ∫ ω, q₁ ω * (fieldEval A ω * fieldEval (mapTests (scaleMap Δ s₁) (p k)) ω * fieldEval B ω)
        ∂copiesLaw (Fin n) := by
    rw [(h₁ _ W (region_mul (region_mono (shell_subset_ball hb) (hp k))
      (scale_ball hs₂ hs₂1.le hU)) hW).2, map_mul, hB']
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [eval_mul]
    ring
  simp only [h6]
  have hclk (k : ℕ) := closure_poly hint (scale_shell (Δ := Δ) hs₁ (hp k))
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
    (by simpa using hp0.const_mul (C₁ * (K * (absMean A * absMean B)))))
  have h7 := closure_mixing hint hK hKp (closure_sub hint hcl (hclk k))
  rw [dist_comm, Real.dist_eq, ← integral_sub (hbd hmain.1)
    (hbd (closure_mixing hint hK hKp (hclk k)).1), ← htr (p k), mul_assoc]
  refine (abs_integral_le_integral_abs).trans (le_trans ?_ (mul_le_mul_of_nonneg_left h7.2 hC₁))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun ω => abs_nonneg _) (h7.1.abs.const_mul C₁)
    (Eventually.of_forall fun ω => ?_)
  change |_| ≤ C₁ * |_|
  rw [← mul_sub, abs_mul]
  refine (mul_le_mul_of_nonneg_right (hq₁ ω) (abs_nonneg _)).trans (le_of_eq ?_)
  congr 2
  ring

/-- Transport of an operator by an isometry of the realization that comes from a symmetry. -/
theorem isOp_conj (hΨ : IsRealization Δ n Ψ) {s : ℝ} (hs : 0 < s)
    {τ : FieldPoly (Fin n) →ₐ[ℝ] FieldPoly (Fin n)} (hτ : IsSymm Δ τ)
    {q q' : (Fin n → TemperedField) → ℝ}
    (hqq : ∀ P : FieldPoly (Fin n), ∫ ω, fieldEval (τ P) ω * q' ω ∂copiesLaw (Fin n)
      = ∫ ω, fieldEval P ω * q ω ∂copiesLaw (Fin n))
    {T T' : 𝓗 →L[ℝ] 𝓗} (hT : IsOp Δ Ψ s q T) (hT' : IsOp Δ Ψ s q' T') {R : 𝓗 →L[ℝ] 𝓗}
    (hR : ∀ U, InRegion unitBall U → R (Ψ U) = Ψ (τ U)) (x y : 𝓗) :
    ⟪R x, T' (R y)⟫_ℝ = ⟪x, T y⟫_ℝ := by
  have h1 (U W) (hU : InRegion unitBall U) (hW : InRegion unitBall W) :
      ⟪R (Ψ W), T' (R (Ψ U))⟫_ℝ = ⟪Ψ W, T (Ψ U)⟫_ℝ := by
    rw [hR U hU, hR W hW, (hT' _ _ (hτ.ball U hU) (hτ.ball W hW)).2, (hT U W hU hW).2, hτ.inv,
      hτ.scale s U hs]
    have h2 := hqq (mapTests (invMap Δ) W * mapTests (scaleMap Δ s) U)
    rw [map_mul] at h2
    simp only [eval_mul] at h2
    refine Eq.trans ?_ (h2.trans ?_)
    · exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
    · exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
  have h2 (U) (hU : InRegion unitBall U) (x : 𝓗) :
      ⟪R x, T' (R (Ψ U))⟫_ℝ = ⟪x, T (Ψ U)⟫_ℝ := by
    refine congrFun (Continuous.ext_on (dense_ball hΨ)
      (f := fun x => ⟪R x, T' (R (Ψ U))⟫_ℝ) (g := fun x => ⟪x, T (Ψ U)⟫_ℝ)
      (R.continuous.inner continuous_const) (continuous_id.inner continuous_const) ?_) x
    rintro _ ⟨W, hW, rfl⟩
    exact h1 U W hU hW
  refine congrFun (Continuous.ext_on (dense_ball hΨ)
    (f := fun y => ⟪R x, T' (R y)⟫_ℝ) (g := fun y => ⟪x, T y⟫_ℝ)
    (continuous_const.inner (T'.continuous.comp R.continuous))
    (continuous_const.inner T.continuous) ?_) y
  rintro _ ⟨U, hU, rfl⟩
  exact h2 U hU x

end OverlapFilter

end IsingMag
