-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.FilterOperator

/-!
# Overlap filters

An overlap filter is a bounded continuous even function of finitely many overlaps with supports in a
shell `s < |x| < 1`.  Every filter has an operator.  Filters are closed under `1 - f`, under products of
operators, under adjoints and under rotations, and their operators commute with the sign changes and the
exchange of the two copies.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace

namespace IsingMag

namespace OverlapFilter

variable {Δ : ℝ} {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

/-- A bounded continuous even function of finitely many overlaps with supports in the shell
`s < |x| < 1`. -/
structure Filt (s : ℝ) where
  /-- The number of overlaps. -/
  m : ℕ
  /-- The tests of the overlaps. -/
  φ : Fin m → OffTest
  /-- The function of the overlaps. -/
  Θ : (Fin m → ℝ) → ℝ
  /-- The inner radius of the supports. -/
  a : ℝ
  /-- The outer radius of the supports. -/
  b : ℝ
  cont : Continuous Θ
  bdd : ∃ C, ∀ y, |Θ y| ≤ C
  even : ∀ y, Θ (-y) = Θ y
  lt_a : s < a
  a_le_b : a ≤ b
  b_lt : b < 1
  supp : ∀ j, tsupport ((φ j).1 : Space → ℝ) ⊆ closedShell a b

/-- The value of a filter. -/
def Filt.val {s : ℝ} (Q : OffTest → (Fin 2 → TemperedField) → ℝ) (f : Filt s)
    (ω : Fin 2 → TemperedField) : ℝ := f.Θ fun j => Q (f.φ j) ω

theorem overlap_aemeasurable (hov : IsOverlapField Δ Q) {m : ℕ} (φ : Fin m → OffTest)
    {Θ : (Fin m → ℝ) → ℝ} (hΘ : Continuous Θ) :
    AEStronglyMeasurable (fun ω => Θ fun j => Q (φ j) ω) (copiesLaw (Fin 2)) :=
  (hΘ.measurable.comp_aemeasurable (aemeasurable_pi_iff.mpr fun j =>
    (hov.memLp (φ j)).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable

theorem overlap_integrable (hov : IsOverlapField Δ Q) {m : ℕ} (φ : Fin m → OffTest)
    {Θ : (Fin m → ℝ) → ℝ} (hΘ : Continuous Θ) (hb : ∃ C, ∀ y, |Θ y| ≤ C) :
    Integrable (fun ω => Θ fun j => Q (φ j) ω) (copiesLaw (Fin 2)) := by
  obtain ⟨C, hC⟩ := hb
  exact Integrable.of_bound (overlap_aemeasurable hov φ hΘ) C (Eventually.of_forall fun ω => hC _)

/-- A bounded factor between two polynomials keeps integrability. -/
theorem integrable_between (hint : PolyIntegrable) {q : (Fin 2 → TemperedField) → ℝ} {C : ℝ}
    (hq : AEStronglyMeasurable q (copiesLaw (Fin 2))) (hC : ∀ ω, |q ω| ≤ C)
    (A B : FieldPoly (Fin 2)) :
    Integrable (fun ω => fieldEval A ω * q ω * fieldEval B ω) (copiesLaw (Fin 2)) := by
  have h := (poly_integrable' hint (A * B)).bdd_mul hq (Eventually.of_forall hC)
  refine h.congr (Eventually.of_forall fun ω => ?_)
  simp only [eval_mul]
  ring

/-! ### Changes of tests -/

theorem mean_poly_filter (hin : CriticalInputs Δ) (hint : PolyIntegrable)
    (σ : Equiv.Perm (Fin 2)) {θ : Fin 2 → OffTest → OffTest} (hθ : ∀ i, KeepsMoments (θ i)) {m : ℕ}
    {q q' : Fin m → (Fin 2 → TemperedField) → ℝ} (hq : ∀ j, Transports σ θ (q j) (q' j))
    {Θ : (Fin m → ℝ) → ℝ} (hΘ : Continuous Θ) (hb : ∃ C, ∀ y, |Θ y| ≤ C)
    (P : FieldPoly (Fin 2)) :
    ∫ ω, fieldEval (twist σ θ P) ω * Θ (fun j => q' j ω) ∂copiesLaw (Fin 2)
      = ∫ ω, fieldEval P ω * Θ (fun j => q j ω) ∂copiesLaw (Fin 2) := by
  obtain ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine integral_transport hin hint σ hθ hq P (F := fun x y => x * Θ y)
    (continuous_fst.mul (hΘ.comp continuous_snd)) (C := C) fun x y => ?_
  rw [abs_mul]
  nlinarith [hC y, abs_nonneg x, abs_nonneg (Θ y),
    mul_le_mul_of_nonneg_left (hC y) (abs_nonneg x)]

theorem error_filter (hin : CriticalInputs Δ) (hint : PolyIntegrable)
    (σ : Equiv.Perm (Fin 2)) {θ : Fin 2 → OffTest → OffTest} (hθ : ∀ i, KeepsMoments (θ i)) {m : ℕ}
    {q q' : Fin m → (Fin 2 → TemperedField) → ℝ} (hq : ∀ j, Transports σ θ (q j) (q' j))
    {Θ : (Fin m → ℝ) → ℝ} (hΘ : Continuous Θ) (hb : ∃ C, ∀ y, |Θ y| ≤ C)
    (P : FieldPoly (Fin 2)) :
    ∫ ω, |Θ (fun j => q' j ω) - fieldEval (twist σ θ P) ω| ∂copiesLaw (Fin 2)
      = ∫ ω, |Θ (fun j => q j ω) - fieldEval P ω| ∂copiesLaw (Fin 2) := by
  obtain ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine integral_transport hin hint σ hθ hq P (F := fun x y => |Θ y - x|)
    (((hΘ.comp continuous_snd).sub continuous_fst).abs) (C := C + 1) fun x y => ?_
  rw [abs_abs]
  refine (abs_sub _ _).trans ?_
  nlinarith [hC y, abs_nonneg x, mul_nonneg hC0 (abs_nonneg x)]

/-! ### Operators of filters -/

theorem Filt.closure (hov : IsOverlapField Δ Q) {s : ℝ} (f : Filt s) :
    ∃ a b : ℝ, s < a ∧ a ≤ b ∧ b < 1 ∧ InMeanClosure 2 (closedShell a b) (f.val Q) := by
  have h1 := f.lt_a
  have h2 := f.a_le_b
  have h3 := f.b_lt
  refine ⟨(s + f.a) / 2, (1 + f.b) / 2, by linarith, by linarith, by linarith, ?_⟩
  have hopen : IsOpen {x : Space | (s + f.a) / 2 < ‖x‖ ∧ ‖x‖ < (1 + f.b) / 2} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hsub : {x : Space | (s + f.a) / 2 < ‖x‖ ∧ ‖x‖ < (1 + f.b) / 2}
      ⊆ closedShell ((s + f.a) / 2) ((1 + f.b) / 2) := fun x hx => ⟨hx.1.le, hx.2.le⟩
  refine OverlapFilter.closure_mono hsub
    (hov.filter f.m f.φ f.Θ _ hopen (fun j x hx => ?_) f.cont f.bdd)
  have h := f.supp j hx
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

variable {𝓗 : Type} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
  {Ψ : FieldPoly (Fin 2) →ₗ[ℝ] 𝓗}

theorem Filt.exists_op (hov : IsOverlapField Δ Q) (hint : PolyIntegrable) (hmix : FieldMixing)
    (hshell : ShellOperators Δ) (hΨ : IsRealization Δ 2 Ψ) {s : ℝ} (hs : 0 < s) (f : Filt s) :
    ∃ T : 𝓗 →L[ℝ] 𝓗, IsOp Δ Ψ s (f.val Q) T := by
  obtain ⟨a, b, hsa, hab, hb, hcl⟩ := f.closure hov
  obtain ⟨C, -, h⟩ := OverlapFilter.exists_op hint hmix hshell hΨ hs hsa hab hb
  obtain ⟨T, hT, -⟩ := h _ hcl
  exact ⟨T, hT⟩

/-- The constant filter `1`. -/
noncomputable def Filt.one {s : ℝ} (hs : s < 1) : Filt s where
  m := 0
  φ := Fin.elim0
  Θ := fun _ => 1
  a := (s + 1) / 2
  b := (s + 1) / 2
  cont := continuous_const
  bdd := ⟨1, fun _ => by simp⟩
  even := fun _ => rfl
  lt_a := by linarith
  a_le_b := le_rfl
  b_lt := by linarith
  supp := fun j => j.elim0

/-- The filter `1 - f`. -/
def Filt.compl {s : ℝ} (f : Filt s) : Filt s where
  m := f.m
  φ := f.φ
  Θ := fun y => 1 - f.Θ y
  a := f.a
  b := f.b
  cont := continuous_const.sub f.cont
  bdd := by
    obtain ⟨C, hC⟩ := f.bdd
    refine ⟨1 + C, fun y => (abs_sub _ _).trans ?_⟩
    rw [abs_one]
    linarith [hC y]
  even := fun y => by rw [f.even]
  lt_a := f.lt_a
  a_le_b := f.a_le_b
  b_lt := f.b_lt
  supp := f.supp

/-- The filter of the product of the operators of `f₁` and `f₂`. -/
noncomputable def Filt.comp (Δ : ℝ) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁1 : s₁ < 1) (hs₂1 : s₂ < 1)
    (f₁ : Filt s₁) (f₂ : Filt s₂) : Filt (s₁ * s₂) where
  m := f₁.m + f₂.m
  φ := Fin.append f₁.φ fun j => scaleMap (2 * Δ) s₁ (f₂.φ j)
  Θ := fun y => f₁.Θ (fun i => y (Fin.castAdd f₂.m i)) * f₂.Θ fun j => y (Fin.natAdd f₁.m j)
  a := min f₁.a (s₁ * f₂.a)
  b := max f₁.b (s₁ * f₂.b)
  cont := (f₁.cont.comp (by fun_prop)).mul (f₂.cont.comp (by fun_prop))
  bdd := by
    obtain ⟨C₁, h₁⟩ := f₁.bdd
    obtain ⟨C₂, h₂⟩ := f₂.bdd
    refine ⟨C₁ * C₂, fun y => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (h₁ _) (h₂ _) (abs_nonneg _) ((abs_nonneg _).trans (h₁ 0))
  even := fun y => congrArg₂ (· * ·) (f₁.even _) (f₂.even _)
  lt_a := lt_min ((mul_lt_of_lt_one_right hs₁ hs₂1).trans f₁.lt_a)
    (mul_lt_mul_of_pos_left f₂.lt_a hs₁)
  a_le_b := (min_le_left _ _).trans (f₁.a_le_b.trans (le_max_left _ _))
  b_lt := max_lt f₁.b_lt (by
    have h := mul_lt_mul_of_pos_left f₂.b_lt hs₁
    linarith)
  supp := fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]
      exact fun x hx => ⟨(min_le_left _ _).trans (f₁.supp i hx).1,
        (f₁.supp i hx).2.trans (le_max_left _ _)⟩
    · rw [Fin.append_right]
      intro x hx
      have h := tsupport_scaled_subset hs₁ (scaleMap_spec (2 * Δ) hs₁) (f₂.φ i) (f₂.supp i) hx
      exact ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩

/-- The filter of the adjoint operator. -/
noncomputable def Filt.adj (Δ : ℝ) {s : ℝ} (hs : 0 < s) (f : Filt s) : Filt s where
  m := f.m
  φ := fun j => scaleMap (2 * Δ) s (invMap (2 * Δ) (f.φ j))
  Θ := f.Θ
  a := s * f.b⁻¹
  b := s * f.a⁻¹
  cont := f.cont
  bdd := f.bdd
  even := f.even
  lt_a := lt_mul_of_one_lt_right hs
    ((one_lt_inv₀ (hs.trans (f.lt_a.trans_le f.a_le_b))).mpr f.b_lt)
  a_le_b := mul_le_mul_of_nonneg_left
    (inv_anti₀ (hs.trans f.lt_a) f.a_le_b) hs.le
  b_lt := by
    rw [← div_eq_mul_inv]
    exact (div_lt_one (hs.trans f.lt_a)).mpr f.lt_a
  supp := fun j => tsupport_scaled_subset hs (scaleMap_spec (2 * Δ) hs) _
    (tsupport_inverted_subset (invMap_spec (2 * Δ)) (hs.trans f.lt_a) _ (f.supp j))

/-- The rotated filter. -/
noncomputable def Filt.rot {s : ℝ} (g : Space ≃ₗᵢ[ℝ] Space) (f : Filt s) : Filt s where
  m := f.m
  φ := fun j => rotMap g (f.φ j)
  Θ := f.Θ
  a := f.a
  b := f.b
  cont := f.cont
  bdd := f.bdd
  even := f.even
  lt_a := f.lt_a
  a_le_b := f.a_le_b
  b_lt := f.b_lt
  supp := fun j x hx => by
    rw [tsupport_rotMap] at hx
    have h := f.supp j hx
    exact ⟨by rw [← g.norm_map x]; exact h.1, by rw [← g.norm_map x]; exact h.2⟩

theorem Filt.isOp_compl {s : ℝ} {f : Filt s} {S T : 𝓗 →L[ℝ] 𝓗}
    (hS : IsOp Δ Ψ s (fun _ => 1) S) (hT : IsOp Δ Ψ s (f.val Q) T) :
    IsOp Δ Ψ s (f.compl.val Q) (S - T) := by
  have h := hS.linear hT 1 (-1)
  have h1 : (fun ω => 1 * 1 + -1 * f.val Q ω) = f.compl.val Q := by
    funext ω
    simp [Filt.val, Filt.compl, sub_eq_add_neg]
  have h2 : (1 : ℝ) • S + (-1 : ℝ) • T = S - T := by rw [one_smul, neg_one_smul, sub_eq_add_neg]
  rwa [h1, h2] at h

theorem Filt.isOp_comp (hin : CriticalInputs Δ) (hov : IsOverlapField Δ Q) (hint : PolyIntegrable)
    (hmix : FieldMixing) (hshell : ShellOperators Δ) (hΨ : IsRealization Δ 2 Ψ) {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₁1 : s₁ < 1) (hs₂ : 0 < s₂) (hs₂1 : s₂ < 1) {f₁ : Filt s₁} {f₂ : Filt s₂}
    {T₁ T₂ : 𝓗 →L[ℝ] 𝓗} (h₁ : IsOp Δ Ψ s₁ (f₁.val Q) T₁) (h₂ : IsOp Δ Ψ s₂ (f₂.val Q) T₂) :
    IsOp Δ Ψ (s₁ * s₂) ((Filt.comp Δ hs₁ hs₁1 hs₂1 f₁ f₂).val Q) (T₁ ∘L T₂) := by
  obtain ⟨a, b, hsa, hab, hb, hcl⟩ := f₂.closure hov
  obtain ⟨C, hC⟩ := f₁.bdd
  have h := OverlapFilter.isOp_comp hint hmix hshell hΨ hs₁ hs₁1 hs₂ hsa hab hb
    (q₂' := fun ω => f₂.Θ fun j => Q (scaleMap (2 * Δ) s₁ (f₂.φ j)) ω) h₁ h₂
    (fun ω => hC _) (overlap_aemeasurable hov f₁.φ f₁.cont) hcl
    (overlap_integrable hov _ f₂.cont f₂.bdd) fun p =>
      error_filter hin hint (Equiv.refl _) (θ := fun _ => scaleMap Δ s₁)
        (fun _ => keepsMoments_scaling hin hs₁ (scaleMap_spec Δ hs₁))
        (fun j => overlap_scaling hov hint hs₁ (f₂.φ j)) f₂.cont f₂.bdd p
  have h3 : (Filt.comp Δ hs₁ hs₁1 hs₂1 f₁ f₂).val Q
      = fun ω => f₁.val Q ω * f₂.Θ fun j => Q (scaleMap (2 * Δ) s₁ (f₂.φ j)) ω := by
    funext ω
    simp only [Filt.val, Filt.comp, Fin.append_left, Fin.append_right]
  rwa [h3]

theorem Filt.isOp_adj (hin : CriticalInputs Δ) (hcorr : CriticalCorrelations Δ)
    (hov : IsOverlapField Δ Q) (hint : PolyIntegrable) {s : ℝ} (hs : 0 < s) {f : Filt s}
    {T : 𝓗 →L[ℝ] 𝓗} (hT : IsOp Δ Ψ s (f.val Q) T) :
    IsOp Δ Ψ s ((f.adj Δ hs).val Q) (ContinuousLinearMap.adjoint T) := by
  intro U W hU hW
  obtain ⟨C, hC⟩ := f.bdd
  refine ⟨integrable_between hint (overlap_aemeasurable hov _ (f.adj Δ hs).cont) (C := C)
    (fun ω => hC _) _ _, ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm, (hT W U hW hU).2]
  have h1 := mean_poly_filter hin hint (Equiv.refl _) (θ := fun _ => invMap Δ)
    (fun _ => keepsMoments_inversion hcorr (invMap_spec Δ))
    (fun j => overlap_inversion hov hint (f.φ j)) f.cont f.bdd
    (mapTests (invMap Δ) U * mapTests (scaleMap Δ s) W)
  have h2 := mean_poly_filter hin hint (Equiv.refl _) (θ := fun _ => scaleMap Δ s)
    (fun _ => keepsMoments_scaling hin hs (scaleMap_spec Δ hs))
    (fun j => overlap_scaling hov hint hs (invMap (2 * Δ) (f.φ j))) f.cont f.bdd
    (mapTests (invMap Δ) (mapTests (invMap Δ) U * mapTests (scaleMap Δ s) W))
  have h3 : twist (Equiv.refl (Fin 2)) (fun _ => scaleMap Δ s)
      (mapTests (invMap Δ) (mapTests (invMap Δ) U * mapTests (scaleMap Δ s) W))
      = mapTests (scaleMap Δ s) U * mapTests (invMap Δ) W := by
    change mapTests (scaleMap Δ s) _ = _
    rw [map_mul, map_mul]
    congr 1
    · congr 1
      unfold mapTests
      rw [MvPolynomial.rename_rename]
      convert MvPolynomial.rename_id_apply U using 3
      funext x
      exact congrArg (Prod.mk x.1) (invMap_invMap x.2)
    · unfold mapTests
      rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
      congr 1
      congr 1
      funext x
      exact congrArg (Prod.mk x.1) (scale_inv_scale hs x.2)
  have h4 : ∫ ω, fieldEval (mapTests (invMap Δ) U * mapTests (scaleMap Δ s) W) ω * f.val Q ω
      ∂copiesLaw (Fin 2) = ∫ ω, fieldEval (mapTests (scaleMap Δ s) U * mapTests (invMap Δ) W) ω
        * (f.adj Δ hs).val Q ω ∂copiesLaw (Fin 2) := by
    rw [← h3]
    exact (h2.trans h1).symm
  refine Eq.trans ?_ (h4.trans ?_)
  · exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [eval_mul]; ring)
  · exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [eval_mul]; ring)

/-! ### Symmetries -/

theorem Filt.rot_conj (hin : CriticalInputs Δ) (hov : IsOverlapField Δ Q) (hint : PolyIntegrable)
    (hΨ : IsRealization Δ 2 Ψ) {s : ℝ} (hs : 0 < s) {f : Filt s} (g : Space ≃ₗᵢ[ℝ] Space)
    {T T' : 𝓗 →L[ℝ] 𝓗} (hT : IsOp Δ Ψ s (f.val Q) T) (hT' : IsOp Δ Ψ s ((f.rot g).val Q) T')
    {R : 𝓗 →L[ℝ] 𝓗} (hR : ∀ U, InRegion unitBall U → R (Ψ U) = Ψ (mapTests (rotMap g) U))
    (x y : 𝓗) : ⟪R x, T' (R y)⟫_ℝ = ⟪x, T y⟫_ℝ :=
  isOp_conj hΨ hs (isSymm_rot hin g) (fun P =>
    mean_poly_filter hin hint (Equiv.refl _) (θ := fun _ => rotMap g)
      (fun _ => keepsMoments_rotation hin (rotMap_spec g))
      (fun j => overlap_rotation hov hint g (f.φ j)) f.cont f.bdd P) hT hT' hR x y

theorem Filt.flip_conj (hin : CriticalInputs Δ) (hov : IsOverlapField Δ Q) (hint : PolyIntegrable)
    (hΨ : IsRealization Δ 2 Ψ) {s : ℝ} (hs : 0 < s) {f : Filt s} (i : Fin 2)
    {T : 𝓗 →L[ℝ] 𝓗} (hT : IsOp Δ Ψ s (f.val Q) T)
    {R : 𝓗 →L[ℝ] 𝓗} (hR : ∀ U, InRegion unitBall U → R (Ψ U) = Ψ (flipMap {i} U))
    (x y : 𝓗) : ⟪R x, T (R y)⟫_ℝ = ⟪x, T y⟫_ℝ := by
  refine isOp_conj hΨ hs (isSymm_flip hin {i}) (fun P => ?_) hT hT hR x y
  have h := mean_poly_filter hin hint (Equiv.refl _) (θ := flipTest {i}) (keepsMoments_flip hin {i})
    (fun j => overlap_flip hov hint i (f.φ j)) f.cont f.bdd P
  refine Eq.trans ?_ h
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change _ * f.Θ _ = _ * f.Θ (-fun j => Q (f.φ j) ω)
  rw [f.even]
  rfl

theorem Filt.swap_conj (hin : CriticalInputs Δ) (hov : IsOverlapField Δ Q) (hint : PolyIntegrable)
    (hΨ : IsRealization Δ 2 Ψ) {s : ℝ} (hs : 0 < s) {f : Filt s}
    {T : 𝓗 →L[ℝ] 𝓗} (hT : IsOp Δ Ψ s (f.val Q) T)
    {R : 𝓗 →L[ℝ] 𝓗} (hR : ∀ U, InRegion unitBall U → R (Ψ U) = Ψ (swapMap U))
    (x y : 𝓗) : ⟪R x, T (R y)⟫_ℝ = ⟪x, T y⟫_ℝ :=
  isOp_conj hΨ hs (isSymm_swap hin) (fun P =>
    mean_poly_filter hin hint (Equiv.swap (0 : Fin 2) 1) (θ := fun _ => id)
      (fun _ => keepsMoments_id) (fun j => overlap_swap hov hint (f.φ j)) f.cont f.bdd P)
    hT hT hR x y

/-! ### Positivity -/

/-- The difference of the products of the two copies. -/
noncomputable def wedgePoly {k : ℕ} (f : Fin k → OffTest) : FieldPoly (Fin 2) :=
  ∏ i, MvPolynomial.X (0, f i) - ∏ i, MvPolynomial.X (1, f i)

theorem mapTests_wedgePoly {k : ℕ} (θ : OffTest → OffTest) (f : Fin k → OffTest) :
    mapTests θ (wedgePoly f) = wedgePoly fun i => θ (f i) := by
  simp [wedgePoly, mapTests, map_sub, map_prod]

theorem eval_wedgePoly {k : ℕ} (f : Fin k → OffTest) (ω : Fin 2 → TemperedField) :
    fieldEval (wedgePoly f) ω = ∏ i, ω 0 (f i).1 - ∏ i, ω 1 (f i).1 := by
  simp only [wedgePoly, eval_sub, eval_prod, eval_X]

theorem region_wedgePoly {k : ℕ} {f : Fin k → OffTest}
    (hf : ∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) : InRegion unitBall (wedgePoly f) :=
  region_sub (region_prod fun i _ => region_X (hf i)) (region_prod fun i _ => region_X (hf i))

theorem Filt.nonneg (hov : IsOverlapField Δ Q) {s : ℝ} (hs : 0 < s) {f : Filt s}
    (hf0 : ∀ y, 0 ≤ f.Θ y) {T : 𝓗 →L[ℝ] 𝓗} (hT : IsOp Δ Ψ s (f.val Q) T) {k l : ℕ}
    {u : Fin k → OffTest} {w : Fin l → OffTest} (hu : ∀ i, tsupport ((u i).1 : Space → ℝ) ⊆ unitBall)
    (hw : ∀ i, tsupport ((w i).1 : Space → ℝ) ⊆ unitBall) (hu0 : ∀ i x, 0 ≤ (u i).1 x)
    (hw0 : ∀ i x, 0 ≤ (w i).1 x) : 0 ≤ ⟪Ψ (wedgePoly w), T (Ψ (wedgePoly u))⟫_ℝ := by
  rw [(hT _ _ (region_wedgePoly hu) (region_wedgePoly hw)).2, mapTests_wedgePoly,
    mapTests_wedgePoly]
  simp only [eval_wedgePoly]
  obtain ⟨C, hC⟩ := f.bdd
  exact hov.nonneg f.m l k f.φ f.Θ _ _ f.cont hf0 ⟨C, fun y => (le_abs_self _).trans (hC y)⟩
    (fun i => invMap_nonneg (hw0 i)) fun i => scaleMap_nonneg hs (hu0 i)

end OverlapFilter

end IsingMag
