-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.OverlapSecond
public import IsingMag.Radial.PolynomialLaw

/-!
# Means of polynomials in two independent lattice copies

`blockPair R σ` is the pair of the fields `X_R` of two independent critical spin configurations.

* `tendsto_fieldEval`: the means of polynomials converge to the means under the law of two copies.
* `tendsto_fieldEval_mul`: the same for a polynomial times a bounded continuous function of
  finitely many polynomials.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ : ℝ}

/-! ### The value of a polynomial -/

section Eval

variable {ι : Type} (p q : FieldPoly ι) (ω : ι → TemperedField)

@[simp] theorem fieldEval_add : fieldEval (p + q) ω = fieldEval p ω + fieldEval q ω := map_add _ _ _
@[simp] theorem fieldEval_sub : fieldEval (p - q) ω = fieldEval p ω - fieldEval q ω := map_sub _ _ _
@[simp] theorem fieldEval_mul : fieldEval (p * q) ω = fieldEval p ω * fieldEval q ω := map_mul _ _ _
@[simp] theorem fieldEval_C (a : ℝ) : fieldEval (MvPolynomial.C a) ω = a := MvPolynomial.eval_C _
@[simp] theorem fieldEval_X (x : ι × OffTest) :
    fieldEval (MvPolynomial.X x) ω = ω x.1 x.2.1 := MvPolynomial.eval_X _
@[simp] theorem fieldEval_sum {κ : Type*} (s : Finset κ) (P : κ → FieldPoly ι) :
    fieldEval (∑ i ∈ s, P i) ω = ∑ i ∈ s, fieldEval (P i) ω := map_sum _ _ _
@[simp] theorem fieldEval_prod {κ : Type*} (s : Finset κ) (P : κ → FieldPoly ι) :
    fieldEval (∏ i ∈ s, P i) ω = ∏ i ∈ s, fieldEval (P i) ω := map_prod _ _ _

end Eval

theorem integrable_fieldEval (hin : CriticalInputs Δ) {n : ℕ} (p : FieldPoly (Fin n)) :
    Integrable (fieldEval p) (copiesLaw (Fin n)) :=
  memLp_one_iff_integrable.mp ((poly_integrable hin n p).2 1 ENNReal.one_ne_top)

/-! ### Two lattice copies -/

/-- The fields `X_R` of two spin configurations. -/
noncomputable def blockPair (R : ℝ) (σ : Fin 2 → Site → Bool) : Fin 2 → TemperedField :=
  fun i => blockField (criticalScale R) R (σ i)

theorem continuous_blockPair_apply {R : ℝ} (hR : 1 ≤ R) (i : Fin 2) (f : 𝓢(Space, ℝ)) :
    Continuous fun σ => blockPair R σ i f :=
  ((continuous_field_apply f).comp (continuous_blockField hR)).comp (continuous_apply i)

theorem continuous_fieldEval_blockPair {R : ℝ} (hR : 1 ≤ R) (p : FieldPoly (Fin 2)) :
    Continuous fun σ => fieldEval p (blockPair R σ) :=
  (MvPolynomial.continuous_eval p).comp
    (continuous_pi fun x => continuous_blockPair_apply hR x.1 x.2.1)

theorem integral_magneticLaw_zero {R : ℝ} (hR : 1 ≤ R) {G : TemperedField → ℝ} (hG : Continuous G) :
    ∫ T, G T ∂(magneticLaw R 0 : Measure TemperedField)
      = ∫ τ, G (blockField (criticalScale R) R τ) ∂(criticalState 0 : Measure (Site → Bool)) := by
  rw [integral_magneticLaw hR 0 hG.measurable.aestronglyMeasurable]
  simp only [scaleState, zero_div]
  rfl

/-- Moments of one copy converge. -/
theorem tendsto_list_moment (hin : CriticalInputs Δ) (l : List OffTest) :
    Tendsto (fun R => ∫ τ, (l.map fun f => blockField (criticalScale R) R τ f.1).prod
        ∂(criticalState 0 : Measure (Site → Bool))) atTop
      (𝓝 (∫ T, (l.map fun f => T f.1).prod ∂criticalFieldLaw)) := by
  have h := (moment_convergence hin 0 l.length fun i => (l[i.1]).1).2 (fun _ => 0) tendsto_const_nhds
  have hprod : ∀ T : TemperedField, ∏ i : Fin l.length, T (l[i.1]).1 = (l.map fun f => T f.1).prod :=
    fun T => Fin.prod_univ_fun_getElem l fun f => T f.1
  simp only [hprod] at h
  refine h.congr' ((eventually_ge_atTop 1).mono fun R hR => ?_)
  refine integral_magneticLaw_zero hR (G := fun T => (l.map fun f => T f.1).prod) ?_
  simp only [← hprod]
  exact continuous_finsetProd _ fun i _ => continuous_field_apply _

/-- The product of smeared spins of both copies, one list for each copy. -/
noncomputable def listPoly (l₀ l₁ : List OffTest) : FieldPoly (Fin 2) :=
  (l₀.map fun f => MvPolynomial.X (0, f)).prod * (l₁.map fun f => MvPolynomial.X (1, f)).prod

theorem fieldEval_listPoly (l₀ l₁ : List OffTest) (ω : Fin 2 → TemperedField) :
    fieldEval (listPoly l₀ l₁) ω
      = (l₀.map fun f => ω 0 f.1).prod * (l₁.map fun f => ω 1 f.1).prod := by
  rw [listPoly, fieldEval_mul]
  congr 1
  · rw [fieldEval, map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun f _ => MvPolynomial.eval_X _
  · rw [fieldEval, map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun f _ => MvPolynomial.eval_X _

theorem tendsto_fieldEval_list (hin : CriticalInputs Δ) (p : FieldPoly (Fin 2)) :
    ∀ l₀ l₁ : List OffTest,
      Tendsto (fun R => ∫ σ, fieldEval (p * listPoly l₀ l₁) (blockPair R σ) ∂pairState) atTop
        (𝓝 (∫ ω, fieldEval (p * listPoly l₀ l₁) ω ∂copiesLaw (Fin 2))) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro l₀ l₁
    have h := ((tendsto_list_moment hin l₀).mul (tendsto_list_moment hin l₁)).const_mul a
    simp only [fieldEval_mul, fieldEval_C, fieldEval_listPoly]
    rw [integral_const_mul, copiesLaw, integral_two_copies criticalFieldLaw
      (fun T => (l₀.map fun f => T f.1).prod) fun T => (l₁.map fun f => T f.1).prod]
    refine h.congr fun R => ?_
    rw [integral_const_mul, pairState, ← integral_two_copies]
    rfl
  | add p q hp hq =>
    intro l₀ l₁
    simp only [add_mul, fieldEval_add]
    rw [integral_add (integrable_fieldEval hin _) (integrable_fieldEval hin _)]
    refine ((hp l₀ l₁).add (hq l₀ l₁)).congr' ((eventually_ge_atTop 1).mono fun R hR => ?_)
    exact (integral_add (integrable_pairState (continuous_fieldEval_blockPair hR _))
      (integrable_pairState (continuous_fieldEval_blockPair hR _))).symm
  | mul_X p x hp =>
    intro l₀ l₁
    obtain ⟨i, f⟩ := x
    have hcases : ∃ l₀' l₁', p * MvPolynomial.X (i, f) * listPoly l₀ l₁ = p * listPoly l₀' l₁' := by
      fin_cases i
      · refine ⟨f :: l₀, l₁, ?_⟩
        simp only [listPoly, List.map_cons, List.prod_cons]
        change p * MvPolynomial.X (0, f) * _ = _
        ring
      · refine ⟨l₀, f :: l₁, ?_⟩
        simp only [listPoly, List.map_cons, List.prod_cons]
        change p * MvPolynomial.X (1, f) * _ = _
        ring
    obtain ⟨l₀', l₁', h⟩ := hcases
    rw [h]
    exact hp l₀' l₁'

/-- The means of polynomials in two lattice copies converge. -/
theorem tendsto_fieldEval (hin : CriticalInputs Δ) (p : FieldPoly (Fin 2)) :
    Tendsto (fun R => ∫ σ, fieldEval p (blockPair R σ) ∂pairState) atTop (𝓝 (fieldMean p)) := by
  have h := tendsto_fieldEval_list hin p [] []
  have h1 : p * listPoly [] [] = p := by simp [listPoly]
  rwa [h1] at h

/-! ### Bounded continuous functions of polynomials -/

section Smears

variable {κ : Type} [Fintype κ] (f : κ → 𝓢(Space, ℝ))

/-- The values of a field on finitely many tests. -/
noncomputable def smears (T : TemperedField) : κ → ℝ := fun v => T (f v)

omit [Fintype κ] in
theorem radial_continuous_smears : Continuous (smears f) :=
  continuous_pi fun v => continuous_field_apply (f v)

/-- The joint law of finitely many smears of two independent copies. -/
noncomputable def smearLaw (ρ : ProbabilityMeasure TemperedField) :
    ProbabilityMeasure (Fin 2 → κ → ℝ) :=
  ProbabilityMeasure.pi fun _ : Fin 2 => ρ.map (smears f)

theorem smearLaw_eq (ρ : ProbabilityMeasure TemperedField) :
    (smearLaw f ρ : Measure (Fin 2 → κ → ℝ))
      = (Measure.pi fun _ : Fin 2 => (ρ : Measure TemperedField)).map fun ω i => smears f (ω i) :=
  (Measure.pi_map_pi (μ := fun _ : Fin 2 => (ρ : Measure TemperedField)) (f := fun _ => smears f)
    fun _ => (radial_continuous_smears f).measurable.aemeasurable).symm

theorem smearLaw_block {R : ℝ} (hR : 1 ≤ R) :
    (smearLaw f (magneticLaw R 0) : Measure (Fin 2 → κ → ℝ))
      = pairState.map fun σ i => smears f (blockPair R σ i) := by
  have h2 : (magneticLaw R 0 : Measure TemperedField).map (smears f)
      = (criticalState 0 : Measure (Site → Bool)).map
        fun τ => smears f (blockField (criticalScale R) R τ) := by
    rw [magneticLaw_eq, scaleState, zero_div,
      Measure.map_map (radial_continuous_smears f).measurable (continuous_blockField hR).measurable]
    rfl
  change (Measure.pi fun _ : Fin 2 => (magneticLaw R 0 : Measure TemperedField).map (smears f)) = _
  simp only [h2]
  exact (Measure.pi_map_pi (μ := fun _ : Fin 2 => (criticalState 0 : Measure (Site → Bool)))
    (f := fun _ τ => smears f (blockField (criticalScale R) R τ))
    fun _ => ((radial_continuous_smears f).comp (continuous_blockField hR)).measurable.aemeasurable).symm

omit [Fintype κ] in
theorem continuous_smears_block {R : ℝ} (hR : 1 ≤ R) :
    Continuous fun (σ : Fin 2 → Site → Bool) i => smears f (blockPair R σ i) :=
  continuous_pi fun i => continuous_pi fun _ => continuous_blockPair_apply hR i _

/-- Continuous functions of finitely many smears with bounded second moments converge in mean. -/
theorem tendsto_smears (hin : CriticalInputs Δ) {H : (Fin 2 → κ → ℝ) → ℝ} (hH : Continuous H) {C : ℝ}
    (hC : ∀ᶠ R : ℝ in atTop, ∫ σ, H (fun i => smears f (blockPair R σ i)) ^ 2 ∂pairState ≤ C) :
    Tendsto (fun R => ∫ σ, H (fun i => smears f (blockPair R σ i)) ∂pairState) atTop
      (𝓝 (∫ ω, H (fun i => smears f (ω i)) ∂copiesLaw (Fin 2))) := by
  have hlaw : Tendsto (fun R : ℝ => smearLaw f (magneticLaw R 0)) atTop
      (𝓝 (smearLaw f (magneticLimit 0))) := by
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (fun R : ℝ => magneticLaw R 0)
      (magneticLimit 0) (law_convergence hin 0 (fun _ => 0) tendsto_const_nhds) (radial_continuous_smears f)
    exact (ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.mpr fun _ => h1)
  have hpull : ∀ R : ℝ, 1 ≤ R → ∀ G : (Fin 2 → κ → ℝ) → ℝ, Continuous G →
      ∫ y, G y ∂(smearLaw f (magneticLaw R 0) : Measure (Fin 2 → κ → ℝ))
        = ∫ σ, G (fun i => smears f (blockPair R σ i)) ∂pairState := fun R hR G hG => by
    rw [smearLaw_block f hR]
    exact integral_map (continuous_smears_block f hR).measurable.aemeasurable
      hG.measurable.aestronglyMeasurable
  have hsq : ∀ᶠ R : ℝ in atTop, Integrable (fun y => H y ^ 2)
        (smearLaw f (magneticLaw R 0) : Measure (Fin 2 → κ → ℝ)) ∧
      ∫ y, H y ^ 2 ∂(smearLaw f (magneticLaw R 0) : Measure (Fin 2 → κ → ℝ)) ≤ C := by
    filter_upwards [hC, eventually_ge_atTop 1] with R hR1 hR
    constructor
    · rw [smearLaw_block f hR]
      exact (integrable_map_measure (hH.pow 2).measurable.aestronglyMeasurable
        (continuous_smears_block f hR).measurable.aemeasurable).mpr
          (integrable_pairState ((hH.pow 2).comp (continuous_smears_block f hR)))
    · exact (hpull R hR (fun y => H y ^ 2) (hH.pow 2)).trans_le hR1
  have key := (integrable_and_tendsto_of_sq_le hlaw hH hsq).2
  have hlim : ∫ y, H y ∂(smearLaw f (magneticLimit 0) : Measure (Fin 2 → κ → ℝ))
      = ∫ ω, H (fun i => smears f (ω i)) ∂copiesLaw (Fin 2) := by
    rw [smearLaw_eq]
    exact integral_map (measurable_pi_iff.mpr fun i => (radial_continuous_smears f).measurable.comp
      (measurable_pi_apply i)).aemeasurable hH.measurable.aestronglyMeasurable
  rw [hlim] at key
  exact key.congr' ((eventually_ge_atTop 1).mono fun R hR => hpull R hR H hH)

end Smears

/-- Finitely many polynomials are polynomials in finitely many common smears. -/
theorem exists_common_smears {ι κ : Type} [Fintype κ] (P : κ → FieldPoly ι) :
    ∃ (V : Finset (ι × OffTest)) (Q : κ → MvPolynomial V ℝ),
      ((V : Set (ι × OffTest)) = ⋃ k, ((P k).vars : Set (ι × OffTest))) ∧
        ∀ k ω, fieldEval (P k) ω = MvPolynomial.eval (fun v => ω v.1.1 v.1.2.1) (Q k) := by
  classical
  let V : Finset (ι × OffTest) := Finset.univ.biUnion fun k => (P k).vars
  have hsub : ∀ k, ∃ Q : MvPolynomial V ℝ, MvPolynomial.rename Subtype.val Q = P k := fun k =>
    MvPolynomial.exists_rename_eq_of_vars_subset_range _ _ Subtype.val_injective (by
      rw [Subtype.range_coe]
      exact_mod_cast Finset.subset_biUnion_of_mem (fun j => (P j).vars) (Finset.mem_univ k))
  choose Q hQ using hsub
  refine ⟨V, Q, by simp [V], fun k ω => ?_⟩
  rw [← hQ, fieldEval, MvPolynomial.eval_rename]
  rfl

/-- The second moment of a polynomial times bounded functions stays bounded. -/
theorem eventually_sq_le (hin : CriticalInputs Δ) (W : FieldPoly (Fin 2))
    {g : ℝ → (Fin 2 → Site → Bool) → ℝ} {C : ℝ} (hg : ∀ R : ℝ, 1 ≤ R → Continuous (g R))
    (hC : ∀ R σ, |g R σ| ≤ C) :
    ∀ᶠ R : ℝ in atTop, ∫ σ, (fieldEval W (blockPair R σ) * g R σ) ^ 2 ∂pairState
      ≤ C ^ 2 * (fieldMean (W * W) + 1) := by
  filter_upwards [(tendsto_fieldEval hin (W * W)).eventually_lt_const (lt_add_one _),
    eventually_ge_atTop 1] with R hR1 hR
  have hc := continuous_fieldEval_blockPair hR W
  have h1 : ∫ σ, (fieldEval W (blockPair R σ) * g R σ) ^ 2 ∂pairState
      ≤ ∫ σ, C ^ 2 * fieldEval (W * W) (blockPair R σ) ∂pairState := by
    refine integral_mono (integrable_pairState ((hc.mul (hg R hR)).pow 2)) (integrable_pairState
      (continuous_const.mul (continuous_fieldEval_blockPair hR (W * W)))) fun σ => ?_
    change (fieldEval W (blockPair R σ) * g R σ) ^ 2 ≤ C ^ 2 * fieldEval (W * W) (blockPair R σ)
    rw [fieldEval_mul, mul_pow, mul_comm, ← sq (fieldEval W _)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC R σ) 2
  rw [integral_const_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hR1.le (sq_nonneg C))

/-- The means of a polynomial times a bounded continuous function of polynomials converge. -/
theorem tendsto_fieldEval_mul (hin : CriticalInputs Δ) {m : ℕ} (W : FieldPoly (Fin 2))
    (p : Fin m → FieldPoly (Fin 2)) {Θ : (Fin m → ℝ) → ℝ} (hΘ : Continuous Θ) {C : ℝ}
    (hC : ∀ y, |Θ y| ≤ C) :
    Tendsto (fun R => ∫ σ, fieldEval W (blockPair R σ)
        * Θ (fun j => fieldEval (p j) (blockPair R σ)) ∂pairState) atTop
      (𝓝 (∫ ω, fieldEval W ω * Θ (fun j => fieldEval (p j) ω) ∂copiesLaw (Fin 2))) := by
  obtain ⟨V, Q, -, hQ⟩ := exists_common_smears fun k : Option (Fin m) => k.elim W p
  obtain ⟨Q₀, hW⟩ : ∃ Q₀ : MvPolynomial V ℝ, ∀ ω, fieldEval W ω
      = MvPolynomial.eval (fun v => ω v.1.1 v.1.2.1) Q₀ := ⟨Q none, hQ none⟩
  obtain ⟨q, hp⟩ : ∃ q : Fin m → MvPolynomial V ℝ, ∀ j ω, fieldEval (p j) ω
      = MvPolynomial.eval (fun v => ω v.1.1 v.1.2.1) (q j) :=
    ⟨fun j => Q (some j), fun j => hQ (some j)⟩
  clear hQ Q
  have hvar : Continuous fun (y : Fin 2 → V → ℝ) (v : V) => y v.1.1 v :=
    continuous_pi fun v => (continuous_apply v).comp (continuous_apply v.1.1)
  have hH : Continuous fun y : Fin 2 → V → ℝ => MvPolynomial.eval (fun v => y v.1.1 v) Q₀
      * Θ fun j => MvPolynomial.eval (fun v => y v.1.1 v) (q j) :=
    ((MvPolynomial.continuous_eval _).comp hvar).mul
      (hΘ.comp (continuous_pi fun j => (MvPolynomial.continuous_eval _).comp hvar))
  have hsq := eventually_sq_le hin W (g := fun R σ => Θ fun j => fieldEval (p j) (blockPair R σ))
    (C := C) (fun R hR => hΘ.comp (continuous_pi fun j => continuous_fieldEval_blockPair hR (p j)))
    fun R σ => hC _
  simp only [hW, hp] at hsq ⊢
  exact tendsto_smears (fun v : V => v.1.2.1) hin hH hsq

end IsingMag
