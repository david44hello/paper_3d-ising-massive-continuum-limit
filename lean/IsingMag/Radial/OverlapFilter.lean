-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.OverlapSquare
public import IsingMag.Radial.OverlapTame
public import IsingMag.Radial.PolynomialDense
public import IsingMag.Radial.Steps

/-!
# Bounded functions of overlaps are limits of polynomials

* `integrable_exp_smear`: smeared spins of the critical field have all exponential moments.
* `exists_poly_near_function`: a bounded continuous function of polynomials is a limit in mean of
  polynomials in the same smears.
* `overlap_filter`: a bounded continuous function of overlaps is a limit in mean of polynomials whose
  tests are supported near the supports of the overlaps.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ENNReal

namespace IsingMag

variable {Δ : ℝ}

/-! ### Exponential moments -/

theorem integrable_exp_smear (hin : CriticalInputs Δ) (f : 𝓢(Space, ℝ)) (r : ℝ) :
    Integrable (fun T : TemperedField => Real.exp (r * |T f|)) criticalFieldLaw := by
  have hβ := criticalCoupling_nonneg
  obtain ⟨M, hM⟩ := (test_schwartz f).bound
  have hM0 : 0 ≤ M := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hM 0)) (decay_pos 0)
  obtain ⟨C, -, hC⟩ := exists_exp_smear_le hβ hin.limit.toZeroFieldMoments hin.plus 0
    (|2 * r| * M) le_rfl (by positivity)
  have hcont : Continuous fun T : TemperedField => Real.exp (r * |T f|) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_field_apply f).abs)
  refine (integrable_and_tendsto_of_sq_le (law_convergence hin 0 (fun _ => 0) tendsto_const_nhds)
    hcont (C := C) ((eventually_ge_atTop 1).mono fun R hR => ?_)).1
  have hb := continuous_blockField hR
  have hc2 : Continuous fun T : TemperedField => Real.exp (r * |T f|) ^ 2 := hcont.pow 2
  constructor
  · rw [magneticLaw_eq, integrable_map_measure hc2.measurable.aestronglyMeasurable
      hb.measurable.aemeasurable]
    exact integrable_of_continuous (hc2.comp hb) _
  · rw [integral_magneticLaw_zero hR hc2]
    have h1 := hC R 0 (fun _ => 0) (fun z => 2 * r * smearCoef criticalCoupling R f z) hR
      (fun z => by simp) fun z => by
        have h2 := isSmear_smearCoef (β := criticalCoupling) hβ hR (y := 0)
          (f := fun x => 2 * r * f x) (N := |2 * r| * M) (fun x => by
            rw [abs_mul, sub_zero, mul_assoc]
            exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)) z
        refine le_trans (le_of_eq ?_) h2
        simp only [smearCoef]
        congr 1; ring
    refine le_trans (integral_mono ?_ ?_ fun τ => ?_) h1
    · exact integrable_of_continuous (hc2.comp hb) _
    · refine integrable_of_continuous (Real.continuous_exp.comp (Continuous.abs ?_)) _
      exact continuous_spinSum ((summable_smearCoef hR (test_schwartz f)).mul_left (2 * r))
    · change Real.exp (r * |blockField (criticalScale R) R τ f|) ^ 2
        ≤ Real.exp |spinSum (fun z => 2 * r * smearCoef criticalCoupling R f z) τ|
      simp only [spinSum_const_mul, blockField_apply hR]
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      rw [abs_mul]
      push_cast
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)

/-! ### Polynomials near bounded functions -/

theorem abs_le_add_sq {ε : ℝ} (hε : 0 < ε) (x : ℝ) : |x| ≤ ε / 2 + x ^ 2 / (2 * ε) := by
  have h1 : 0 ≤ (|x| - ε) ^ 2 / (2 * ε) := by positivity
  have h2 : (|x| - ε) ^ 2 / (2 * ε) = |x| ^ 2 / (2 * ε) - |x| + ε / 2 := by field_simp; ring
  rw [h2, sq_abs] at h1
  linarith

/-- Small mean square implies small mean. -/
theorem integral_abs_lt_of_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h : Ω → ℝ} (hh : MemLp h 2 μ) {ε : ℝ} (hε : 0 < ε) (hsq : ∫ ω, h ω ^ 2 ∂μ < ε ^ 2) :
    ∫ ω, |h ω| ∂μ < ε := by
  have hdom : Integrable (fun ω => ε / 2 + h ω ^ 2 / (2 * ε)) μ :=
    (integrable_const _).add (hh.integrable_sq.div_const _)
  have h1 := integral_mono (hh.integrable one_le_two).abs hdom fun ω => abs_le_add_sq hε (h ω)
  rw [integral_add (integrable_const _) (hh.integrable_sq.div_const _), integral_div (2 * ε),
    integral_const, probReal_univ, one_smul] at h1
  have h2 : (∫ ω, h ω ^ 2 ∂μ) / (2 * ε) < ε / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

/-- A bounded continuous function of polynomials is a limit in mean of polynomials in the same
smears. -/
theorem exists_poly_near_function (hin : CriticalInputs Δ) {m : ℕ} (P : Fin m → FieldPoly (Fin 2))
    {Θ : (Fin m → ℝ) → ℝ} (hΘ : Continuous Θ) {C : ℝ} (hC : ∀ y, |Θ y| ≤ C) {U : Set Space}
    (hP : ∀ j, InRegion U (P j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : FieldPoly (Fin 2), InRegion U p ∧
      ∫ ω, |Θ (fun j => fieldEval (P j) ω) - fieldEval p ω| ∂copiesLaw (Fin 2) < ε := by
  classical
  obtain ⟨V, Q, hV, hQ⟩ := exists_common_smears P
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let x : (Fin 2 → TemperedField) → Fin (Fintype.card V) → ℝ := fun ω i => ω (e i).1.1 (e i).1.2.1
  have hx : Measurable x := measurable_pi_iff.mpr fun i =>
    (continuous_field_apply _).measurable.comp (measurable_pi_apply _)
  let ν : Measure (Fin (Fintype.card V) → ℝ) := (copiesLaw (Fin 2)).map x
  have hν : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.map x _))
  -- exponential moments
  have hexp : ∀ r : ℝ, Integrable (fun y : Fin (Fintype.card V) → ℝ => Real.exp (r * ∑ i, |y i|)) ν := by
    intro r
    have hc : Continuous fun y : Fin (Fintype.card V) → ℝ => Real.exp (r * ∑ i, |y i|) := by fun_prop
    rw [integrable_map_measure hc.measurable.aestronglyMeasurable hx.aemeasurable]
    have h1 : ∀ i, Integrable (fun ω => Real.exp ((Finset.univ : Finset (Fin (Fintype.card V))).card
        * (r * |x ω i|))) (copiesLaw (Fin 2)) := fun i => by
      have h2 := (measurePreserving_eval (fun _ : Fin 2 => criticalFieldLaw)
        (e i).1.1).integrable_comp_of_integrable (integrable_exp_smear hin (e i).1.2.1
          ((Finset.univ : Finset (Fin (Fintype.card V))).card * r))
      refine h2.congr (Eventually.of_forall fun ω => ?_)
      change Real.exp (_ * r * |ω (e i).1.1 (e i).1.2.1|) = _
      rw [mul_assoc]
    refine ((integrable_const (1 : ℝ)).add (integrable_finsetSum Finset.univ fun i _ => h1 i)).mono'
      (hc.measurable.comp hx).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    change ‖Real.exp (r * ∑ i, |x ω i|)‖ ≤ 1 + ∑ i, _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Finset.mul_sum]
    exact exp_sum_le Finset.univ
  -- the function of the smears
  let F : (Fin (Fintype.card V) → ℝ) → ℝ := fun y =>
    Θ fun j => MvPolynomial.eval (fun v => y (e.symm v)) (Q j)
  have hF : Continuous F := hΘ.comp (continuous_pi fun j => (MvPolynomial.continuous_eval _).comp
    (continuous_pi fun v => continuous_apply _))
  have hFval : ∀ ω, F (x ω) = Θ fun j => fieldEval (P j) ω := fun ω => by
    simp only [F, x, Equiv.apply_symm_apply, hQ]
  have hF2 : MemLp F 2 ν := MemLp.of_bound hF.measurable.aestronglyMeasurable C
    (Eventually.of_forall fun y => hC _)
  obtain ⟨s, hs, hle⟩ := exists_polynomial_near ν hexp F hF2 (by positivity : 0 < ε ^ 2)
  let p : FieldPoly (Fin 2) := MvPolynomial.rename (fun i => (e i).1) s
  have hpval : ∀ ω, fieldEval p ω = MvPolynomial.eval (x ω) s := fun ω => by
    rw [fieldEval, MvPolynomial.eval_rename]
    rfl
  refine ⟨p, ?_, ?_⟩
  · rw [InRegion, MvPolynomial.mem_supported]
    intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ (Finset.mem_coe.mp hw))
    have h1 : ((e i).1 : Fin 2 × OffTest) ∈ (V : Set (Fin 2 × OffTest)) := (e i).2
    rw [hV] at h1
    obtain ⟨j, hj⟩ := mem_iUnion.mp h1
    exact MvPolynomial.mem_supported.mp (hP j) hj
  · have hcs : Continuous fun y : Fin (Fintype.card V) → ℝ => MvPolynomial.eval y s :=
      MvPolynomial.continuous_eval s
    have hd : MemLp (fun y => F y - MvPolynomial.eval y s) 2 ν := hF2.sub hs
    have hca : Continuous fun y => |F y - MvPolynomial.eval y s| := (hF.sub hcs).abs
    have h1 := integral_abs_lt_of_sq hd hε hle
    rw [integral_map hx.aemeasurable hca.measurable.aestronglyMeasurable] at h1
    simpa only [hFval, hpval] using h1

/-! ### Regions -/



theorem inRegion_pairPoly {U : Set Space} {N : ℕ} (a : Fin N → ℝ) (f g : Fin N → OffTest)
    (h : ∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ U ∧ tsupport ((g i).1 : Space → ℝ) ⊆ U) :
    InRegion U (pairPoly a f g) :=
  Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.mul_mem _ (MvPolynomial.X_mem_supported.mpr (h i).1)
      (MvPolynomial.X_mem_supported.mpr (h i).2))

/-- Bounded continuous functions of overlaps are limits in mean of polynomials near the supports. -/
theorem overlap_filter (hin : CriticalInputs Δ) {m : ℕ} {φ : Fin m → OffTest}
    {q : Fin m → (Fin 2 → TemperedField) → ℝ} (hq : ∀ j, IsOverlapLimit (φ j) (q j))
    {Θ : (Fin m → ℝ) → ℝ} {U : Set Space} (hU : IsOpen U)
    (hφU : ∀ j, tsupport ((φ j).1 : Space → ℝ) ⊆ U) (hΘ : Continuous Θ) {C : ℝ}
    (hC : ∀ y, |Θ y| ≤ C) : InMeanClosure 2 U fun ω => Θ fun j => q j ω := by
  have hqm : AEMeasurable (fun ω j => q j ω) (copiesLaw (Fin 2)) :=
    aemeasurable_pi_iff.mpr fun j => (hq j).1.aestronglyMeasurable.aemeasurable
  have hint : ∀ {Ψ : (Fin m → ℝ) → ℝ}, Continuous Ψ → (∀ y, |Ψ y| ≤ C) →
      ∀ {F : (Fin 2 → TemperedField) → Fin m → ℝ}, AEMeasurable F (copiesLaw (Fin 2)) →
        Integrable (fun ω => Ψ (F ω)) (copiesLaw (Fin 2)) := fun hΨ hb F hF =>
    Integrable.of_bound (hΨ.comp_aestronglyMeasurable hF.aestronglyMeasurable) C
      (Eventually.of_forall fun ω => hb _)
  refine ⟨hint hΘ hC hqm, fun ε hε => ?_⟩
  obtain ⟨Ψ, hΨ, hlim, -⟩ := exists_tame_seq hΘ hC
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  -- a tame function near `Θ`
  have h1 : Tendsto (fun n => ∫ ω, |Θ (fun j => q j ω) - Ψ n fun j => q j ω| ∂copiesLaw (Fin 2)) atTop
      (𝓝 0) := by
    have h2 := tendsto_integral_of_dominated_convergence (μ := copiesLaw (Fin 2))
      (F := fun n ω => |Θ (fun j => q j ω) - Ψ n fun j => q j ω|) (f := fun _ => 0) (fun _ => 2 * C)
      (fun n => ((hint hΘ hC hqm).sub (hint (hΨ n).cont (hΨ n).bound hqm)).abs.aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_abs]
        have := abs_sub (Θ fun j => q j ω) (Ψ n fun j => q j ω)
        linarith [hC fun j => q j ω, (hΨ n).bound fun j => q j ω])
      (Eventually.of_forall fun ω => by
        have h3 := ((hlim fun j => q j ω).const_sub (Θ fun j => q j ω)).abs
        rwa [sub_self, abs_zero] at h3)
    rwa [integral_zero] at h2
  obtain ⟨n, hn⟩ := (h1.eventually_lt_const (by positivity : 0 < ε / 3)).exists
  -- sums of products near the overlaps
  obtain ⟨D, hD0, hD⟩ := (hΨ n).modulus (ε / 6) (by positivity)
  set δ : ℝ := ε / (6 * (D * m + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  choose N a f g hfg hN using fun j => overlap_limit_near hin (hq j) hU (hφU j) hδ0
  let P : Fin m → FieldPoly (Fin 2) := fun j => pairPoly (a j) (f j) (g j)
  have h4 := integral_tame_sub_le (hΨ n) hD (fun j => (hq j).1) fun j => memLp_fieldEval hin (P j)
  have h5 : ∫ ω, |Ψ n (fun j => q j ω) - Ψ n fun j => fieldEval (P j) ω| ∂copiesLaw (Fin 2)
      ≤ ε / 3 := by
    refine h4.2.trans ?_
    have h6 : ∑ j, ∫ ω, (q j ω - fieldEval (P j) ω) ^ 2 ∂copiesLaw (Fin 2) ≤ m * δ := by
      refine (Finset.sum_le_sum fun j _ => (hN j).le).trans (le_of_eq ?_)
      simp
    have h7 : D * (m * δ) ≤ ε / 6 := by
      rw [hδ, ← mul_assoc, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 0 ≤ D * m := by positivity
      nlinarith
    linarith [mul_le_mul_of_nonneg_left h6 hD0]
  -- a polynomial
  obtain ⟨p, hpU, hp⟩ := exists_poly_near_function hin P (hΨ n).cont (hΨ n).bound
    (fun j => inRegion_pairPoly (a j) (f j) (g j) (hfg j)) (by positivity : 0 < ε / 3)
  refine ⟨p, hpU, ?_⟩
  have hPm : AEMeasurable (fun ω j => fieldEval (P j) ω) (copiesLaw (Fin 2)) :=
    aemeasurable_pi_iff.mpr fun j => (poly_integrable hin 2 (P j)).1.aemeasurable
  have i1 : Integrable (fun ω => |Θ (fun j => q j ω) - Ψ n fun j => q j ω|) (copiesLaw (Fin 2)) :=
    ((hint hΘ hC hqm).sub (hint (hΨ n).cont (hΨ n).bound hqm)).abs
  have i2 := h4.1
  have i3 : Integrable (fun ω => |Ψ n (fun j => fieldEval (P j) ω) - fieldEval p ω|)
      (copiesLaw (Fin 2)) :=
    ((hint (hΨ n).cont (hΨ n).bound hPm).sub (integrable_fieldEval hin p)).abs
  have h8 : ∫ ω, |Θ (fun j => q j ω) - fieldEval p ω| ∂copiesLaw (Fin 2)
      ≤ ∫ ω, |Θ (fun j => q j ω) - Ψ n fun j => q j ω| ∂copiesLaw (Fin 2)
        + ∫ ω, |Ψ n (fun j => q j ω) - Ψ n fun j => fieldEval (P j) ω| ∂copiesLaw (Fin 2)
        + ∫ ω, |Ψ n (fun j => fieldEval (P j) ω) - fieldEval p ω| ∂copiesLaw (Fin 2) := by
    have i12 : Integrable (fun ω => |Θ (fun j => q j ω) - Ψ n fun j => q j ω|
        + |Ψ n (fun j => q j ω) - Ψ n fun j => fieldEval (P j) ω|) (copiesLaw (Fin 2)) := i1.add i2
    have e1 := integral_add i1 i2
    have e2 := integral_add i12 i3
    refine le_trans (integral_mono ((hint hΘ hC hqm).sub (integrable_fieldEval hin p)).abs
      (i12.add i3) fun ω => ?_) (le_of_eq (e2.trans ?_))
    · change |Θ (fun j => q j ω) - fieldEval p ω| ≤ |Θ (fun j => q j ω) - Ψ n fun j => q j ω|
        + |Ψ n (fun j => q j ω) - Ψ n fun j => fieldEval (P j) ω|
        + |Ψ n (fun j => fieldEval (P j) ω) - fieldEval p ω|
      exact (abs_sub_le _ (Ψ n fun j => fieldEval (P j) ω) _).trans
        (add_le_add (abs_sub_le _ _ _) le_rfl)
    · rw [e1]
  linarith

end IsingMag
