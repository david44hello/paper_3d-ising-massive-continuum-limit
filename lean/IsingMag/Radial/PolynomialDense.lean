-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Polynomials are dense in the square integrable functions of a law with exponential moments
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace IsingMag

private theorem polynomial_eval_continuous {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun y : Fin n → ℝ => MvPolynomial.eval y p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
      simpa only [MvPolynomial.eval_C] using
        (continuous_const : Continuous (fun _ : Fin n → ℝ => a))
  | add p q hp hq =>
      convert hp.add hq using 1 <;> ext y <;>
        simp only [MvPolynomial.eval_add, Pi.add_apply]
  | mul_X p i hp =>
      convert hp.mul (continuous_apply i) using 1 <;> ext y <;>
        simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X, Pi.mul_apply]

private theorem polynomial_exp_bound {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) :
    ∃ C k : ℝ, 0 ≤ C ∧ 0 ≤ k ∧
      ∀ y : Fin n → ℝ,
        |MvPolynomial.eval y p| ≤ C * Real.exp (k * ∑ i, |y i|) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
      refine ⟨|a|, 0, abs_nonneg _, le_rfl, ?_⟩
      intro y
      simp
  | add p q hp hq =>
      obtain ⟨C, k, hC, hk, hp⟩ := hp
      obtain ⟨D, l, hD, hl, hq⟩ := hq
      refine ⟨C + D, k + l, add_nonneg hC hD, add_nonneg hk hl, ?_⟩
      intro y
      have hs : 0 ≤ ∑ i, |y i| :=
        Finset.sum_nonneg (fun i _ => abs_nonneg (y i))
      have hkexp :
          Real.exp (k * ∑ i, |y i|) ≤
            Real.exp ((k + l) * ∑ i, |y i|) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by linarith) hs)
      have hlexp :
          Real.exp (l * ∑ i, |y i|) ≤
            Real.exp ((k + l) * ∑ i, |y i|) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by linarith) hs)
      calc
        |MvPolynomial.eval y (p + q)| ≤
            |MvPolynomial.eval y p| + |MvPolynomial.eval y q| := by
              rw [MvPolynomial.eval_add]
              exact abs_add_le _ _
        _ ≤ C * Real.exp (k * ∑ i, |y i|) +
            D * Real.exp (l * ∑ i, |y i|) :=
          add_le_add (hp y) (hq y)
        _ ≤ C * Real.exp ((k + l) * ∑ i, |y i|) +
            D * Real.exp ((k + l) * ∑ i, |y i|) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hkexp hC)
            (mul_le_mul_of_nonneg_left hlexp hD)
        _ = (C + D) * Real.exp ((k + l) * ∑ i, |y i|) := by ring
  | mul_X p i hp =>
      obtain ⟨C, k, hC, hk, hp⟩ := hp
      refine ⟨C, k + 1, hC, add_nonneg hk zero_le_one, ?_⟩
      intro y
      have hi : |y i| ≤ ∑ j, |y j| :=
        Finset.single_le_sum
          (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i)
      have hvar : |y i| ≤ Real.exp (∑ j, |y j|) := by
        have he := Real.add_one_le_exp (∑ j, |y j|)
        linarith
      calc
        |MvPolynomial.eval y (p * MvPolynomial.X i)| =
            |MvPolynomial.eval y p| * |y i| := by
              simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X, abs_mul]
        _ ≤ (C * Real.exp (k * ∑ j, |y j|)) *
            Real.exp (∑ j, |y j|) :=
          mul_le_mul (hp y) hvar (abs_nonneg _)
            (mul_nonneg hC (Real.exp_pos _).le)
        _ = C * Real.exp ((k + 1) * ∑ j, |y j|) := by
          rw [add_mul, one_mul, Real.exp_add]
          ring

private theorem polynomial_sq_mul_exp_integrable {n : ℕ}
    (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν]
    (hexp : ∀ c : ℝ,
      Integrable (fun y : Fin n → ℝ => Real.exp (c * ∑ i, |y i|)) ν)
    (p : MvPolynomial (Fin n) ℝ) (c : ℝ) :
    Integrable
      (fun y : Fin n → ℝ =>
        MvPolynomial.eval y p ^ 2 * Real.exp (c * ∑ i, |y i|)) ν := by
  classical
  obtain ⟨C, k, hC, hk, hbound⟩ := polynomial_exp_bound p
  have hscont : Continuous (fun y : Fin n → ℝ => ∑ i, |y i|) := by
    fun_prop
  have hecont :
      Continuous (fun y : Fin n → ℝ => Real.exp (c * ∑ i, |y i|)) := by
    have hmul :
        Continuous (fun y : Fin n → ℝ => c * ∑ i, |y i|) := by
      convert
        (continuous_const : Continuous (fun _ : Fin n → ℝ => c)).mul hscont
        using 1 <;> ext y <;> simp only [Pi.mul_apply]
    convert Real.continuous_exp.comp hmul using 1 <;> ext y <;>
      simp only [Function.comp_apply]
  have hm :
      AEStronglyMeasurable
        (fun y : Fin n → ℝ =>
          MvPolynomial.eval y p ^ 2 * Real.exp (c * ∑ i, |y i|)) ν := by
    have hc :
        Continuous
          (fun y : Fin n → ℝ =>
            MvPolynomial.eval y p ^ 2 * Real.exp (c * ∑ i, |y i|)) := by
      convert ((polynomial_eval_continuous p).pow 2).mul hecont using 1 <;>
        ext y <;> simp only [Pi.mul_apply, Pi.pow_apply]
    exact hc.aestronglyMeasurable
  refine ((hexp (2 * k + c)).const_mul (C ^ 2)).mono' hm ?_
  filter_upwards [] with y
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  have hnonneg : 0 ≤ C * Real.exp (k * ∑ i, |y i|) :=
    mul_nonneg hC (Real.exp_pos _).le
  have hsq :
      MvPolynomial.eval y p ^ 2 ≤
        (C * Real.exp (k * ∑ i, |y i|)) ^ 2 := by
    have hmul :=
      mul_le_mul (hbound y) (hbound y)
        (abs_nonneg (MvPolynomial.eval y p)) hnonneg
    simpa only [← pow_two, sq_abs] using hmul
  calc
    MvPolynomial.eval y p ^ 2 * Real.exp (c * ∑ i, |y i|) ≤
        (C * Real.exp (k * ∑ i, |y i|)) ^ 2 *
          Real.exp (c * ∑ i, |y i|) :=
      mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    _ = C ^ 2 * Real.exp ((2 * k + c) * ∑ i, |y i|) := by
      rw [show (2 * k + c) * (∑ i, |y i|) =
          (k * (∑ i, |y i|) + k * (∑ i, |y i|)) +
            c * (∑ i, |y i|) by ring,
        Real.exp_add, Real.exp_add]
      ring

private theorem polynomial_sq_integrable {n : ℕ}
    (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν]
    (hexp : ∀ c : ℝ,
      Integrable (fun y : Fin n → ℝ => Real.exp (c * ∑ i, |y i|)) ν)
    (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun y => MvPolynomial.eval y p ^ 2) ν := by
  simpa only [zero_mul, Real.exp_zero, mul_one] using
    polynomial_sq_mul_exp_integrable ν hexp p 0

private theorem polynomial_memLp {n : ℕ}
    (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν]
    (hexp : ∀ c : ℝ,
      Integrable (fun y : Fin n → ℝ => Real.exp (c * ∑ i, |y i|)) ν)
    (p : MvPolynomial (Fin n) ℝ) :
    MemLp (fun y => MvPolynomial.eval y p) 2 ν := by
  exact
    (memLp_two_iff_integrable_sq
      (polynomial_eval_continuous p).aestronglyMeasurable).2
      (polynomial_sq_integrable ν hexp p)

private theorem exponential_memLp {n : ℕ}
    (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν]
    (hexp : ∀ c : ℝ,
      Integrable (fun y : Fin n → ℝ => Real.exp (c * ∑ i, |y i|)) ν)
    (c : ℝ) :
    MemLp (fun y : Fin n → ℝ => Real.exp (c * ∑ i, |y i|)) 2 ν := by
  have hc :
      Continuous (fun y : Fin n → ℝ => Real.exp (c * ∑ i, |y i|)) := by
    fun_prop
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
  have heq :
      (fun y : Fin n → ℝ => Real.exp (c * ∑ i, |y i|) ^ 2) =
        (fun y : Fin n → ℝ => Real.exp ((2 * c) * ∑ i, |y i|)) := by
    funext y
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [heq]
  exact hexp (2 * c)

private theorem integrable_abs_mul_exponential {n : ℕ}
    (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν]
    (hexp : ∀ c : ℝ,
      Integrable (fun y : Fin n → ℝ => Real.exp (c * ∑ i, |y i|)) ν)
    (g : (Fin n → ℝ) → ℝ) (hg : MemLp g 2 ν) (c : ℝ) :
    Integrable
      (fun y : Fin n → ℝ => |g y| * Real.exp (c * ∑ i, |y i|)) ν := by
  have h := hg.integrable_mul (exponential_memLp ν hexp c)
  convert h.norm using 1
  ext y
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul,
    abs_of_pos (Real.exp_pos _)]

private theorem linear_form_abs_bound {n : ℕ}
    (t y : Fin n → ℝ) :
    |∑ i, t i * y i| ≤ (∑ i, |t i|) * ∑ i, |y i| := by
  classical
  calc
    |∑ i, t i * y i| ≤ ∑ i, |t i * y i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |t i| * |y i| := by
      simp only [abs_mul]
    _ ≤ ∑ i, |t i| * (∑ j, |y j|) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum
          (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i))
        (abs_nonneg (t i))
    _ = (∑ i, |t i|) * ∑ j, |y j| := by
      rw [Finset.sum_mul]

private theorem integrable_abs_mul_exponential_linear_form {n : ℕ}
    (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν]
    (hexp : ∀ c : ℝ,
      Integrable (fun y : Fin n → ℝ => Real.exp (c * ∑ i, |y i|)) ν)
    (g : (Fin n → ℝ) → ℝ) (hg : MemLp g 2 ν)
    (t : Fin n → ℝ) (c : ℝ) :
    Integrable
      (fun y : Fin n → ℝ =>
        |g y| * Real.exp (c * |∑ i, t i * y i|)) ν := by
  classical
  have he :
      Continuous
        (fun y : Fin n → ℝ => Real.exp (c * |∑ i, t i * y i|)) := by
    fun_prop
  have hm :
      AEStronglyMeasurable
        (fun y : Fin n → ℝ =>
          |g y| * Real.exp (c * |∑ i, t i * y i|)) ν := by
    convert hg.aestronglyMeasurable.norm.mul he.aestronglyMeasurable
      using 1 <;> ext y <;>
      simp only [Real.norm_eq_abs, Pi.mul_apply]
  refine
    (integrable_abs_mul_exponential ν hexp g hg
      (|c| * ∑ i, |t i|)).mono' hm ?_
  filter_upwards [] with y
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
  apply mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  apply Real.exp_le_exp.mpr
  calc
    c * |∑ i, t i * y i| ≤ |c| * |∑ i, t i * y i| :=
      mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg _)
    _ ≤ |c| * ((∑ i, |t i|) * ∑ i, |y i|) :=
      mul_le_mul_of_nonneg_left (linear_form_abs_bound t y) (abs_nonneg _)
    _ = (|c| * ∑ i, |t i|) * ∑ i, |y i| := by
      ring

private theorem polynomial_eval_linear_form_pow {n : ℕ}
    (t y : Fin n → ℝ) (k : ℕ) :
    MvPolynomial.eval y
        ((∑ i : Fin n, MvPolynomial.C (t i) * MvPolynomial.X i) ^ k) =
      (∑ i, t i * y i) ^ k := by
  classical
  have hlinear :
      MvPolynomial.eval y
          (∑ i : Fin n, MvPolynomial.C (t i) * MvPolynomial.X i) =
        ∑ i, t i * y i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change
      MvPolynomial.eval y (MvPolynomial.C (t i) * MvPolynomial.X i) =
        t i * y i
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [map_pow]
  exact congrArg (fun r : ℝ => r ^ k) hlinear

private theorem complex_exp_partial_sum_norm_bound (s : ℝ) (N : ℕ) :
    ‖∑ k ∈ Finset.range N,
      (((s : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))‖ ≤
        Real.exp |s| := by
  calc
    _ ≤ ∑ k ∈ Finset.range N,
          ‖((s : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)‖ :=
      norm_sum_le _ _
    _ = ∑ k ∈ Finset.range N, |s| ^ k / (k.factorial : ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      simp [norm_div, norm_pow, norm_mul, Real.norm_eq_abs]
    _ ≤ Real.exp |s| :=
      Real.sum_le_exp_of_nonneg (abs_nonneg s) N

private theorem fourier_integral_annihilator_eq_zero {n : ℕ}
    (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν]
    (g : (Fin n → ℝ) → ℝ) (hg : MemLp g 2 ν)
    (hfourier : ∀ t : Fin n → ℝ,
      (∫ y, (g y : ℂ) *
        Complex.exp (((∑ i, t i * y i : ℝ) : ℂ) * Complex.I) ∂ν) = 0) :
    g =ᵐ[ν] 0 := by
  classical
  have hgi : Integrable g ν :=
    MemLp.integrable (by norm_num : (1 : ENNReal) ≤ 2) hg
  let a : (Fin n → ℝ) → ℝ := fun y => |g y|
  let b : (Fin n → ℝ) → ℝ := fun y => |g y| - g y
  have ha0 (y : Fin n → ℝ) : 0 ≤ a y := abs_nonneg _
  have hb0 (y : Fin n → ℝ) : 0 ≤ b y :=
    sub_nonneg.mpr (le_abs_self (g y))
  have ha : Integrable a ν := by
    simpa only [a, Real.norm_eq_abs] using hgi.norm
  have hb : Integrable b ν := ha.sub hgi
  have ham : AEMeasurable (fun y => ENNReal.ofReal (a y)) ν :=
    ha.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hbm : AEMeasurable (fun y => ENNReal.ofReal (b y)) ν :=
    hb.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  let νa : Measure (Fin n → ℝ) :=
    ν.withDensity (fun y => ENNReal.ofReal (a y))
  let νb : Measure (Fin n → ℝ) :=
    ν.withDensity (fun y => ENNReal.ofReal (b y))
  letI : IsFiniteMeasure νa := by
    dsimp [νa]
    exact isFiniteMeasure_withDensity_ofReal ha.hasFiniteIntegral
  letI : IsFiniteMeasure νb := by
    dsimp [νb]
    exact isFiniteMeasure_withDensity_ofReal hb.hasFiniteIntegral
  have hint (u : (Fin n → ℝ) → ℝ) (hu : Integrable u ν)
      (L : StrongDual ℝ (Fin n → ℝ)) :
      Integrable
        (fun y => (u y : ℂ) * Complex.exp ((L y : ℂ) * Complex.I)) ν := by
    have hc :
        Continuous
          (fun y : Fin n → ℝ =>
            Complex.exp ((L y : ℂ) * Complex.I)) := by
      fun_prop
    refine hu.norm.mono'
      (hu.ofReal.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
    filter_upwards [] with y
    simp [norm_mul, Complex.norm_exp, Complex.mul_re]
  have hmeasures : νa = νb := by
    apply Measure.ext_of_charFunDual
    funext L
    let t : Fin n → ℝ := fun i => L (Pi.single i (1 : ℝ))
    have hL (y : Fin n → ℝ) : L y = ∑ i, t i * y i := by
      have hy : (∑ i : Fin n, y i • Pi.single i (1 : ℝ)) = y := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply, mul_ite]
      calc
        L y = L (∑ i : Fin n, y i • Pi.single i (1 : ℝ)) :=
          congrArg L hy.symm
        _ = ∑ i : Fin n, y i * L (Pi.single i (1 : ℝ)) := by
          simp
        _ = ∑ i, t i * y i := by
          apply Finset.sum_congr rfl
          intro i hi
          exact mul_comm _ _
    have hfL :
        (∫ y, (g y : ℂ) *
          Complex.exp ((L y : ℂ) * Complex.I) ∂ν) = 0 := by
      calc
        _ = ∫ y, (g y : ℂ) *
            Complex.exp (((∑ i, t i * y i : ℝ) : ℂ) * Complex.I) ∂ν := by
          apply integral_congr_ae
          filter_upwards [] with y
          rw [hL y]
        _ = 0 := hfourier t
    rw [charFunDual_apply, charFunDual_apply]
    change
      (∫ y, Complex.exp ((L y : ℂ) * Complex.I)
        ∂(ν.withDensity (fun y => ENNReal.ofReal (a y)))) =
      (∫ y, Complex.exp ((L y : ℂ) * Complex.I)
        ∂(ν.withDensity (fun y => ENNReal.ofReal (b y))))
    rw [integral_withDensity_eq_integral_toReal_smul₀ ham (by simp),
      integral_withDensity_eq_integral_toReal_smul₀ hbm (by simp)]
    simp only [ENNReal.toReal_ofReal, ha0, hb0, Algebra.smul_def]
    change
      (∫ y, (a y : ℂ) * Complex.exp ((L y : ℂ) * Complex.I) ∂ν) =
      (∫ y, (b y : ℂ) * Complex.exp ((L y : ℂ) * Complex.I) ∂ν)
    apply sub_eq_zero.mp
    calc
      _ = ∫ y, (g y : ℂ) *
          Complex.exp ((L y : ℂ) * Complex.I) ∂ν := by
        rw [← integral_sub (hint a ha L) (hint b hb L)]
        apply integral_congr_ae
        filter_upwards [] with y
        simp only [a, b, Complex.ofReal_sub]
        ring
      _ = 0 := hfL
  have hdens :
      (fun y => ENNReal.ofReal (a y)) =ᵐ[ν]
        (fun y => ENNReal.ofReal (b y)) :=
    (withDensity_eq_iff_of_sigmaFinite ham hbm).mp hmeasures
  filter_upwards [hdens] with y hy
  have hreal := congrArg ENNReal.toReal hy
  rw [ENNReal.toReal_ofReal (ha0 y), ENNReal.toReal_ofReal (hb0 y)] at hreal
  change g y = 0
  dsimp [a, b] at hreal
  linarith

private theorem polynomial_integral_annihilator_eq_zero {n : ℕ}
    (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν]
    (hexp : ∀ c : ℝ,
      Integrable (fun y : Fin n → ℝ => Real.exp (c * ∑ i, |y i|)) ν)
    (g : (Fin n → ℝ) → ℝ) (hg : MemLp g 2 ν)
    (horth : ∀ p : MvPolynomial (Fin n) ℝ,
      ∫ y, g y * MvPolynomial.eval y p ∂ν = 0) :
    g =ᵐ[ν] 0 := by
  classical
  have hmom (t : Fin n → ℝ) (k : ℕ) :
      ∫ y, g y * (∑ i, t i * y i) ^ k ∂ν = 0 := by
    calc
      (∫ y, g y * (∑ i, t i * y i) ^ k ∂ν) =
          ∫ y, g y * MvPolynomial.eval y
            ((∑ i : Fin n, MvPolynomial.C (t i) * MvPolynomial.X i) ^ k) ∂ν := by
              apply integral_congr_ae
              filter_upwards [] with y
              exact congrArg (fun a : ℝ => g y * a)
                (polynomial_eval_linear_form_pow t y k).symm
      _ = 0 := horth _
  have himom (t : Fin n → ℝ) (k : ℕ) :
      Integrable (fun y => g y * (∑ i, t i * y i) ^ k) ν := by
    have h :=
      hg.integrable_mul
        (polynomial_memLp ν hexp
          ((∑ i : Fin n, MvPolynomial.C (t i) * MvPolynomial.X i) ^ k))
    convert h using 1 <;> ext y <;>
      simp only [Pi.mul_apply, polynomial_eval_linear_form_pow]
  have hdom (t : Fin n → ℝ) (c : ℝ) :
      Integrable
        (fun y : Fin n → ℝ =>
          |g y| * Real.exp (c * |∑ i, t i * y i|)) ν :=
    integrable_abs_mul_exponential_linear_form ν hexp g hg t c
  have hcmom (t : Fin n → ℝ) (k : ℕ) :
      (∫ y, (g y : ℂ) * ((∑ i, t i * y i : ℝ) : ℂ) ^ k ∂ν) = 0 := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) (hmom t k)
    rw [← integral_complex_ofReal] at h
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_zero] using h
  have hcterm (t : Fin n → ℝ) (k : ℕ) :
      (∫ y, (g y : ℂ) *
        ((((∑ i, t i * y i : ℝ) : ℂ) * Complex.I) ^ k /
          (k.factorial : ℂ)) ∂ν) = 0 := by
    calc
      _ = (Complex.I ^ k / (k.factorial : ℂ)) *
          (∫ y, (g y : ℂ) * ((∑ i, t i * y i : ℝ) : ℂ) ^ k ∂ν) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with y
        simp only [mul_pow]
        ring
      _ = 0 := by rw [hcmom, mul_zero]
  have hciterm (t : Fin n → ℝ) (k : ℕ) :
      Integrable
        (fun y => (g y : ℂ) *
          ((((∑ i, t i * y i : ℝ) : ℂ) * Complex.I) ^ k /
            (k.factorial : ℂ))) ν := by
    have hi :=
      ((himom t k).ofReal).const_mul
        (Complex.I ^ k / (k.factorial : ℂ))
    convert hi using 1
    ext y
    change
      (g y : ℂ) *
          ((((∑ i, t i * y i : ℝ) : ℂ) * Complex.I) ^ k /
            (k.factorial : ℂ)) =
        (Complex.I ^ k / (k.factorial : ℂ)) *
          ((g y * (∑ i, t i * y i) ^ k : ℝ) : ℂ)
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]
    ring
  have hpartial_integrable (t : Fin n → ℝ) (N : ℕ) :
      Integrable
        (fun y => (g y : ℂ) *
          (∑ k ∈ Finset.range N,
            (((∑ i, t i * y i : ℝ) : ℂ) * Complex.I) ^ k /
              (k.factorial : ℂ))) ν := by
    simp_rw [Finset.mul_sum]
    exact integrable_finset_sum _ (fun k hk => hciterm t k)
  have hpartial_zero (t : Fin n → ℝ) (N : ℕ) :
      (∫ y, (g y : ℂ) *
        (∑ k ∈ Finset.range N,
          (((∑ i, t i * y i : ℝ) : ℂ) * Complex.I) ^ k /
            (k.factorial : ℂ)) ∂ν) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [integral_finset_sum _ (fun k hk => hciterm t k)]
    simp only [hcterm, Finset.sum_const_zero]
  have hpartial_bound (t : Fin n → ℝ) (N : ℕ) (y : Fin n → ℝ) :
      ‖(g y : ℂ) *
        (∑ k ∈ Finset.range N,
          (((∑ i, t i * y i : ℝ) : ℂ) * Complex.I) ^ k /
            (k.factorial : ℂ))‖ ≤
        |g y| * Real.exp |∑ i, t i * y i| := by
    rw [norm_mul]
    simpa [Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left
        (complex_exp_partial_sum_norm_bound (∑ i, t i * y i) N)
        (abs_nonneg (g y))
  apply fourier_integral_annihilator_eq_zero ν g hg
  intro t
  have hlim :
      Tendsto
        (fun N : ℕ =>
          ∫ y, (g y : ℂ) *
            (∑ k ∈ Finset.range N,
              (((∑ i, t i * y i : ℝ) : ℂ) * Complex.I) ^ k /
                (k.factorial : ℂ)) ∂ν)
        atTop
        (𝓝 (∫ y, (g y : ℂ) *
          Complex.exp (((∑ i, t i * y i : ℝ) : ℂ) * Complex.I) ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun y : Fin n → ℝ => |g y| * Real.exp |∑ i, t i * y i|)
    · intro N
      exact (hpartial_integrable t N).aestronglyMeasurable
    · simpa only [one_mul] using hdom t 1
    · intro N
      exact Eventually.of_forall (hpartial_bound t N)
    · apply Eventually.of_forall
      intro y
      let z : ℂ := (((∑ i, t i * y i : ℝ) : ℂ) * Complex.I)
      have hs :
          HasSum (fun k : ℕ => z ^ k / (k.factorial : ℂ))
            (Complex.exp z) := by
        first
        | simpa using (NormedSpace.expSeries_div_hasSum_exp z)
        | simpa only [NormedSpace.exp_eq_exp_ℂ] using
            (NormedSpace.expSeries_div_hasSum_exp z)
        | simpa only [Complex.exp_eq_exp_ℂ] using
            (NormedSpace.expSeries_div_hasSum_exp z)
        | simpa only [exp_eq_exp_ℂ] using
            (NormedSpace.expSeries_div_hasSum_exp z)
      exact tendsto_const_nhds.mul hs.tendsto_sum_nat
  apply tendsto_nhds_unique hlim
  simpa only [hpartial_zero] using
    (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (0 : ℂ)))

private theorem polynomial_classes_dense {n : ℕ}
    (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν]
    (hexp : ∀ c : ℝ,
      Integrable (fun y : Fin n → ℝ => Real.exp (c * ∑ i, |y i|)) ν) :
    DenseRange
      (fun p : MvPolynomial (Fin n) ℝ =>
        (polynomial_memLp ν hexp p).toLp
          (fun y => MvPolynomial.eval y p)) := by
  classical
  let P₀ : MvPolynomial (Fin n) ℝ → Lp ℝ 2 ν :=
    fun p =>
      (polynomial_memLp ν hexp p).toLp
        (fun y => MvPolynomial.eval y p)
  let P : MvPolynomial (Fin n) ℝ →ₗ[ℝ] Lp ℝ 2 ν :=
    { toFun := P₀
      map_add' := by
        intro p q
        apply Lp.ext
        filter_upwards
          [(polynomial_memLp ν hexp (p + q)).coeFn_toLp,
            Lp.coeFn_add (P₀ p) (P₀ q),
            (polynomial_memLp ν hexp p).coeFn_toLp,
            (polynomial_memLp ν hexp q).coeFn_toLp]
          with y hpq hadd hp hq
        rw [hadd]
        change (P₀ (p + q)) y = (P₀ p) y + (P₀ q) y
        rw [hpq, hp, hq, MvPolynomial.eval_add]
      map_smul' := by
        intro a p
        apply Lp.ext
        filter_upwards
          [(polynomial_memLp ν hexp (a • p)).coeFn_toLp,
            Lp.coeFn_smul a (P₀ p),
            (polynomial_memLp ν hexp p).coeFn_toLp]
          with y hap hsmul hp
        change (P₀ (a • p)) y = (a • P₀ p) y
        rw [hsmul]
        change (P₀ (a • p)) y = a * (P₀ p) y
        rw [hap, hp]
        simp }
  let S : Submodule ℝ (Lp ℝ 2 ν) := LinearMap.range P
  have hbot : S.orthogonal = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro g hg
    have horthg := hg
    rw [Submodule.mem_orthogonal'] at horthg
    have hgp : ∀ p : MvPolynomial (Fin n) ℝ,
        ∫ y, g y * MvPolynomial.eval y p ∂ν = 0 := by
      intro p
      have hi : inner ℝ g (P p) = 0 :=
        horthg (P p) ⟨p, rfl⟩
      rw [L2.inner_def] at hi
      have heq :
          (∫ y, g y * MvPolynomial.eval y p ∂ν) =
            ∫ y, inner ℝ (g y) ((P p) y) ∂ν := by
        apply integral_congr_ae
        filter_upwards [(polynomial_memLp ν hexp p).coeFn_toLp] with y hp
        change g y * MvPolynomial.eval y p =
          inner ℝ (g y) ((P₀ p) y)
        rw [hp]
        simp [mul_comm]
      exact heq.trans hi
    have hgz : (fun y => g y) =ᵐ[ν] 0 :=
      polynomial_integral_annihilator_eq_zero ν hexp
        (fun y => g y) (Lp.memLp g) hgp
    have hzero : g = 0 := by
      apply Lp.ext
      exact hgz.trans (Lp.coeFn_zero ℝ 2 ν).symm
    simpa only [Submodule.mem_bot] using hzero
  have htop : S.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff]
    exact hbot
  intro g
  change g ∈ closure (S : Set (Lp ℝ 2 ν))
  rw [← Submodule.topologicalClosure_coe, htop]
  trivial

private theorem polynomial_mean_square_dense {n : ℕ}
    (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν]
    (hexp : ∀ c : ℝ,
      Integrable (fun y : Fin n → ℝ => Real.exp (c * ∑ i, |y i|)) ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin n) ℝ,
      ∫ y, (f y - MvPolynomial.eval y p) ^ 2 ∂ν < ε := by
  let P : MvPolynomial (Fin n) ℝ → Lp ℝ 2 ν :=
    fun p =>
      (polynomial_memLp ν hexp p).toLp
        (fun y => MvPolynomial.eval y p)
  let f₂ : Lp ℝ 2 ν := hf.toLp f
  have hd : DenseRange P := polynomial_classes_dense ν hexp
  have hcl : f₂ ∈ closure (Set.range P) := hd f₂
  obtain ⟨v, hv, hdist⟩ :=
    (Metric.mem_closure_iff.mp hcl) (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  obtain ⟨p, rfl⟩ := hv
  refine ⟨p, ?_⟩
  have haef : f₂ =ᵐ[ν] f := hf.coeFn_toLp
  have haep : P p =ᵐ[ν] (fun y => MvPolynomial.eval y p) :=
    (polynomial_memLp ν hexp p).coeFn_toLp
  have hsq :
      (∫ y, (f y - MvPolynomial.eval y p) ^ 2 ∂ν) =
        ‖f₂ - P p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub f₂ (P p), haef, haep] with y hy hyf hyp
    rw [hy]
    simp only [Pi.sub_apply, hyf, hyp, real_inner_self_eq_norm_sq,
      Real.norm_eq_abs, sq_abs]
  rw [hsq]
  have hn : ‖f₂ - P p‖ < Real.sqrt ε := by
    simpa only [dist_eq_norm] using hdist
  have hpos :
      0 < (Real.sqrt ε - ‖f₂ - P p‖) *
        (Real.sqrt ε + ‖f₂ - P p‖) :=
    mul_pos (sub_pos.mpr hn)
      (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hε) (norm_nonneg _))
  nlinarith [Real.sq_sqrt hε.le]

/-- If all exponential moments of a finite measure on `ℝⁿ` are finite, every square integrable
function is a limit of polynomials in mean square. -/
theorem exists_polynomial_near {n : ℕ} (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν]
    (hexp : ∀ c : ℝ, Integrable (fun y : Fin n → ℝ => Real.exp (c * ∑ i, |y i|)) ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin n) ℝ, MemLp (fun y => MvPolynomial.eval y p) 2 ν ∧
      ∫ y, (f y - MvPolynomial.eval y p) ^ 2 ∂ν < ε := by
  obtain ⟨p, hp⟩ := polynomial_mean_square_dense ν hexp f hf hε
  exact ⟨p, polynomial_memLp ν hexp p, hp⟩

end IsingMag
