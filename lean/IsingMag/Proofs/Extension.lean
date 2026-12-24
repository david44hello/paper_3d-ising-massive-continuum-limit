-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Objects
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Positivity

/-! A common complex neighborhood for the scaled magnetizations. -/

open Filter Topology Set MeasureTheory

namespace IsingMag

private noncomputable def transform (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ x, (z + (x : ℂ))⁻¹ ∂μ

private theorem re_le_norm_add {x : ℝ} (hx : 0 ≤ x) (z : ℂ) :
    z.re ≤ ‖z + (x : ℂ)‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  simpa using hx

/-- On a smaller right half-plane, the reciprocal and its derivative are
bounded independently of the point of integration. -/
private theorem differentiableAt_transform {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, 0 ≤ x) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (transform μ) z := by
  let d := z.re / 2
  have hd : 0 < d := half_pos hz
  have hV : {w : ℂ | d < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hz)
  have hmeas (w : ℂ) : AEStronglyMeasurable (fun x : ℝ => (w + (x : ℂ))⁻¹) μ := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  have hint : Integrable (fun x : ℝ => (z + (x : ℂ))⁻¹) μ := by
    refine (integrable_const z.re⁻¹).mono' (hmeas z) ?_
    filter_upwards [hsupp] with x hx
    rw [norm_inv]
    exact inv_anti₀ hz (re_le_norm_add hx z)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w (x : ℝ) => (w + (x : ℂ))⁻¹) (F' := fun w x => -1 / (w + (x : ℂ)) ^ 2)
    (bound := fun _ => 1 / d ^ 2) hV (Eventually.of_forall hmeas) hint ?_ ?_
    (integrable_const _) ?_).2.differentiableAt
  · apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards [hsupp] with x hx
    intro w hw
    have h : d ≤ ‖w + (x : ℂ)‖ := (le_of_lt hw).trans (re_le_norm_add hx w)
    rw [norm_div, norm_neg, norm_one, norm_pow]
    exact one_div_le_one_div_of_le (pow_pos hd _) (pow_le_pow_left₀ hd.le h _)
  · filter_upwards [hsupp] with x hx
    intro w hw
    have h : 0 < ‖w + (x : ℂ)‖ := (hd.trans hw).trans_le (re_le_norm_add hx w)
    exact ((hasDerivAt_id' w).add_const (x : ℂ)).inv (norm_pos_iff.mp h)

private theorem norm_transform_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, 0 ≤ x) {c r : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (hr : 0 < r)
    {z : ℂ} (hz : c * r ≤ z.re) :
    ‖transform μ z‖ ≤ c⁻¹ * ∫ x, 1 / (r + x) ∂μ := by
  have hint : Integrable (fun x => 1 / (r + x)) μ := by
    refine (integrable_const (1 / r)).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      fun_prop
    · filter_upwards [hsupp] with x hx
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (r + x))]
      exact one_div_le_one_div_of_le hr (le_add_of_nonneg_right hx)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hint.const_mul _) ?_
  filter_upwards [hsupp] with x hx
  have h : c * (r + x) ≤ ‖z + (x : ℂ)‖ := by
    rw [mul_add]
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.ofReal_re]
    exact add_le_add hz (mul_le_of_le_one_left hx hc')
  rw [norm_inv, one_div, ← mul_inv]
  exact inv_anti₀ (by positivity) h

private noncomputable def complexMag (μ : Measure ℝ) (z : ℂ) : ℂ :=
  (Complex.sinh z * Complex.cosh z) * transform μ (Complex.sinh z ^ 2)

private theorem differentiableAt_complexMag {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, 0 ≤ x) {z : ℂ} (hz : 0 < (Complex.sinh z ^ 2).re) :
    DifferentiableAt ℂ (complexMag μ) z :=
  (Complex.differentiableAt_sinh.fun_mul Complex.differentiableAt_cosh).fun_mul
    ((differentiableAt_transform hsupp hz).comp (f := fun w => Complex.sinh w ^ 2) z
      (Complex.differentiableAt_sinh.pow 2))

private theorem complexMag_real {μ : Measure ℝ} {m : ℝ → ℝ}
    (htransform : ∀ h : ℝ, 0 < h →
      (∫ x, 1 / (Real.sinh h ^ 2 + x) ∂μ) = m h / (Real.sinh h * Real.cosh h))
    {h : ℝ} (hh : 0 < h) : complexMag μ h = (m h : ℂ) := by
  have hp : 0 < Real.sinh h * Real.cosh h :=
    mul_pos (Real.sinh_pos_iff.mpr hh) (Real.cosh_pos _)
  have heq : transform μ (Complex.sinh h ^ 2) =
      ((∫ x, 1 / (Real.sinh h ^ 2 + x) ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [transform, one_div, Complex.ofReal_inv, Complex.ofReal_add,
      Complex.ofReal_pow, Complex.ofReal_sinh]
  rw [complexMag, heq, htransform h hh, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_div_cancel₀ _ hp.ne']

private theorem norm_complexMag_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, 0 ≤ x) {m : ℝ → ℝ}
    (htransform : ∀ h : ℝ, 0 < h →
      (∫ x, 1 / (Real.sinh h ^ 2 + x) ∂μ) = m h / (Real.sinh h * Real.cosh h))
    {c k u : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (hu : 0 < u) {z : ℂ}
    (hden : c * Real.sinh u ^ 2 ≤ (Complex.sinh z ^ 2).re)
    (hnum : ‖Complex.sinh z * Complex.cosh z‖ ≤ k * (Real.sinh u * Real.cosh u)) :
    ‖complexMag μ z‖ ≤ (k * c⁻¹) * m u := by
  have hp := Real.sinh_pos_iff.mpr hu
  have h := norm_transform_le hsupp hc hc' (pow_pos hp 2) hden
  rw [complexMag, norm_mul]
  refine (mul_le_mul hnum h (norm_nonneg _) ((norm_nonneg _).trans hnum)).trans_eq ?_
  rw [mul_mul_mul_comm, htransform u hu, mul_div_cancel₀ _ (mul_pos hp (Real.cosh_pos _)).ne']

/-- Dividing out the common scale leaves a function continuous even at scale zero. -/
private noncomputable def scaledSinh (z : ℂ) (u : ℝ) : ℂ :=
  z * dslope Complex.sinh 0 ((u : ℂ) * z)

private theorem scaledSinh_zero (z : ℂ) : scaledSinh z 0 = z := by
  simp [scaledSinh, Complex.deriv_sinh]

private theorem sinh_eq_scaledSinh (z : ℂ) (u : ℝ) :
    Complex.sinh ((u : ℂ) * z) = (u : ℂ) * scaledSinh z u := by
  rw [scaledSinh, ← mul_assoc]
  simpa using (sub_smul_dslope Complex.sinh 0 ((u : ℂ) * z)).symm

private theorem continuous_scaledSinh {f : ℂ × ℝ → ℂ} (hf : Continuous f) :
    Continuous (fun p => scaledSinh (f p) p.2) := by
  have hd : Continuous (dslope Complex.sinh 0) :=
    continuousOn_univ.mp ((continuousOn_dslope univ_mem).mpr
      ⟨Complex.continuous_sinh.continuousOn, Complex.differentiableAt_sinh⟩)
  exact hf.mul (hd.comp ((Complex.continuous_ofReal.comp continuous_snd).mul hf))

/-- At zero scale the two strict inequalities reduce to c < t² and t < k.
Compactness gives one neighborhood on which they persist simultaneously. -/
private theorem scaledSinh_neighborhood {a b c k : ℝ} (ha : 0 < a) (hc : c < a ^ 2)
    (hk : b < k) :
    ∃ U : Set ℂ, IsOpen U ∧ (∀ t ∈ Icc a b, (t : ℂ) ∈ U) ∧
      ∀ᶠ u : ℝ in 𝓝 0, ∀ z ∈ U,
        c * (scaledSinh 1 u ^ 2).re < (scaledSinh z u ^ 2).re ∧
        ‖scaledSinh z u * Complex.cosh ((u : ℂ) * z)‖ <
          k * ‖scaledSinh 1 u * Complex.cosh ((u : ℂ) * 1)‖ := by
  let W := {p : ℂ × ℝ | c * (scaledSinh 1 p.2 ^ 2).re < (scaledSinh p.1 p.2 ^ 2).re} ∩
    {p : ℂ × ℝ | ‖scaledSinh p.1 p.2 * Complex.cosh ((p.2 : ℂ) * p.1)‖ <
      k * ‖scaledSinh 1 p.2 * Complex.cosh ((p.2 : ℂ) * 1)‖}
  have hW : IsOpen W := by
    have h₁ := continuous_scaledSinh (continuous_const (y := (1 : ℂ)))
    have hz := continuous_scaledSinh continuous_fst
    have hu : Continuous (fun p : ℂ × ℝ => (p.2 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_snd
    exact (isOpen_lt (continuous_const.mul (Complex.continuous_re.comp (h₁.pow 2)))
      (Complex.continuous_re.comp (hz.pow 2))).inter
      (isOpen_lt (hz.mul (Complex.continuous_cosh.comp (hu.mul continuous_fst))).norm
        (continuous_const.mul
          (h₁.mul (Complex.continuous_cosh.comp (hu.mul continuous_const))).norm))
  have hsub : (Complex.ofReal '' Icc a b) ×ˢ ({0} : Set ℝ) ⊆ W := by
    rintro ⟨z, u⟩ ⟨⟨t, ht, rfl⟩, hu⟩
    change u = 0 at hu
    subst u
    have ht₀ := ha.le.trans ht.1
    constructor
    · simpa [scaledSinh_zero, ← Complex.ofReal_pow] using
        hc.trans_le (pow_le_pow_left₀ ha.le ht.1 2)
    · simpa [scaledSinh_zero, abs_of_nonneg ht₀] using ht.2.trans_lt hk
  obtain ⟨U, V, hU, hV, hI, h₀, hUV⟩ := generalized_tube_lemma
    (isCompact_Icc.image Complex.continuous_ofReal) isCompact_singleton hW hsub
  refine ⟨U, hU, fun t ht => hI ⟨t, ht, rfl⟩, ?_⟩
  filter_upwards [hV.mem_nhds (h₀ (mem_singleton 0))] with u hu
  exact fun z hz => hUV (show (z, u) ∈ U ×ˢ V from ⟨hz, hu⟩)

/-- Restore the powers of the scale in the two comparisons with the unit point. -/
private theorem sinh_comparisons {u c k : ℝ} (hu : 0 < u) {z : ℂ}
    (hden : c * (scaledSinh 1 u ^ 2).re < (scaledSinh z u ^ 2).re)
    (hnum : ‖scaledSinh z u * Complex.cosh ((u : ℂ) * z)‖ <
      k * ‖scaledSinh 1 u * Complex.cosh ((u : ℂ) * 1)‖) :
    c * Real.sinh u ^ 2 ≤ (Complex.sinh ((u : ℂ) * z) ^ 2).re ∧
      ‖Complex.sinh ((u : ℂ) * z) * Complex.cosh ((u : ℂ) * z)‖ ≤
        k * (Real.sinh u * Real.cosh u) := by
  have hd (w : ℂ) : (Complex.sinh ((u : ℂ) * w) ^ 2).re = u ^ 2 * (scaledSinh w u ^ 2).re := by
    rw [sinh_eq_scaledSinh, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have hn (w : ℂ) : ‖Complex.sinh ((u : ℂ) * w) * Complex.cosh ((u : ℂ) * w)‖ =
      u * ‖scaledSinh w u * Complex.cosh ((u : ℂ) * w)‖ := by
    rw [sinh_eq_scaledSinh, mul_assoc, norm_mul, Complex.norm_of_nonneg hu.le]
  constructor
  · have h := mul_le_mul_of_nonneg_left hden.le (sq_nonneg u)
    rw [mul_left_comm, ← hd, ← hd, mul_one, ← Complex.ofReal_sinh, ← Complex.ofReal_pow,
      Complex.ofReal_re] at h
    exact h
  · have h := mul_le_mul_of_nonneg_left hnum.le hu.le
    rw [mul_left_comm u k, ← hn, ← hn, mul_one, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
      ← Complex.ofReal_mul, Complex.norm_of_nonneg
        (mul_pos (Real.sinh_pos_iff.mpr hu) (Real.cosh_pos _)).le] at h
    exact h

/-- Section 7.3, construct the bounded holomorphic extensions needed for
convergence of all derivatives from the real transform (7.1). Only the
magnetization at the unit scale is needed for the bound. -/
public theorem sec7_3_extension_proof (s m : ℝ → ℝ) (hs : Tendsto s atTop atTop)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hsupp : ∀ᵐ x ∂μ, 0 ≤ x)
    (htransform : ∀ h : ℝ, 0 < h →
      (∫ x, 1 / (Real.sinh h ^ 2 + x) ∂μ) = m h / (Real.sinh h * Real.cosh h))
    (hunit : ∃ C : ℝ, ∀ᶠ R in atTop, bScale s R * m (1 / s R) ≤ C) :
    ∀ a b : ℝ, 0 < a → a < b →
      ∃ U : Set ℂ, IsOpen U ∧ (∀ t ∈ Icc a b, (t : ℂ) ∈ U) ∧
        ∃ B : ℝ, 0 < B ∧ ∃ F : ℝ → ℂ → ℂ, ∀ᶠ R in atTop,
          DifferentiableOn ℂ (F R) U ∧ (∀ z ∈ U, ‖F R z‖ ≤ B) ∧
          ∀ t ∈ Icc a b, F R t = ((bScale s R * m (t / s R) : ℝ) : ℂ) := by
  intro a b ha hab
  let c := min 1 (a ^ 2 / 2)
  let k := b + 1
  have hc : 0 < c := lt_min one_pos (half_pos (pow_pos ha 2))
  have hc' : c ≤ 1 := min_le_left _ _
  have hca : c < a ^ 2 := (min_le_right _ _).trans_lt (half_lt_self (pow_pos ha 2))
  have hk : b < k := lt_add_one _
  have hK := mul_pos ((ha.trans hab).trans hk) (inv_pos.mpr hc)
  obtain ⟨U, hU, hI, hV⟩ := scaledSinh_neighborhood ha hca hk
  obtain ⟨C, hC⟩ := hunit
  let F := fun (R : ℝ) (z : ℂ) =>
    (bScale s R : ℂ) * complexMag μ (((1 / s R : ℝ) : ℂ) * z)
  refine ⟨U, hU, hI, k * c⁻¹ * (|C| + 1), mul_pos hK (by positivity), F, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hs.eventually (eventually_gt_atTop 0),
    (hs.const_div_atTop 1).eventually hV, hC] with R hR hsR hV' hC'
  have hb : 0 < bScale s R := div_pos (pow_pos hR _) hsR
  have hu : 0 < 1 / s R := one_div_pos.mpr hsR
  have hcomp (z : ℂ) (hz : z ∈ U) :=
    sinh_comparisons hu (hV' z hz).1 (hV' z hz).2
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hpos := (mul_pos hc (pow_pos (Real.sinh_pos_iff.mpr hu) 2)).trans_le (hcomp z hz).1
    have hd := (differentiableAt_complexMag hsupp hpos).comp
      (f := fun w => ((1 / s R : ℝ) : ℂ) * w) z
      (differentiableAt_id.const_mul ((1 / s R : ℝ) : ℂ))
    exact (hd.const_mul (bScale s R : ℂ)).differentiableWithinAt
  · intro z hz
    obtain ⟨hden, hnum⟩ := hcomp z hz
    have h := norm_complexMag_le hsupp htransform hc hc' hu hden hnum
    dsimp only [F]
    rw [norm_mul, Complex.norm_of_nonneg hb.le]
    refine (mul_le_mul_of_nonneg_left h hb.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (hC'.trans ((le_abs_self C).trans (lt_add_one _).le)) hK.le
  · intro t ht
    dsimp only [F]
    rw [← Complex.ofReal_mul, one_div_mul_eq_div,
      complexMag_real htransform (div_pos (ha.trans_le ht.1) hsR), Complex.ofReal_mul]

end IsingMag
