-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Scalar.SphereVariable
public import IsingMag.Lattice.LimitLaw

/-!
# The field about a point on a small scale, and the translation of predictions

* `map_zoomField`: the field about `y` on the scale `a`, in critical units, has the law of the critical field.
* `polyField_zoomField`: a polynomial of it is the polynomial with the moved tests.
* `rimBond_shift`: the prediction of a translated bond.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace

namespace IsingMag

variable {Δ E b c C : ℝ} {φ : CTest} {Dn : ℝ → ℝ}

theorem zoomField_eq (Δ a : ℝ) (y : Space) (ω : TemperedField) :
    zoomField Δ a y ω = a ^ (-yh Δ) • dilateField a (pullField (AffineIsometryEquiv.constVAdd ℝ Space (-y)) ω) := by
  rw [zoomField, show Δ - 3 = -yh Δ by rw [yh]; ring]
  rfl

theorem continuous_zoomField (Δ a : ℝ) (y : Space) : Continuous (zoomField Δ a y) := by
  have h1 := (continuous_dilateField_smul (a ^ (-yh Δ)) a).comp
    (PointwiseConvergenceCLM.precomp ℝ (pullTest (AffineIsometryEquiv.constVAdd ℝ Space (-y)))).continuous
  refine h1.congr fun ω => ?_
  rw [zoomField_eq]
  rfl

/-- The law of the critical field does not change under translation and dilation in critical units. -/
theorem map_zoomField (hin : CriticalInputs Δ) {a : ℝ} (ha : 0 < a) (y : Space) :
    criticalFieldLaw.map (zoomField Δ a y) = criticalFieldLaw := by
  have h1 := euclidean_invariance hin 0 (AffineIsometryEquiv.constVAdd ℝ Space (-y))
  have h2 := dilation hin 0 a ha
  rw [mul_zero] at h2
  have h3 : zoomField Δ a y = (fun T => a ^ (-yh Δ) • dilateField a T)
      ∘ pullField (AffineIsometryEquiv.constVAdd ℝ Space (-y)) := funext fun ω => zoomField_eq Δ a y ω
  have h4 : Measurable (pullField (AffineIsometryEquiv.constVAdd ℝ Space (-y))) :=
    (PointwiseConvergenceCLM.precomp ℝ (pullTest (AffineIsometryEquiv.constVAdd ℝ Space (-y)))).continuous.measurable
  rw [criticalFieldLaw, h3, ← Measure.map_map (continuous_dilateField_smul (-yh Δ |> fun u => a ^ u) a).measurable h4,
    h1, h2]

theorem zoomField_apply {a : ℝ} (ha : 0 < a) (y : Space) (ω : TemperedField) (f : CTest) :
    zoomField Δ a y ω f.1 = ω (moveTest Δ a y f).1 := by
  have h1 : (moveTest Δ a y f).1
      = a ^ (-yh Δ) • pullTest (AffineIsometryEquiv.constVAdd ℝ Space (-y)) (dilateTest a f.1) := by
    ext x
    rw [moveTest_apply Δ ha]
    change _ = a ^ (-yh Δ) * dilateTest a f.1 (-y + x)
    rw [dilateTest_eq ha, neg_add_eq_sub]
  rw [zoomField_eq, h1, map_smul]
  rfl

theorem polyField_zoomField {a : ℝ} (ha : 0 < a) (y : Space) (P : TestPoly) (ω : TemperedField) :
    polyField P (zoomField Δ a y ω) = polyField (MvPolynomial.rename (moveTest Δ a y) P) ω := by
  rw [polyField, polyField, MvPolynomial.eval_rename]
  congr 1
  exact congrArg _ (funext fun f => zoomField_apply ha y ω f)

/-! ### Translation of a prediction -/

theorem eRim_shift (z : Site) (ρ : ℝ) (y : Site) : y ∈ eRim z ρ ↔ y - z ∈ eRim 0 ρ := by
  rw [mem_eRim, mem_eRim, sub_zero]

theorem agreeOn_shift (z : Site) (ρ : ℝ) (τ σ : Site → Bool) :
    agreeOn (eRim z ρ : Set Site) (fun y => τ (y - z)) (fun y => σ (y - z)) = agreeOn (eRim 0 ρ : Set Site) τ σ := by
  have h1 : (∀ x ∈ (eRim z ρ : Set Site), σ (x - z) = τ (x - z)) ↔ ∀ x ∈ (eRim 0 ρ : Set Site), σ x = τ x := by
    constructor
    · intro h x hx
      have h2 := h (x + z) (Finset.mem_coe.mpr ((eRim_shift z ρ _).mpr (by simpa using hx)))
      simpa using h2
    · intro h x hx
      exact h _ (Finset.mem_coe.mpr ((eRim_shift z ρ x).mp (Finset.mem_coe.mp hx)))
  by_cases h : ∀ x ∈ (eRim 0 ρ : Set Site), σ x = τ x
  · rw [agreeOn_of_agree h, agreeOn_of_agree (h1.mpr h)]
  · rw [agreeOn_of_not h, agreeOn_of_not (mt h1.mp h)]

/-- The prediction of a translated function from the translated rim. -/
theorem predict_shift (z : Site) (ρ : ℝ) {F : (Site → Bool) → ℝ} (hF : IsLocal F) (τ : Site → Bool) :
    predict (coupling criticalCoupling) (eRim z ρ) F (fun y => τ (y - z))
      = predict (coupling criticalCoupling) (eRim 0 ρ) (fun σ => F fun y => σ (y - z)) τ := by
  rw [predict_eq, predict_eq, couplingMean_critical_translate z ((isLocal_agreeOn _ _).mul' hF),
    couplingMean_critical_translate z (isLocal_agreeOn (eRim z ρ) _)]
  simp only [agreeOn_shift]

theorem rimBond_shift (ρ : ℝ) (z : Site) (i : Fin 3) (τ : Site → Bool) :
    rimBond ρ (z, i) (fun y => τ (y - z)) = rimBond ρ (0, i) τ := by
  rw [rimBond, predict_shift z ρ (isLocal_labelBond _), rimBond]
  congr 1
  funext σ
  rw [labelBond, labelBond, critBond_shift]
  congr 1
  simp [bondEnd]

/-- The distance of the prediction of a bond from a polynomial about its place does not depend on the place. -/
theorem cNorm_rimBond_shift {ρ : ℝ} (hρ : 0 < ρ) (z : Site) (i : Fin 3) (d : ℝ) (W : TestPoly) :
    cNorm (fun σ => rimBond ρ (z, i) σ - d * polyAt ρ z W σ)
      = cNorm fun σ => rimBond ρ (0, i) σ - d * polyAt ρ 0 W σ := by
  have h1 := critNorm_shift (F := fun σ => rimBond ρ (z, i) σ - d * polyAt ρ z W σ)
    (isLocal_minus (isLocal_rimBond _ _) ((isLocal_polyAt hρ z W).const_mul' d)) z
  refine h1.symm.trans ?_
  congr 1
  funext σ
  rw [rimBond_shift, polyAt_shift]

end IsingMag
