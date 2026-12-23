-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.SmearCovariance

/-!
# A radial test function and its translates

* `radialTest`: a smooth function of the Euclidean norm with values in `[0, 1]` that is one on the
  unit ball and zero outside the ball of radius two.
* `translation v`: the motion `x ↦ x - v`.  Composition with it moves the support of a test by `v`.
* `exists_aligning_motion`: a motion that carries the test and its translate by `v` to a reflected
  test and a time shift of the same test.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ContDiff

namespace IsingMag

/-- The radial profile. -/
noncomputable def radialProfile (x : Space) : ℝ := Real.smoothTransition ((4 - ‖x‖ ^ 2) / 3)

theorem contDiff_radialProfile : ContDiff ℝ ∞ radialProfile :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 3)

theorem radialProfile_eq_zero {x : Space} (hx : 2 ≤ ‖x‖) : radialProfile x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

theorem radialProfile_eq_one {x : Space} (hx : ‖x‖ ≤ 1) : radialProfile x = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg x])

theorem hasCompactSupport_radialProfile : HasCompactSupport radialProfile :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Space) 2) fun x hx => by
    refine radialProfile_eq_zero ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le

/-- The radial test function. -/
noncomputable def radialTest : 𝓢(Space, ℝ) :=
  hasCompactSupport_radialProfile.toSchwartzMap contDiff_radialProfile

theorem radialTest_apply (x : Space) : radialTest x = radialProfile x := rfl

theorem hasCompactSupport_radialTest : HasCompactSupport radialTest :=
  hasCompactSupport_radialProfile

theorem radialTest_nonneg (x : Space) : 0 ≤ radialTest x := Real.smoothTransition.nonneg _

theorem radialTest_eq_one {x : Space} (hx : ‖x‖ ≤ 1) : radialTest x = 1 := radialProfile_eq_one hx

/-- The test depends on the norm only. -/
theorem radialTest_congr {x y : Space} (h : ‖x‖ = ‖y‖) : radialTest x = radialTest y := by
  rw [radialTest_apply, radialTest_apply, radialProfile, radialProfile, h]

theorem tsupport_radialTest : tsupport radialTest ⊆ Metric.closedBall 0 2 := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact hx (radialProfile_eq_zero (not_le.mp h).le)

/-! ### Translations -/

/-- The motion `x ↦ x - v`. -/
noncomputable def translation (v : Space) : Space ≃ᵃⁱ[ℝ] Space :=
  AffineIsometryEquiv.constVAdd ℝ Space (-v)

theorem translation_apply (v x : Space) : translation v x = x - v := by
  change -v + x = _
  abel

/-- The test moved to the half space `x₁ > 0`. -/
noncomputable def timeTest : 𝓢(Space, ℝ) := pullTest (timeShift 3) radialTest

theorem hasCompactSupport_timeTest : HasCompactSupport timeTest :=
  hasCompactSupport_pullTest _ hasCompactSupport_radialTest

theorem tsupport_timeTest : tsupport timeTest ⊆ {x | 0 < x 0} := by
  rw [timeTest, tsupport_pullTest]
  intro x hx
  have h1 := tsupport_radialTest hx
  rw [Metric.mem_closedBall, dist_zero_right] at h1
  have h2 : |timeShift 3 x 0| ≤ 2 :=
    ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (timeShift 3 x) 0)).trans h1
  rw [timeShift_coord, ite_eq_left rfl, abs_le] at h2
  change 0 < x 0
  linarith [h2.1]

/-- A linear isometry that maps the point `‖v‖ e₁` to `v`. -/
theorem exists_isometry_time (v : Space) :
    ∃ ρ : Space ≃ₗᵢ[ℝ] Space, ρ (EuclideanSpace.single 0 ‖v‖) = v :=
  ⟨_, Submodule.reflection_sub (by rw [norm_time, abs_norm])⟩

/-- A motion that carries the test to the reflected test in the half space, and its translate by `v`
to the time shift by `‖v‖ - 6` of the test in the half space. -/
theorem exists_aligning_motion (v : Space) : ∃ g : Space ≃ᵃⁱ[ℝ] Space,
    pullTest g radialTest = pullTest timeReflection timeTest ∧
      pullTest g (pullTest (translation v) radialTest)
        = pullTest (timeShift (‖v‖ - 6)) timeTest := by
  obtain ⟨ρ, hρ⟩ := exists_isometry_time v
  refine ⟨(timeShift (-3)).trans ρ.toAffineIsometryEquiv, ?_, ?_⟩
  · ext x
    change radialTest (ρ (timeShift (-3) x)) = radialTest (timeShift 3 (timeReflection x))
    refine radialTest_congr ?_
    rw [ρ.norm_map, ← norm_reflection (timeShift (-3) x), reflection_shift, neg_neg]
  · ext x
    change radialTest (translation v (ρ (timeShift (-3) x)))
      = radialTest (timeShift 3 (timeShift (‖v‖ - 6) x))
    refine radialTest_congr ?_
    have h1 : translation v (ρ (timeShift (-3) x))
        = ρ (timeShift ‖v‖ (timeShift (-3) x)) := by
      rw [translation_apply, timeShift_apply ‖v‖, map_sub, hρ]
    have h2 : ‖v‖ + -3 = 3 + (‖v‖ - 6) := by ring
    rw [h1, ρ.norm_map, shift_shift, shift_shift, h2]

end IsingMag
