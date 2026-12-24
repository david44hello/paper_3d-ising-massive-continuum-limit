-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.SeparatedLimit
public import IsingMag.Limit.CumulantShift

/-!
# Tests that are cut off near given points

`cutTest η f y` is the test `f` times smooth radial factors that vanish within `η` of the points `y j`.  It
depends continuously on the points, in the supremum norm and with a common support.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E : ℝ} {k p : ℕ}

/-- The radial factor: zero in the unit ball, one outside the ball of radius two. -/
noncomputable def outer (x : Space) : ℝ := 1 - radialTest x

theorem outer_nonneg (x : Space) : 0 ≤ outer x := sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem outer_le_one (x : Space) : outer x ≤ 1 := sub_le_self _ (radialTest_nonneg _)

theorem outer_zero {x : Space} (hx : ‖x‖ ≤ 1) : outer x = 0 := by rw [outer, radialTest_eq_one hx, sub_self]

theorem outer_one {x : Space} (hx : 2 ≤ ‖x‖) : outer x = 1 := by
  rw [outer, show radialTest x = 0 from radialProfile_eq_zero hx, sub_zero]

theorem outer_congr {x y : Space} (h : ‖x‖ = ‖y‖) : outer x = outer y := by rw [outer, outer, radialTest_congr h]

theorem continuous_outer : Continuous outer := continuous_const.sub radialTest.continuous

theorem uniform_outer {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x y : Space, ‖x - y‖ < δ → |outer x - outer y| < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp
    (hasCompactSupport_radialTest.uniformContinuous_of_continuous radialTest.continuous) ε hε
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  have h1 := h (show dist x y < δ by rwa [dist_eq_norm])
  rw [Real.dist_eq] at h1
  have h2 : outer x - outer y = -(radialTest x - radialTest y) := by rw [outer, outer]; ring
  rw [h2, abs_neg]
  exact h1

/-- The product of the radial factors. -/
noncomputable def cutFactor (η : ℝ) (y : Fin k → Space) (x : Space) : ℝ := ∏ j, outer (η⁻¹ • (x - y j))

theorem cutFactor_nonneg (η : ℝ) (y : Fin k → Space) (x : Space) : 0 ≤ cutFactor η y x :=
  Finset.prod_nonneg fun _ _ => outer_nonneg _

theorem cutFactor_le_one (η : ℝ) (y : Fin k → Space) (x : Space) : cutFactor η y x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => outer_nonneg _) fun _ _ => outer_le_one _

theorem cutFactor_zero {η : ℝ} (hη : 0 < η) {y : Fin k → Space} {x : Space} {j : Fin k} (h : ‖x - y j‖ ≤ η) :
    cutFactor η y x = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ j) (outer_zero ?_)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hη.le, inv_mul_le_iff₀ hη, mul_one]
  exact h

theorem cutFactor_one {η : ℝ} (hη : 0 < η) {y : Fin k → Space} {x : Space} (h : ∀ j, 2 * η ≤ ‖x - y j‖) :
    cutFactor η y x = 1 := by
  refine Finset.prod_eq_one fun j _ => outer_one ?_
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hη.le, le_inv_mul_iff₀ hη, mul_comm]
  exact h j

theorem cut_prod_sub_prod_le {α : Type*} (s : Finset α) {a b : α → ℝ} (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) : |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have h1 : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j
        = (a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    have h2 : |∏ j ∈ s, a j| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun j _ => (ha j).1)]
      exact Finset.prod_le_one₀ (fun j _ => (ha j).1) fun j _ => (ha j).2
    have h3 : |b i| ≤ 1 := by rw [abs_of_nonneg (hb i).1]; exact (hb i).2
    rw [h1]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h2
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) h3).trans ih

theorem uniform_cutFactor (k : ℕ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) : ∃ δ > 0, ∀ y y' : Fin k → Space,
    (∀ j, ‖y j - y' j‖ < δ) → ∀ x, |cutFactor η y x - cutFactor η y' x| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := uniform_outer (show 0 < ε / (k + 1) by positivity)
  refine ⟨η * δ, by positivity, fun y y' hy x => ?_⟩
  refine (cut_prod_sub_prod_le Finset.univ (fun j => ⟨outer_nonneg _, outer_le_one _⟩)
    fun j => ⟨outer_nonneg _, outer_le_one _⟩).trans ?_
  calc _ ≤ ∑ _j : Fin k, ε / (k + 1) := by
        refine Finset.sum_le_sum fun j _ => (h _ _ ?_).le
        have h1 : η⁻¹ • (x - y j) - η⁻¹ • (x - y' j) = η⁻¹ • (y' j - y j) := by module
        rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg hη.le, inv_mul_lt_iff₀ hη, norm_sub_rev]
        exact hy j
    _ = k * (ε / (k + 1)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

theorem exists_cutTest (η : ℝ) (f : CTest) (y : Fin k → Space) :
    ∃ g : CTest, ∀ x, g.1 x = f.1 x * cutFactor η y x := by
  have h1 : HasCompactSupport fun x => f.1 x * cutFactor η y x := f.2.mul_right
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun x => f.1 x * cutFactor η y x := by
    refine f.1.smooth'.mul ?_
    have h3 : ∀ j : Fin k, ContDiff ℝ (⊤ : ℕ∞) fun x : Space => outer (η⁻¹ • (x - y j)) := fun j =>
      contDiff_const.sub (radialTest.smooth'.comp ((contDiff_id.sub contDiff_const).const_smul η⁻¹))
    exact contDiff_prod fun j _ => h3 j
  exact ⟨⟨h1.toSchwartzMap h2, h1⟩, fun _ => rfl⟩

/-- The test `f`, cut off near the points `y j`. -/
noncomputable def cutTest (η : ℝ) (f : CTest) (y : Fin k → Space) : CTest := (exists_cutTest η f y).choose

theorem cutTest_apply (η : ℝ) (f : CTest) (y : Fin k → Space) (x : Space) :
    (cutTest η f y).1 x = f.1 x * cutFactor η y x := (exists_cutTest η f y).choose_spec x

theorem abs_cutTest_le (η : ℝ) (f : CTest) (y : Fin k → Space) (x : Space) : |(cutTest η f y).1 x| ≤ |f.1 x| := by
  rw [cutTest_apply, abs_mul, abs_of_nonneg (cutFactor_nonneg _ _ _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (cutFactor_le_one _ _ _)

theorem cutTest_away {η : ℝ} (hη : 0 < η) (f : CTest) (y : Fin k → Space) (s : Finset (Fin k)) :
    cutTest η f y ∈ awayTests y s η := by
  intro j _ x hx
  rw [cutTest_apply, cutFactor_zero hη hx, mul_zero]

theorem cutTest_pull (η : ℝ) (f : CTest) (y : Fin k → Space) (g : Space ≃ₗᵢ[ℝ] Space) :
    pullCTest g.symm.toAffineIsometryEquiv (cutTest η f y)
      = cutTest η (pullCTest g.symm.toAffineIsometryEquiv f) fun j => g (y j) := by
  apply Subtype.ext
  ext x
  change (cutTest η f y).1 (g.symm x) = _
  rw [cutTest_apply, cutTest_apply]
  change _ = f.1 (g.symm x) * _
  congr 1
  refine Finset.prod_congr rfl fun j _ => outer_congr ?_
  have h : g.symm x - y j = g.symm (x - g (y j)) := by rw [map_sub, g.symm_apply_apply]
  rw [norm_smul, norm_smul, h, g.symm.norm_map]

/-- The product of the smears of the cut tests, as a polynomial. -/
noncomputable def cutPoly (η : ℝ) (f : Fin p → CTest) (y : Fin k → Space) : TestPoly :=
  ∏ i, MvPolynomial.X (cutTest η (f i) y)

theorem polyAt_cutPoly (r η : ℝ) (f : Fin p → CTest) (y : Fin k → Space) :
    polyAt r 0 (cutPoly η f y) = fun σ => ∏ i, smearAt r 0 (cutTest η (f i) y).1 σ := by
  funext σ
  rw [polyAt, cutPoly, map_prod]
  simp only [MvPolynomial.eval_X]

theorem cutPoly_away {η : ℝ} (hη : 0 < η) (f : Fin p → CTest) (y : Fin k → Space) (s : Finset (Fin k)) :
    cutPoly η f y ∈ MvPolynomial.supported ℝ (awayTests y s η) :=
  Subalgebra.prod_mem _ fun i _ => MvPolynomial.X_mem_supported.mpr (cutTest_away hη (f i) y s)

/-- The tests composed with the inverse of a linear isometry. -/
noncomputable def turnTests (g : Space ≃ₗᵢ[ℝ] Space) (f : Fin p → CTest) : Fin p → CTest :=
  fun i => pullCTest g.symm.toAffineIsometryEquiv (f i)

theorem turnPoly_cutPoly (η : ℝ) (f : Fin p → CTest) (y : Fin k → Space) (g : Space ≃ₗᵢ[ℝ] Space) :
    turnPoly g (cutPoly η f y) = cutPoly η (turnTests g f) fun j => g (y j) := by
  rw [turnPoly, cutPoly, map_prod, cutPoly]
  exact Finset.prod_congr rfl fun i _ => by rw [MvPolynomial.rename_X, cutTest_pull]; rfl

/-- The coefficients of a cut smear, with bounds that do not depend on the points. -/
theorem smearBound_cutTest {L N r : ℝ} {f : CTest} (hf0 : ∀ x, L < ‖x‖ → f.1 x = 0) (hfN : ∀ x, |f.1 x| ≤ N) (hr : 1 ≤ r)
    (η : ℝ) (y : Fin k → Space) :
    SmearBound r L N fun z => (criticalScale r)⁻¹ * (cutTest η f y).1 (scaled r (z - 0)) := by
  have hs := criticalScale_pos hr
  refine ⟨fun z hz => ?_, fun z => ?_⟩
  · rw [cutTest_apply, sub_zero, hf0 _ hz, zero_mul, mul_zero]
  · rw [abs_mul, abs_of_pos (inv_pos.mpr hs), inv_mul_eq_div]
    gcongr
    exact (abs_cutTest_le _ _ _ _).trans (hfN _)

variable {ι : Type*} {l : Filter ι} {J : ι → Site → Site → ℝ} {R : ι → ℝ}

theorem ScaledFamily.tame_cutPoly (h : ScaledFamily l J R) (hin : CriticalInputs Δ) (η : ℝ) (f : Fin p → CTest)
    (y : ι → Fin k → Space) : Tame l J fun i => polyAt (R i) 0 (cutPoly η f (y i)) := by
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin p)), Tame l J fun i => smearAt (R i) 0 (cutTest η (f j) (y i)).1 := by
    intro j _
    obtain ⟨L, N, -, hN, hf0, hfN⟩ := (f j).exists_bound
    have h2 := h.tame_spinSum hin hN (d := fun i z => (criticalScale (R i))⁻¹ * (cutTest η (f j) (y i)).1 (scaled (R i) (z - 0)))
      (by filter_upwards [h.one_le] with i hi using smearBound_cutTest hf0 hfN hi η (y i))
    simpa only [← smearAt_eq_spinSum] using h2
  have h3 := (near_prod Finset.univ (fun j hj => near_refl (h1 j hj).loc) h1).2
  simpa only [polyAt_cutPoly] using h3

/-- If the points converge, the smears of the cut tests may be replaced by those of the limit. -/
theorem ScaledFamily.near_cutPoly (h : ScaledFamily l J R) (hin : CriticalInputs Δ) {η : ℝ} (hη : 0 < η)
    (f : Fin p → CTest) {y : ι → Fin k → Space} {y₀ : Fin k → Space} (hy : ∀ j, Tendsto (fun i => y i j) l (𝓝 (y₀ j))) :
    IsNear l J (fun i => polyAt (R i) 0 (cutPoly η f (y i))) fun i => polyAt (R i) 0 (cutPoly η f y₀) := by
  have hR0 : ∀ᶠ i in l, 0 < R i := h.scale.eventually_gt_atTop 0
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin p)), IsNear l J (fun i => smearAt (R i) 0 (cutTest η (f j) (y i)).1)
      fun i => smearAt (R i) 0 (cutTest η (f j) y₀).1 := by
    intro j _
    obtain ⟨L, N, -, hN, hf0, hfN⟩ := (f j).exists_bound
    let d : ι → Site → ℝ := fun i z => (criticalScale (R i))⁻¹ * (cutTest η (f j) (y i)).1 (scaled (R i) (z - 0))
      - (criticalScale (R i))⁻¹ * (cutTest η (f j) y₀).1 (scaled (R i) (z - 0))
    have hd : ∀ ε > 0, ∀ᶠ i in l, SmearBound (R i) L ε (d i) := by
      intro ε hε
      obtain ⟨δ, hδ, hu⟩ := uniform_cutFactor k hη (show 0 < ε / N by positivity)
      have h2 : ∀ᶠ i in l, ∀ j, ‖y i j - y₀ j‖ < δ := eventually_all.mpr fun j => by
        filter_upwards [(Metric.tendsto_nhds.mp (hy j)) δ hδ] with i hi
        rwa [dist_eq_norm] at hi
      filter_upwards [h.one_le, h2] with i hi hi2
      have hs := criticalScale_pos hi
      have e1 : ∀ z, d i z = (criticalScale (R i))⁻¹ * ((f j).1 (scaled (R i) (z - 0))
          * (cutFactor η (y i) (scaled (R i) (z - 0)) - cutFactor η y₀ (scaled (R i) (z - 0)))) := fun z => by
        simp only [d, cutTest_apply]
        ring
      refine ⟨fun z hz => ?_, fun z => ?_⟩
      · rw [e1, sub_zero, hf0 _ hz, zero_mul, mul_zero]
      · rw [e1, abs_mul, abs_of_pos (inv_pos.mpr hs), inv_mul_eq_div, abs_mul]
        gcongr
        calc _ ≤ N * (ε / N) := mul_le_mul (hfN _) (hu _ _ hi2 _) (abs_nonneg _) hN.le
          _ = ε := by field_simp
    have h3 := h.vanishing_spinSum hin hd
    have h4 : ∀ᶠ i in l, spinSum (d i)
        = fun σ => smearAt (R i) 0 (cutTest η (f j) (y i)).1 σ - smearAt (R i) 0 (cutTest η (f j) y₀).1 σ := by
      filter_upwards [hR0] with i hi
      funext σ
      have hs1 := (summable_ctest hi 0 (cutTest η (f j) (y i)) σ).mul_left (criticalScale (R i))⁻¹
      have hs2 := (summable_ctest hi 0 (cutTest η (f j) y₀) σ).mul_left (criticalScale (R i))⁻¹
      rw [smearAt, smearAt, ← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_sub hs2, spinSum]
      exact tsum_congr fun z => by simp only [d]; ring
    refine ⟨?_, fun q hq => ?_⟩
    · filter_upwards [h3.loc, h4] with i h5 h6
      rwa [h6] at h5
    · refine (h3.lim q hq).congr' ?_
      filter_upwards [h4] with i h6
      rw [h6]
  have h2 : ∀ j ∈ (Finset.univ : Finset (Fin p)), Tame l J fun i => smearAt (R i) 0 (cutTest η (f j) y₀).1 :=
    fun j _ => h.tame_smearAt hin _
  have h3 := (near_prod Finset.univ h1 h2).1
  simpa only [polyAt_cutPoly] using h3

end IsingMag
