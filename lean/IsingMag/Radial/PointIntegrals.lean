-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.PointTests

/-!
# Integrals of products of tests

Products of nonnegative functions that concentrate at the points of a list evaluate a continuous
function there, the integral over an appended list is an iterated integral, and the integral of an
inverted test is an integral of the test over the inverted points.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace ContDiff

namespace IsingMag

/-- Products of nonnegative functions that concentrate at the points `X i` with integrals tending to
`c i` evaluate a function that is continuous at `X`. -/
theorem tendsto_integral_concentrate {ι κ : Type*} [Fintype ι] {l : Filter κ}
    {φ : κ → ι → Space → ℝ} {X : ι → Space} {c : ι → ℝ} {Γ : (ι → Space) → ℝ}
    (h0 : ∀ᶠ n in l, ∀ i y, 0 ≤ φ n i y) (hint : ∀ᶠ n in l, ∀ i, Integrable (φ n i))
    (hc : ∀ i, Tendsto (fun n => ∫ y, φ n i y) l (𝓝 (c i)))
    (hsupp : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ i y, φ n i y ≠ 0 → dist y (X i) ≤ ε)
    (hΓ : ContinuousAt Γ X)
    (hI : ∀ᶠ n in l, Integrable fun Y : ι → Space => (∏ i, φ n i (Y i)) * Γ Y) :
    Tendsto (fun n => ∫ Y : ι → Space, (∏ i, φ n i (Y i)) * Γ Y) l (𝓝 ((∏ i, c i) * Γ X)) := by
  have hprod : Tendsto (fun n => ∏ i, ∫ y, φ n i y) l (𝓝 (∏ i, c i)) :=
    tendsto_finsetProd _ fun i _ => hc i
  have hdiff : Tendsto (fun n => (∫ Y : ι → Space, (∏ i, φ n i (Y i)) * Γ Y)
      - (∏ i, ∫ y, φ n i y) * Γ X) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hP : 0 < |∏ i, c i| + 1 := by positivity
    obtain ⟨δ, hδ, hδΓ⟩ := Metric.continuousAt_iff.mp hΓ (ε / (2 * (|∏ i, c i| + 1)))
      (by positivity)
    filter_upwards [h0, hint, hsupp (δ / 2) (half_pos hδ), hI,
      (hprod.abs).eventually_lt_const (lt_add_one _)] with n h0 hint hsupp hI hlt
    have hpi : Integrable fun Y : ι → Space => ∏ i, φ n i (Y i) := Integrable.fintype_prod hint
    have hval : ∫ Y : ι → Space, ∏ i, φ n i (Y i) = ∏ i, ∫ y, φ n i y :=
      integral_fintype_prod_volume_eq_prod _
    rw [dist_zero_right, ← hval, ← integral_mul_const, ← integral_sub hI (hpi.mul_const _)]
    have hle : ∀ Y : ι → Space, ‖(∏ i, φ n i (Y i)) * Γ Y - (∏ i, φ n i (Y i)) * Γ X‖
        ≤ (∏ i, φ n i (Y i)) * (ε / (2 * (|∏ i, c i| + 1))) := fun Y => by
      have hnn : 0 ≤ ∏ i, φ n i (Y i) := Finset.prod_nonneg fun i _ => h0 i _
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg hnn]
      by_cases hz : ∏ i, φ n i (Y i) = 0
      · rw [hz, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ hnn
        refine (hδΓ ?_).le
        refine (dist_pi_lt_iff hδ).mpr fun i => ?_
        exact (hsupp i _ (Finset.prod_ne_zero_iff.mp hz i (Finset.mem_univ i))).trans_lt
          (half_lt_self hδ)
    refine (norm_integral_le_of_norm_le (hpi.mul_const _) (Eventually.of_forall hle)).trans_lt ?_
    rw [integral_mul_const, hval]
    calc (∏ i, ∫ y, φ n i y) * (ε / (2 * (|∏ i, c i| + 1)))
        ≤ (|∏ i, c i| + 1) * (ε / (2 * (|∏ i, c i| + 1))) :=
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans hlt.le) (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  have h := hdiff.add (hprod.mul_const (Γ X))
  rw [zero_add] at h
  exact h.congr fun n => by ring

/-- The pair of two lists as one list. -/
noncomputable def appendEquiv (k l : ℕ) :
    ((Fin k → Space) × (Fin l → Space)) ≃ᵐ (Fin (k + l) → Space) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin k ⊕ Fin l => Space).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => Space) finSumFinEquiv)

theorem appendEquiv_apply (k l : ℕ) (p : (Fin k → Space) × (Fin l → Space)) :
    appendEquiv k l p = Fin.append p.1 p.2 := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left, ← finSumFinEquiv_apply_left]
    exact Equiv.piCongrLeft_apply_apply (fun _ => Space) finSumFinEquiv _ (Sum.inl i)
  · rw [Fin.append_right, ← finSumFinEquiv_apply_right]
    exact Equiv.piCongrLeft_apply_apply (fun _ => Space) finSumFinEquiv _ (Sum.inr i)

theorem measurePreserving_appendEquiv (k l : ℕ) :
    MeasurePreserving (appendEquiv k l) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi_symm fun _ : Fin k ⊕ Fin l => Space).trans
    (volume_measurePreserving_piCongrLeft (fun _ => Space) finSumFinEquiv)

/-- The integral over an appended list. -/
theorem integral_append (k l : ℕ) (F : (Fin (k + l) → Space) → ℝ) :
    ∫ Z : Fin (k + l) → Space, F Z
      = ∫ p : (Fin k → Space) × (Fin l → Space), F (Fin.append p.1 p.2) := by
  rw [← (measurePreserving_appendEquiv k l).integral_comp (appendEquiv k l).measurableEmbedding]
  simp only [appendEquiv_apply]

theorem integrable_append {k l : ℕ} {F : (Fin (k + l) → Space) → ℝ} :
    Integrable (fun p : (Fin k → Space) × (Fin l → Space) => F (Fin.append p.1 p.2)) ↔
      Integrable F := by
  rw [← (measurePreserving_appendEquiv k l).integrable_comp_emb
    (appendEquiv k l).measurableEmbedding]
  refine iff_of_eq (congrArg (fun G => Integrable G volume) (funext fun p => ?_))
  rw [Function.comp_apply, appendEquiv_apply]

theorem continuous_append (k l : ℕ) :
    Continuous fun p : (Fin k → Space) × (Fin l → Space) => Fin.append p.1 p.2 :=
  continuous_pi fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      fun_prop
    · simp only [Fin.append_right]
      fun_prop

/-! ### The inversion -/

theorem hasFDerivAt_invPoint {x : Space} (hx : x ≠ 0) :
    HasFDerivAt invPoint (((‖x‖ ^ 2)⁻¹) •
      ((ℝ ∙ x)ᗮ.reflection.toContinuousLinearEquiv : Space →L[ℝ] Space)) x := by
  have h := EuclideanGeometry.hasFDerivAt_inversion (c := (0 : Space)) (R := 1) hx
  have h1 : EuclideanGeometry.inversion (0 : Space) 1 = invPoint := funext fun y => by
    rw [EuclideanGeometry.inversion, invPoint]
    simp
  rw [h1] at h
  convert h using 2
  · simp
  · simp

theorem abs_det_invPoint {x : Space} (hx : x ≠ 0) :
    |(((‖x‖ ^ 2)⁻¹) • ((ℝ ∙ x)ᗮ.reflection.toContinuousLinearEquiv : Space →L[ℝ] Space)).det|
      = (‖x‖ ^ 6)⁻¹ := by
  have h : (((‖x‖ ^ 2)⁻¹) • ((ℝ ∙ x)ᗮ.reflection.toContinuousLinearEquiv : Space →L[ℝ] Space)).det
      = LinearMap.det (((‖x‖ ^ 2)⁻¹) • (ℝ ∙ x)ᗮ.reflection.toLinearMap) := rfl
  rw [h, LinearMap.det_smul, Submodule.det_reflection, abs_mul, abs_neg_one_pow, mul_one,
    abs_pow, finrank_euclideanSpace, Fintype.card_fin, abs_of_nonneg (by positivity)]
  have := norm_pos_iff.mpr hx
  field_simp

/-- The integral of an inverted test against `Γ` is the integral of the test over the inverted
points, with the weight `|x| ^ (-2 Δ)`. -/
theorem integral_invTest {Δ : ℝ} (hm : TestMaps Δ) (f : OffTest) (Γ : Space → ℝ) :
    ∫ y, (invTest Δ f).1 y * Γ y = ∫ x, f.1 x * (‖x‖ ^ (-(2 * Δ)) * Γ (invPoint x)) := by
  have himg : invPoint '' {0}ᶜ = {0}ᶜ := by
    refine Subset.antisymm ?_ fun x hx => ⟨invPoint x, invPoint_ne_zero hx, invPoint_invPoint x⟩
    rintro - ⟨x, hx, rfl⟩
    exact invPoint_ne_zero hx
  have hinj : InjOn invPoint {0}ᶜ := fun x _ y _ h => by
    rw [← invPoint_invPoint x, h, invPoint_invPoint]
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_singleton (0 : Space)).compl
    (fun x hx => (hasFDerivAt_invPoint hx).hasFDerivWithinAt) hinj
    fun y => (invTest Δ f).1 y * Γ y
  have hnull : ∀ G : Space → ℝ, ∫ x in {0}ᶜ, G x = ∫ x, G x := fun G => by
    rw [restrict_compl_singleton]
  rw [himg, hnull] at h
  rw [h, ← hnull fun x => f.1 x * (‖x‖ ^ (-(2 * Δ)) * Γ (invPoint x))]
  refine setIntegral_congr_fun (measurableSet_singleton (0 : Space)).compl fun x hx => ?_
  have hpos := norm_pos_iff.mpr hx
  change |_| • ((invTest Δ f).1 (invPoint x) * Γ (invPoint x)) = _
  rw [abs_det_invPoint hx, invTest_apply hm f (invPoint_ne_zero hx), invPoint_invPoint,
    norm_invPoint, smul_eq_mul]
  have h1 : (‖x‖ ^ 6)⁻¹ * ‖x‖⁻¹ ^ (2 * Δ - 6) = ‖x‖ ^ (-(2 * Δ)) := by
    rw [Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, ← Real.rpow_natCast, ← Real.rpow_neg hpos.le,
      ← Real.rpow_add hpos]
    congr 1
    push_cast
    ring
  rw [← h1]
  ring

end IsingMag
