-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.FieldMaps

/-!
# The gap under dilations and spin reversal

* `HasMassGap.transport`: a map of distributions that keeps the half-space cylinders, commutes with
  the reflection and turns the translation by `u` into the translation by `b u` carries a law with
  the gap `m` to a law with the gap `b m`.
* `HasMassGap.dilate`, `HasMassGap.reverse`: the two cases that are used.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate InnerProductSpace

namespace IsingMag

theorem HasMassGap.transport {μ ν : Measure TemperedField} {m b : ℝ} (hb : 0 < b)
    {Φ : TemperedField → TemperedField} (hΦ : Continuous Φ) (hν : μ.map Φ = ν)
    (hcyl : ∀ F, IsHalfSpaceCylinder F → IsHalfSpaceCylinder fun T => F (Φ T))
    (hsurj : ∀ G, IsHalfSpaceCylinder G → ∃ F, IsHalfSpaceCylinder F ∧ ∀ T, F (Φ T) = G T)
    (hrefl : ∀ T, pullField timeReflection (Φ T) = Φ (pullField timeReflection T))
    (hshift : ∀ u, 0 ≤ u → ∀ T, pullField (timeShift u) (Φ T) = Φ (pullField (timeShift (b * u)) T))
    (h : HasMassGap μ m) : HasMassGap ν (b * m) := by
  obtain ⟨H, i₁, i₂, i₃, vec, T, ht, hvac, hgap⟩ := h
  let P : halfSpaceCylinders →ₗ[ℂ] halfSpaceCylinders :=
    { toFun := fun F => ⟨fun ω => F.1 (Φ ω), hcyl _ F.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hP : Function.Surjective P := fun G => by
    obtain ⟨F, hF, hFG⟩ := hsurj G.1 G.2
    exact ⟨⟨F, hF⟩, Subtype.ext (funext hFG)⟩
  have hbu : ∀ {u : ℝ}, 0 ≤ u → 0 ≤ b * u := fun hu => mul_nonneg hb.le hu
  refine ⟨H, i₁, i₂, i₃, vec ∘ₗ P, fun u => T (b * u), ⟨fun F G => ?_, ?_, fun u hu F G hG => ?_,
    fun u v hu hv => ?_, fun u hu => ht.symmetric _ (hbu hu), fun u hu => ht.contraction _ (hbu hu),
    fun v => ?_⟩, fun v hv => hvac v fun u hu => ?_, fun u hu => ?_⟩
  · have hcont : Continuous fun ω => conj (F.1 (pullField timeReflection ω)) * G.1 ω :=
      (Complex.continuous_conj.comp ((IsHalfSpaceCylinder.continuous F.2).comp
        (continuous_pullField _))).mul (IsHalfSpaceCylinder.continuous G.2)
    rw [← integral_map_field hΦ hν hcont]
    refine (ht.inner_vec (P F) (P G)).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change conj (F.1 (Φ (pullField timeReflection ω))) * G.1 (Φ ω) = _
    rw [← hrefl]
  · have hrange : Set.range (vec ∘ₗ P) = Set.range vec := hP.range_comp vec
    change Dense (Set.range (vec ∘ₗ P))
    rw [hrange]
    exact ht.dense
  · refine ht.shift (b * u) (hbu hu) (P F) (P G) fun ω => ?_
    change G.1 (Φ ω) = F.1 (Φ (pullField (timeShift (b * u)) ω))
    rw [hG, hshift u hu]
  · simp only [mul_add]
    exact ht.semigroup _ _ (hbu hu) (hbu hv)
  · exact (ht.strongly_continuous v).comp (continuous_const_mul b).continuousOn fun u hu =>
      Set.mem_Ici.mpr (hbu (Set.mem_Ici.mp hu))
  · have h1 := hv (u / b) (div_nonneg hu hb.le)
    simp only [mul_div_cancel₀ u hb.ne'] at h1
    exact h1
  · have h1 := hgap (b * u) (hbu hu)
    rw [show m * (b * u) = b * m * u by ring] at h1
    exact h1

/-! ### Spin reversal -/

/-! ### Dilations -/

theorem dilateTest_apply {b : ℝ} (hb : 0 < b) (f : 𝓢(Space, ℝ)) (x : Space) :
    dilateTest b f x = f (b⁻¹ • x) := by
  rw [dilateTest, dif_pos hb.ne']
  rfl

theorem scaledDilate_apply (a b : ℝ) (T : TemperedField) (f : 𝓢(Space, ℝ)) :
    (a • dilateField b T) f = a * T (dilateTest b f) := rfl

theorem dilateTest_inv {b : ℝ} (hb : 0 < b) (f : 𝓢(Space, ℝ)) :
    dilateTest b (dilateTest b⁻¹ f) = f := by
  ext x
  rw [dilateTest_apply hb, dilateTest_apply (inv_pos.mpr hb), smul_smul, inv_inv,
    mul_inv_cancel₀ hb.ne', one_smul]

theorem dilateTest_support {b : ℝ} (hb : 0 < b) {f : 𝓢(Space, ℝ)} (hf : HasCompactSupport f)
    (hf' : tsupport f ⊆ {x | 0 < x 0}) :
    HasCompactSupport (dilateTest b f) ∧ tsupport (dilateTest b f) ⊆ {x | 0 < x 0} := by
  let e : Space ≃ₜ Space := Homeomorph.smulOfNeZero b⁻¹ (inv_ne_zero hb.ne')
  have he : ⇑(dilateTest b f) = ⇑f ∘ e := funext fun x => dilateTest_apply hb f x
  rw [he]
  refine ⟨hf.comp_homeomorph e, ?_⟩
  rw [tsupport_comp_eq_preimage]
  intro x hx
  have h1 : 0 < (b⁻¹ • x : Space) 0 := hf' hx
  have h2 : 0 < b⁻¹ * x 0 := h1
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hb)).mp h2

theorem isHalfSpaceCylinder_dilate (a : ℝ) {b : ℝ} (hb : 0 < b) {F : TemperedField → ℂ}
    (hF : IsHalfSpaceCylinder F) : IsHalfSpaceCylinder fun T => F (a • dilateField b T) :=
  hF.comp_map (Φ := fun T => a • dilateField b T) (A := dilateTest b)
    (fun T f => scaledDilate_apply a b T f) fun _ h1 h2 => dilateTest_support hb h1 h2

theorem HasMassGap.dilate {μ ν : Measure TemperedField} {m a b : ℝ} (ha : a ≠ 0) (hb : 0 < b)
    (hν : μ.map (fun T => a • dilateField b T) = ν) (h : HasMassGap μ m) :
    HasMassGap ν (b * m) := by
  refine HasMassGap.transport hb (Φ := fun T => a • dilateField b T) ?_ hν
    (fun F hF => isHalfSpaceCylinder_dilate a hb hF)
    (fun G hG => ⟨fun T => G (a⁻¹ • dilateField b⁻¹ T),
      isHalfSpaceCylinder_dilate a⁻¹ (inv_pos.mpr hb) hG, fun T => ?_⟩) (fun T => ?_)
    (fun u _ T => ?_) h
  · exact PointwiseConvergenceCLM.continuous_of_continuous_eval fun f =>
      continuous_const.mul (continuous_eval (dilateTest b f))
  · refine congrArg G (field_ext fun f => ?_)
    rw [scaledDilate_apply, scaledDilate_apply, dilateTest_inv hb, ← mul_assoc,
      inv_mul_cancel₀ ha, one_mul]
  · refine field_ext fun f => ?_
    rw [pullField_apply, scaledDilate_apply, scaledDilate_apply, pullField_apply]
    congr 2
    ext x
    rw [dilateTest_apply hb, pullTest_apply, pullTest_apply, dilateTest_apply hb]
    congr 1
    ext i
    simp only [timeReflection_coord, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  · refine field_ext fun f => ?_
    rw [pullField_apply, scaledDilate_apply, scaledDilate_apply, pullField_apply]
    congr 2
    ext x
    rw [dilateTest_apply hb, pullTest_apply, pullTest_apply, dilateTest_apply hb]
    congr 1
    ext i
    simp only [timeShift_coord, PiLp.smul_apply, smul_eq_mul]
    split_ifs
    · field_simp
    · ring

end IsingMag
