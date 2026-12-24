-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.RadialTest
public import IsingMag.Radial.Steps

/-!
# Test functions off the origin

The vector space of the smooth tests with compact support off the origin, the scaled, inverted and
rotated tests as functions, normalized bumps, products with smooth functions, and the partition of a
test into pieces with small supports.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace ContDiff

namespace IsingMag

/-! ### The vector space of tests -/

/-- The tests off the origin form a vector space. -/
def offZeroSubmodule : Submodule ℝ 𝓢(Space, ℝ) where
  carrier := {f | OffZero f}
  add_mem' {f g} hf hg := by
    refine ⟨hf.1.add hg.1, fun h => ?_⟩
    rcases (tsupport_add (f : Space → ℝ) (g : Space → ℝ)) h with h | h
    · exact hf.2 h
    · exact hg.2 h
  zero_mem' := by
    refine ⟨HasCompactSupport.zero, ?_⟩
    have h : tsupport ((0 : 𝓢(Space, ℝ)) : Space → ℝ) = ∅ := tsupport_eq_empty_iff.mpr rfl
    rw [h]
    exact notMem_empty 0
  smul_mem' c f hf := by
    refine ⟨hf.1.smul_left (f := fun _ => c), fun h => hf.2 ?_⟩
    refine closure_mono (fun x hx => ?_) h
    intro h0
    refine hx ?_
    change c * f x = 0
    rw [h0, mul_zero]

noncomputable instance : AddCommGroup OffTest := inferInstanceAs (AddCommGroup offZeroSubmodule)

noncomputable instance : Module ℝ OffTest := inferInstanceAs (Module ℝ offZeroSubmodule)

theorem offTest_sum {ι : Type*} (s : Finset ι) (f : ι → OffTest) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 :=
  map_sum offZeroSubmodule.subtype f s

theorem offTest_ext {f g : OffTest} (h : ∀ x, f.1 x = g.1 x) : f = g :=
  Subtype.ext (SchwartzMap.ext h)

theorem offTest_zero_apply (f : OffTest) : f.1 0 = 0 := image_eq_zero_of_notMem_tsupport f.2.2

/-- A smooth function with compact support off the origin as a test. -/
noncomputable def mkOff (g : Space → ℝ) (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (h0 : (0 : Space) ∉ tsupport g) : OffTest := ⟨hc.toSchwartzMap hs, hc, h0⟩

theorem mkOff_apply {g : Space → ℝ} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (h0 : (0 : Space) ∉ tsupport g) (x : Space) : (mkOff g hs hc h0).1 x = g x := rfl

theorem tsupport_mkOff {g : Space → ℝ} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (h0 : (0 : Space) ∉ tsupport g) : tsupport ((mkOff g hs hc h0).1 : Space → ℝ) = tsupport g := rfl

theorem tsupport_subset_of_eq_zero {f : Space → ℝ} {C : Set Space} (hC : IsClosed C)
    (h : ∀ x, x ∉ C → f x = 0) : tsupport f ⊆ C :=
  closure_minimal (fun x hx => by_contra fun hxC => hx (h x hxC)) hC

theorem contDiff_offTest (f : OffTest) : ContDiff ℝ ∞ (f.1 : Space → ℝ) := f.1.smooth ⊤

theorem continuous_offTest (f : OffTest) : Continuous (f.1 : Space → ℝ) := f.1.continuous

theorem integrable_offTest (f : OffTest) : Integrable (f.1 : Space → ℝ) :=
  f.1.continuous.integrable_of_hasCompactSupport f.2.1

/-! ### Scaled, inverted and rotated tests -/

/-- The point `x / |x|²`. -/
noncomputable def invPoint (x : Space) : Space := (‖x‖ ^ 2)⁻¹ • x

theorem invPoint_ne_zero {x : Space} (hx : x ≠ 0) : invPoint x ≠ 0 := by
  have := norm_pos_iff.mpr hx
  exact smul_ne_zero (by positivity) hx

theorem norm_invPoint (x : Space) : ‖invPoint x‖ = ‖x‖⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [invPoint]
  · have := norm_pos_iff.mpr hx
    rw [invPoint, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp

theorem invPoint_invPoint (x : Space) : invPoint (invPoint x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [invPoint]
  · have := norm_pos_iff.mpr hx
    conv_lhs => rw [invPoint, norm_invPoint, invPoint, smul_smul]
    have h : (‖x‖⁻¹ ^ 2)⁻¹ * (‖x‖ ^ 2)⁻¹ = 1 := by field_simp
    rw [h, one_smul]

theorem continuousAt_invPoint {x : Space} (hx : x ≠ 0) : ContinuousAt invPoint x := by
  have h : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  exact ((continuous_norm.pow 2).continuousAt.inv₀ h).smul continuousAt_id

open Classical in
/-- The scaled test `s ^ (Δ - 3) f (x / s)`. -/
noncomputable def scaleTest (Δ s : ℝ) (f : OffTest) : OffTest :=
  if h : ∃ g : OffTest, IsScaled Δ s f.1 g.1 then h.choose else f

open Classical in
/-- The inverted test `|x| ^ (2 Δ - 6) f (x / |x|²)`. -/
noncomputable def invTest (Δ : ℝ) (f : OffTest) : OffTest :=
  if h : ∃ g : OffTest, IsInverted Δ f.1 g.1 then h.choose else f

open Classical in
/-- The test `f ∘ g`. -/
noncomputable def rotTest (g : Space ≃ₗᵢ[ℝ] Space) (f : OffTest) : OffTest :=
  if h : ∃ f' : OffTest, ∀ x, f'.1 x = f.1 (g x) then h.choose else f

section Maps

variable {Δ : ℝ} (hm : TestMaps Δ)
include hm

theorem isScalingMap_scaleTest {s : ℝ} (hs : 0 < s) : IsScalingMap Δ s (scaleTest Δ s) := by
  intro f
  obtain ⟨θ, hθ⟩ := hm.2.1 s hs
  have h : ∃ g : OffTest, IsScaled Δ s f.1 g.1 := ⟨θ f, hθ f⟩
  rw [scaleTest, dif_pos h]
  exact h.choose_spec

theorem scaleTest_apply {s : ℝ} (hs : 0 < s) (f : OffTest) (x : Space) :
    (scaleTest Δ s f).1 x = s ^ (Δ - 3) * f.1 (s⁻¹ • x) := isScalingMap_scaleTest hm hs f x

theorem isInversionMap_invTest : IsInversionMap Δ (invTest Δ) := by
  intro f
  obtain ⟨θ, hθ, -⟩ := hm.1
  have h : ∃ g : OffTest, IsInverted Δ f.1 g.1 := ⟨θ f, hθ f⟩
  rw [invTest, dif_pos h]
  exact h.choose_spec

theorem invTest_apply (f : OffTest) {x : Space} (hx : x ≠ 0) :
    (invTest Δ f).1 x = ‖x‖ ^ (2 * Δ - 6) * f.1 (invPoint x) := isInversionMap_invTest hm f x hx

omit hm in
theorem isRotationMap_rotTest (hm : TestMaps Δ) (g : Space ≃ₗᵢ[ℝ] Space) :
    IsRotationMap g (rotTest g) := by
  intro f
  obtain ⟨θ, hθ⟩ := hm.2.2 g
  have h : ∃ f' : OffTest, ∀ x, f'.1 x = f.1 (g x) := ⟨θ f, hθ f⟩
  rw [rotTest, dif_pos h]
  exact h.choose_spec

theorem rotTest_apply (g : Space ≃ₗᵢ[ℝ] Space) (f : OffTest) (x : Space) :
    (rotTest g f).1 x = f.1 (g x) := isRotationMap_rotTest hm g f x

theorem scaleTest_unique {s : ℝ} (hs : 0 < s) {θ : OffTest → OffTest} (hθ : IsScalingMap Δ s θ) :
    θ = scaleTest Δ s :=
  funext fun f => offTest_ext fun x => (hθ f x).trans (scaleTest_apply hm hs f x).symm

theorem scaleTest_scaleTest {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (f : OffTest) :
    scaleTest Δ s (scaleTest Δ t f) = scaleTest Δ (s * t) f := offTest_ext fun x => by
  rw [scaleTest_apply hm hs, scaleTest_apply hm ht, scaleTest_apply hm (mul_pos hs ht),
    Real.mul_rpow hs.le ht.le, smul_smul, mul_assoc, mul_inv, mul_comm t⁻¹]

theorem scaleTest_one (f : OffTest) : scaleTest Δ 1 f = f := offTest_ext fun x => by
  rw [scaleTest_apply hm one_pos, Real.one_rpow, one_mul, inv_one, one_smul]

theorem invTest_smul (c : ℝ) (f : OffTest) : invTest Δ (c • f) = c • invTest Δ f :=
  offTest_ext fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [offTest_zero_apply, offTest_zero_apply]
    · change _ = c * (invTest Δ f).1 x
      rw [invTest_apply hm _ hx, invTest_apply hm _ hx]
      change _ * (c * _) = _
      ring

theorem invTest_invTest (f : OffTest) : invTest Δ (invTest Δ f) = f := offTest_ext fun x => by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [offTest_zero_apply, offTest_zero_apply]
  · have := norm_pos_iff.mpr hx
    rw [invTest_apply hm _ hx, invTest_apply hm _ (invPoint_ne_zero hx), invPoint_invPoint,
      norm_invPoint, ← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
      mul_inv_cancel₀ (by positivity), Real.one_rpow, one_mul]

theorem invTest_scaleTest {s : ℝ} (hs : 0 < s) (f : OffTest) :
    invTest Δ (scaleTest Δ s f) = scaleTest Δ s⁻¹ (invTest Δ f) := offTest_ext fun x => by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [offTest_zero_apply, offTest_zero_apply]
  · have h0 := norm_pos_iff.mpr hx
    have h1 : s • x ≠ 0 := smul_ne_zero hs.ne' hx
    rw [invTest_apply hm _ hx, scaleTest_apply hm hs, scaleTest_apply hm (inv_pos.mpr hs), inv_inv,
      invTest_apply hm _ h1]
    have h2 : invPoint (s • x) = s⁻¹ • invPoint x := by
      rw [invPoint, invPoint, norm_smul, Real.norm_of_nonneg hs.le, smul_smul, smul_smul]
      congr 1
      field_simp
    have h3 : s⁻¹ ^ (Δ - 3) * ‖s • x‖ ^ (2 * Δ - 6) = s ^ (Δ - 3) * ‖x‖ ^ (2 * Δ - 6) := by
      rw [norm_smul, Real.norm_of_nonneg hs.le, Real.mul_rpow hs.le h0.le, ← mul_assoc,
        Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]
      congr 2
      ring
    rw [h2, ← mul_assoc, ← mul_assoc, h3]
    ring

theorem rotTest_scaleTest (g : Space ≃ₗᵢ[ℝ] Space) {s : ℝ} (hs : 0 < s) (f : OffTest) :
    rotTest g (scaleTest Δ s f) = scaleTest Δ s (rotTest g f) := offTest_ext fun x => by
  rw [rotTest_apply hm, scaleTest_apply hm hs, scaleTest_apply hm hs, rotTest_apply hm, g.map_smul]

theorem rotTest_invTest (g : Space ≃ₗᵢ[ℝ] Space) (f : OffTest) :
    rotTest g (invTest Δ f) = invTest Δ (rotTest g f) := offTest_ext fun x => by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [offTest_zero_apply, offTest_zero_apply]
  · have h1 : g x ≠ 0 := fun h => hx (g.map_eq_zero_iff.mp h)
    rw [rotTest_apply hm, invTest_apply hm _ h1, invTest_apply hm _ hx, rotTest_apply hm,
      g.norm_map, invPoint, invPoint, g.map_smul, g.norm_map]

/-! ### Supports -/

theorem mem_tsupport_scaleTest {s : ℝ} (hs : 0 < s) {f : OffTest} {x : Space}
    (hx : x ∈ tsupport ((scaleTest Δ s f).1 : Space → ℝ)) :
    s⁻¹ • x ∈ tsupport (f.1 : Space → ℝ) := by
  refine tsupport_subset_of_eq_zero (C := (fun y => s⁻¹ • y) ⁻¹' tsupport (f.1 : Space → ℝ))
    ((isClosed_tsupport _).preimage (continuous_const_smul _)) (fun y hy => ?_) hx
  rw [scaleTest_apply hm hs, image_eq_zero_of_notMem_tsupport hy, mul_zero]

theorem mem_tsupport_rotTest {g : Space ≃ₗᵢ[ℝ] Space} {f : OffTest} {x : Space}
    (hx : x ∈ tsupport ((rotTest g f).1 : Space → ℝ)) : g x ∈ tsupport (f.1 : Space → ℝ) := by
  refine tsupport_subset_of_eq_zero (C := g ⁻¹' tsupport (f.1 : Space → ℝ))
    ((isClosed_tsupport _).preimage g.continuous) (fun y hy => ?_) hx
  rw [rotTest_apply hm, image_eq_zero_of_notMem_tsupport hy]

theorem mem_tsupport_invTest {f : OffTest} {x : Space}
    (hx : x ∈ tsupport ((invTest Δ f).1 : Space → ℝ)) :
    x ≠ 0 ∧ invPoint x ∈ tsupport (f.1 : Space → ℝ) := by
  have h0 : x ≠ 0 := fun h => (invTest Δ f).2.2 (h ▸ hx)
  refine ⟨h0, ?_⟩
  have hc : IsCompact (invPoint '' tsupport (f.1 : Space → ℝ)) :=
    f.2.1.isCompact.image_of_continuousOn fun y hy =>
      (continuousAt_invPoint fun h => f.2.2 (h ▸ hy)).continuousWithinAt
  obtain ⟨y, hy, rfl⟩ := tsupport_subset_of_eq_zero hc.isClosed (fun y hy => by
    rcases eq_or_ne y 0 with rfl | hy0
    · exact offTest_zero_apply _
    · rw [invTest_apply hm _ hy0, image_eq_zero_of_notMem_tsupport
        fun h => hy ⟨invPoint y, h, invPoint_invPoint y⟩, mul_zero]) hx
  rwa [invPoint_invPoint]

end Maps

/-! ### Products with smooth functions -/

/-- The product of a test with a smooth function. -/
noncomputable def mulOff (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ) (f : OffTest) : OffTest :=
  mkOff (fun x => χ x * f.1 x) (hχ.mul (contDiff_offTest f)) f.2.1.mul_left
    fun h => f.2.2 (tsupport_mul_subset_right h)

theorem mulOff_apply {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (f : OffTest) (x : Space) :
    (mulOff χ hχ f).1 x = χ x * f.1 x := rfl

theorem tsupport_mulOff_subset {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (f : OffTest) :
    tsupport ((mulOff χ hχ f).1 : Space → ℝ) ⊆ tsupport χ ∩ tsupport (f.1 : Space → ℝ) :=
  subset_inter tsupport_mul_subset_left tsupport_mul_subset_right

/-- The value of an inverted product with a smooth function. -/
theorem invTest_mulOff {Δ : ℝ} (hm : TestMaps Δ) {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (f : OffTest)
    (y : Space) : (invTest Δ (mulOff χ hχ f)).1 y = χ (invPoint y) * (invTest Δ f).1 y := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [offTest_zero_apply, offTest_zero_apply, mul_zero]
  · rw [invTest_apply hm _ hy, invTest_apply hm _ hy, mulOff_apply]
    ring

/-! ### Bumps -/

theorem exists_bump {x : Space} {r : ℝ} (hr : 0 < r) (hx : r < ‖x‖) :
    ∃ f : OffTest, (∀ y, 0 ≤ f.1 y) ∧ ∫ y, f.1 y = 1 ∧
      tsupport (f.1 : Space → ℝ) ⊆ Metric.closedBall x r := by
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have h : tsupport (b.normed volume) = Metric.closedBall x r := b.tsupport_normed_eq
  refine ⟨mkOff (b.normed volume) b.contDiff_normed b.hasCompactSupport_normed ?_,
    fun y => b.nonneg_normed y, b.integral_normed, h.le⟩
  rw [h, Metric.mem_closedBall, dist_zero_left]
  exact not_le.mpr hx

/-! ### Small pieces of a test -/

/-- A smooth partition of unity on a compact set with small supports. -/
theorem exists_partition {K : Set Space} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (x : Fin N → Space) (χ : Fin N → Space → ℝ), (∀ i, ContDiff ℝ ∞ (χ i)) ∧
      (∀ i y, 0 ≤ χ i y) ∧ (∀ y, ∑ i, χ i y ≤ 1) ∧ (∀ y ∈ K, ∑ i, χ i y = 1) ∧
      ∀ i, tsupport (χ i) ⊆ Metric.ball (x i) δ ∧ x i ∈ K := by
  classical
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ Space)
    hK.isClosed (fun x : K => Metric.ball (x : Space) δ) (fun _ => Metric.isOpen_ball)
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hδ⟩
  have hfin := f.locallyFinite.finite_nonempty_inter_compact hK
  let F := hfin.toFinset
  let e := F.equivFin.symm
  refine ⟨F.card, fun i => ((e i : K) : Space), fun i => f (e i), fun i => (f (e i)).contMDiff.contDiff,
    fun i y => f.nonneg _ _, fun y => ?_, fun y hy => ?_, fun i => ⟨hf _, (e i : K).2⟩⟩
  · rw [e.sum_comp (fun i : F => f (i : K) y), Finset.sum_coe_sort F fun i => f i y]
    refine le_trans ?_ (f.sum_le_one y)
    rw [finsum_eq_sum_of_support_subset (s := F ∪ (f.locallyFinite.point_finite y).toFinset) _
      (by intro i hi; simp only [Finset.coe_union, Finite.coe_toFinset]; right; exact hi)]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun i _ _ => f.nonneg _ _
  · rw [e.sum_comp (fun i : F => f (i : K) y), Finset.sum_coe_sort F fun i => f i y,
      ← f.sum_eq_one hy]
    refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm
    exact hfin.mem_toFinset.mpr ⟨y, hi, hy⟩

/-- A test is a finite sum of its products with cut-off functions with small supports. -/
theorem sum_mulOff {N : ℕ} {χ : Fin N → Space → ℝ} (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (f : OffTest)
    (h1 : ∀ y ∈ tsupport (f.1 : Space → ℝ), ∑ i, χ i y = 1) : ∑ i, mulOff (χ i) (hχ i) f = f :=
  offTest_ext fun x => by
    rw [offTest_sum, SchwartzMap.sum_apply]
    simp only [mulOff_apply]
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ tsupport (f.1 : Space → ℝ)
    · rw [h1 x hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-! ### Derivatives of tests -/

theorem exists_isDerivative (i : Fin 3) (f : OffTest) : ∃ f' : OffTest, IsDerivative i f.1 f'.1 ∧
    tsupport (f'.1 : Space → ℝ) ⊆ tsupport (f.1 : Space → ℝ) := by
  have h : tsupport (fun x => fderiv ℝ (f.1 : Space → ℝ) x (EuclideanSpace.single i 1))
      ⊆ tsupport (f.1 : Space → ℝ) := tsupport_fderiv_apply_subset ℝ _
  exact ⟨mkOff (fun x => fderiv ℝ f.1 x (EuclideanSpace.single i 1))
    (((contDiff_offTest f).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
    (f.2.1.fderiv_apply ℝ _) fun h0 => f.2.2 (h h0), fun x => rfl, h⟩

theorem exists_isRotationDerivative (i j : Fin 3) (f : OffTest) :
    ∃ f' : OffTest, IsRotationDerivative i j f.1 f'.1 ∧
      tsupport (f'.1 : Space → ℝ) ⊆ tsupport (f.1 : Space → ℝ) := by
  obtain ⟨g, hg, hg'⟩ := exists_isDerivative i f
  obtain ⟨g₂, hg₂, hg₂'⟩ := exists_isDerivative j f
  have hc : ∀ l : Fin 3, ContDiff ℝ ∞ fun x : Space => x l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff
  refine ⟨mulOff (fun x => x j) (hc j) g - mulOff (fun x => x i) (hc i) g₂, fun x => ?_, ?_⟩
  · change x j * g.1 x - x i * g₂.1 x = _
    rw [hg x, hg₂ x]
  · refine tsupport_subset_of_eq_zero (isClosed_tsupport _) fun x hx => ?_
    change x j * g.1 x - x i * g₂.1 x = 0
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hg' h),
      image_eq_zero_of_notMem_tsupport fun h => hx (hg₂' h)]
    ring

end IsingMag
