-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.Algebra

/-!
# The maps of test functions: inversion, scalings, rotations
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ContDiff

namespace IsingMag

private theorem testMap_apply_zero (f : OffTest) : f.1 (0 : Space) = 0 := by
  by_contra h
  exact f.2.2 (subset_closure h)

private theorem testMap_offZero_of_transport
    (f : OffTest) (F : 𝓢(Space, ℝ)) (c : ℝ)
    (A B : Space → Space) (hB : Continuous B)
    (hBA : ∀ x, B (A x) = x)
    (hBzero : ∀ x, B x = 0 → x = 0)
    (hF : ∀ x, F x = c * f.1 (A x)) : OffZero F := by
  have hK : IsCompact (B '' tsupport (f.1 : Space → ℝ)) :=
    (show IsCompact (tsupport (f.1 : Space → ℝ)) from f.2.1).image hB
  have hsub :
      tsupport (F : Space → ℝ) ⊆ B '' tsupport (f.1 : Space → ℝ) := by
    change closure (Function.support (F : Space → ℝ)) ⊆ _
    refine closure_minimal ?_ hK.isClosed
    intro x hx
    refine ⟨A x, ?_, hBA x⟩
    apply subset_closure
    change f.1 (A x) ≠ 0
    intro hzero
    have hx' : F x ≠ 0 := hx
    apply hx'
    rw [hF x, hzero, mul_zero]
  refine ⟨?_, ?_⟩
  · exact hK.of_isClosed_subset isClosed_closure hsub
  · intro hzero
    rcases hsub hzero with ⟨x, hx, hBx⟩
    exact f.2.2 (by simpa only [hBzero x hBx] using hx)

private theorem testMap_isClosed_closedShell (a b : ℝ) :
    IsClosed (closedShell a b) := by
  exact (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

private theorem testMap_norm_inversion {x : Space} (hx : x ≠ 0) :
    ‖(‖x‖ ^ 2)⁻¹ • x‖ = ‖x‖⁻¹ := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖x‖))]
  field_simp [hn] <;> ring

private theorem testMap_inversion_ne_zero {x : Space} (hx : x ≠ 0) :
    (‖x‖ ^ 2)⁻¹ • x ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [testMap_norm_inversion hx]
  exact inv_ne_zero (norm_ne_zero_iff.mpr hx)

private theorem testMap_inversion_involutive {x : Space} (hx : x ≠ 0) :
    (‖(‖x‖ ^ 2)⁻¹ • x‖ ^ 2)⁻¹ • ((‖x‖ ^ 2)⁻¹ • x) = x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hc : ((‖x‖⁻¹) ^ 2)⁻¹ * (‖x‖ ^ 2)⁻¹ = 1 := by
    field_simp [hn] <;> ring
  rw [testMap_norm_inversion hx, smul_smul, hc, one_smul]

private theorem testMap_inversion_weight (Δ : ℝ) {x : Space} (hx : x ≠ 0) :
    ‖x‖ ^ (2 * Δ - 6) * ‖(‖x‖ ^ 2)⁻¹ • x‖ ^ (2 * Δ - 6) = 1 := by
  rw [testMap_norm_inversion hx,
    ← Real.mul_rpow (norm_nonneg x) (inv_nonneg.mpr (norm_nonneg x)),
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), Real.one_rpow]

private theorem testMap_contDiffAt_inversion {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : Space => (‖y‖ ^ 2)⁻¹ • y) x := by
  have hnorm : ContDiffAt ℝ ∞ (fun y : Space => ‖y‖) x :=
    contDiffAt_norm ℝ hx
  exact ((hnorm.pow 2).inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).smul
    (contDiffAt_id : ContDiffAt ℝ ∞ (fun y : Space => y) x)

private theorem testMap_exists_inverted_test (Δ : ℝ) (f : OffTest) :
    ∃ f' : OffTest, IsInverted Δ f.1 f'.1 := by
  classical
  let I : Space → Space := fun x => (‖x‖ ^ 2)⁻¹ • x
  let F : Space → ℝ := fun x => ‖x‖ ^ (2 * Δ - 6) * f.1 (I x)
  have hI (x : Space) (hx : x ≠ 0) : ContDiffAt ℝ ∞ I x :=
    testMap_contDiffAt_inversion hx
  have hK : IsCompact (I '' tsupport (f.1 : Space → ℝ)) := by
    apply (show IsCompact (tsupport (f.1 : Space → ℝ)) from f.2.1).image_of_continuousOn
    intro x hx
    have hx0 : x ≠ 0 := by
      intro hx0
      apply f.2.2
      simpa only [hx0] using hx
    exact (hI x hx0).continuousAt.continuousWithinAt
  have hFzero : F (0 : Space) = 0 := by
    simp [F, I, testMap_apply_zero f]
  have hsub : tsupport F ⊆ I '' tsupport (f.1 : Space → ℝ) := by
    change closure (Function.support F) ⊆ _
    refine closure_minimal ?_ hK.isClosed
    intro x hx
    have hx' : F x ≠ 0 := hx
    have hx0 : x ≠ 0 := by
      intro hx0
      subst x
      exact hx' hFzero
    refine ⟨I x, ?_, ?_⟩
    · apply subset_closure
      change f.1 (I x) ≠ 0
      intro hzero
      apply hx'
      change ‖x‖ ^ (2 * Δ - 6) * f.1 (I x) = 0
      rw [hzero, mul_zero]
    · exact testMap_inversion_involutive hx0
  have hcompact : HasCompactSupport F :=
    hK.of_isClosed_subset isClosed_closure hsub
  have hnot : (0 : Space) ∉ tsupport F := by
    intro hzero
    rcases hsub hzero with ⟨x, hx, hIx⟩
    have hx0 : x ≠ 0 := by
      intro hx0
      subst x
      exact f.2.2 hx
    exact testMap_inversion_ne_zero hx0 hIx
  have hsmooth : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst x
      have hclosed : IsClosed (tsupport F) := isClosed_closure
      have hU : (tsupport F)ᶜ ∈ 𝓝 (0 : Space) :=
        hclosed.isOpen_compl.mem_nhds hnot
      have heq : F =ᶠ[𝓝 (0 : Space)] (fun _ : Space => (0 : ℝ)) := by
        filter_upwards [hU] with y hy
        by_contra hfy
        exact hy (subset_closure hfy)
      have hc : ContDiffAt ℝ ∞ (fun _ : Space => (0 : ℝ)) (0 : Space) :=
        contDiffAt_const
      first
      | exact hc.congr_of_eventuallyEq heq
      | exact hc.congr_of_eventuallyEq heq.symm
    · have hnorm : ContDiffAt ℝ ∞ (fun y : Space => ‖y‖) x :=
        contDiffAt_norm ℝ hx
      change ContDiffAt ℝ ∞
        (fun y : Space => ‖y‖ ^ (2 * Δ - 6) * f.1 (I y)) x
      exact (hnorm.rpow_const_of_ne (norm_ne_zero_iff.mpr hx)).mul
        ((f.1.contDiffAt (⊤ : ℕ∞)).comp x (hI x hx))
  let f' : 𝓢(Space, ℝ) := hcompact.toSchwartzMap hsmooth
  refine ⟨⟨f', ?_⟩, ?_⟩
  · exact ⟨hcompact, hnot⟩
  · intro x hx
    rfl

/-- Every test off the origin has an inverted test, and inverting twice gives the test back. -/
theorem exists_inversionMap (Δ : ℝ) : ∃ θ, IsInversionMap Δ θ ∧ ∀ f, θ (θ f) = f := by
  classical
  choose θ hθ using testMap_exists_inverted_test Δ
  refine ⟨θ, hθ, ?_⟩
  intro f
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  by_cases hx : x = 0
  · subst x
    exact (testMap_apply_zero (θ (θ f))).trans (testMap_apply_zero f).symm
  · rw [hθ (θ f) x hx, hθ f _ (testMap_inversion_ne_zero hx),
      testMap_inversion_involutive hx, ← mul_assoc,
      testMap_inversion_weight Δ hx, one_mul]

theorem exists_scalingMap (Δ : ℝ) {s : ℝ} (hs : 0 < s) : ∃ θ, IsScalingMap Δ s θ := by
  have htest (f : OffTest) :
      OffZero (s ^ (Δ - 3) • dilateTest s f.1) := by
    refine testMap_offZero_of_transport f _ (s ^ (Δ - 3))
      (fun x => s⁻¹ • x) (fun x => s • x) ?_ ?_ ?_ ?_
    · exact (continuous_const : Continuous (fun _ : Space => s)).smul
        (continuous_id : Continuous (fun x : Space => x))
    · intro x
      simp [smul_smul, hs.ne']
    · intro x hx
      have hx' := congrArg (fun y : Space => s⁻¹ • y) hx
      simpa [smul_smul, hs.ne'] using hx'
    · intro x
      change s ^ (Δ - 3) * dilateTest s f.1 x =
        s ^ (Δ - 3) * f.1 (s⁻¹ • x)
      rw [dilateTest_eq hs]
  refine ⟨fun f => ⟨s ^ (Δ - 3) • dilateTest s f.1, htest f⟩, ?_⟩
  intro f x
  change s ^ (Δ - 3) * dilateTest s f.1 x =
    s ^ (Δ - 3) * f.1 (s⁻¹ • x)
  rw [dilateTest_eq hs]

theorem exists_rotationMap (g : Space ≃ₗᵢ[ℝ] Space) : ∃ θ, IsRotationMap g θ := by
  have heq (f : OffTest) (x : Space) :
      pullTest g.toAffineIsometryEquiv f.1 x = f.1 (g x) := by
    rfl
  have htest (f : OffTest) :
      OffZero (pullTest g.toAffineIsometryEquiv f.1) := by
    refine testMap_offZero_of_transport f _ 1
      (fun x => g x) (fun x => g.symm x) g.symm.continuous ?_ ?_ ?_
    · intro x
      exact g.symm_apply_apply x
    · intro x hx
      have hx' := congrArg (fun y : Space => g y) hx
      simpa using hx'
    · intro x
      simpa only [one_mul] using heq f x
  refine ⟨fun f => ⟨pullTest g.toAffineIsometryEquiv f.1, htest f⟩, ?_⟩
  intro f x
  exact heq f x

theorem test_maps (Δ : ℝ) : TestMaps Δ :=
  ⟨exists_inversionMap Δ, fun _ hs => exists_scalingMap Δ hs, exists_rotationMap⟩

/-- The three kinds of maps are determined by their defining equation. -/
theorem inversionMap_unique {Δ : ℝ} {θ θ' : OffTest → OffTest} (h : IsInversionMap Δ θ)
    (h' : IsInversionMap Δ θ') : θ = θ' := by
  funext f
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  by_cases hx : x = 0
  · subst x
    exact (testMap_apply_zero (θ f)).trans (testMap_apply_zero (θ' f)).symm
  · exact (h f x hx).trans (h' f x hx).symm

/-- Inversion maps a closed shell to the inverted shell. -/
theorem tsupport_inverted_subset {Δ : ℝ} {θ : OffTest → OffTest} (h : IsInversionMap Δ θ)
    {a b : ℝ} (ha : 0 < a) (f : OffTest) (hf : tsupport (f.1 : Space → ℝ) ⊆ closedShell a b) :
    tsupport ((θ f).1 : Space → ℝ) ⊆ closedShell b⁻¹ a⁻¹ := by
  change closure (Function.support ((θ f).1 : Space → ℝ)) ⊆ _
  refine closure_minimal ?_ (testMap_isClosed_closedShell _ _)
  intro x hx
  have hx' : (θ f).1 x ≠ 0 := hx
  have hx0 : x ≠ 0 := by
    intro hx0
    subst x
    exact hx' (testMap_apply_zero (θ f))
  have hfx : f.1 ((‖x‖ ^ 2)⁻¹ • x) ≠ 0 := by
    intro hzero
    apply hx'
    rw [h f x hx0, hzero, mul_zero]
  have hbounds := hf (subset_closure hfx)
  change a ≤ ‖(‖x‖ ^ 2)⁻¹ • x‖ ∧ ‖(‖x‖ ^ 2)⁻¹ • x‖ ≤ b at hbounds
  rw [testMap_norm_inversion hx0] at hbounds
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hb : 0 < b := lt_of_lt_of_le (inv_pos.mpr hn) hbounds.2
  have hxb : (1 : ℝ) ≤ ‖x‖ * b := by
    have hh := mul_le_mul_of_nonneg_left hbounds.2 hn.le
    simpa [hn.ne'] using hh
  have hax : ‖x‖ * a ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hbounds.1 hn.le
    simpa [hn.ne'] using hh
  constructor
  · have hh : (1 : ℝ) / b ≤ ‖x‖ := (div_le_iff₀ hb).2 hxb
    simpa only [one_div] using hh
  · have hh : ‖x‖ ≤ (1 : ℝ) / a := (le_div_iff₀ ha).2 hax
    simpa only [one_div] using hh

/-- Scaling maps a closed shell to the scaled shell. -/
theorem tsupport_scaled_subset {Δ s : ℝ} (hs : 0 < s) {θ : OffTest → OffTest}
    (h : IsScalingMap Δ s θ) {a b : ℝ} (f : OffTest)
    (hf : tsupport (f.1 : Space → ℝ) ⊆ closedShell a b) :
    tsupport ((θ f).1 : Space → ℝ) ⊆ closedShell (s * a) (s * b) := by
  change closure (Function.support ((θ f).1 : Space → ℝ)) ⊆ _
  refine closure_minimal ?_ (testMap_isClosed_closedShell _ _)
  intro x hx
  have hx' : (θ f).1 x ≠ 0 := hx
  have hfx : f.1 (s⁻¹ • x) ≠ 0 := by
    intro hzero
    apply hx'
    rw [h f x, hzero, mul_zero]
  have hbounds := hf (subset_closure hfx)
  change a ≤ ‖s⁻¹ • x‖ ∧ ‖s⁻¹ • x‖ ≤ b at hbounds
  have hnorm : ‖s⁻¹ • x‖ = s⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
  rw [hnorm] at hbounds
  constructor
  · have hh := mul_le_mul_of_nonneg_left hbounds.1 hs.le
    simpa [← mul_assoc, hs.ne'] using hh
  · have hh := mul_le_mul_of_nonneg_left hbounds.2 hs.le
    simpa [← mul_assoc, hs.ne'] using hh

/-- Every test in the unit ball off the origin is supported in a closed shell inside the ball. -/
theorem exists_closedShell (f : OffTest) (hf : tsupport (f.1 : Space → ℝ) ⊆ unitBall) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < 1 ∧ tsupport (f.1 : Space → ℝ) ⊆ closedShell a b := by
  classical
  have hK : IsCompact (tsupport (f.1 : Space → ℝ)) := f.2.1
  by_cases hne : (tsupport (f.1 : Space → ℝ)).Nonempty
  · obtain ⟨x, hx, hxmin⟩ := hK.exists_isMinOn hne continuous_norm.continuousOn
    obtain ⟨y, hy, hymax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    refine ⟨‖x‖, ‖y‖, ?_, ?_, ?_, ?_⟩
    · apply norm_pos_iff.mpr
      intro hx0
      apply f.2.2
      simpa only [hx0] using hx
    · exact hxmin hy
    · exact hf hy
    · intro z hz
      exact ⟨hxmin hz, hymax hz⟩
  · refine ⟨(1 / 2 : ℝ), 1 / 2, by norm_num, le_rfl, by norm_num, ?_⟩
    intro x hx
    exact (hne ⟨x, hx⟩).elim

end IsingMag
