-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Objects

/-!
# The Schwartz space of `ℝ³` is second countable

The topology of the Schwartz space is given by countably many seminorms. Each of them is the
supremum norm of a continuous function on the closed unit ball: the weighted derivative, carried
over by a map of the open unit ball onto the whole space, and continued by zero.
-/

@[expose] public section

open Filter Topology Set
open scoped SchwartzMap

namespace IsingMag

/-- The map `y ↦ y / (1 - |y|)` of the open unit ball onto the space. -/
noncomputable def ballMap (y : Space) : Space := (1 - ‖y‖)⁻¹ • y

theorem exists_ballMap_eq (x : Space) : ∃ y : Space, ‖y‖ < 1 ∧ ballMap y = x := by
  let a : ℝ := 1 + ‖x‖
  have ha : 0 < a := by
    dsimp [a]
    positivity
  let y : Space := a⁻¹ • x
  have hn : ‖y‖ = ‖x‖ / a := by
    change ‖a⁻¹ • x‖ = ‖x‖ / a
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha, div_eq_mul_inv]
    exact mul_comm _ _
  have hy : ‖y‖ < 1 := by
    rw [hn]
    apply (div_lt_one ha).2
    dsimp [a]
    linarith
  have hsub : 1 - ‖y‖ = a⁻¹ := by
    rw [hn]
    calc
      1 - ‖x‖ / a = a / a - ‖x‖ / a := by
        rw [div_self ha.ne']
      _ = (a - ‖x‖) / a := (sub_div _ _ _).symm
      _ = a⁻¹ := by simp [a]
  refine ⟨y, hy, ?_⟩
  change (1 - ‖y‖)⁻¹ • y = x
  rw [hsub, inv_inv]
  change a • (a⁻¹ • x) = x
  rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]

theorem norm_ballMap {y : Space} (hy : ‖y‖ < 1) :
    ‖ballMap y‖ = ‖y‖ / (1 - ‖y‖) := by
  rw [ballMap, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (sub_pos.mpr hy), div_eq_mul_inv]
  exact mul_comm _ _

/-- The weighted derivative of order `n` on the open ball, continued by zero. -/
noncomputable def ballDeriv (k n : ℕ) (f : 𝓢(Space, ℝ)) (y : Space) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => Space) ℝ :=
  if ‖y‖ < 1 then ‖ballMap y‖ ^ k • iteratedFDeriv ℝ n f (ballMap y) else 0

private theorem norm_ballDeriv_boundary_bound
    (k n : ℕ) (f : 𝓢(Space, ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hdecay : ∀ x : Space,
      ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ n f x‖ ≤ C)
    {y : Space} (hy : (1 / 2 : ℝ) ≤ ‖y‖) :
    ‖ballDeriv k n f y‖ ≤ 2 * C * max (1 - ‖y‖) 0 := by
  by_cases h : ‖y‖ < 1
  · let b : ℝ := ‖ballMap y‖ ^ k * ‖iteratedFDeriv ℝ n f (ballMap y)‖
    have hb : 0 ≤ b := by
      dsimp [b]
      positivity
    have hbd : ‖ballMap y‖ * b ≤ C := by
      have hd := hdecay (ballMap y)
      rw [pow_succ] at hd
      dsimp [b]
      nlinarith only [hd]
    have hm : ‖ballMap y‖ * (1 - ‖y‖) = ‖y‖ := by
      rw [norm_ballMap h, div_mul_cancel₀ _ (sub_pos.mpr h).ne']
    have hbdy : ‖y‖ * b ≤ C * (1 - ‖y‖) := by
      calc
        ‖y‖ * b = (‖ballMap y‖ * (1 - ‖y‖)) * b := by rw [hm]
        _ = (‖ballMap y‖ * b) * (1 - ‖y‖) := by ring
        _ ≤ C * (1 - ‖y‖) :=
          mul_le_mul_of_nonneg_right hbd (sub_pos.mpr h).le
    have hhalf : (1 / 2 : ℝ) * b ≤ ‖y‖ * b :=
      mul_le_mul_of_nonneg_right hy hb
    have hbsmall : b ≤ 2 * C * (1 - ‖y‖) := by
      nlinarith only [hhalf, hbdy]
    simpa only [ballDeriv, if_pos h, norm_smul, norm_pow, norm_norm,
      max_eq_left (sub_pos.mpr h).le, b] using hbsmall
  · simp only [ballDeriv, if_neg h, norm_zero]
    positivity

theorem continuous_ballDeriv (k n : ℕ) (f : 𝓢(Space, ℝ)) :
    Continuous (ballDeriv k n f) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  by_cases hy₀ : ‖y₀‖ < 1
  · have hmap : ContinuousAt ballMap y₀ := by
      unfold ballMap
      exact
        ((continuousAt_const.sub continuous_norm.continuousAt).inv₀
          (sub_pos.mpr hy₀).ne').smul continuousAt_id
    have hd : Continuous (iteratedFDeriv ℝ n f) :=
      (f.smooth n).continuous_iteratedFDeriv'
    have hc : ContinuousAt
        (fun y : Space =>
          ‖ballMap y‖ ^ k • iteratedFDeriv ℝ n f (ballMap y)) y₀ :=
      (hmap.norm.pow k).smul (hd.continuousAt.comp hmap)
    have heq :
        (fun y : Space =>
          ‖ballMap y‖ ^ k • iteratedFDeriv ℝ n f (ballMap y)) =ᶠ[𝓝 y₀]
          ballDeriv k n f := by
      filter_upwards
        [(isOpen_lt continuous_norm continuous_const).mem_nhds hy₀] with y hy
      simp only [ballDeriv, if_pos hy]
    first
    | exact hc.congr_of_eventuallyEq heq
    | exact hc.congr_of_eventuallyEq heq.symm
    | exact heq.continuousAt_iff.mp hc
    | exact hc.congr heq
  · obtain ⟨C, hC, hdecay⟩ := f.decay (k + 1) n
    have hy₀' : 1 ≤ ‖y₀‖ := le_of_not_gt hy₀
    have hhalf : (1 / 2 : ℝ) < ‖y₀‖ := by linarith
    have hbound :
        ∀ᶠ y : Space in 𝓝 y₀,
          ‖ballDeriv k n f y‖ ≤ 2 * C * max (1 - ‖y‖) 0 := by
      filter_upwards
        [(isOpen_lt continuous_const continuous_norm).mem_nhds hhalf] with y hy
      exact norm_ballDeriv_boundary_bound k n f C hC.le hdecay hy.le
    have hmax : max (1 - ‖y₀‖) 0 = 0 := by
      apply max_eq_right
      linarith
    have hlim :
        Tendsto (fun y : Space => 2 * C * max (1 - ‖y‖) 0)
          (𝓝 y₀) (𝓝 0) := by
      have hc : Continuous (fun y : Space => 2 * C * max (1 - ‖y‖) 0) :=
        continuous_const.mul
          ((continuous_const.sub continuous_norm).max continuous_const)
      simpa only [hmax, mul_zero] using hc.tendsto y₀
    have hvalue : ballDeriv k n f y₀ = 0 := by
      simp only [ballDeriv, if_neg hy₀]
    change Tendsto (ballDeriv k n f) (𝓝 y₀) (𝓝 (ballDeriv k n f y₀))
    rw [hvalue]
    exact squeeze_zero_norm' hbound hlim

theorem ballDeriv_add (k n : ℕ) (f g : 𝓢(Space, ℝ)) (y : Space) :
    ballDeriv k n (f + g) y = ballDeriv k n f y + ballDeriv k n g y := by
  by_cases hy : ‖y‖ < 1
  · simp only [ballDeriv, if_pos hy]
    have hd :
        iteratedFDeriv ℝ n (fun x : Space => f x + g x) (ballMap y) =
          iteratedFDeriv ℝ n f (ballMap y) +
            iteratedFDeriv ℝ n g (ballMap y) := by
      exact iteratedFDeriv_add_apply (f.smooth n).contDiffAt (g.smooth n).contDiffAt
    change
      ‖ballMap y‖ ^ k •
          iteratedFDeriv ℝ n (fun x : Space => f x + g x) (ballMap y) =
        ‖ballMap y‖ ^ k • iteratedFDeriv ℝ n f (ballMap y) +
          ‖ballMap y‖ ^ k • iteratedFDeriv ℝ n g (ballMap y)
    rw [hd, smul_add]
  · simp [ballDeriv, hy]

theorem ballDeriv_smul (k n : ℕ) (c : ℝ) (f : 𝓢(Space, ℝ)) (y : Space) :
    ballDeriv k n (c • f) y = c • ballDeriv k n f y := by
  by_cases hy : ‖y‖ < 1
  · simp only [ballDeriv, if_pos hy]
    change
      ‖ballMap y‖ ^ k •
          iteratedFDeriv ℝ n (c • (f : Space → ℝ)) (ballMap y) =
        c • (‖ballMap y‖ ^ k • iteratedFDeriv ℝ n f (ballMap y))
    rw [iteratedFDeriv_const_smul_apply (f.smooth n).contDiffAt]
    exact smul_comm _ _ _
  · simp [ballDeriv, hy]

/-- The same as a linear map into the continuous functions on the closed ball. -/
noncomputable def ballDerivMap (k n : ℕ) : 𝓢(Space, ℝ) →ₗ[ℝ]
    C(Metric.closedBall (0 : Space) 1, ContinuousMultilinearMap ℝ (fun _ : Fin n => Space) ℝ) where
  toFun f := ⟨fun y => ballDeriv k n f y, (continuous_ballDeriv k n f).comp continuous_subtype_val⟩
  map_add' f g := ContinuousMap.ext fun y => ballDeriv_add k n f g y
  map_smul' c f := ContinuousMap.ext fun y => ballDeriv_smul k n c f y

theorem norm_ballDerivMap (k n : ℕ) (f : 𝓢(Space, ℝ)) :
    ‖ballDerivMap k n f‖ = SchwartzMap.seminorm ℝ k n f := by
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ (apply_nonneg _ _)).2 ?_
    intro y
    change ‖ballDeriv k n f (y : Space)‖ ≤ SchwartzMap.seminorm ℝ k n f
    by_cases hy : ‖(y : Space)‖ < 1
    · simpa only [ballDeriv, if_pos hy, norm_smul, norm_pow, norm_norm] using
        (SchwartzMap.le_seminorm ℝ k n f (ballMap y))
    · simpa only [ballDeriv, if_neg hy, norm_zero] using
        (apply_nonneg (SchwartzMap.seminorm ℝ k n) f)
  · refine SchwartzMap.seminorm_le_bound ℝ k n f
      (norm_nonneg (ballDerivMap k n f)) ?_
    intro x
    obtain ⟨y, hy, hxy⟩ := exists_ballMap_eq x
    let y' : Metric.closedBall (0 : Space) 1 :=
      ⟨y, by
        change dist y 0 ≤ 1
        simpa only [dist_zero_right] using hy.le⟩
    have hb : ‖(ballDerivMap k n f) y'‖ ≤ ‖ballDerivMap k n f‖ :=
      ContinuousMap.norm_coe_le_norm _ _
    change ‖ballDeriv k n f y‖ ≤ ‖ballDerivMap k n f‖ at hb
    simpa only [ballDeriv, if_pos hy, hxy, norm_smul, norm_pow, norm_norm] using hb

private theorem tendsto_ballContinuousMap_iff
    (n : ℕ) {α : Type}
    (u : α →
      C(Metric.closedBall (0 : Space) 1,
        ContinuousMultilinearMap ℝ (fun _ : Fin n => Space) ℝ))
    (l : Filter α)
    (f : C(Metric.closedBall (0 : Space) 1,
      ContinuousMultilinearMap ℝ (fun _ : Fin n => Space) ℝ)) :
    Tendsto u l (𝓝 f) ↔
      ∀ ε > 0, ∀ᶠ a in l, ‖u a - f‖ < ε := by
  let K := Metric.closedBall (0 : Space) 1
  let E := ContinuousMultilinearMap ℝ (fun _ : Fin n => Space) ℝ
  let e := ContinuousMap.equivBoundedOfCompact K E
  have he : Topology.IsInducing (e : C(K, E) → BoundedContinuousFunction K E) :=
    (ContinuousMap.isUniformInducing_equivBoundedOfCompact K E).isInducing
  have hnorm (g h : C(K, E)) : ‖e g - e h‖ = ‖g - h‖ := by
    first
    | rfl
    | apply le_antisymm
      · first
        | refine (BoundedContinuousFunction.norm_le _ (norm_nonneg _)).2 ?_
        | refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 ?_
        intro x
        change ‖g x - h x‖ ≤ ‖g - h‖
        exact ContinuousMap.norm_coe_le_norm (g - h) x
      · refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 ?_
        intro x
        change ‖g x - h x‖ ≤ ‖e g - e h‖
        exact BoundedContinuousFunction.norm_coe_le_norm (e g - e h) x
  have hdist (g h : C(K, E)) : dist (e g) (e h) = ‖g - h‖ := by
    calc
      dist (e g) (e h) = ‖e g - e h‖ := dist_eq_norm (e g) (e h)
      _ = ‖g - h‖ := hnorm g h
  have ht :
      Tendsto u l (𝓝 f) ↔
        Tendsto (fun a => e (u a)) l (𝓝 (e f)) := by
    first
    | exact he.tendsto_nhds_iff
    | change Tendsto u l (𝓝 f) ↔ Tendsto (e ∘ u) l (𝓝 (e f))
      rw [(isInducing_iff_nhds.mp he) f]
      exact Filter.tendsto_comap_iff
  rw [ht]
  constructor
  · intro hu ε hε
    filter_upwards [Metric.tendsto_nhds.mp hu ε hε] with a ha
    exact lt_of_eq_of_lt (hdist (u a) f).symm ha
  · intro hu
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hu ε hε] with a ha
    exact lt_of_eq_of_lt (hdist (u a) f) ha

/-- The Schwartz space of `ℝ³` is second countable. -/
theorem secondCountable_schwartz : SecondCountableTopology 𝓢(Space, ℝ) := by
  letI : ∀ n : ℕ, FiniteDimensional ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin n => Space) ℝ) := fun n =>
    FiniteDimensional.of_injective
      (ContinuousMultilinearMap.toMultilinearMapLinear :
        ContinuousMultilinearMap ℝ (fun _ : Fin n => Space) ℝ →ₗ[ℝ]
          MultilinearMap ℝ (fun _ : Fin n => Space) ℝ)
      ContinuousMultilinearMap.toMultilinearMap_injective
  let Φ : 𝓢(Space, ℝ) →
      ((p : ℕ × ℕ) →
        C(Metric.closedBall (0 : Space) 1,
          ContinuousMultilinearMap ℝ (fun _ : Fin p.2 => Space) ℝ)) :=
    fun f p => ballDerivMap p.1 p.2 f
  have hnorm (f g : 𝓢(Space, ℝ)) (p : ℕ × ℕ) :
      ‖Φ f p - Φ g p‖ =
        schwartzSeminormFamily ℝ Space ℝ p (f - g) := by
    change ‖ballDerivMap p.1 p.2 f - ballDerivMap p.1 p.2 g‖ =
      SchwartzMap.seminorm ℝ p.1 p.2 (f - g)
    rw [← map_sub, norm_ballDerivMap]
  have hconv {α : Type} (u : α → 𝓢(Space, ℝ)) (l : Filter α)
      (f : 𝓢(Space, ℝ)) :
      Tendsto u l (𝓝 f) ↔ Tendsto (fun a => Φ (u a)) l (𝓝 (Φ f)) := by
    constructor
    · intro hu
      apply tendsto_pi_nhds.mpr
      intro p
      apply (tendsto_ballContinuousMap_iff p.2
        (fun a => Φ (u a) p) l (Φ f p)).mpr
      intro ε hε
      have he :=
        ((schwartz_withSeminorms ℝ Space ℝ).tendsto_nhds u f).mp hu p ε hε
      simpa only [hnorm] using he
    · intro hu
      apply ((schwartz_withSeminorms ℝ Space ℝ).tendsto_nhds u f).mpr
      intro p ε hε
      have he :=
        (tendsto_ballContinuousMap_iff p.2
          (fun a => Φ (u a) p) l (Φ f p)).mp
          ((tendsto_pi_nhds.mp hu) p) ε hε
      simpa only [hnorm] using he
  have hΦ : Topology.IsInducing Φ := by
    apply isInducing_iff_nhds.mpr
    intro f
    apply le_antisymm
    · have h : Tendsto Φ (𝓝 f) (𝓝 (Φ f)) :=
        (hconv (fun g => g) (𝓝 f) f).mp tendsto_id
      exact h.le_comap
    · have h : Tendsto (fun g : 𝓢(Space, ℝ) => g)
          (Filter.comap Φ (𝓝 (Φ f))) (𝓝 f) :=
        (hconv (fun g => g) (Filter.comap Φ (𝓝 (Φ f))) f).mpr tendsto_comap
      intro s hs
      exact h hs
  exact hΦ.secondCountableTopology

end IsingMag
