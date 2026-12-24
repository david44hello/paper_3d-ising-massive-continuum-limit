-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.FilterMove

/-!
# The first even energy is primary

A translation of a product inside the unit ball is composed of two moves along segments that avoid the
origin.  For this the tests are cut into pieces: among finitely many detours, whose points meet only at
their ends, every piece can be chosen to block at most one.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

namespace OverlapFilter

/-! ### The detours -/

/-- The height function of a detour. -/
noncomputable def tent (α : ℝ) : ℝ := min α (1 - α)

theorem continuous_tent : Continuous tent := continuous_id.min (continuous_const.sub continuous_id)

theorem tent_nonneg {α : ℝ} (h : α ∈ Icc (0 : ℝ) 1) : 0 ≤ tent α :=
  le_min h.1 (by linarith [h.2])

theorem tent_le {α : ℝ} (h : α ∈ Icc (0 : ℝ) 1) : tent α ≤ 1 :=
  (min_le_left _ _).trans h.2

/-- The point with parameter `α` of the detour of height `μ` over the segment from `0` to `a`. -/
noncomputable def detour (a e : Space) (μ α : ℝ) : Space := α • a + (μ * tent α) • e

theorem continuous_detour (a e : Space) (μ : ℝ) : Continuous (detour a e μ) :=
  (continuous_id.smul continuous_const).add
    ((continuous_const.mul continuous_tent).smul continuous_const)

/-- Different detours meet only at their ends. -/
theorem detour_inter {a e : Space} (hind : LinearIndependent ℝ ![a, e]) {μ μ' α α' : ℝ} (hμ : μ ≠ μ')
    (hα : α ∈ Icc (0 : ℝ) 1) (h : detour a e μ α = detour a e μ' α') : α = 0 ∨ α = 1 := by
  have h1 : (α - α') • a + (μ * tent α - μ' * tent α') • e = 0 := by
    have h2 : detour a e μ α - detour a e μ' α' = 0 := sub_eq_zero.mpr h
    unfold detour at h2
    rw [sub_smul, sub_smul, ← h2]
    abel
  obtain ⟨h3, h4⟩ := LinearIndependent.pair_iff.mp hind _ _ h1
  have h5 : α = α' := by linarith
  rw [← h5] at h4
  have h6 : (μ - μ') * tent α = 0 := by linarith
  have h7 : tent α = 0 := (mul_eq_zero.mp h6).resolve_left (sub_ne_zero.mpr hμ)
  unfold tent at h7
  rcases min_choice α (1 - α) with h8 | h8
  · left; linarith
  · right; linarith

/-- A vector independent of `a`, as short as needed. -/
theorem exists_independent {a : Space} (ha : a ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ e : Space, LinearIndependent ℝ ![a, e] ∧ ‖e‖ ≤ ρ := by
  have h1 : Submodule.span ℝ {a} ≠ ⊤ := fun h => by
    have h2 := finrank_span_singleton (K := ℝ) ha
    rw [h, finrank_top, finrank_euclideanSpace_fin] at h2
    norm_num at h2
  obtain ⟨u, hu⟩ : ∃ u : Space, u ∉ Submodule.span ℝ {a} := by
    by_contra h
    push_neg at h
    exact h1 (Submodule.eq_top_iff'.mpr h)
  have hu0 : u ≠ 0 := fun h => hu (h ▸ Submodule.zero_mem _)
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hc : ρ * ‖u‖⁻¹ ≠ 0 := by positivity
  refine ⟨(ρ * ‖u‖⁻¹) • u, ?_, ?_⟩
  · refine LinearIndependent.pair_iff.mpr fun s t h => ?_
    have ht : t = 0 := by
      by_contra ht
      refine hu ?_
      have h3 : u = (-(t * (ρ * ‖u‖⁻¹))⁻¹ * s) • a := by
        have h4 : (t * (ρ * ‖u‖⁻¹)) • u = -(s • a) := by
          rw [mul_smul]
          exact eq_neg_of_add_eq_zero_right h
        have h5 : t * (ρ * ‖u‖⁻¹) ≠ 0 := mul_ne_zero ht hc
        rw [neg_mul, neg_smul, mul_smul, ← smul_neg, ← h4, smul_smul, inv_mul_cancel₀ h5, one_smul]
      rw [h3]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)
    refine ⟨?_, ht⟩
    rw [ht, zero_smul, add_zero] at h
    exact (smul_eq_zero.mp h).resolve_right ha
  · rw [norm_smul, norm_mul, norm_inv, norm_norm, Real.norm_of_nonneg hρ.le, mul_assoc,
      inv_mul_cancel₀ hun.ne', mul_one]

/-! ### The moves -/

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

theorem moveTest_moveTest (a b : Space) (f : 𝓢(Space, ℝ)) :
    moveTest a (moveTest b f) = moveTest (a + b) f :=
  SchwartzMap.ext fun x => by
    rw [moveTest_apply, moveTest_apply, moveTest_apply, sub_sub]

/-- A move along a detour that stays in the punctured ball. -/
theorem move_detour (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) {v : H} (hv : HasEnergy Δ vec E v)
    (he : IsSpinEven vec v) (a e : Space) (μ : ℝ) {k : ℕ} {f : Fin k → 𝓢(Space, ℝ)}
    (hf : ∀ i, BallTest (f i))
    (hpath : ∀ α ∈ Icc (0 : ℝ) 1, ∀ i, ∀ x ∈ tsupport (f i : Space → ℝ),
      x + detour a e μ α ∈ puncturedBall) :
    ⟪v, vec k fun i => moveTest a (f i)⟫_ℝ = ⟪v, vec k f⟫_ℝ := by
  set c := detour a e μ (1 / 2) with hc
  have hc' : c = (1 / 2 : ℝ) • a + (μ * (1 / 2)) • e := by
    rw [hc]
    unfold detour tent
    norm_num
  have h1 : ⟪v, vec k fun i => moveTest c (f i)⟫_ℝ = ⟪v, vec k f⟫_ℝ := by
    refine move_straight hS hv he c hf fun t ht i x hx => ?_
    have h2 := hpath (t / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩ i x hx
    have h3 : detour a e μ (t / 2) = t • c := by
      rw [hc']
      unfold detour tent
      rw [min_eq_left (by linarith [ht.2]), smul_add, smul_smul, smul_smul]
      congr 2 <;> ring
    rwa [h3] at h2
  have hball (i : Fin k) : BallTest (moveTest c (f i)) := by
    refine ⟨?_, fun x hx => ?_⟩
    · refine ((show IsCompact (tsupport (f i : Space → ℝ)) from (hf i).1).image
        (continuous_id.add continuous_const : Continuous fun x : Space => x + c)).of_isClosed_subset
        isClosed_closure fun x hx => ⟨x - c, tsupport_moveTest _ _ hx, by simp⟩
    · have h2 := hpath (1 / 2) ⟨by norm_num, by norm_num⟩ i _ (tsupport_moveTest _ _ hx)
      rwa [← hc, sub_add_cancel] at h2
  have h2 : ⟪v, vec k fun i => moveTest (a - c) (moveTest c (f i))⟫_ℝ
      = ⟪v, vec k fun i => moveTest c (f i)⟫_ℝ := by
    refine move_straight hS hv he (a - c) hball fun t ht i x hx => ?_
    have h2 := hpath ((1 + t) / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩ i _
      (tsupport_moveTest _ _ hx)
    have h3 : detour a e μ ((1 + t) / 2) = c + t • (a - c) := by
      rw [hc']
      unfold detour tent
      rw [min_eq_right (by linarith [ht.1])]
      module
    rw [h3] at h2
    have h4 : x - c + (c + t • (a - c)) = x + t • (a - c) := by abel
    rwa [h4] at h2
  rw [← h1, ← h2]
  simp only [moveTest_moveTest, sub_add_cancel]

/-- The pairing with the first even energy is invariant under translations inside the unit ball. -/
theorem primary_of_first (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) {v : H} (hv : HasEnergy Δ vec E v)
    (he : IsSpinEven vec v) : IsPrimary vec v := by
  classical
  intro a k f f' hf hf' hff'
  have hmove (i : Fin k) : f' i = moveTest a (f i) := SchwartzMap.ext fun x => hff' i x
  by_cases ha : a = 0
  · have h1 : f' = f := by
      funext i
      refine SchwartzMap.ext fun x => ?_
      rw [hff', ha, sub_zero]
    rw [h1]
  have hsupp (i : Fin k) {x : Space} (hx : x ∈ tsupport (f i : Space → ℝ)) :
      x ∈ puncturedBall ∧ x + a ∈ puncturedBall := by
    refine ⟨(hf i).2 hx, (hf' i).2 ?_⟩
    rw [hmove]
    have hcl : IsClosed {x : Space | x + a ∈ tsupport (moveTest a (f i) : Space → ℝ)} :=
      isClosed_closure.preimage (continuous_id.add continuous_const)
    have hsub : Function.support (f i : Space → ℝ)
        ⊆ {x : Space | x + a ∈ tsupport (moveTest a (f i) : Space → ℝ)} := fun y hy => by
      refine subset_closure ?_
      change moveTest a (f i) (y + a) ≠ 0
      rw [moveTest_apply, add_sub_cancel_right]
      exact hy
    exact closure_minimal hsub hcl hx
  -- the segment stays away from the sphere
  let L : Set Space := ⋃ i, (fun p : Space × ℝ => p.1 + p.2 • a) ''
    (tsupport (f i : Space → ℝ) ×ˢ Icc (0 : ℝ) 1)
  have hL : IsCompact L := isCompact_iUnion fun i =>
    ((show IsCompact (tsupport (f i : Space → ℝ)) from (hf i).1).prod isCompact_Icc).image
      (by fun_prop)
  have hLb : L ⊆ Metric.ball 0 1 := by
    refine iUnion_subset fun i => ?_
    rintro _ ⟨p, hp, rfl⟩
    have h1 := hsupp i hp.1
    have h2 : p.1 + p.2 • a = (1 - p.2) • p.1 + p.2 • (p.1 + a) := by module
    change p.1 + p.2 • a ∈ _
    rw [h2]
    exact (convex_ball (0 : Space) 1) (mem_ball_zero_iff.mpr h1.1.2) (mem_ball_zero_iff.mpr h1.2.2)
      (by linarith [hp.2.2]) hp.2.1 (by ring)
  obtain ⟨ρ, hρ, hρL⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ L, ‖x‖ + ρ < 1 := by
    by_cases hne : L.Nonempty
    · obtain ⟨x, hx, hmax⟩ := hL.exists_isMaxOn hne continuous_norm.continuousOn
      have h1 := mem_ball_zero_iff.mp (hLb hx)
      refine ⟨(1 - ‖x‖) / 2, by linarith, fun y hy => ?_⟩
      have h2 : ‖y‖ ≤ ‖x‖ := hmax hy
      linarith
    · exact ⟨1, one_pos, fun x hx => (hne ⟨x, hx⟩).elim⟩
  obtain ⟨e, hind, hen⟩ := exists_independent ha hρ
  -- the detours
  let μ : Fin (k + 1) → ℝ := fun j => ((j : ℝ) + 1) / (k + 1)
  have hμinj {i j : Fin (k + 1)} (h : i ≠ j) : μ i ≠ μ j := fun h1 => h (by
    have h2 : (0 : ℝ) < k + 1 := by positivity
    have h3 : ((i : ℝ) + 1) = (j : ℝ) + 1 := by
      have h4 := congrArg (fun x => x * ((k : ℝ) + 1)) h1
      simpa only [μ, div_mul_cancel₀ _ h2.ne'] using h4
    exact Fin.ext (by exact_mod_cast add_right_cancel h3))
  have hμ1 (j : Fin (k + 1)) : 0 ≤ μ j ∧ μ j ≤ 1 := by
    refine ⟨by positivity, ?_⟩
    have h1 : ((j : ℕ) : ℝ) + 1 ≤ k + 1 := by exact_mod_cast j.2
    exact (div_le_one (by positivity)).mpr h1
  let Bad : Fin (k + 1) → Set Space := fun j => (fun α => -detour a e (μ j) α) '' Icc (0 : ℝ) 1
  have hBad (j) : IsClosed (Bad j) :=
    (isCompact_Icc.image (continuous_detour a e (μ j)).neg).isClosed
  let O : Fin (k + 1) → Set Space := fun j => ⋂ i, ⋂ (_ : i ≠ j), (Bad i)ᶜ
  have hO (j) : IsOpen (O j) :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => (hBad i).isOpen_compl
  have hcover (l : Fin k) : tsupport (f l : Space → ℝ) ⊆ ⋃ j, O j := by
    intro x hx
    have h1 := hsupp l hx
    by_cases h2 : ∃ j, x ∈ Bad j
    · obtain ⟨j, α, hα, hαx⟩ := h2
      refine mem_iUnion.mpr ⟨j, mem_iInter.mpr fun i => mem_iInter.mpr fun hij => ?_⟩
      rintro ⟨β, hβ, hβx⟩
      have h3 : detour a e (μ j) α = detour a e (μ i) β := neg_injective (hαx.trans hβx.symm)
      have hαx' : -detour a e (μ j) α = x := hαx
      rcases detour_inter hind (hμinj hij.symm) hα h3 with h4 | h4
      · refine h1.1.1 ?_
        rw [← hαx', h4]
        simp [detour, tent]
      · refine h1.2.1 ?_
        rw [← hαx', h4]
        simp [detour, tent]
    · push_neg at h2
      exact mem_iUnion.mpr ⟨0, mem_iInter.mpr fun i => mem_iInter.mpr fun _ => h2 i⟩
  choose g hgsum hg using fun l => exists_partition (f l) (hf l).1 hO (hcover l)
  have hgball (l j) : BallTest (g l j) := ⟨(hg l j).1, (hg l j).2.1.trans (hf l).2⟩
  have hgball' (l j) : BallTest (moveTest a (g l j)) := by
    refine ⟨?_, fun x hx => ?_⟩
    · refine ((show IsCompact (tsupport (g l j : Space → ℝ)) from (hg l j).1).image
        (continuous_id.add continuous_const : Continuous fun x : Space => x + a)).of_isClosed_subset
        isClosed_closure fun x hx => ⟨x - a, tsupport_moveTest _ _ hx, by simp⟩
    · have h1 := (hsupp l ((hg l j).2.1 (tsupport_moveTest _ _ hx))).2
      rwa [sub_add_cancel] at h1
  have hexp (F : Fin k → 𝓢(Space, ℝ)) (G : Fin k → Fin (k + 1) → 𝓢(Space, ℝ))
      (hF : ∀ l, BallTest (F l)) (hG : ∀ l j, BallTest (G l j)) (h : ∀ l, F l = ∑ j, G l j) :
      vec k F = ∑ σ : Fin k → Fin (k + 1), vec k fun l => G l (σ l) := by
    have h1 := vec_combination hS (Finset.univ : Finset (Fin k → Fin (k + 1))) (fun _ => 1)
      (F := fun σ l => G l (σ l)) (f := F) (fun σ l => hG _ _) hF fun ω => by
        simp only [h, map_sum, one_mul]
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    simpa only [one_smul] using h1
  have h1 := hexp f g hf hgball fun l => SchwartzMap.ext fun x => by
    rw [hgsum, SchwartzMap.sum_apply]
  have h2 := hexp f' (fun l j => moveTest a (g l j)) hf' hgball' fun l =>
    SchwartzMap.ext fun x => by
      rw [hff', hgsum, SchwartzMap.sum_apply]
      rfl
  rw [h1, h2, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  obtain ⟨i, hi⟩ : ∃ i, ∀ l, σ l ≠ i := by
    by_contra h
    push_neg at h
    have h3 := Fintype.card_le_of_surjective σ h
    simp only [Fintype.card_fin] at h3
    omega
  refine move_detour hS hv he a e (μ i) (fun l => hgball l (σ l)) fun α hα l x hx => ⟨?_, ?_⟩
  · intro h3
    have h4 := (hg l (σ l)).2.2 hx
    refine mem_iInter.mp (mem_iInter.mp h4 i) (hi l).symm ⟨α, hα, ?_⟩
    exact (eq_neg_of_add_eq_zero_left h3).symm
  · have h3 : x + α • a ∈ L := mem_iUnion.mpr ⟨l, (x, α), ⟨(hg l (σ l)).2.1 hx, hα⟩, rfl⟩
    have h4 := hρL _ h3
    have h5 : ‖(μ i * tent α) • e‖ ≤ ρ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hμ1 i).1 (tent_nonneg hα))]
      have h6 : μ i * tent α ≤ 1 := mul_le_one₀ (hμ1 i).2 (tent_nonneg hα) (tent_le hα)
      calc μ i * tent α * ‖e‖ ≤ 1 * ‖e‖ := mul_le_mul_of_nonneg_right h6 (norm_nonneg e)
        _ ≤ ρ := by rw [one_mul]; exact hen
    have h7 : x + detour a e (μ i) α = (x + α • a) + (μ i * tent α) • e := by
      unfold detour; abel
    rw [h7]
    exact (norm_add_le _ _).trans_lt (by linarith)

end OverlapFilter

/-- All even vectors of the first even energy are primary. -/
theorem first_energy_primary : FirstEnergyPrimary := by
  intro Δ E H _ _ _ vec Ψ Ψ₂ Q hS v hv he
  exact OverlapFilter.primary_of_first hS hv he

end IsingMag
