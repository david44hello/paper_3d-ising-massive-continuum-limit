-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.FilterSpectral
public import IsingMag.Radial.NoSecondVector

/-!
# Contraction to the origin, and vectors that see only the vacuum

* `tendsto_scaleOp_vacuum`: the dilations `S_s x` tend to the vacuum component of `x` for `s → 0`.
* `tendsto_scaleOp_first`: for an even `x` without vacuum component `s^(-E) S_s x` tends to the component of `x`
  on the vector of the first even energy, if this energy is simple.
* `translated_vectors_zero`: vectors `g a`, `|a| ≤ 1/2`, that describe one functional about the points `a`, and
  that are orthogonal under overlaps to an invariant vector, vanish if they are orthogonal to the vacuum.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

namespace RadialSetup

/-- The even part of a vector with an energy. -/
theorem even_part (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {l : ℝ} {x : H} (hx : HasEnergy Δ vec l x) :
    ∃ y : H, HasEnergy Δ vec l y ∧ IsSpinEven vec y ∧ ∀ u : H, h.flipOp u = u → ⟪x, u⟫_ℝ = ⟪y, u⟫_ℝ := by
  refine ⟨(1 / 2 : ℝ) • (x + h.flipOp x), h.energy_of_scaleOp fun s hs hs1 => ?_, h.spinEven_iff.mpr ?_,
    fun u hu => ?_⟩
  · rw [map_smul, map_add, ← h.flipOp_scaleOp hs hs1, h.scaleOp_of_energy hx hs hs1, map_smul, ← smul_add,
      smul_comm]
  · rw [map_smul, map_add, h.flipOp_flipOp, add_comm]
  · have h1 : ⟪h.flipOp x, u⟫_ℝ = ⟪x, u⟫_ℝ := by rw [h.flipOp_symm, hu]
    rw [real_inner_smul_left, inner_add_left, h1]
    ring

theorem vacuum_ne_zero (h : RadialSetup Δ E vec Ψ Ψ₂ Q) : ⟪Ψ 1, Ψ 1⟫_ℝ = 1 := by
  rw [inner_realization h.maps h.one InRegion.one InRegion.one, map_one, one_mul, fieldMean]
  simp [point_fieldEval_one]

/-- A vector of energy zero is a multiple of the vacuum. -/
theorem energy_zero (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {x : H} (hx : HasEnergy Δ vec 0 x) :
    ∃ a : ℝ, x = a • Ψ 1 := by
  have hΔ := h.delta_pos
  have hodd : x - h.flipOp x = 0 := by
    by_contra hne
    have h1 : HasEnergy Δ vec 0 (x - h.flipOp x) := h.energy_of_scaleOp fun s hs hs1 => by
      rw [map_sub, ← h.flipOp_scaleOp hs hs1, h.scaleOp_of_energy hx hs hs1, map_smul, ← smul_sub]
    have h2 : IsSpinOdd vec (x - h.flipOp x) := h.spinOdd_iff.mpr (by
      rw [map_sub, h.flipOp_flipOp, neg_sub])
    obtain ⟨σ, c, hc, -, -, -, hall⟩ := h.first.odd
    rcases hall 0 _ hne h1 h2 with ⟨h3, -⟩ | h3 <;> linarith
  have heven : IsSpinEven vec x := h.spinEven_iff.mpr (sub_eq_zero.mp hodd).symm
  by_cases hx0 : x = 0
  · exact ⟨0, by rw [hx0, zero_smul]⟩
  rcases h.first.even 0 x hx0 hx heven with ⟨-, a, ha⟩ | h1
  · exact ⟨a, by rw [ha, h.vacuum_eq]⟩
  · linarith

theorem scaleOp_vacuum' (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    scaleOp Δ Ψ s (Ψ 1) = Ψ 1 := by
  rw [h.scaleOp_of_energy h.energy_vacuum hs hs1, Real.rpow_zero, one_smul]

/-- `S_s x` tends to the vacuum component of `x`. -/
theorem tendsto_scaleOp_vacuum (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (x : H) :
    Tendsto (fun s : ℝ => scaleOp Δ Ψ s x) (𝓝[>] 0) (𝓝 (⟪Ψ 1, x⟫_ℝ • Ψ 1)) := by
  obtain ⟨J, e, lam, h0, he, -⟩ := h.discrete
  have h1 := OverlapFilter.tendsto_scaled_zero e (S := fun s => scaleOp Δ Ψ s) (μ := lam) (E := 0)
    (u := x - ⟪Ψ 1, x⟫_ℝ • Ψ 1) (fun s hs hs1 j => h.scaleOp_of_energy (he j) hs hs1)
    (fun s hs hs1 => h.scaleOp_symm hs hs1) fun j hj => by
      have h2 : lam j = 0 := le_antisymm hj (h0 j)
      obtain ⟨a, ha⟩ := h.energy_zero (h2 ▸ he j)
      rw [ha, real_inner_smul_left, inner_sub_right, real_inner_smul_right, h.vacuum_ne_zero, mul_one, sub_self,
        mul_zero]
  have h2 := h1.add_const (⟪Ψ 1, x⟫_ℝ • Ψ 1)
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
  rw [Real.rpow_zero, inv_one, one_smul, map_sub, map_smul, h.scaleOp_vacuum' hs.1 hs.2.le, sub_add_cancel]

/-- The leading term of an even vector without vacuum component, if the first even energy is simple. -/
theorem tendsto_scaleOp_first (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {v : H} (hv : HasEnergy Δ vec E v) (hv0 : v ≠ 0)
    (hve : IsSpinEven vec v)
    (hsimple : ∀ w : H, HasEnergy Δ vec E w → IsSpinEven vec w → ∃ a : ℝ, w = a • v) {x : H}
    (hx : IsSpinEven vec x) (hxΩ : ⟪Ψ 1, x⟫_ℝ = 0) :
    Tendsto (fun s : ℝ => (s ^ E)⁻¹ • scaleOp Δ Ψ s x) (𝓝[>] 0) (𝓝 ((⟪v, x⟫_ℝ / ⟪v, v⟫_ℝ) • v)) := by
  obtain ⟨J, e, lam, h0, he, -⟩ := h.discrete
  have hE : 0 < E := h.least.1.1
  have hvv : ⟪v, v⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hv0
  set c := ⟪v, x⟫_ℝ / ⟪v, v⟫_ℝ with hc
  have hue : h.flipOp (x - c • v) = x - c • v := by
    rw [map_sub, map_smul, h.spinEven_iff.mp hx, h.spinEven_iff.mp hve]
  have h1 := OverlapFilter.tendsto_scaled_zero e (S := fun s => scaleOp Δ Ψ s) (μ := lam) (E := E)
    (u := x - c • v) (fun s hs hs1 j => h.scaleOp_of_energy (he j) hs hs1)
    (fun s hs hs1 => h.scaleOp_symm hs hs1) fun j hj => by
      obtain ⟨y, hy, hye, hyu⟩ := h.even_part (he j)
      rw [hyu _ hue]
      by_cases hy0 : y = 0
      · rw [hy0, inner_zero_left]
      rcases h.first.even _ y hy0 hy hye with ⟨-, a, ha⟩ | h2
      · rw [ha, h.vacuum_eq, real_inner_smul_left, inner_sub_right, real_inner_smul_right, hxΩ,
          h.inner_eq_zero_of_energy hE.ne h.energy_vacuum hv, mul_zero, sub_self, mul_zero]
      · have h3 : lam j ∈ evenEnergies Δ vec :=
          ⟨by linarith [h.delta_pos], y, hy0, hy, hye⟩
        have h4 : lam j = E := le_antisymm hj (h.least.2 h3)
        obtain ⟨a, ha⟩ := hsimple y (h4 ▸ hy) hye
        rw [ha, real_inner_smul_left, inner_sub_right, real_inner_smul_right, hc, div_mul_cancel₀ _ hvv, sub_self,
          mul_zero]
  have h2 := h1.add_const (c • v)
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
  have h3 : (s ^ E) ≠ 0 := (Real.rpow_pos_of_pos hs.1 E).ne'
  rw [map_sub, map_smul, h.scaleOp_of_energy hv hs.1 hs.2.le, smul_sub, smul_comm c, smul_smul (s ^ E)⁻¹,
    inv_mul_cancel₀ h3, one_smul, sub_add_cancel]

/-! ### Vectors about different points that describe one functional -/

variable {v : H} {C : ℝ} {g : Space → H}

/-- The vectors `g a` give the same values: `⟪g a, X⟫ = ⟪g 0, X + a⟫`. -/
def SameValues (Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H) (g : Space → H) : Prop :=
  ∀ a : Space, ‖a‖ ≤ 1 / 2 → ∀ (k : ℕ) (X : Fin k → Space), X ∈ pointSet k → (fun i => X i + a) ∈ pointSet k →
    ⟪g a, pointVector Ψ X⟫_ℝ = ⟪g 0, pointVector Ψ fun i => X i + a⟫_ℝ

theorem wronskian_last_two (h : RadialSetup Δ E vec Ψ Ψ₂ Q)
    (hve : IsSpinEven vec v) (hv : IsProperRotationInvariant vec v) (hC : HasPairCoupling Δ vec E v C)
    (hC0 : C ≠ 0) (hg : SameValues Ψ g) (horth : ∀ a, ‖a‖ ≤ 1 / 2 → OverlapOrthogonal Δ vec Ψ₂ Q v (g a)) {M : ℕ}
    {X : Fin (2 * M + 1 + 1) → Space} (hX : X ∈ pointSet (2 * M + 1 + 1)) (hXs : ∀ i, ‖X i‖ < 1 / 2)
    (m : Fin 3) : ⟪g 0, pointVector Ψ X⟫_ℝ * pairingDeriv Ψ (Ψ 1) X (addPoint 0 (axis m))
      = pairingDeriv Ψ (g 0) X (addPoint 0 (axis m)) * ⟪Ψ 1, pointVector Ψ X⟫_ℝ := by
  set a := X (Fin.natAdd (2 * M + 1) 0) with ha
  have ha2 : ‖a‖ ≤ 1 / 2 := (hXs _).le
  let Y₀ : Fin (2 * M + 1) → Space := fun j => X (Fin.castAdd 1 j) - a
  have hXeq : (fun i => addPoint Y₀ 0 i + a) = X := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [addPoint, Fin.append_left]
      exact sub_add_cancel _ _
    · rw [addPoint, Fin.append_right, zero_add, ha, Subsingleton.elim i 0]
  have hY₀ : Y₀ ∈ pointSet (2 * M + 1) := by
    refine ⟨fun i j hij => Fin.castAdd_injective _ _ (hX.1 (sub_left_injective hij)), fun j => ⟨?_, ?_⟩⟩
    · refine sub_ne_zero.mpr fun h0 => ?_
      have h1 := congrArg Fin.val (hX.1 h0)
      have h2 := j.2
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
      omega
    · refine (norm_sub_le _ _).trans_lt ?_
      linarith [hXs (Fin.castAdd 1 j), hXs (Fin.natAdd (2 * M + 1) 0)]
  have h1 := h.wronskian_two hve hv hC hC0 (horth a ha2) hY₀ (a := a) (fun Y h1 h2 => hg a ha2 _ Y h1 h2)
    (by rw [hXeq]; exact hX) m
  simp only [shiftedPairing, shiftedDeriv, zero_smul, hXeq] at h1
  exact h1

theorem wronskian_slot_two (h : RadialSetup Δ E vec Ψ Ψ₂ Q)
    (hve : IsSpinEven vec v) (hv : IsProperRotationInvariant vec v) (hC : HasPairCoupling Δ vec E v C)
    (hC0 : C ≠ 0) (hg : SameValues Ψ g) (horth : ∀ a, ‖a‖ ≤ 1 / 2 → OverlapOrthogonal Δ vec Ψ₂ Q v (g a)) {M : ℕ}
    {X : Fin (2 * M + 1 + 1) → Space} (hX : X ∈ pointSet (2 * M + 1 + 1)) (hXs : ∀ i, ‖X i‖ < 1 / 2)
    (i : Fin (2 * M + 1 + 1)) (m : Fin 3) :
    ⟪g 0, pointVector Ψ X⟫_ℝ * pairingDeriv Ψ (Ψ 1) X (Pi.single i (axis m))
      = pairingDeriv Ψ (g 0) X (Pi.single i (axis m)) * ⟪Ψ 1, pointVector Ψ X⟫_ℝ := by
  let last : Fin (2 * M + 1 + 1) := Fin.natAdd (2 * M + 1) (0 : Fin 1)
  let π : Equiv.Perm (Fin (2 * M + 1 + 1)) := Equiv.swap i last
  have hX' : (fun j => X (π j)) ∈ pointSet (2 * M + 1 + 1) :=
    ⟨hX.1.comp π.injective, fun j => hX.2 (π j)⟩
  have hdir : (fun j => (Pi.single i (axis m) : Fin (2 * M + 1 + 1) → Space) (π j))
      = addPoint 0 (axis m) := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [addPoint, Fin.append_left, Pi.zero_apply]
      refine Pi.single_eq_of_ne (fun h0 => ?_) _
      have h1 : Fin.castAdd 1 j = last := by
        have h2 := congrArg π h0
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at h2
      have h3 := congrArg Fin.val h1
      have h4 := j.2
      simp only [last, Fin.val_castAdd, Fin.val_natAdd] at h3
      omega
    · rw [addPoint, Fin.append_right, Subsingleton.elim j 0]
      have h1 : π (Fin.natAdd (2 * M + 1) (0 : Fin 1)) = i := Equiv.swap_apply_right i last
      rw [h1, Pi.single_eq_same]
  have h1 := h.wronskian_last_two hve hv hC hC0 hg horth hX' (fun j => hXs (π j)) m
  rw [h.pairingDeriv_perm (Ψ 1) π hX, h.pairingDeriv_perm (g 0) π hX, hdir,
    ← pointVector_perm h.inputs h.correlations h.maps h.one π hX]
  exact h1

/-- The identity `W ∂F = F ∂W` for the derivative along the list itself. -/
theorem wronskian_self_two (h : RadialSetup Δ E vec Ψ Ψ₂ Q)
    (hve : IsSpinEven vec v) (hv : IsProperRotationInvariant vec v) (hC : HasPairCoupling Δ vec E v C)
    (hC0 : C ≠ 0) (hg : SameValues Ψ g) (horth : ∀ a, ‖a‖ ≤ 1 / 2 → OverlapOrthogonal Δ vec Ψ₂ Q v (g a)) {M : ℕ}
    {X : Fin (2 * M + 1 + 1) → Space} (hX : X ∈ pointSet (2 * M + 1 + 1)) (hXs : ∀ i, ‖X i‖ < 1 / 2)
    (d : Fin (2 * M + 1 + 1) → Space) :
    ⟪g 0, pointVector Ψ X⟫_ℝ * pairingDeriv Ψ (Ψ 1) X d
      = pairingDeriv Ψ (g 0) X d * ⟪Ψ 1, pointVector Ψ X⟫_ℝ := by
  classical
  have hsum : d = ∑ i, ∑ m, (d i) m • (Pi.single i (axis m) : Fin (2 * M + 1 + 1) → Space) := by
    have h1 : ∀ i, ∑ m, (d i) m • (Pi.single i (axis m) : Fin (2 * M + 1 + 1) → Space)
        = Pi.single i (d i) := fun i => by
      conv_rhs => rw [← sum_smul_axis (d i)]
      have h2 := map_sum (LinearMap.single ℝ (fun _ : Fin (2 * M + 1 + 1) => Space) i)
        (fun m => (d i) m • axis m) Finset.univ
      simp only [map_smul] at h2
      exact h2.symm
    simp only [h1]
    exact (Finset.univ_sum_single d).symm
  have hexp : ∀ u : H, pairingDeriv Ψ u X d
      = ∑ i, ∑ m, (d i) m * pairingDeriv Ψ u X (Pi.single i (axis m)) := fun u => by
    conv_lhs => rw [hsum]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [hexp, hexp, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 := h.wronskian_slot_two hve hv hC hC0 hg horth hX hXs i m
  linear_combination (d i) m * h1

theorem smul_mem_pointSet {k : ℕ} {X : Fin k → Space} (hX : X ∈ pointSet k) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    s • X ∈ pointSet k := by
  refine ⟨fun i j hij => hX.1 (smul_right_injective Space hs.ne' hij), fun i => ⟨smul_ne_zero hs.ne' (hX.2 i).1, ?_⟩⟩
  change ‖s • X i‖ < 1
  rw [norm_smul, Real.norm_of_nonneg hs.le]
  have h1 := (hX.2 i).2
  nlinarith [norm_nonneg (X i)]

/-- The quotient of the two pairings does not change under dilations. -/
theorem quotient_dilation (h : RadialSetup Δ E vec Ψ Ψ₂ Q)
    (hve : IsSpinEven vec v) (hv : IsProperRotationInvariant vec v) (hC : HasPairCoupling Δ vec E v C)
    (hC0 : C ≠ 0) (hg : SameValues Ψ g) (horth : ∀ a, ‖a‖ ≤ 1 / 2 → OverlapOrthogonal Δ vec Ψ₂ Q v (g a)) {M : ℕ}
    {X : Fin (2 * M + 1 + 1) → Space} (hX : X ∈ pointSet (2 * M + 1 + 1)) (hXs : ∀ i, ‖X i‖ < 1 / 2) {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) :
    ⟪g 0, pointVector Ψ X⟫_ℝ * ⟪Ψ 1, pointVector Ψ (s • X)⟫_ℝ
      = ⟪g 0, pointVector Ψ (s • X)⟫_ℝ * ⟪Ψ 1, pointVector Ψ X⟫_ℝ := by
  have hpos : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < ⟪Ψ 1, pointVector Ψ (t • X)⟫_ℝ := fun t ht ht1 => by
    rw [h.inner_vacuum_pointVector (smul_mem_pointSet hX ht ht1)]
    exact h.pointCorr_even_pos (M + 1) _ (smul_mem_pointSet hX ht ht1)
  have hder : ∀ (u : H) (t : ℝ), 0 < t → t ≤ 1 → HasDerivAt (fun t : ℝ => ⟪u, pointVector Ψ (t • X)⟫_ℝ)
      (pairingDeriv Ψ u (t • X) X) t := fun u t ht ht1 => by
    have h1 : HasFDerivAt (fun Y : Fin (2 * M + 1 + 1) → Space => ⟪u, pointVector Ψ Y⟫_ℝ)
        (pairingDeriv Ψ u (t • X)) (t • X) :=
      ((contDiffAt_inner_pointVector h.inputs h.correlations h.maps h.one u
        (smul_mem_pointSet hX ht ht1)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => t • X) X t := by
      have h3 := (hasDerivAt_id t).smul_const X
      rwa [one_smul] at h3
    exact h1.comp_hasDerivAt t h2
  let q : ℝ → ℝ := fun t => ⟪g 0, pointVector Ψ (t • X)⟫_ℝ / ⟪Ψ 1, pointVector Ψ (t • X)⟫_ℝ
  have hq : ∀ t, 0 < t → t ≤ 1 → HasDerivAt q 0 t := fun t ht ht1 => by
    have h1 := (hder (g 0) t ht ht1).div (hder (Ψ 1) t ht ht1) (hpos t ht ht1).ne'
    have h2 := h.wronskian_self_two hve hv hC hC0 hg horth (smul_mem_pointSet hX ht ht1) (fun i => by
      change ‖t • X i‖ < 1 / 2
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      nlinarith [norm_nonneg (X i), hXs i]) X
    rwa [← h2, sub_self, zero_div] at h1
  have hconst : q 1 = q s := by
    refine constant_of_derivWithin_zero (f := q) (a := s) (b := 1)
      (fun t ht => (hq t (hs.trans_le ht.1) ht.2).differentiableAt.differentiableWithinAt) (fun t ht => ?_) 1
      ⟨hs1, le_rfl⟩
    exact (hq t (hs.trans_le ht.1) ht.2.le).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (ht.1.trans_lt ht.2) t ⟨ht.1, ht.2.le⟩)
  have h1 := hpos 1 one_pos le_rfl
  have h2 := hpos s hs hs1
  simp only [q] at hconst
  rw [div_eq_div_iff h1.ne' h2.ne', one_smul] at hconst
  exact hconst

/-- The vectors vanish. -/
theorem translated_vectors_zero (h : RadialSetup Δ E vec Ψ Ψ₂ Q)
    (hve : IsSpinEven vec v) (hv : IsProperRotationInvariant vec v) (hC : HasPairCoupling Δ vec E v C)
    (hC0 : C ≠ 0) (hg : SameValues Ψ g) (horth : ∀ a, ‖a‖ ≤ 1 / 2 → OverlapOrthogonal Δ vec Ψ₂ Q v (g a))
    (heven : IsSpinEven vec (g 0)) (hvac : ⟪g 0, Ψ 1⟫_ℝ = 0) : g 0 = 0 := by
  have hsmall : ∀ (M : ℕ) (X : Fin (2 * M + 1 + 1) → Space), X ∈ pointSet (2 * M + 1 + 1) →
      (∀ i, ‖X i‖ < 1 / 2) → ⟪g 0, pointVector Ψ X⟫_ℝ = 0 := by
    intro M X hX hXs
    have hF : 0 < ⟪Ψ 1, pointVector Ψ X⟫_ℝ := by
      rw [h.inner_vacuum_pointVector hX]
      exact h.pointCorr_even_pos (M + 1) X hX
    have hconst : ∀ s : ℝ, 0 < s → s ≤ 1 → ⟪g 0, scaleOp Δ Ψ s (pointVector Ψ X)⟫_ℝ
        = ⟪g 0, pointVector Ψ X⟫_ℝ := fun s hs hs1 => by
      have h1 := h.quotient_dilation hve hv hC hC0 hg horth hX hXs hs hs1
      have h2 := h.scaleOp_pointVector hs hs1 hX
      have h3 : ⟪Ψ 1, scaleOp Δ Ψ s (pointVector Ψ X)⟫_ℝ = ⟪Ψ 1, pointVector Ψ X⟫_ℝ := by
        rw [← h.scaleOp_symm hs hs1, h.scaleOp_vacuum' hs hs1]
      have h4 : (fun i => s • X i) = s • X := rfl
      rw [h2, real_inner_smul_right, h4] at h3 ⊢
      refine mul_right_cancel₀ hF.ne' ?_
      rw [mul_assoc, ← h1, ← h3]
      ring
    have h1 := (tendsto_const_nhds (x := g 0)).inner (𝕜 := ℝ) (h.tendsto_scaleOp_vacuum (pointVector Ψ X))
    rw [real_inner_smul_right, hvac, mul_zero] at h1
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    exact (hconst s hs.1 hs.2.le).symm
  have hhalf0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hS : scaleOp Δ Ψ (1 / 2) (g 0) = 0 := by
    refine ext_pointVector h.inputs h.correlations h.maps h.one fun k X hX => ?_
    rw [inner_zero_left, h.scaleOp_symm hhalf0 hhalf1, h.scaleOp_pointVector hhalf0 hhalf1 hX, real_inner_smul_right]
    refine mul_eq_zero_of_right _ ?_
    have hX2 := smul_mem_pointSet hX hhalf0 hhalf1
    rcases Nat.even_or_odd' k with ⟨M, rfl | rfl⟩
    · rcases M with _ | M
      · have h1 : pointVector Ψ (fun i => (1 / 2 : ℝ) • X i) = Ψ 1 := by
          have h2 := tendsto_pointBumps h.inputs h.correlations h.maps h.one hX2
          refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun n => ?_)
          simp [spinProduct]
        rw [h1]
        exact hvac
      · refine hsmall M _ hX2 fun i => ?_
        change ‖(1 / 2 : ℝ) • X i‖ < 1 / 2
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [(hX.2 i).2]
    · have h1 := h.flipOp_symm (g 0) (pointVector Ψ fun i => (1 / 2 : ℝ) • X i)
      have h2 : h.flipOp (pointVector Ψ fun i => (1 / 2 : ℝ) • X i) = _ := h.flipOp_pointVector hX2
      rw [h.spinEven_iff.mp heven, h2, (odd_two_mul_add_one M).neg_one_pow,
        neg_one_smul, inner_neg_right] at h1
      linarith
  obtain ⟨J, e, lam, -, he, -⟩ := h.discrete
  refine e.repr.injective (lp.ext (funext fun j => ?_))
  rw [e.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
  have h1 := h.scaleOp_symm hhalf0 hhalf1 (e j) (g 0)
  rw [hS, inner_zero_right, h.scaleOp_of_energy (he j) hhalf0 hhalf1, real_inner_smul_left] at h1
  exact (mul_eq_zero.mp h1).resolve_left (Real.rpow_pos_of_pos hhalf0 _).ne'

end RadialSetup

end IsingMag
