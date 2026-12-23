-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.PointWronskian

/-!
# No second vector

Let `w` be orthogonal to `v` under an even number of overlaps.  The pairings `W` of `w` and `F` of the
vacuum with an even list of points satisfy `F ∂W = W ∂F` for the derivative in every point.  Both are
homogeneous, of degrees that differ by the energy `E > 0`, so Euler's identity gives `E F W = 0`.  Since
`F` is positive, `W` vanishes.  So `w` is orthogonal to a dense subspace.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

section Setup

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

namespace RadialSetup

/-- The derivative of the pairing of `u` with the points of a list. -/
noncomputable def pairingDeriv (Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H) (u : H) {k : ℕ} (X : Fin k → Space) :
    (Fin k → Space) →L[ℝ] ℝ := fderiv ℝ (fun Y : Fin k → Space => ⟪u, pointVector Ψ Y⟫_ℝ) X

/-- The identity `W ∂F = F ∂W` for the derivative in the last point. -/
theorem wronskian_last (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {v w : H} {C : ℝ}
    (hve : IsSpinEven vec v) (hv : IsProperRotationInvariant vec v) (hC : HasPairCoupling Δ vec E v C)
    (hC0 : C ≠ 0) (hwp : IsPrimary vec w) (horth : OverlapOrthogonal Δ vec Ψ₂ Q v w) {M : ℕ}
    {X : Fin (2 * M + 1 + 1) → Space} (hX : X ∈ pointSet (2 * M + 1 + 1)) (hXs : ∀ i, ‖X i‖ < 1 / 2)
    (m : Fin 3) : ⟪w, pointVector Ψ X⟫_ℝ * pairingDeriv Ψ (Ψ 1) X (addPoint 0 (axis m))
      = pairingDeriv Ψ w X (addPoint 0 (axis m)) * ⟪Ψ 1, pointVector Ψ X⟫_ℝ := by
  set a := X (Fin.natAdd (2 * M + 1) 0) with ha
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
  have h1 := h.wronskian_origin hve hv hC hC0 hwp horth hY₀ (a := a) (by rw [hXeq]; exact hX) m
  simp only [shiftedPairing, shiftedDeriv, zero_smul, hXeq] at h1
  exact h1

/-- The derivative of the pairing with a list in another order. -/
theorem pairingDeriv_perm (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (u : H) {k : ℕ} (π : Equiv.Perm (Fin k))
    {X : Fin k → Space} (hX : X ∈ pointSet k) (d : Fin k → Space) :
    pairingDeriv Ψ u X d = pairingDeriv Ψ u (fun i => X (π i)) fun i => d (π i) := by
  have hX' : (fun i => X (π i)) ∈ pointSet k := ⟨hX.1.comp π.injective, fun i => hX.2 (π i)⟩
  let P : (Fin k → Space) →L[ℝ] (Fin k → Space) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Space) (π i)
  have h1 : HasFDerivAt (fun Y : Fin k → Space => ⟪u, pointVector Ψ Y⟫_ℝ)
      (pairingDeriv Ψ u fun i => X (π i)) (P X) :=
    ((contDiffAt_inner_pointVector h.inputs h.correlations h.maps h.one u hX').differentiableAt
      (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun Y : Fin k → Space => ⟪u, pointVector Ψ Y⟫_ℝ)
      ((pairingDeriv Ψ u fun i => X (π i)).comp P) X := by
    refine (h1.comp X P.hasFDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_pointSet k).mem_nhds hX] with Y hY
    change ⟪u, pointVector Ψ Y⟫_ℝ = ⟪u, pointVector Ψ fun i => Y (π i)⟫_ℝ
    rw [pointVector_perm h.inputs h.correlations h.maps h.one π hY]
  rw [pairingDeriv, h2.fderiv]
  rfl

/-- The identity `W ∂F = F ∂W` for the derivative in every point. -/
theorem wronskian_slot (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {v w : H} {C : ℝ}
    (hve : IsSpinEven vec v) (hv : IsProperRotationInvariant vec v) (hC : HasPairCoupling Δ vec E v C)
    (hC0 : C ≠ 0) (hwp : IsPrimary vec w) (horth : OverlapOrthogonal Δ vec Ψ₂ Q v w) {M : ℕ}
    {X : Fin (2 * M + 1 + 1) → Space} (hX : X ∈ pointSet (2 * M + 1 + 1)) (hXs : ∀ i, ‖X i‖ < 1 / 2)
    (i : Fin (2 * M + 1 + 1)) (m : Fin 3) :
    ⟪w, pointVector Ψ X⟫_ℝ * pairingDeriv Ψ (Ψ 1) X (Pi.single i (axis m))
      = pairingDeriv Ψ w X (Pi.single i (axis m)) * ⟪Ψ 1, pointVector Ψ X⟫_ℝ := by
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
  have h1 := h.wronskian_last hve hv hC hC0 hwp horth hX' (fun j => hXs (π j)) m
  rw [h.pairingDeriv_perm (Ψ 1) π hX, h.pairingDeriv_perm w π hX, hdir,
    ← pointVector_perm h.inputs h.correlations h.maps h.one π hX]
  exact h1

/-- The pairing of `w` with an even number of points near the origin vanishes. -/
theorem inner_pointVector_even_eq_zero (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {v w : H} {C : ℝ}
    (hve : IsSpinEven vec v) (hv : IsProperRotationInvariant vec v) (hC : HasPairCoupling Δ vec E v C)
    (hC0 : C ≠ 0) (hwE : HasEnergy Δ vec E w) (hwp : IsPrimary vec w)
    (horth : OverlapOrthogonal Δ vec Ψ₂ Q v w) {M : ℕ} {X : Fin (2 * M + 1 + 1) → Space}
    (hX : X ∈ pointSet (2 * M + 1 + 1)) (hXs : ∀ i, ‖X i‖ < 1 / 2) : ⟪w, pointVector Ψ X⟫_ℝ = 0 := by
  classical
  have hsum : X = ∑ i, ∑ m, (X i) m • (Pi.single i (axis m) : Fin (2 * M + 1 + 1) → Space) := by
    have h1 : ∀ i, ∑ m, (X i) m • (Pi.single i (axis m) : Fin (2 * M + 1 + 1) → Space)
        = Pi.single i (X i) := fun i => by
      conv_rhs => rw [← sum_smul_axis (X i)]
      have h2 := map_sum (LinearMap.single ℝ (fun _ : Fin (2 * M + 1 + 1) => Space) i)
        (fun m => (X i) m • axis m) Finset.univ
      simp only [map_smul] at h2
      exact h2.symm
    simp only [h1]
    exact (Finset.univ_sum_single X).symm
  have hexp : ∀ u : H, pairingDeriv Ψ u X X
      = ∑ i, ∑ m, (X i) m * pairingDeriv Ψ u X (Pi.single i (axis m)) := fun u => by
    conv_lhs => rw [hsum]
    rw [← hsum]
    conv_lhs => arg 2; rw [hsum]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hW : ⟪w, pointVector Ψ X⟫_ℝ * pairingDeriv Ψ (Ψ 1) X X
      = pairingDeriv Ψ w X X * ⟪Ψ 1, pointVector Ψ X⟫_ℝ := by
    rw [hexp, hexp, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 := h.wronskian_slot hve hv hC hC0 hwp horth hX hXs i m
    linear_combination (X i) m * h1
  have h1 : pairingDeriv Ψ (Ψ 1) X X = _ := h.fderiv_inner_pointVector_self h.energy_vacuum hX
  have h2 : pairingDeriv Ψ w X X = _ := h.fderiv_inner_pointVector_self hwE hX
  rw [h1, h2] at hW
  have hF : 0 < ⟪Ψ 1, pointVector Ψ X⟫_ℝ := by
    rw [h.inner_vacuum_pointVector hX]
    exact h.pointCorr_even_pos (M + 1) X hX
  have hE : 0 < E := h.least.1.1
  have h3 : E * ⟪Ψ 1, pointVector Ψ X⟫_ℝ * ⟪w, pointVector Ψ X⟫_ℝ = 0 := by linear_combination -hW
  exact (mul_eq_zero.mp h3).resolve_left (mul_pos hE hF).ne'

end RadialSetup

end Setup

/-- A vector that is orthogonal under all products of an even number of overlaps to a rotation invariant
vector with a nonzero coupling to a pair of spins vanishes. -/
theorem no_second_vector : NoSecondVector := by
  intro Δ E H _ _ _ vec Ψ Ψ₂ Q h v w C _ hve hv hC hC0 hwE hwe hwp _ horth
  have hE : 0 < E := h.least.1.1
  refine ext_pointVector h.inputs h.correlations h.maps h.one fun k X hX => ?_
  rw [inner_zero_left]
  have hhalf : ∀ {k : ℕ} {X : Fin k → Space}, X ∈ pointSet k → (1 / 2 : ℝ) • X ∈ pointSet k :=
    fun {k X} hX => by
      have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
      refine ⟨fun i j hij => hX.1 (smul_right_injective Space hne hij), fun i => ⟨smul_ne_zero hne (hX.2 i).1, ?_⟩⟩
      change ‖(1 / 2 : ℝ) • X i‖ < 1
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [(hX.2 i).2]
  rcases Nat.even_or_odd' k with ⟨M, rfl | rfl⟩
  · rcases M with _ | M
    · -- the empty list
      have h1 := h.inner_pointVector_smul hwE hX (s := 1 / 2) (by norm_num) (hhalf hX)
      have h2 : (1 / 2 : ℝ) • X = X := funext fun i => absurd i.2 (by simp)
      rw [h2] at h1
      have h3 : ((1 : ℝ) / 2) ^ (E - ((2 * 0 : ℕ) : ℝ) * Δ) < 1 :=
        Real.rpow_lt_one (by norm_num) (by norm_num) (by push_cast; linarith)
      have h4 : (1 - ((1 : ℝ) / 2) ^ (E - ((2 * 0 : ℕ) : ℝ) * Δ)) * ⟪w, pointVector Ψ X⟫_ℝ = 0 := by
        rw [sub_mul, one_mul, ← h1, sub_self]
      exact (mul_eq_zero.mp h4).resolve_left (by linarith)
    · -- an even list, moved near the origin
      have hX2 := hhalf hX
      have h1 := h.inner_pointVector_smul hwE hX (s := 1 / 2) (by norm_num) hX2
      have h2 : ⟪w, pointVector Ψ ((1 / 2 : ℝ) • X)⟫_ℝ = 0 :=
        h.inner_pointVector_even_eq_zero hve hv hC hC0 hwE hwp horth (M := M) hX2 fun i => by
          change ‖(1 / 2 : ℝ) • X i‖ < 1 / 2
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          linarith [(hX.2 i).2]
      rw [h2] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (Real.rpow_pos_of_pos (by norm_num) _).ne'
  · -- an odd list
    have h1 := h.flipOp_symm w (pointVector Ψ X)
    rw [h.spinEven_iff.mp hwe, h.flipOp_pointVector hX, (odd_two_mul_add_one M).neg_one_pow,
      neg_one_smul, inner_neg_right] at h1
    linarith

end IsingMag
