-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.RadialOperators

/-!
# The state of a single spin at the origin and its first descendants

The vectors `σ` and `P_m` of the expansion of a single spin at the origin have the energies `Δ` and
`Δ + 1`, they are odd, and rotations act on them as on a scalar and a vector.  The pairing of a vector of
energy below `Δ + 2` with a single spin is an affine function of the position.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

section Jets

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem sum_axis_smul (m : Fin 3) (t : ℝ) (y : Fin 3 → H) : ∑ k, (t • axis m) k • y k = t • y m := by
  simp only [PiLp.smul_apply, axis_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- A first order expression of second order size vanishes. -/
theorem jet_unique {x : H} {y : Fin 3 → H} {C r : ℝ} (hr : 0 < r)
    (h : ∀ z : Space, z ≠ 0 → ‖z‖ ≤ r → ‖x + ∑ m, z m • y m‖ ≤ C * ‖z‖ ^ 2) :
    x = 0 ∧ ∀ m, y m = 0 := by
  have ht0 := jetStep_pos hr
  have htlim := tendsto_jetStep r
  have h1 : ∀ m n, ‖x + jetStep r n • y m‖ ≤ C * jetStep r n ^ 2 := fun m n => by
    have h2 := h (jetStep r n • axis m) (smul_ne_zero (ht0 n).ne' (axis_ne_zero m)) (by
      rw [norm_smul, norm_axis, mul_one, Real.norm_of_nonneg (ht0 n).le]
      linarith [two_mul_jetStep_le hr n, ht0 n])
    rwa [sum_axis_smul, norm_smul, norm_axis, mul_one, Real.norm_of_nonneg (ht0 n).le] at h2
  have hx : x = 0 := by
    have h2 : Tendsto (fun n => ‖x + jetStep r n • y 0‖) atTop (𝓝 ‖x + (0 : ℝ) • y 0‖) :=
      (tendsto_const_nhds.add (htlim.smul_const _)).norm
    have h3 : Tendsto (fun n => C * jetStep r n ^ 2) atTop (𝓝 0) := by
      simpa using (htlim.pow 2).const_mul C
    have h4 := le_of_tendsto_of_tendsto' h2 h3 (h1 0)
    rw [zero_smul, add_zero] at h4
    exact norm_le_zero_iff.mp h4
  refine ⟨hx, fun m => ?_⟩
  have h3 : Tendsto (fun n => C * jetStep r n) atTop (𝓝 0) := by simpa using htlim.const_mul C
  refine norm_le_zero_iff.mp (ge_of_tendsto' h3 fun n => ?_)
  have h4 := h1 m n
  rw [hx, zero_add, norm_smul, Real.norm_of_nonneg (ht0 n).le] at h4
  have h5 := ht0 n
  have h6 : jetStep r n * ‖y m‖ ≤ jetStep r n * (C * jetStep r n) := by
    calc _ ≤ C * jetStep r n ^ 2 := h4
      _ = _ := by ring
  exact le_of_mul_le_mul_left h6 h5

/-- An operator that moves the points linearly acts linearly on the first order expansion. -/
theorem IsSpinExpansion.map {κ : Space → H} {c d r C : ℝ} {σ : H} {P : Fin 3 → H}
    (hJ : IsSpinExpansion κ c d r C σ P) (hr : 0 < r) (hC : 0 ≤ C) (A : H →L[ℝ] H) (a : ℝ)
    (B : Space →ₗ[ℝ] Space)
    (hA : ∀ z : Space, z ≠ 0 → ‖z‖ ≤ r → A (κ z) = a • κ (B z) ∧ B z ≠ 0 ∧ ‖B z‖ ≤ ‖z‖) :
    A σ = a • σ ∧ ∀ m, A (P m) = a • ∑ k, (B (axis m)) k • P k := by
  have hB : ∀ (z : Space) (k : Fin 3), (B z) k = ∑ m, z m * (B (axis m)) k := fun z k => by
    conv_lhs => rw [← sum_smul_axis z, map_sum]
    simp only [map_smul]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  have h1 := jet_unique (x := a • σ - A σ) (y := fun m => a • ∑ k, (B (axis m)) k • P k - A (P m))
    (C := (|a| + ‖A‖) * C) hr fun z hz hzr => by
      obtain ⟨h2, h3, h4⟩ := hA z hz hzr
      have h5 := hJ.bound z hz hzr
      have h6 := hJ.bound (B z) h3 (h4.trans hzr)
      have h7 : a • σ - A σ + ∑ m, z m • (a • ∑ k, (B (axis m)) k • P k - A (P m))
          = A (κ z - σ - ∑ m, z m • P m) - a • (κ (B z) - σ - ∑ k, (B z) k • P k) := by
        have h8 : ∑ k, (B z) k • P k = ∑ m, z m • ∑ k, (B (axis m)) k • P k := by
          simp only [hB z, Finset.sum_smul, Finset.smul_sum, smul_smul]
          exact Finset.sum_comm
        rw [h8, map_sub, map_sub, h2, map_sum]
        simp only [map_smul, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
        have h9 : ∀ (m k : Fin 3), z m • a • (B (axis m)) k • P k = a • z m • (B (axis m)) k • P k :=
          fun m k => smul_comm _ _ _
        simp only [h9]
        abel
      rw [h7]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      calc ‖A (κ z - σ - ∑ m, z m • P m)‖ + |a| * ‖κ (B z) - σ - ∑ k, (B z) k • P k‖
          ≤ ‖A‖ * (C * ‖z‖ ^ 2) + |a| * (C * ‖B z‖ ^ 2) := by
            gcongr
            exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left h5 (norm_nonneg _))
        _ ≤ ‖A‖ * (C * ‖z‖ ^ 2) + |a| * (C * ‖z‖ ^ 2) := by gcongr
        _ = (|a| + ‖A‖) * C * ‖z‖ ^ 2 := by ring
  exact ⟨(sub_eq_zero.mp h1.1).symm, fun m => (sub_eq_zero.mp (h1.2 m)).symm⟩

end Jets

/-- The vector of a single spin at `z`. -/
noncomputable def spinAt {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H) (z : Space) : H := pointVector Ψ fun _ : Fin 1 => z

section Setup

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

namespace RadialSetup

theorem inner_spinAt (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {x y : Space} (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1)
    (hy0 : y ≠ 0) (hy1 : ‖y‖ < 1) : ⟪spinAt Ψ x, spinAt Ψ y⟫_ℝ = spinKernel Δ x y := by
  rw [spinAt, spinAt, inner_pointVector h.inputs h.correlations h.maps h.one
    (const_mem_pointSet hx0 hx1) (const_mem_pointSet hy0 hy1),
    pointKernel_one h.inputs h.correlations hx0 hx1 hy0 hy1]

theorem exists_spinStates (h : RadialSetup Δ E vec Ψ Ψ₂ Q) : ∃ (σ : H) (P : Fin 3 → H) (r C : ℝ),
    0 < r ∧ r < 1 ∧ 0 ≤ C ∧
      IsSpinExpansion (spinAt Ψ) (point_pairConst Δ) (2 * Δ * point_pairConst Δ) r C σ P := by
  obtain ⟨M, r, hM, hr, hr1, hbd⟩ := exists_spinKernel_bound (Δ := Δ)
  obtain ⟨σ, P, hJ⟩ := exists_spinExpansion (κ := spinAt Ψ) (c := point_pairConst Δ)
    (d := 2 * Δ * point_pairConst Δ) hM hr fun x y hx hy hxr hyr => by
      rw [h.inner_spinAt hx (hxr.trans_lt hr1) hy (hyr.trans_lt hr1)]
      exact hbd x y hxr hyr
  exact ⟨σ, P, r, √M, hr, hr1, Real.sqrt_nonneg _, hJ⟩

/-- The state of the spin at the origin. -/
noncomputable def spinZero (h : RadialSetup Δ E vec Ψ Ψ₂ Q) : H := h.exists_spinStates.choose

/-- The first derivatives of the vector of a spin at the origin. -/
noncomputable def spinOne (h : RadialSetup Δ E vec Ψ Ψ₂ Q) : Fin 3 → H :=
  h.exists_spinStates.choose_spec.choose

theorem spinExpansion (h : RadialSetup Δ E vec Ψ Ψ₂ Q) : ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ 0 ≤ C ∧
    IsSpinExpansion (spinAt Ψ) (point_pairConst Δ) (2 * Δ * point_pairConst Δ) r C h.spinZero h.spinOne :=
  h.exists_spinStates.choose_spec.choose_spec

omit [CompleteSpace H] in
theorem delta_pos (h : RadialSetup Δ E vec Ψ Ψ₂ Q) : 0 < Δ := by linarith [h.inputs.limit.lower]

theorem scaleOp_spinAt (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {z : Space}
    (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) : scaleOp Δ Ψ s (spinAt Ψ z) = s ^ Δ • spinAt Ψ (s • z) := by
  rw [spinAt, h.scaleOp_pointVector hs hs1 (const_mem_pointSet hz0 hz1), pow_one]
  rfl

theorem scaleOp_spinStates (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    scaleOp Δ Ψ s h.spinZero = s ^ Δ • h.spinZero ∧
      ∀ m, scaleOp Δ Ψ s (h.spinOne m) = s ^ (Δ + 1) • h.spinOne m := by
  obtain ⟨r, C, hr, hr1, hC, hJ⟩ := h.spinExpansion
  have h1 := hJ.map hr hC (scaleOp Δ Ψ s) (s ^ Δ) (s • LinearMap.id) fun z hz hzr => by
    refine ⟨h.scaleOp_spinAt hs hs1 hz (hzr.trans_lt hr1), smul_ne_zero hs.ne' hz, ?_⟩
    change ‖s • z‖ ≤ ‖z‖
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hs1
  refine ⟨h1.1, fun m => (h1.2 m).trans ?_⟩
  change s ^ Δ • ∑ k, (s • axis m) k • h.spinOne k = _
  rw [sum_axis_smul, smul_smul, Real.rpow_add hs, Real.rpow_one]

theorem energy_spinZero (h : RadialSetup Δ E vec Ψ Ψ₂ Q) : HasEnergy Δ vec Δ h.spinZero :=
  h.energy_of_scaleOp fun _ hs hs1 => (h.scaleOp_spinStates hs hs1).1

theorem energy_spinOne (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (m : Fin 3) :
    HasEnergy Δ vec (Δ + 1) (h.spinOne m) :=
  h.energy_of_scaleOp fun _ hs hs1 => (h.scaleOp_spinStates hs hs1).2 m

theorem flipOp_spinAt (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {z : Space} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    h.flipOp (spinAt Ψ z) = -spinAt Ψ z := by
  rw [spinAt, h.flipOp_pointVector (const_mem_pointSet hz0 hz1), pow_one, neg_one_smul]

theorem flipOp_spinStates (h : RadialSetup Δ E vec Ψ Ψ₂ Q) :
    h.flipOp h.spinZero = -h.spinZero ∧ ∀ m, h.flipOp (h.spinOne m) = -h.spinOne m := by
  obtain ⟨r, C, hr, hr1, hC, hJ⟩ := h.spinExpansion
  have h1 := hJ.map hr hC h.flipOp (-1) LinearMap.id fun z hz hzr => by
    refine ⟨?_, hz, le_rfl⟩
    rw [h.flipOp_spinAt hz (hzr.trans_lt hr1), neg_one_smul]
    rfl
  refine ⟨h1.1.trans (neg_one_smul _ _), fun m => (h1.2 m).trans ?_⟩
  change (-1 : ℝ) • ∑ k, (axis m) k • h.spinOne k = _
  have h2 := sum_axis_smul m 1 h.spinOne
  rw [one_smul, one_smul] at h2
  rw [h2, neg_one_smul]

theorem rotOp_spinOne (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (g : Space ≃ₗᵢ[ℝ] Space) (m : Fin 3) :
    h.rotOp g (h.spinOne m) = ∑ k, (g.symm (axis m)) k • h.spinOne k := by
  obtain ⟨r, C, hr, hr1, hC, hJ⟩ := h.spinExpansion
  have h1 := hJ.map hr hC (h.rotOp g) 1 (g.symm.toLinearEquiv : Space →ₗ[ℝ] Space) fun z hz hzr => by
    refine ⟨?_, fun h0 => hz (g.symm.map_eq_zero_iff.mp h0), (g.symm.norm_map z).le⟩
    rw [spinAt, h.rotOp_pointVector g (const_mem_pointSet hz (hzr.trans_lt hr1)), one_smul]
    rfl
  exact (h1.2 m).trans (one_smul _ _)

/-- A vector of energy below `Δ + 2` pairs with a single spin by an affine function. -/
theorem inner_spinAt_of_energy (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {l : ℝ} (hl : l < Δ + 2) {u : H}
    (hu : HasEnergy Δ vec l u) {z : Space} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    ⟪u, spinAt Ψ z⟫_ℝ = ⟪u, h.spinZero⟫_ℝ + ∑ m, z m * ⟪u, h.spinOne m⟫_ℝ := by
  obtain ⟨r, C, hr, hr1, hC, hJ⟩ := h.spinExpansion
  let R : Space → ℝ := fun z => ⟪u, spinAt Ψ z - h.spinZero - ∑ m, z m • h.spinOne m⟫_ℝ
  have hscale : ∀ s : ℝ, 0 < s → s ≤ 1 → s ^ l * R z = s ^ Δ * R (s • z) := fun s hs hs1 => by
    have h1 : scaleOp Δ Ψ s (spinAt Ψ z - h.spinZero - ∑ m, z m • h.spinOne m)
        = s ^ Δ • (spinAt Ψ (s • z) - h.spinZero - ∑ m, (s • z) m • h.spinOne m) := by
      rw [map_sub, map_sub, map_sum, h.scaleOp_spinAt hs hs1 hz0 hz1, (h.scaleOp_spinStates hs hs1).1,
        smul_sub, smul_sub, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, (h.scaleOp_spinStates hs hs1).2, smul_smul, smul_smul, Real.rpow_add hs,
        Real.rpow_one, PiLp.smul_apply, smul_eq_mul]
      congr 1
      ring
    simp only [R]
    rw [← real_inner_smul_left, ← h.scaleOp_of_energy hu hs hs1, h.scaleOp_symm hs hs1, h1,
      real_inner_smul_right]
  have hz := norm_pos_iff.mpr hz0
  have hbd : ∀ s : ℝ, 0 < s → s ≤ r → |R z| ≤ ‖u‖ * C * ‖z‖ ^ 2 * s ^ (Δ + 2 - l) := fun s hs hsr => by
    have h2 := hJ.bound (s • z) (smul_ne_zero hs.ne' hz0) (by
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      nlinarith)
    have h3 : |R (s • z)| ≤ ‖u‖ * (C * ‖s • z‖ ^ 2) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    rw [norm_smul, Real.norm_of_nonneg hs.le] at h3
    have hsl : 0 < s ^ l := Real.rpow_pos_of_pos hs l
    have h4 : R z = (s ^ l)⁻¹ * (s ^ Δ * R (s • z)) := by
      rw [← hscale s hs (hsr.trans hr1.le)]
      field_simp
    rw [h4, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hsl), abs_of_pos (Real.rpow_pos_of_pos hs Δ)]
    calc (s ^ l)⁻¹ * (s ^ Δ * |R (s • z)|)
        ≤ (s ^ l)⁻¹ * (s ^ Δ * (‖u‖ * (C * (s * ‖z‖) ^ 2))) := by gcongr
      _ = ‖u‖ * C * ‖z‖ ^ 2 * (s ^ Δ * s ^ 2 * (s ^ l)⁻¹) := by ring
      _ = ‖u‖ * C * ‖z‖ ^ 2 * s ^ (Δ + 2 - l) := by
        rw [Real.rpow_sub hs, Real.rpow_add hs, Real.rpow_two]
        ring
  have hR : R z = 0 := by
    have h2 : Tendsto (fun s : ℝ => ‖u‖ * C * ‖z‖ ^ 2 * s ^ (Δ + 2 - l)) (𝓝[>] 0) (𝓝 0) := by
      have h3 := (Real.continuousAt_rpow_const 0 (Δ + 2 - l) (Or.inr (by linarith))).tendsto.const_mul
        (‖u‖ * C * ‖z‖ ^ 2)
      rw [Real.zero_rpow (by linarith), mul_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h4 : |R z| ≤ 0 := by
      refine ge_of_tendsto h2 ?_
      filter_upwards [Ioc_mem_nhdsGT hr] with s hs
      exact hbd s hs.1 hs.2
    exact abs_eq_zero.mp (le_antisymm h4 (abs_nonneg _))
  simp only [R] at hR
  rw [inner_sub_right, inner_sub_right, inner_sum] at hR
  simp only [real_inner_smul_right] at hR
  linarith

/-- The vector of a spin tends to `σ` at the origin. -/
theorem tendsto_spinAt (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n => spinAt Ψ (jetStep r n • axis 0)) atTop (𝓝 h.spinZero) := by
  obtain ⟨r', C, hr', hr1', hC, hJ⟩ := h.spinExpansion
  have ht0 := jetStep_pos hr
  have htlim := tendsto_jetStep r
  have h1 : Tendsto (fun n => C * jetStep r n ^ 2 + jetStep r n * ‖h.spinOne 0‖) atTop (𝓝 0) := by
    have h2 := ((htlim.pow 2).const_mul C).add (htlim.mul_const ‖h.spinOne 0‖)
    simpa using h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [htlim.eventually_le_const hr'] with n hn
  have h3 := hJ.bound (jetStep r n • axis 0) (smul_ne_zero (ht0 n).ne' (axis_ne_zero 0)) (by
    rwa [norm_smul, norm_axis, mul_one, Real.norm_of_nonneg (ht0 n).le])
  rw [sum_axis_smul, norm_smul, norm_axis, mul_one, Real.norm_of_nonneg (ht0 n).le] at h3
  calc ‖spinAt Ψ (jetStep r n • axis 0) - h.spinZero‖
      = ‖(spinAt Ψ (jetStep r n • axis 0) - h.spinZero - jetStep r n • h.spinOne 0)
          + jetStep r n • h.spinOne 0‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ C * jetStep r n ^ 2 + jetStep r n * ‖h.spinOne 0‖ := by
      rw [norm_smul, Real.norm_of_nonneg (ht0 n).le]
      gcongr

/-! ### Pairings of single smeared spins -/

theorem inner_spin_eq_integral (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (u : H) {f : OffTest}
    (hf : tsupport (f.1 : Space → ℝ) ⊆ unitBall) :
    ⟪u, Ψ (MvPolynomial.X (0, f))⟫_ℝ = ∫ z, f.1 z * ⟪u, spinAt Ψ z⟫_ℝ := by
  have hd : IsDisjointList fun _ : Fin 1 => f :=
    ⟨fun _ => hf, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  have h1 := inner_spinProduct_eq_integral h.inputs h.correlations h.maps h.one u hd
  rw [spinProduct, Fin.prod_univ_one] at h1
  rw [h1, ← (volume_preserving_funUnique (Fin 1) Space).integral_comp
    (MeasurableEquiv.funUnique (Fin 1) Space).measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  change (∏ i, f.1 (X i)) * ⟪u, pointVector Ψ X⟫_ℝ = f.1 (X default) * ⟪u, pointVector Ψ fun _ => X default⟫_ℝ
  rw [Fin.prod_univ_one]
  have h2 : X = fun _ => X default := funext fun i => congrArg X (Subsingleton.elim i default)
  rw [← h2]
  rfl

end RadialSetup

end Setup

end IsingMag
