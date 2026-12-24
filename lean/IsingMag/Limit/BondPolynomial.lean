-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.BondAlgebra
public import IsingMag.Limit.BondFamily
public import IsingMag.Thermal.RingSetup

/-!
# A bond acts like one polynomial in smears

`exists_bond_polynomial`: for every `κ > 0` there is one polynomial `P` in smears of tests in the unit
ball such that the correlations of a bond at the origin with all functions of the spins at distance at least
`R` are those of `D(R) P` at the scale `R`, up to `κ D(R)`.  The same holds for `P` composed with any linear
isometry.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E : ℝ}

/-- The tests that vanish outside the ball of radius `b`. -/
def ballTests (b : ℝ) : Set CTest := {f | ∀ y : Space, b < ‖y‖ → f.1 y = 0}

namespace RingData

variable {D : RingData}

/-- The tests of the ring, shrunk by the factor `Λ` and composed with the isometry `g`. -/
noncomputable def ringTest (D : RingData) (hD : D.Shape) (Δ Λ : ℝ) (g : Space ≃ₗᵢ[ℝ] Space) (i : Fin D.arity) :
    CTest := pullCTest g.toAffineIsometryEquiv (moveTest Δ Λ⁻¹ 0 ⟨D.test i, hD.hasCompactSupport i⟩)

/-- The polynomial of the ring in the original tests. -/
noncomputable def basePoly (D : RingData) (hD : D.Shape) : TestPoly :=
  MvPolynomial.rename (fun i => (⟨D.test i, hD.hasCompactSupport i⟩ : CTest)) D.poly

/-- The polynomial of the ring in the shrunk and rotated tests. -/
noncomputable def ringPoly (D : RingData) (hD : D.Shape) (Δ Λ : ℝ) (g : Space ≃ₗᵢ[ℝ] Space) : TestPoly :=
  MvPolynomial.rename (D.ringTest hD Δ Λ g) D.poly

theorem ringPoly_eq (hD : D.Shape) (Δ Λ : ℝ) (g : Space ≃ₗᵢ[ℝ] Space) :
    D.ringPoly hD Δ Λ g = MvPolynomial.rename (pullCTest g.toAffineIsometryEquiv)
      (MvPolynomial.rename (moveTest Δ Λ⁻¹ 0) (D.basePoly hD)) := by
  rw [ringPoly, basePoly, MvPolynomial.rename_rename, MvPolynomial.rename_rename]
  rfl

theorem pullCTest_refl (f : CTest) :
    pullCTest (LinearIsometryEquiv.refl ℝ Space).toAffineIsometryEquiv f = f := by
  apply Subtype.ext
  ext x
  rfl

theorem ringPoly_refl (hD : D.Shape) (Δ Λ : ℝ) :
    D.ringPoly hD Δ Λ (LinearIsometryEquiv.refl ℝ Space)
      = MvPolynomial.rename (moveTest Δ Λ⁻¹ 0) (D.basePoly hD) := by
  rw [ringPoly_eq]
  have h : pullCTest (LinearIsometryEquiv.refl ℝ Space).toAffineIsometryEquiv = id := funext pullCTest_refl
  rw [h, MvPolynomial.rename_id_apply]

theorem ringPoly_pull (hD : D.Shape) (Δ Λ : ℝ) (g : Space ≃ₗᵢ[ℝ] Space) :
    MvPolynomial.rename (pullCTest g.toAffineIsometryEquiv) (D.ringPoly hD Δ Λ (LinearIsometryEquiv.refl ℝ Space))
      = D.ringPoly hD Δ Λ g := by rw [ringPoly_refl, ringPoly_eq]

theorem exp_width_le (hD : D.Shape) : Real.exp D.width ≤ 2 := by
  have h1 : Real.exp D.width ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hD.width_le
  have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 := Real.exp_one_lt_d9
  have h4 := Real.exp_pos (1 / 2)
  nlinarith

theorem ringTest_mem (hD : D.Shape) (Δ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (g : Space ≃ₗᵢ[ℝ] Space) (i : Fin D.arity) :
    D.ringTest hD Δ Λ g i ∈ ballTests (2 / Λ) := by
  intro y hy
  change (moveTest Δ Λ⁻¹ 0 ⟨D.test i, hD.hasCompactSupport i⟩).1 (g y) = 0
  rw [moveTest_apply Δ (inv_pos.mpr hΛ), inv_inv, sub_zero]
  refine mul_eq_zero_of_right _ ?_
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  have h1 := (hD.supp i h).2
  rw [norm_smul, Real.norm_of_nonneg hΛ.le, g.norm_map] at h1
  rw [div_lt_iff₀ hΛ] at hy
  linarith [exp_width_le hD]

theorem ringPoly_mem (hD : D.Shape) (Δ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (g : Space ≃ₗᵢ[ℝ] Space) :
    D.ringPoly hD Δ Λ g ∈ MvPolynomial.supported ℝ (ballTests (2 / Λ)) := by
  classical
  refine MvPolynomial.mem_supported.mpr fun f hf => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ (Finset.mem_coe.mp hf))
  exact ringTest_mem hD Δ hΛ g i

/-- The centred polynomial is an even function of the spins in the ball of radius `2 r / Λ`. -/
theorem isCentredEven_ringPoly (hD : D.Shape) (Δ : ℝ) {Λ r : ℝ} (hΛ : 0 < Λ) (hr : 0 < r) (g : Space ≃ₗᵢ[ℝ] Space)
    (J : Site → Site → ℝ) : IsCentredEven (couplingState J : Measure (Site → Bool))
      {y | ‖scaled 1 (y - 0)‖ ≤ 2 / Λ * r} (centred J (polyAt r 0 (D.ringPoly hD Δ Λ g))) where
  dep σ τ h := by
    rw [centred, centred, dependsOn_polyAt hr 0 (ringPoly_mem hD Δ hΛ g) h]
  even σ := by
    rw [centred, centred, ringPoly, polyAt_rename, smearPoly_flip hD.even]
  mean := couplingMean_centred J (isLocal_polyAt hr 0 _)

theorem limitMean_ringPoly (hin : CriticalInputs Δ) (hD : D.Shape) {Λ : ℝ} (hΛ : 0 < Λ) (g : Space ≃ₗᵢ[ℝ] Space) :
    limitMean (D.ringPoly hD Δ Λ g) = limitMean (D.basePoly hD) := by
  rw [ringPoly_eq, limitMean_pull hin, limitMean_move hin (inv_pos.mpr hΛ)]

theorem limitMean_ringPoly_sq (hin : CriticalInputs Δ) (hD : D.Shape) {Λ : ℝ} (hΛ : 0 < Λ)
    (g : Space ≃ₗᵢ[ℝ] Space) : limitMean (D.ringPoly hD Δ Λ g * D.ringPoly hD Δ Λ g)
      = limitMean (D.basePoly hD * D.basePoly hD) := by
  rw [ringPoly_eq, ← map_mul, ← map_mul, limitMean_pull hin, limitMean_move hin (inv_pos.mpr hΛ)]

theorem pull_squarePoly {b : ℝ} {φ : CTest} (hφ : IsShellTest b φ) (g : Space ≃ₗᵢ[ℝ] Space) :
    MvPolynomial.rename (pullCTest g.toAffineIsometryEquiv) (squarePoly φ) = squarePoly φ := by
  have h : pullCTest g.toAffineIsometryEquiv φ = φ := by
    apply Subtype.ext
    ext x
    exact hφ.radial _ _ (g.norm_map x)
  rw [squarePoly, map_mul, MvPolynomial.rename_X, h]

/-- The limit of the correlations with the radial square does not depend on the isometry. -/
theorem limitMean_ringPoly_square (hin : CriticalInputs Δ) (hD : D.Shape) (Λ : ℝ) {b : ℝ} {φ : CTest}
    (hφ : IsShellTest b φ) (g : Space ≃ₗᵢ[ℝ] Space) :
    limitMean (D.ringPoly hD Δ Λ g * squarePoly φ)
      = limitMean (D.ringPoly hD Δ Λ (LinearIsometryEquiv.refl ℝ Space) * squarePoly φ) := by
  rw [← ringPoly_pull hD Δ Λ g, ← pull_squarePoly hφ g, ← map_mul, limitMean_pull hin, pull_squarePoly hφ g]

/-- The number `a = E[P φ²] - E[P] E[φ²]` of the shrunk polynomial. -/
noncomputable def ringFactor (D : RingData) (hD : D.Shape) (Δ Λ : ℝ) (φ : CTest) : ℝ :=
  limitMean (D.ringPoly hD Δ Λ (LinearIsometryEquiv.refl ℝ Space) * squarePoly φ)
    - limitMean (D.basePoly hD) * limitMean (squarePoly φ)

variable {ι : Type*} {l : Filter ι} {β R : ι → ℝ} {J : ι → Site → Site → ℝ}

theorem tendsto_ringFactor (hin : CriticalInputs Δ) (hD : D.Shape) {Λ : ℝ} (hΛ : 0 < Λ) {b : ℝ} {φ : CTest}
    (hφ : IsShellTest b φ) (g : Space ≃ₗᵢ[ℝ] Space) (h : CriticalLimit l J R) :
    Tendsto (fun i => couplingMean (J i) fun σ => centred (J i) (polyAt (R i) 0 (D.ringPoly hD Δ Λ g)) σ
      * polyAt (R i) 0 (squarePoly φ) σ) l (𝓝 (D.ringFactor hD Δ Λ φ)) := by
  have h1 := h.tendsto_centred_mul hin (D.ringPoly hD Δ Λ g) (squarePoly φ)
  rwa [limitMean_ringPoly_square hin hD Λ hφ g, limitMean_ringPoly hin hD hΛ] at h1

/-- The same for the polynomial of the ring at the scale `R / Λ`. -/
theorem tendsto_ringFactor_base (hin : CriticalInputs Δ) (hD : D.Shape) {Λ : ℝ} (hΛ : 0 < Λ) {b : ℝ} {φ : CTest}
    (hφ : IsShellTest b φ) (h : CriticalLimit l J R) :
    Tendsto (fun i => couplingMean (J i) fun σ => centred (J i) (smearPoly D.poly D.test (R i / Λ) 0) σ
      * polyAt (R i) 0 (squarePoly φ) σ) l (𝓝 (D.ringFactor hD Δ Λ φ)) := by
  have hS := h.toScaledFamily
  have hR0 := h.scale.eventually_gt_atTop 0
  have hnear : IsNear l J (fun i => polyAt (R i / Λ) 0 (D.basePoly hD))
      fun i => polyAt (R i) 0 (D.ringPoly hD Δ Λ (LinearIsometryEquiv.refl ℝ Space)) := by
    rw [ringPoly_refl]
    refine hS.near_polyAt_move hin (inv_pos.mpr hΛ) (ρ := fun i => R i / Λ) (x := fun _ => 0) ?_ (y := 0) ?_ _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hR0] with i hi
      field_simp
    · have h0 : ∀ i, scaled (R i) (0 : Site) = 0 := fun i => by
        ext j
        simp [scaled]
      simp only [h0]
      exact tendsto_const_nhds
  have hloc1 : ∀ᶠ i in l, IsLocal (polyAt (R i / Λ) 0 (D.basePoly hD)) := by
    filter_upwards [hR0] with i hi using isLocal_polyAt (div_pos hi hΛ) 0 _
  have hloc2 := hS.isLocal_polyAt (D.ringPoly hD Δ Λ (LinearIsometryEquiv.refl ℝ Space))
  have hsq := hS.isLocal_polyAt (squarePoly φ)
  have hP := hS.tame_polyAt hin (D.ringPoly hD Δ Λ (LinearIsometryEquiv.refl ℝ Space))
  have hQ := hS.tame_polyAt hin (squarePoly φ)
  have h1 := (hnear.mul (near_refl hsq) hP hQ).tendsto_mean
    (by filter_upwards [hloc1, hsq] with i hi hi' using hi.mul' hi')
    (by filter_upwards [hloc2, hsq] with i hi hi' using hi.mul' hi')
    (a := limitMean (D.ringPoly hD Δ Λ (LinearIsometryEquiv.refl ℝ Space) * squarePoly φ))
    (by
      have h3 := h.tendsto_polyAt hin (D.ringPoly hD Δ Λ (LinearIsometryEquiv.refl ℝ Space) * squarePoly φ)
      simpa only [polyAt_mul] using h3)
  have h2 := hnear.tendsto_mean hloc1 hloc2 (h.tendsto_polyAt hin _)
  rw [limitMean_ringPoly hin hD hΛ] at h2
  refine (h1.sub (h2.mul (h.tendsto_polyAt hin (squarePoly φ)))).congr' ?_
  filter_upwards [hloc1, hsq] with i hi hi'
  rw [← unit_couplingMean_centred_mul (J i) hi hi', basePoly, polyAt_rename]

end RingData

end IsingMag
