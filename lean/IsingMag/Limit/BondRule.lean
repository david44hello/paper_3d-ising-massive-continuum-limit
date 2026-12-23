-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.BondPolynomialMain
public import IsingMag.Lattice.ShiftBound
public import IsingMag.Limit.GapFamily

/-!
# The prediction of a critical bond, for all sites and directions

At the critical coupling the covariance `D(r)` of a bond at the origin with the square of a radial smear does
not depend on the direction of the bond.  `BondRule` collects what the later steps use: `D(r)` is comparable
to the prediction norm, and `D(r) P` predicts every bond from the distance `r` on.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E : ℝ}

/-- The mean in the critical state. -/
noncomputable abbrev critMean (F : (Site → Bool) → ℝ) : ℝ := couplingMean (coupling criticalCoupling) F

/-- A bond minus its critical mean. -/
noncomputable abbrev critBond (x x' : Site) : (Site → Bool) → ℝ := centred (coupling criticalCoupling) (bondSpin x x')

/-! ### Symmetry -/

theorem adjacent_zero_cases {x' : Site} (hx : Adjacent 0 x') : ∃ i, |x' i| = 1 ∧ ∀ j, j ≠ i → x' j = 0 := by
  have h : |x' 0| + |x' 1| + |x' 2| = 1 := by
    have h1 := hx
    simpa [Adjacent, Fin.sum_univ_three] using h1
  have h0 := abs_nonneg (x' 0)
  have h1 := abs_nonneg (x' 1)
  have h2 := abs_nonneg (x' 2)
  rcases lt_or_ge 0 |x' 0| with a | a
  · refine ⟨0, by omega, fun j hj => abs_eq_zero.mp ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · change |x' 1| = 0
      omega
    · change |x' 2| = 0
      omega
  · rcases lt_or_ge 0 |x' 1| with b | b
    · refine ⟨1, by omega, fun j hj => abs_eq_zero.mp ?_⟩
      fin_cases j
      · change |x' 0| = 0
        omega
      · exact absurd rfl hj
      · change |x' 2| = 0
        omega
    · refine ⟨2, by omega, fun j hj => abs_eq_zero.mp ?_⟩
      fin_cases j
      · change |x' 0| = 0
        omega
      · change |x' 1| = 0
        omega
      · exact absurd rfl hj

/-- A symmetry of the lattice that fixes the origin and carries the first bond to a given one. -/
theorem exists_axis_symmetry {x' : Site} (hx : Adjacent 0 x') : ∃ φ : Site ≃ Site,
    (∀ u v, Adjacent (φ u) (φ v) ↔ Adjacent u v) ∧ φ 0 = 0 ∧ φ (axisPoint 1) = x' ∧
      ∀ y, ‖scaled 1 (φ y)‖ = ‖scaled 1 y‖ := by
  classical
  obtain ⟨i, hi, hj⟩ := adjacent_zero_cases hx
  let c : Fin 3 → ℤ := fun k => if k = i then x' i else 1
  have hc : ∀ k, |c k| = 1 := fun k => by
    simp only [c]
    split_ifs
    · exact hi
    · exact abs_one
  have hcc : ∀ k, c k * c k = 1 := fun k => by rw [← abs_mul_abs_self, hc, one_mul]
  let s := Equiv.swap (0 : Fin 3) i
  have hs : ∀ k, s (s k) = k := fun k => Equiv.swap_apply_self _ _ k
  let φ : Site ≃ Site :=
    { toFun := fun z k => c k * z (s k)
      invFun := fun z k => c (s k) * z (s k)
      left_inv := fun z => funext fun k => by
        change c (s k) * (c (s k) * z (s (s k))) = z k
        rw [← mul_assoc, hcc, one_mul, hs]
      right_inv := fun z => funext fun k => by
        change c k * (c (s (s k)) * z (s (s k))) = z k
        rw [hs, ← mul_assoc, hcc, one_mul] }
  have happ : ∀ z k, φ z k = c k * z (s k) := fun _ _ => rfl
  refine ⟨φ, adjacent_congr s fun u v k => ?_, ?_, ?_, fun y => ?_⟩
  · rw [happ, happ, ← mul_sub, abs_mul, hc, one_mul]
  · funext k
    rw [happ]
    simp
  · funext k
    rw [happ, axisPoint]
    by_cases hk : k = i
    · have h1 : s k = 0 := by rw [hk]; exact Equiv.swap_apply_right _ _
      rw [h1, hk]
      simp [c]
    · have h1 : s k ≠ 0 := fun h => hk (by
        have h2 := congrArg s h
        rw [hs] at h2
        rw [h2]
        exact Equiv.swap_apply_left _ _)
      rw [Pi.single_eq_of_ne h1, mul_zero, hj k hk]
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_scaled_sq, norm_scaled_sq]
    congr 1
    have h1 : ∀ k, ((φ y k : ℤ) : ℝ) ^ 2 = ((y (s k) : ℤ) : ℝ) ^ 2 := fun k => by
      rw [happ, Int.cast_mul, mul_pow]
      have h2 : ((c k : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast (by rw [sq, hcc] : c k ^ 2 = 1)
      rw [h2, one_mul]
    simp only [h1]
    exact Equiv.sum_comp s fun k => ((y k : ℤ) : ℝ) ^ 2

/-- The zero-field state is invariant under the symmetries of the lattice. -/
theorem couplingMean_symm (hin : CriticalInputs Δ) {β : ℝ} (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) (φ : Site ≃ Site)
    (hφ : ∀ u v, Adjacent (φ u) (φ v) ↔ Adjacent u v) {F : (Site → Bool) → ℝ} (hF : IsLocal F) :
    couplingMean (coupling β) (fun σ => F fun x => σ (φ.symm x)) = couplingMean (coupling β) F :=
  stateExpect_map hβ (gap_tendsto_plusMean hin hβ hβc) φ hφ 0 hF.continuous

theorem bondPair_symm (hin : CriticalInputs Δ) {β : ℝ} (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) {b r : ℝ} (hr : 0 < r)
    {φ : CTest} (hφ : IsShellTest b φ) {x' : Site} (hx : Adjacent 0 x') :
    bondPair (coupling β) x' φ r = bondPair (coupling β) (axisPoint 1) φ r := by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_axis_symmetry hx
  have hinv0 : ψ.symm 0 = 0 := by rw [Equiv.symm_apply_eq, h2]
  have hinv1 : ψ.symm x' = axisPoint 1 := by rw [Equiv.symm_apply_eq, h3]
  have hb : ∀ σ : Site → Bool, bondSpin 0 x' (fun y => σ (ψ.symm y)) = bondSpin 0 (axisPoint 1) σ := fun σ => by
    simp only [bondSpin, hinv0, hinv1]
  have hm : couplingMean (coupling β) (bondSpin 0 x') = couplingMean (coupling β) (bondSpin 0 (axisPoint 1)) := by
    rw [← couplingMean_symm hin hβ hβc ψ h1 (isLocal_bondSpin 0 x')]
    simp only [hb]
  have hs : ∀ σ : Site → Bool, smearAt r 0 φ.1 (fun y => σ (ψ.symm y)) = smearAt r 0 φ.1 σ := fun σ => by
    rw [smearAt, smearAt]
    congr 1
    rw [← ψ.tsum_eq]
    refine tsum_congr fun y => ?_
    rw [Equiv.symm_apply_apply, sub_zero, sub_zero]
    congr 1
    refine hφ.radial _ _ ?_
    rw [norm_scaled hr, norm_scaled hr, h4]
  have hl : IsLocal fun σ => centred (coupling β) (bondSpin 0 x') σ * smearAt r 0 φ.1 σ ^ 2 := by
    have h5 := isLocal_polyAt hr 0 (squarePoly φ)
    rw [polyAt_squarePoly] at h5
    exact (isLocal_centred_bondSpin _ _ _).mul' h5
  rw [bondPair, ← couplingMean_symm hin hβ hβc ψ h1 hl, bondPair]
  congr 1
  funext σ
  rw [centred, centred, hb, hs, hm]

/-! ### Translation -/

theorem polyAt_shift (r : ℝ) (x : Site) (P : TestPoly) (σ : Site → Bool) :
    polyAt r x P (fun y => σ (y - x)) = polyAt r 0 P σ := by
  rw [polyAt, polyAt]
  congr 1
  refine congrArg _ (funext fun f => ?_)
  rw [smearAt, smearAt]
  congr 1
  rw [← (Equiv.addRight x).tsum_eq]
  refine tsum_congr fun y => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, sub_zero]

theorem isLocal_shift {F : (Site → Bool) → ℝ} (hF : IsLocal F) (x : Site) : IsLocal fun σ => F fun y => σ (y - x) := by
  classical
  obtain ⟨m, hm⟩ := hF
  refine isLocal_of_dependsOn (A := (cube m).image fun y => y - x) fun σ τ h => hm fun y hy => ?_
  exact h (y - x) (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hy)))

theorem critBond_shift (x x' : Site) (σ : Site → Bool) :
    critBond x x' (fun y => σ (y - x)) = critBond 0 (x' - x) σ := by
  have h1 : ∀ τ : Site → Bool, bondSpin x x' (fun y => τ (y - x)) = bondSpin 0 (x' - x) τ := fun τ => by
    simp only [bondSpin, sub_self]
  rw [critBond, critBond, centred, centred, h1, couplingMean_critical_translate x (isLocal_bondSpin x x')]
  simp only [h1]

theorem adjacent_sub_zero {x x' : Site} (h : Adjacent x x') : Adjacent 0 (x' - x) := by
  have h1 := (adjacent_sub x x' x).mpr h
  rwa [sub_self] at h1

theorem critNorm_shift {F : (Site → Bool) → ℝ} (hF : IsLocal F) (x : Site) :
    couplingNorm (coupling criticalCoupling) (fun σ => F fun y => σ (y - x))
      = couplingNorm (coupling criticalCoupling) F := by
  refine (sq_eq_sq₀ (couplingNorm_nonneg _ _) (couplingNorm_nonneg _ _)).mp ?_
  rw [couplingNorm_sq, couplingNorm_sq]
  exact (couplingMean_critical_translate x (hF.comp_real fun y => y ^ 2)).symm

/-! ### The rule -/

/-- What the later steps use about critical bonds: `D(r)` is comparable to the prediction norm, and one
polynomial in smears, multiplied by `D(r)`, predicts every bond from the distance `r` on. -/
structure BondRule (b : ℝ) (φ : CTest) (D : ℝ → ℝ) (c C : ℝ) : Prop where
  shell : IsShellTest b φ
  low : 0 < c
  high : 0 < C
  pos : ∀ᶠ r in atTop, 0 < D r
  compare : ∀ᶠ r in atTop, c * critNorm r ≤ D r ∧ D r ≤ C * critNorm r
  square : ∀ r, 0 < r → critMean (fun σ => critBond 0 (axisPoint 1) σ * polyAt r 0 (squarePoly φ) σ) = D r
  rule : ∀ κ : ℝ, 0 < κ → ∃ P : TestPoly, P ∈ MvPolynomial.supported ℝ (ballTests 1) ∧ limitMean P = 0 ∧
    ∀ g : Space ≃ₗᵢ[ℝ] Space, ∀ᶠ r in atTop, ∀ x x', Adjacent x x' → ∀ F : (Site → Bool) → ℝ, IsLocal F →
      DependsOn F {y | r ≤ ‖scaled 1 (y - x)‖} →
        |critMean (fun σ => critBond x x' σ * F σ)
          - D r * critMean fun σ => polyAt r x (MvPolynomial.rename (pullCTest g.toAffineIsometryEquiv) P) σ * F σ|
          ≤ κ * D r * couplingNorm (coupling criticalCoupling) F

theorem exists_bondRule (hin : ThermalInputs Δ E) :
    ∃ (b : ℝ) (φ : CTest) (D : ℝ → ℝ) (c C : ℝ), BondRule b φ D c C := by
  obtain ⟨φ, b, c, C, -, hφ, hc, hC, hcomp, hrule⟩ := exists_bond_polynomial hin
  have hcrit : NearCritical atTop (fun _ : ℝ => criticalCoupling) (fun r : ℝ => r) :=
    nearCritical_critical hin.critical tendsto_id
  have hsymm : ∀ r, 0 < r → ∀ x', Adjacent 0 x' → bondPair (coupling criticalCoupling) x' φ r
      = bondPair (coupling criticalCoupling) (axisPoint 1) φ r := fun r hr x' hx =>
    bondPair_symm hin.critical criticalCoupling_nonneg le_rfl hr hφ hx
  refine ⟨b, φ, fun r => bondPair (coupling criticalCoupling) (axisPoint 1) φ r, c, C, hφ, hc, hC, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hcomp atTop _ _ hcrit] with r hr
    obtain ⟨h1, h2, -⟩ := hr (axisPoint 1) adjacent_zero_axisPoint
    exact (mul_pos hc h1).trans_le h2
  · filter_upwards [hcomp atTop _ _ hcrit] with r hr
    exact (hr (axisPoint 1) adjacent_zero_axisPoint).2
  · intro r _
    rw [polyAt_squarePoly]
    rfl
  · intro κ hκ
    obtain ⟨P, hP1, hP2, -, hP⟩ := hrule κ hκ
    refine ⟨P, hP1, hP2, fun g => ?_⟩
    filter_upwards [hP g atTop _ _ hcrit, eventually_gt_atTop 0] with r hr hr0 x x' hx F hF hFd
    have hx0 := adjacent_sub_zero hx
    have hFd' : DependsOn (fun σ : Site → Bool => F fun y => σ (y - x)) {y | r ≤ ‖scaled 1 (y - 0)‖} := by
      intro σ τ h
      refine hFd fun y hy => h (y - x) ?_
      rw [mem_setOf_eq, sub_zero]
      exact hy
    have h1 := hr (x' - x) hx0 _ (isLocal_shift hF x) hFd'
    rw [hsymm r hr0 _ hx0, critNorm_shift hF x] at h1
    have h2 : critMean (fun σ => critBond x x' σ * F σ)
        = critMean fun σ => critBond 0 (x' - x) σ * F fun y => σ (y - x) := by
      rw [critMean, couplingMean_critical_translate x ((isLocal_centred_bondSpin _ x x').mul' hF)]
      exact congrArg _ (funext fun σ => congrArg (· * _) (critBond_shift x x' σ))
    have h3 : critMean (fun σ => polyAt r x (MvPolynomial.rename (pullCTest g.toAffineIsometryEquiv) P) σ * F σ)
        = critMean fun σ => polyAt r 0 (MvPolynomial.rename (pullCTest g.toAffineIsometryEquiv) P) σ
          * F fun y => σ (y - x) := by
      rw [critMean, couplingMean_critical_translate x ((isLocal_polyAt hr0 x _).mul' hF)]
      exact congrArg _ (funext fun σ => congrArg (· * _) (polyAt_shift r x _ σ))
    rw [h2, h3]
    exact h1

end IsingMag
