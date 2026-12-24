-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.ShellPair
public import IsingMag.Limit.TestPoly
public import IsingMag.Limit.TopPolynomial

/-!
# Families of couplings and radii below the scale of the first loss

`NearCritical`: the couplings `β i` tend to the critical one so fast that the pair function is stable, at
every tolerance, through every multiple of the radius `R i`.  Then the moments of smears at the radius `R i`
have the critical limits.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E : ℝ} {ι : Type*} {l : Filter ι} {β R : ι → ℝ} {J : ι → Site → Site → ℝ}

/-- The radii `R i` stay below the scale at which the pair function of `β i` leaves the critical one. -/
structure NearCritical (l : Filter ι) (β R : ι → ℝ) : Prop where
  limit : CriticalLimit l (fun i => coupling (β i)) R
  le : ∀ᶠ i in l, β i ≤ criticalCoupling
  tends : Tendsto β l (𝓝 criticalCoupling)
  stable : ∀ δ K : ℝ, 0 < δ → ∀ᶠ i in l, ∃ N : ℕ, K * R i ≤ N ∧ IsStableThrough (β i) δ N

theorem nearCritical_critical (hin : CriticalInputs Δ) (hR : Tendsto R l atTop) :
    NearCritical l (fun _ => criticalCoupling) R where
  limit := criticalLimit_critical hin hR
  le := Eventually.of_forall fun _ => le_rfl
  tends := tendsto_const_nhds
  stable δ K hδ := Eventually.of_forall fun i => ⟨⌈K * R i⌉₊, Nat.le_ceil _, isStableThrough_critical δ hδ.le _⟩

theorem NearCritical.admissible (h : NearCritical l β R) {δ₀ t₁ : ℝ} (hδ : 0 < δ₀) (ht : 0 < t₁) (R₁ : ℕ)
    (K : ℝ) : ∀ᶠ i in l, ∃ N : ℕ, K * R i ≤ N ∧ Admissible δ₀ t₁ R₁ (criticalCoupling - β i) N := by
  filter_upwards [h.stable δ₀ (max K 1) hδ, h.le, h.limit.scale.eventually_ge_atTop (R₁ : ℝ),
    h.limit.scale.eventually_ge_atTop 0,
    h.tends.eventually (lt_mem_nhds (show criticalCoupling - t₁ < criticalCoupling by linarith))]
    with i ⟨N, hN, hs⟩ hle hR hR0 ht'
  refine ⟨N, (mul_le_mul_of_nonneg_right (le_max_left _ _) hR0).trans hN, by linarith, by linarith, ?_, ?_⟩
  · have h1 : 1 * R i ≤ max K 1 * R i := mul_le_mul_of_nonneg_right (le_max_right _ _) hR0
    rw [one_mul] at h1
    exact_mod_cast hR.trans (h1.trans hN)
  · rwa [sub_sub_cancel]

theorem isCoupling_family {β : ℝ} (h : β ≤ criticalCoupling) :
    IsCoupling (criticalCoupling - (criticalCoupling - β)) criticalCoupling (coupling β) :=
  isCoupling_coupling (by linarith) h

/-! ### Polynomials from finitely many tests -/

theorem polyAt_rename {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (f : Fin n → CTest) (r : ℝ) (x : Site) :
    polyAt r x (MvPolynomial.rename f P) = smearPoly P (fun i => (f i).1) r x := by
  funext σ
  rw [polyAt, MvPolynomial.eval_rename]
  rfl

theorem dependsOn_smearAt {r b : ℝ} (hr : 0 < r) (x : Site) {f : CTest} (hf : ∀ y, b < ‖y‖ → f.1 y = 0) :
    DependsOn (smearAt r x f.1) {y | ‖scaled 1 (y - x)‖ ≤ b * r} := by
  intro σ τ h
  rw [smearAt, smearAt]
  congr 1
  refine tsum_congr fun y => ?_
  by_cases hy : ‖scaled 1 (y - x)‖ ≤ b * r
  · rw [h y hy]
  · rw [hf _ (by rw [norm_scaled hr, lt_div_iff₀ hr]; exact not_le.mp hy), zero_mul, zero_mul]

theorem dependsOn_polyAt {r b : ℝ} (hr : 0 < r) (x : Site) {P : TestPoly}
    (hP : P ∈ MvPolynomial.supported ℝ {f : CTest | ∀ y, b < ‖y‖ → f.1 y = 0}) :
    DependsOn (polyAt r x P) {y | ‖scaled 1 (y - x)‖ ≤ b * r} := by
  intro σ τ h
  rw [polyAt, polyAt]
  refine MvPolynomial.eval₂Hom_congr' rfl (fun f hf _ => ?_) rfl
  exact dependsOn_smearAt hr x (MvPolynomial.mem_supported.mp hP hf) h

/-- A smear of a test that vanishes in the unit ball depends on the spins outside the ball. -/
theorem dependsOn_shellSmear {b r : ℝ} (hr : 0 < r) {φ : CTest} (hφ : IsShellTest b φ) :
    DependsOn (smearAt r 0 φ.1) {y | r ≤ ‖scaled 1 (y - 0)‖} := by
  intro σ τ h
  rw [smearAt, smearAt]
  congr 1
  refine tsum_congr fun y => ?_
  by_cases hy : r ≤ ‖scaled 1 (y - 0)‖
  · rw [h y hy]
  · rw [hφ.zero _ (by rw [norm_scaled hr, div_le_iff₀ hr, one_mul]; exact (not_le.mp hy).le), zero_mul, zero_mul]

theorem RingData.Shape.hasCompactSupport {D : RingData} (h : D.Shape) (i : Fin D.arity) :
    HasCompactSupport (D.test i) := by
  refine (isCompact_closedBall (0 : Space) (Real.exp D.width)).of_isClosed_subset (isClosed_tsupport _) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (h.supp i hx).2.le

/-! ### Convergence of the second moments -/

theorem CriticalLimit.tendsto_centred_mul (h : CriticalLimit l J R) (hin : CriticalInputs Δ) (P Q : TestPoly) :
    Tendsto (fun i => couplingMean (J i) fun σ => centred (J i) (polyAt (R i) 0 P) σ * polyAt (R i) 0 Q σ) l
      (𝓝 (limitMean (P * Q) - limitMean P * limitMean Q)) := by
  refine ((h.tendsto_polyAt hin (P * Q)).sub
    ((h.tendsto_polyAt hin P).mul (h.tendsto_polyAt hin Q))).congr' ?_
  filter_upwards [h.toScaledFamily.isLocal_polyAt P, h.toScaledFamily.isLocal_polyAt Q] with i hP hQ
  rw [unit_couplingMean_centred_mul (J i) hP hQ, polyAt_mul]

theorem le_sq_add_one (x : ℝ) : x ≤ x ^ 2 + 1 := by nlinarith [sq_nonneg (x - 1)]

theorem CriticalLimit.eventually_norm_le (h : CriticalLimit l J R) (hin : CriticalInputs Δ) (P : TestPoly) :
    ∀ᶠ i in l, couplingNorm (J i) (polyAt (R i) 0 P) ≤ |limitMean (P * P)| + 2 := by
  filter_upwards [(h.tendsto_polyAt hin (P * P)).eventually_lt_const
    (show limitMean (P * P) < |limitMean (P * P)| + 1 by linarith [le_abs_self (limitMean (P * P))])] with i hi
  have h1 : couplingNorm (J i) (polyAt (R i) 0 P) ^ 2 = couplingMean (J i) (polyAt (R i) 0 (P * P)) := by
    rw [couplingNorm_sq, polyAt_mul]
    simp only [sq]
  linarith [le_sq_add_one (couplingNorm (J i) (polyAt (R i) 0 P))]

theorem CriticalLimit.eventually_centred_norm_le (h : CriticalLimit l J R) (hin : CriticalInputs Δ) (P : TestPoly) :
    ∀ᶠ i in l, couplingNorm (J i) (centred (J i) (polyAt (R i) 0 P)) ≤ |limitMean (P * P)| + 2 := by
  filter_upwards [h.eventually_norm_le hin P, h.toScaledFamily.isLocal_polyAt P] with i hi hl
  exact (couplingNorm_centred_le _ hl).trans hi

/-! ### The correlation of a bond with the square of a smear -/

/-- The covariance `D(r)` of the bond from the origin to `x'` with the square of the smear of `φ`. -/
noncomputable def bondPair (J : Site → Site → ℝ) (x' : Site) (φ : CTest) (r : ℝ) : ℝ :=
  couplingMean J fun σ => centred J (bondSpin 0 x') σ * smearAt r 0 φ.1 σ ^ 2

/-- The square of the smear as a polynomial. -/
noncomputable def squarePoly (φ : CTest) : TestPoly := MvPolynomial.X φ * MvPolynomial.X φ

theorem polyAt_squarePoly (r : ℝ) (x : Site) (φ : CTest) :
    polyAt r x (squarePoly φ) = fun σ => smearAt r x φ.1 σ ^ 2 := by
  funext σ
  simp only [squarePoly, polyAt_mul, polyAt_X, sq]

theorem dependsOn_squarePoly {b r : ℝ} (hr : 0 < r) {φ : CTest} (hφ : IsShellTest b φ) :
    DependsOn (polyAt r 0 (squarePoly φ)) {y | r ≤ ‖scaled 1 (y - 0)‖} := by
  intro σ τ h
  rw [polyAt_squarePoly]
  change smearAt r 0 φ.1 σ ^ 2 = smearAt r 0 φ.1 τ ^ 2
  rw [dependsOn_shellSmear hr hφ h]

theorem abs_bondPair_le {J : Site → Site → ℝ} (hJ : IsCoupling 0 criticalCoupling J) {x' : Site} (hx : Adjacent 0 x')
    {b r : ℝ} (hr : 4 ≤ r) {φ : CTest} (hφ : IsShellTest b φ) :
    |bondPair J x' φ r| ≤ predNorm J 0 x' r * couplingNorm J (polyAt r 0 (squarePoly φ)) := by
  have hr0 : 0 < r := by linarith
  have h1 := abs_bond_pair_le hJ hx hr (isLocal_polyAt hr0 0 (squarePoly φ)) (dependsOn_squarePoly hr0 hφ)
  rw [polyAt_squarePoly] at h1 ⊢
  exact h1

end IsingMag
