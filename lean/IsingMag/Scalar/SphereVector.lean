-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Scalar.Correlation
public import IsingMag.Units.BondVector

/-!
# The vector of the variable of the bond

* `BondRule.tendsto_origin`: the pairing of the bond at the origin with a polynomial outside a ball.
* `BondRule.exists_variable_vector`: the means of `V` with products of smears outside the unit ball are the pairings
  of a multiple of the eigenvector `v` with the inverted products.
* `BondRule.exponent_eq`: the exponent of `D(r)` is `-E`.
* `BondRule.coupling_pos`: the coupling of this multiple to two spins is positive.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

variable {Δ E b c C : ℝ} {φ : CTest} {Dn : ℝ → ℝ}

theorem zoomField_one (Δ : ℝ) (ω : TemperedField) : zoomField Δ 1 0 ω = ω := by
  refine DFunLike.ext _ _ fun f => ?_
  have h1 : pullTest (AffineIsometryEquiv.constVAdd ℝ Space (-0)) (dilateTest 1 f) = f := by
    ext x
    change dilateTest 1 f (-0 + x) = f x
    rw [dilateTest_eq one_pos, neg_zero, zero_add, inv_one, one_smul]
  rw [zoomField_eq, Real.one_rpow, one_smul]
  change ω (pullTest (AffineIsometryEquiv.constVAdd ℝ Space (-0)) (dilateTest 1 f)) = ω f
  rw [h1]

/-- Tests that vanish in a ball about the origin. -/
def offOrigin (η : ℝ) : Set CTest := {f | ∀ x, ‖x‖ ≤ η → f.1 x = 0}

theorem mem_offOrigin {η : ℝ} {f : CTest} : f ∈ offOrigin η ↔ ∀ x, ‖x‖ ≤ η → f.1 x = 0 := Iff.rfl

theorem offOrigin_away {η : ℝ} {Q : TestPoly} (hQ : Q ∈ MvPolynomial.supported ℝ (offOrigin η)) :
    Q ∈ MvPolynomial.supported ℝ (awayTests (fun _ : Fin 1 => (0 : Space)) Finset.univ η) := by
  have h0 : offOrigin η ⊆ awayTests (fun _ : Fin 1 => (0 : Space)) Finset.univ η := by
    intro f hf j _ x hx
    exact mem_offOrigin.mp hf x (by simpa using hx)
  exact MvPolynomial.supported_mono h0 hQ

theorem dependsOn_offOrigin {η r : ℝ} (hr : 0 < r) (hη : 1 ≤ η) {Q : TestPoly}
    (hQ : Q ∈ MvPolynomial.supported ℝ (offOrigin η)) : DependsOn (polyAt r 0 Q) {y | r ≤ ‖scaled 1 (y - 0)‖} := by
  refine dependsOn_weaken (dependsOn_polyAt_region (U := {x | η < ‖x‖}) (MvPolynomial.supported_mono
    (fun f hf x hx => mem_offOrigin.mp hf x (not_lt.mp hx)) hQ)) fun w hw => ?_
  have h1 := norm_scaled_one_sub hr w 0
  simp only [scaled_zero, sub_zero] at h1
  have h2 : η < ‖scaled r w‖ := hw
  change r ≤ ‖scaled 1 (w - 0)‖
  rw [sub_zero, h1]
  nlinarith

section Rule

variable (h : BondRule b φ Dn c C) (hin : ThermalInputs Δ E) {V : TemperedField → ℝ} {M : ℝ}
  (hV : BondVariable Dn V M) {θ : ℝ}
  (hθ : ∀ a, 0 < a → Tendsto (fun p : ℝ × ℝ => Dn (p.1 * p.2) / Dn p.2) (ratioFilter a) (𝓝 (a ^ θ)))

include h hin hV hθ

/-- The pairing of the bond at the origin with a polynomial outside a ball. -/
theorem BondRule.tendsto_origin {a η : ℝ} (ha : 0 < a) (haη : a < η) {Q : TestPoly}
    (hQ : Q ∈ MvPolynomial.supported ℝ (offOrigin η)) (i : Fin 3) :
    Tendsto (fun r => critMean (fun σ => labelBond (0, i) σ * polyAt r 0 Q σ) / Dn r) atTop
      (𝓝 (a ^ θ * ∫ ω, polyField Q ω * V (zoomField Δ a 0 ω) ∂criticalFieldLaw)) := by
  have h1 := h.tendsto_separated hin hV hθ (y := fun _ : Fin 1 => (0 : Space)) (s := Finset.univ) ha haη
    (fun i _ j _ hij => absurd (Subsingleton.elim i j) hij) (offOrigin_away hQ) (e := fun _ _ => ((0 : Site), i))
    fun j _ => by simp only [scaled_zero]; exact tendsto_const_nhds
  have h2 : ∫ ω, polyField Q ω * ∏ j ∈ (Finset.univ : Finset (Fin 1)), a ^ θ * V (zoomField Δ a 0 ω) ∂criticalFieldLaw
      = a ^ θ * ∫ ω, polyField Q ω * V (zoomField Δ a 0 ω) ∂criticalFieldLaw := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Finset.univ_unique, Finset.prod_singleton]
    ring
  rw [h2] at h1
  refine h1.congr fun r => ?_
  rw [bondMean, Finset.card_univ, Fintype.card_fin, pow_one]
  congr 1
  refine congrArg _ (funext fun σ => ?_)
  simp only [Finset.univ_unique, Finset.prod_singleton]
  ring

theorem BondRule.tendsto_origin_one {η : ℝ} (hη : 1 < η) {Q : TestPoly}
    (hQ : Q ∈ MvPolynomial.supported ℝ (offOrigin η)) (i : Fin 3) :
    Tendsto (fun r => critMean (fun σ => labelBond (0, i) σ * polyAt r 0 Q σ) / Dn r) atTop
      (𝓝 (∫ ω, polyField Q ω * V ω ∂criticalFieldLaw)) := by
  have h1 := h.tendsto_origin hin hV hθ one_pos hη hQ i
  simpa only [Real.one_rpow, one_mul, zoomField_one] using h1

end Rule

/-! ### The inverted products -/

/-- The product of the smears with the inverted tests. -/
noncomputable def invPoly (Δ : ℝ) {n : ℕ} (f : Fin n → OffTest) : TestPoly := testsPoly fun i => (invTest Δ (f i)).toC

theorem invPoly_eq (Δ : ℝ) {n : ℕ} (f : Fin n → OffTest) : invPoly Δ f = toTest (mapTests (invTest Δ) (spinProduct f)) := by
  rw [invPoly, testsPoly, spinProduct, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mapTests, MvPolynomial.rename_X, toTest, MvPolynomial.rename_X]

theorem polyField_invPoly (Δ : ℝ) {n : ℕ} (f : Fin n → OffTest) (ω : TemperedField) :
    polyField (invPoly Δ f) ω = ∏ i, ω (invTest Δ (f i)).1 := polyField_testsPoly _ ω

/-- Inverted tests of the open unit ball vanish in a ball of radius larger than one. -/
theorem exists_invPoly_off (hm : TestMaps Δ) {n : ℕ} {f : Fin n → OffTest}
    (hf : ∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) :
    ∃ η : ℝ, 1 < η ∧ invPoly Δ f ∈ MvPolynomial.supported ℝ (offOrigin η) := by
  have h1 : ∀ i, ∃ η' : ℝ, 1 < η' ∧ ∀ x ∈ tsupport ((invTest Δ (f i)).1 : Space → ℝ), η' ≤ ‖x‖ := fun i => by
    refine IsCompact.exists_forall_le' (show IsCompact (tsupport ((invTest Δ (f i)).1 : Space → ℝ)) from (invTest Δ (f i)).2.1)
      continuous_norm.continuousOn fun x hx => ?_
    obtain ⟨h2, h3⟩ := mem_tsupport_invTest hm hx
    have h4 : ‖invPoint x‖ < 1 := hf i h3
    rw [show ‖invPoint x‖ = ‖x‖⁻¹ from norm_invPoint x] at h4
    exact (inv_lt_one₀ (norm_pos_iff.mpr h2)).mp h4
  choose η' hη' h2 using h1
  have h3 : ∀ᶠ η in 𝓝[>] (1 : ℝ), 1 < η ∧ ∀ i, η < η' i :=
    Filter.Eventually.and self_mem_nhdsWithin (eventually_all.mpr fun i =>
      nhdsWithin_le_nhds (eventually_lt_nhds (hη' i)))
  obtain ⟨η, hη, h4⟩ := h3.exists
  refine ⟨η, hη, ?_⟩
  rw [invPoly, testsPoly]
  refine Subalgebra.prod_mem _ fun i _ => MvPolynomial.X_mem_supported.mpr (mem_offOrigin.mpr fun x hx => ?_)
  by_contra hgx
  have h5 := h2 i x (subset_tsupport _ hgx)
  linarith [h4 i]

section Vector

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)} {Q₀ : OffTest → (Fin 2 → TemperedField) → ℝ}

variable (h : BondRule b φ Dn c C) (hin : ThermalInputs Δ E) {V : TemperedField → ℝ} {M : ℝ}
  (hV : BondVariable Dn V M) {θ : ℝ}
  (hθ : ∀ a, 0 < a → Tendsto (fun p : ℝ × ℝ => Dn (p.1 * p.2) / Dn p.2) (ratioFilter a) (𝓝 (a ^ θ)))
  (hS : RadialSetup Δ E vec Ψ Ψ₂ Q₀)

include h hin hV hθ hS

/-- **The means of `V` with smears outside the unit ball** are the pairings of a multiple of `v`. -/
theorem BondRule.exists_variable_vector {v : H} (hv : HasEnergy Δ vec E v) (hv0 : v ≠ 0) (hve : IsSpinEven vec v)
    (hsimple : ∀ w : H, HasEnergy Δ vec E w → IsSpinEven vec w → ∃ a : ℝ, w = a • v) :
    ∃ q : ℝ, q ≠ 0 ∧ ∀ (n : ℕ) (f : Fin n → OffTest), (∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) →
      ∫ ω, polyField (invPoly Δ f) ω * V ω ∂criticalFieldLaw = ⟪q • v, vec n fun i => (f i).1⟫_ℝ := by
  obtain ⟨c', φ', b', c₁, C₁, hc', hφ', hc₁, -, hcomp, hrule⟩ := exists_bond_vector hS hin hv hv0 hve hsimple
  have hnear := nearCritical_critical (l := (atTop : Filter ℝ)) (R := fun r => r) hin.critical tendsto_id
  have hadj : Adjacent 0 (bondEnd ((0 : Site), (0 : Fin 3))) := adjacent_bondEnd (0, 0)
  set D' : ℝ → ℝ := fun r => bondPair (coupling criticalCoupling) (bondEnd ((0 : Site), (0 : Fin 3))) φ' r with hD'
  have hsqoff : squarePoly φ' ∈ MvPolynomial.supported ℝ (offOrigin 1) :=
    Subalgebra.mul_mem _ (MvPolynomial.X_mem_supported.mpr hφ'.zero) (MvPolynomial.X_mem_supported.mpr hφ'.zero)
  have hratio0 := h.tendsto_origin hin hV hθ (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) hsqoff 0
  set ρ := (1 / 2 : ℝ) ^ θ * ∫ ω, polyField (squarePoly φ') ω * V (zoomField Δ (1 / 2) 0 ω) ∂criticalFieldLaw with hρ
  have hratio : Tendsto (fun r => D' r / Dn r) atTop (𝓝 ρ) := by
    refine hratio0.congr fun r => ?_
    rw [polyAt_squarePoly]
    rfl
  obtain ⟨N, hN, hNlim⟩ := h.exists_norm_limit hin
  have hρ0 : 0 < ρ := by
    refine lt_of_lt_of_le (mul_pos hc₁ hN) (le_of_tendsto_of_tendsto ((hNlim 0).const_mul c₁) hratio ?_)
    filter_upwards [hcomp atTop _ _ hnear, h.pos] with r h1 h2
    have h3 := (h1 _ hadj).2.1
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right h3 h2.le
  refine ⟨ρ * c', mul_ne_zero hρ0.ne' hc', fun n f hf => ?_⟩
  obtain ⟨η, hη, hoff⟩ := exists_invPoly_off hS.maps hf
  have hlim := h.tendsto_origin_one hin hV hθ hη hoff 0
  set G := invPoly Δ f with hG
  set I := ∫ ω, polyField G ω * V ω ∂criticalFieldLaw with hI
  have hcrit := criticalLimit_critical hin.critical (tendsto_id (α := ℝ) (x := atTop))
  have hvec : vec n (fun i => (f i).1) = Ψ (spinProduct f) := hS.vec_eq f hf
  have hspin : InRegion unitBall (spinProduct f) := Subalgebra.prod_mem _ fun i _ => MvPolynomial.X_mem_supported.mpr (hf i)
  set NG := |limitMean (G * G)| + 2 with hNG
  have hNG0 : 0 < NG := by positivity
  have hest : ∀ κ : ℝ, 0 < κ → |I - ⟪(ρ * c') • v, vec n fun i => (f i).1⟫_ℝ|
      ≤ κ * (ρ * NG + ρ * ‖vec n fun i => (f i).1‖) := by
    intro κ hκ
    obtain ⟨P, hP1, hP2, hP3⟩ := hrule κ hκ
    have h4 : limitMean (toTest P * G) = ⟪Ψ P, vec n fun i => (f i).1⟫_ℝ := by
      rw [hvec, real_inner_comm, inner_realization hS.maps hS.one hspin hP1, hG, invPoly_eq, ← map_mul, limitMean_toTest,
        mul_comm]
    have h5 : |I - ρ * limitMean (toTest P * G)| ≤ κ * ρ * NG := by
      have h6 := (hlim.sub (hratio.mul (hcrit.tendsto_polyAt hin.critical (toTest P * G)))).abs
      refine le_of_tendsto_of_tendsto h6 ((hratio.const_mul κ).mul_const NG) ?_
      filter_upwards [hP3 atTop _ _ hnear, h.pos, eventually_gt_atTop 0, hcrit.eventually_norm_le hin.critical G,
        hcomp atTop _ _ hnear] with r h7 h8 h9 h10 h11
      have h12 := h7 _ hadj (polyAt r 0 G) (isLocal_polyAt h9 0 G) (dependsOn_offOrigin h9 hη.le hoff)
      have hD0 : 0 ≤ D' r := (mul_nonneg hc₁.le (h11 _ hadj).1.le).trans (h11 _ hadj).2.1
      simp only [id_eq, polyAt_mul]
      rw [show critMean (fun σ => labelBond (0, 0) σ * polyAt r 0 G σ) / Dn r - D' r / Dn r * couplingMean
          (coupling criticalCoupling) (fun σ => polyAt r 0 (toTest P) σ * polyAt r 0 G σ)
        = (critMean (fun σ => labelBond (0, 0) σ * polyAt r 0 G σ) - D' r * couplingMean (coupling criticalCoupling)
          fun σ => polyAt r 0 (toTest P) σ * polyAt r 0 G σ) / Dn r by ring, abs_div, abs_of_pos h8, div_le_iff₀ h8]
      refine h12.trans ?_
      calc κ * D' r * couplingNorm (coupling criticalCoupling) (polyAt r 0 G) ≤ κ * D' r * NG :=
            mul_le_mul_of_nonneg_left h10 (mul_nonneg hκ.le hD0)
        _ = κ * (D' r / Dn r) * NG * Dn r := by field_simp
    have h6 : |ρ * limitMean (toTest P * G) - ⟪(ρ * c') • v, vec n fun i => (f i).1⟫_ℝ|
        ≤ ρ * (κ * ‖vec n fun i => (f i).1‖) := by
      rw [h4, mul_smul, real_inner_smul_left, ← mul_sub, ← inner_sub_left, abs_mul, abs_of_pos hρ0]
      refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) hρ0.le
      exact mul_le_mul_of_nonneg_right hP2 (norm_nonneg _)
    refine (abs_sub_le _ (ρ * limitMean (toTest P * G)) _).trans ((add_le_add h5 h6).trans (le_of_eq ?_))
    ring
  have hzero : |I - ⟪(ρ * c') • v, vec n fun i => (f i).1⟫_ℝ| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set B := ρ * NG + ρ * ‖vec n fun i => (f i).1‖ with hB
    have hB0 : 0 ≤ B := by positivity
    refine (hest (ε / (B + 1)) (by positivity)).trans ?_
    rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

omit h hin hV hθ in
/-- A nonzero vector pairs with some product of tests in the unit ball. -/
theorem exists_pairing_ne_zero {w : H} (hw : w ≠ 0) : ∃ (n : ℕ) (f : Fin n → OffTest),
    (∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) ∧ ⟪w, vec n fun i => (f i).1⟫_ℝ ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  refine hw ?_
  have h1 : w ∈ (Submodule.span ℝ {u | ∃ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)), (∀ i, BallTest (f i)) ∧ u = vec k f})ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨k, f, hf, rfl⟩ := hu
      exact hcon k (fun i => ⟨f i, (hf i).1, fun h0 => ((hf i).2 h0).1 rfl⟩) fun i x hx => ((hf i).2 hx).2
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]
  have h2 := (Submodule.topologicalClosure_eq_top_iff).mp hS.space.dense
  rw [h2] at h1
  exact (Submodule.mem_bot ℝ).mp h1

/-- **The exponent of `D(r)` is `-E`.** -/
theorem BondRule.exponent_eq {w : H} (hw : HasEnergy Δ vec E w) (hw0 : w ≠ 0)
    (hpair : ∀ (n : ℕ) (f : Fin n → OffTest), (∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) →
      ∫ ω, polyField (invPoly Δ f) ω * V ω ∂criticalFieldLaw = ⟪w, vec n fun i => (f i).1⟫_ℝ) : θ = -E := by
  obtain ⟨n, f, hf, hne⟩ := exists_pairing_ne_zero hS hw0
  have hm := hS.maps
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  set f' : Fin n → OffTest := fun i => scaleTest Δ (1 / 2) (f i) with hf'
  have hf'b : ∀ i, tsupport ((f' i).1 : Space → ℝ) ⊆ unitBall := fun i x hx => by
    have h1 : ‖(1 / 2 : ℝ)⁻¹ • x‖ < 1 := hf i (mem_tsupport_scaleTest hm ha hx)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le] at h1
    change ‖x‖ < 1
    norm_num at h1
    linarith [norm_nonneg x]
  have hmove : MvPolynomial.rename (moveTest Δ (1 / 2) 0) (invPoly Δ f') = invPoly Δ f := by
    rw [invPoly, testsPoly, map_prod, invPoly, testsPoly]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [MvPolynomial.rename_X, moveTest_toC hm ha, hf', invTest_scaleTest hm ha,
      scaleTest_scaleTest hm ha (inv_pos.mpr ha), mul_inv_cancel₀ ha.ne', scaleTest_one hm]
  obtain ⟨η, hη, hoff⟩ := exists_invPoly_off hm hf
  have h1 := h.tendsto_origin_one hin hV hθ hη hoff 0
  have h2 := h.tendsto_origin hin hV hθ ha (by linarith) hoff 0
  have h3 := tendsto_nhds_unique h1 h2
  have h4 : ∫ ω, polyField (invPoly Δ f) ω * V (zoomField Δ (1 / 2) 0 ω) ∂criticalFieldLaw
      = ∫ ω, polyField (invPoly Δ f') ω * V ω ∂criticalFieldLaw := by
    conv_rhs => rw [← map_zoomField hin.critical ha 0]
    rw [integral_map (f := fun ω => polyField (invPoly Δ f') ω * V ω)
      (continuous_zoomField Δ (1 / 2) 0).measurable.aemeasurable
      ((continuous_polyField (invPoly Δ f')).measurable.mul hV.measurable).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [polyField_zoomField ha, hmove]
  have h5 : ⟪w, vec n fun i => (f' i).1⟫_ℝ = (1 / 2 : ℝ) ^ E * ⟪w, vec n fun i => (f i).1⟫_ℝ :=
    hw (1 / 2) ha (by norm_num) n _ _ (fun i => ballTest_of_subset (f i) (hf i))
      fun i x => scaleTest_apply hm ha (f i) x
  rw [h4, hpair n f hf, hpair n f' hf'b, h5, ← mul_assoc, ← Real.rpow_add ha] at h3
  have h6 : (1 / 2 : ℝ) ^ (θ + E) = 1 := by
    have h7 : ((1 / 2 : ℝ) ^ (θ + E) - 1) * ⟪w, vec n fun i => (f i).1⟫_ℝ = 0 := by
      rw [sub_mul, one_mul, ← h3, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h7).resolve_right hne)
  have h8 := congrArg Real.log h6
  rw [Real.log_rpow ha, Real.log_one] at h8
  have h9 : Real.log (1 / 2) ≠ 0 := by
    rw [one_div, Real.log_inv]
    exact neg_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  linarith [(mul_eq_zero.mp h8).resolve_right h9]

end Vector

/-! ### The sign of the coupling -/

/-- The covariance of a critical bond with two smears of nonnegative tests is nonnegative. -/
theorem critMean_bond_smears_nonneg {r : ℝ} (hr : 0 < r) (e : Site × Fin 3) {f g : CTest} (hf : ∀ x, 0 ≤ f.1 x)
    (hg : ∀ x, 0 ≤ g.1 x) (hs : 0 ≤ criticalScale r) :
    0 ≤ critMean fun σ => labelBond e σ * (smearAt r 0 f.1 σ * smearAt r 0 g.1 σ) := by
  obtain ⟨L, -, -, -, hL, -⟩ := f.exists_bound
  obtain ⟨L', -, -, -, hL', -⟩ := g.exists_bound
  have h1 : (fun σ => labelBond e σ * (smearAt r 0 f.1 σ * smearAt r 0 g.1 σ)) = fun σ => ∑ q ∈ smearBox L r ×ˢ smearBox L' r,
      ((criticalScale r)⁻¹ * f.1 (scaled r q.1) * ((criticalScale r)⁻¹ * g.1 (scaled r q.2)))
        * (labelBond e σ * bondSpin q.1 q.2 σ) := by
    funext σ
    rw [smearAt_eq_box hr hL, smearAt_eq_box hr hL', mul_mul_mul_comm, Finset.sum_mul_sum, ← Finset.sum_product',
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [bondSpin]
    ring
  have hloc : ∀ q : Site × Site, IsLocal fun σ => labelBond e σ * bondSpin q.1 q.2 σ := fun q =>
    (isLocal_labelBond e).mul' (isLocal_bondSpin _ _)
  rw [h1, critMean, couplingMean_sum _ _ _ fun q _ => (hloc q).const_mul' _]
  refine Finset.sum_nonneg fun q _ => ?_
  rw [couplingMean_const_mul]
  refine mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hs) (hf _)) (mul_nonneg (inv_nonneg.mpr hs) (hg _))) ?_
  have h2 := unit_couplingMean_pair_mul isCoupling_critical' e.1 (bondEnd e) q.1 q.2
  have hb := isLocal_bondSpin e.1 (bondEnd e)
  have hq := isLocal_bondSpin q.1 q.2
  have h3 : (couplingMean (coupling criticalCoupling) fun σ => labelBond e σ * bondSpin q.1 q.2 σ)
      = (couplingMean (coupling criticalCoupling) fun σ => bondSpin e.1 (bondEnd e) σ * bondSpin q.1 q.2 σ)
        - couplingMean (coupling criticalCoupling) (bondSpin e.1 (bondEnd e))
          * couplingMean (coupling criticalCoupling) (bondSpin q.1 q.2) := by
    have h4 : (fun σ => labelBond e σ * bondSpin q.1 q.2 σ) = fun σ => bondSpin e.1 (bondEnd e) σ * bondSpin q.1 q.2 σ
        - couplingMean (coupling criticalCoupling) (bondSpin e.1 (bondEnd e)) * bondSpin q.1 q.2 σ :=
      funext fun σ => sub_mul _ _ _
    rw [h4, couplingMean_sub _ (hb.mul' hq) (hq.const_mul' _), couplingMean_const_mul]
  rw [h3]
  exact sub_nonneg.mpr h2

/-- Two nonnegative tests in the unit ball with a positive double integral. -/
theorem exists_positive_pair (Δ E : ℝ) : ∃ f g : OffTest, tsupport (f.1 : Space → ℝ) ⊆ unitBall ∧
    tsupport (g.1 : Space → ℝ) ⊆ unitBall ∧ Disjoint (tsupport (f.1 : Space → ℝ)) (tsupport (g.1 : Space → ℝ)) ∧
      (∀ x, 0 ≤ f.1 x) ∧ (∀ x, 0 ≤ g.1 x) ∧
        0 < ∫ p : Space × Space, f.1 p.1 * g.1 p.2 * ‖p.1 - p.2‖ ^ (E - 2 * Δ) := by
  set x₁ : Space := EuclideanSpace.single 0 (1 / 2) with hx₁
  set x₂ : Space := EuclideanSpace.single 1 (1 / 2) with hx₂
  have hn1 : ‖x₁‖ = 1 / 2 := by rw [hx₁]; simp
  have hn2 : ‖x₂‖ = 1 / 2 := by rw [hx₂]; simp
  have hdist : 1 / 2 ≤ ‖x₁ - x₂‖ := by
    have h1 := PiLp.norm_apply_le (x₁ - x₂) 0
    have h2 : (x₁ - x₂) 0 = 1 / 2 := by simp [hx₁, hx₂]
    rw [h2, Real.norm_of_nonneg (by norm_num)] at h1
    exact h1
  have hcut : ∀ x : Space, ‖x‖ = 1 / 2 → ∃ f : OffTest, tsupport (f.1 : Space → ℝ) ⊆ Metric.ball x (1 / 8) ∧ f.1 x = 1 ∧
      ∀ y, 0 ≤ f.1 y := fun x hx => by
    obtain ⟨χ, h1, h2, h3, h4⟩ := OverlapFilter.exists_cutoff (isCompact_singleton (x := x)) (Metric.isOpen_ball (x := x)
      (ε := 1 / 8)) (singleton_subset_iff.mpr (Metric.mem_ball_self (by norm_num)))
    refine ⟨⟨χ, h1, fun h0 => ?_⟩, h2, h3 x rfl, fun y => (h4 y).1⟩
    have h5 := Metric.mem_ball.mp (h2 h0)
    rw [dist_zero_left, hx] at h5
    norm_num at h5
  obtain ⟨f, hf, hf1, hf0⟩ := hcut x₁ hn1
  obtain ⟨g, hg, hg1, hg0⟩ := hcut x₂ hn2
  have hball : ∀ x : Space, ‖x‖ = 1 / 2 → Metric.ball x (1 / 8) ⊆ unitBall := fun x hx y hy => by
    have h1 := Metric.mem_ball.mp hy
    rw [dist_eq_norm] at h1
    have h2 := norm_le_insert' y x
    change ‖y‖ < 1
    linarith
  have hfar : ∀ x ∈ tsupport (f.1 : Space → ℝ), ∀ y ∈ tsupport (g.1 : Space → ℝ), 1 / 4 ≤ ‖x - y‖ := fun x hx y hy => by
    have h1 := Metric.mem_ball.mp (hf hx)
    have h2 := Metric.mem_ball.mp (hg hy)
    rw [dist_eq_norm] at h1 h2
    have h3 : x₁ - x₂ = (x - y) - (x - x₁) + (y - x₂) := by abel
    have h4 : ‖x₁ - x₂‖ ≤ ‖x - y‖ + ‖x - x₁‖ + ‖y - x₂‖ := by
      rw [h3]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    linarith
  refine ⟨f, g, hf.trans (hball _ hn1), hg.trans (hball _ hn2), Set.disjoint_left.mpr fun x hx hx' => ?_, hf0, hg0, ?_⟩
  · have h1 := hfar x hx x hx'
    rw [sub_self, norm_zero] at h1
    norm_num at h1
  set P : Space × Space → ℝ := fun p => f.1 p.1 * g.1 p.2 * (max ‖p.1 - p.2‖ (1 / 4)) ^ (E - 2 * Δ) with hP
  have hPe : (fun p : Space × Space => f.1 p.1 * g.1 p.2 * ‖p.1 - p.2‖ ^ (E - 2 * Δ)) = P := by
    funext p
    simp only [hP]
    by_cases h1 : p.1 ∈ tsupport (f.1 : Space → ℝ)
    · by_cases h2 : p.2 ∈ tsupport (g.1 : Space → ℝ)
      · rw [max_eq_left (hfar _ h1 _ h2)]
      · rw [image_eq_zero_of_notMem_tsupport h2, mul_zero, zero_mul, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul, zero_mul, zero_mul]
  have hPc : Continuous P := by
    refine ((f.1.continuous.comp continuous_fst).mul (g.1.continuous.comp continuous_snd)).mul ?_
    refine Continuous.rpow_const (by fun_prop) fun p => Or.inl ?_
    have : (0 : ℝ) < max ‖p.1 - p.2‖ (1 / 4) := lt_max_of_lt_right (by norm_num)
    exact this.ne'
  have hPs : HasCompactSupport P := by
    refine HasCompactSupport.intro (IsCompact.prod f.2.1 g.2.1) fun p hp => ?_
    simp only [hP]
    rcases not_and_or.mp hp with h1 | h1
    · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport h1, mul_zero, zero_mul]
  rw [hPe]
  refine hPc.integral_pos_of_hasCompactSupport_nonneg_nonzero hPs (fun p => ?_) (x := (x₁, x₂)) ?_
  · exact mul_nonneg (mul_nonneg (hf0 _) (hg0 _)) (Real.rpow_nonneg (le_max_of_le_right (by norm_num)) _)
  · simp only [hP, hf1, hg1, one_mul]
    exact (Real.rpow_pos_of_pos (lt_max_of_lt_right (by norm_num)) _).ne'

section Coupling

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)} {Q₀ : OffTest → (Fin 2 → TemperedField) → ℝ}

/-- **The coupling is positive.** -/
theorem BondRule.coupling_pos (h : BondRule b φ Dn c C) (hin : ThermalInputs Δ E) {V : TemperedField → ℝ} {M : ℝ}
    (hV : BondVariable Dn V M) {θ : ℝ}
    (hθ : ∀ a, 0 < a → Tendsto (fun p : ℝ × ℝ => Dn (p.1 * p.2) / Dn p.2) (ratioFilter a) (𝓝 (a ^ θ)))
    (hS : RadialSetup Δ E vec Ψ Ψ₂ Q₀) {w : H}
    (hpair : ∀ (n : ℕ) (f : Fin n → OffTest), (∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) →
      ∫ ω, polyField (invPoly Δ f) ω * V ω ∂criticalFieldLaw = ⟪w, vec n fun i => (f i).1⟫_ℝ)
    {C₀ : ℝ} (hC₀ : C₀ ≠ 0) (hcoup : HasPairCoupling Δ vec E w C₀) : 0 < C₀ := by
  obtain ⟨f, g, hf, hg, hdisj, hf0, hg0, hpos⟩ := exists_positive_pair Δ E
  have hm := hS.maps
  have hball : ∀ i, tsupport ((![f, g] i).1 : Space → ℝ) ⊆ unitBall := fun i => by
    fin_cases i
    · exact hf
    · exact hg
  obtain ⟨η, hη, hoff⟩ := exists_invPoly_off hm hball
  have h1 := h.tendsto_origin_one hin hV hθ hη hoff 0
  rw [hpair 2 _ hball] at h1
  have h2 : (fun i => (![f, g] i).1) = ![f.1, g.1] := by
    funext i
    fin_cases i <;> rfl
  rw [h2, hcoup f.1 g.1 (ballTest_of_subset f hf) (ballTest_of_subset g hg) hdisj] at h1
  have hinv : ∀ f : OffTest, (∀ x, 0 ≤ f.1 x) → ∀ x, 0 ≤ (invTest Δ f).toC.1 x := fun f hf x => by
    change 0 ≤ (invTest Δ f).1 x
    rcases eq_or_ne x 0 with rfl | hx
    · rw [offTest_zero_apply]
    · rw [invTest_apply hm _ hx]
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf _)
  have h3 : 0 ≤ C₀ * ∫ p : Space × Space, f.1 p.1 * g.1 p.2 * ‖p.1 - p.2‖ ^ (E - 2 * Δ) := by
    refine ge_of_tendsto h1 ?_
    filter_upwards [h.pos, eventually_ge_atTop 1] with r h4 h5
    refine div_nonneg ?_ h4.le
    have h6 := critMean_bond_smears_nonneg (by linarith : 0 < r) (0, 0) (hinv f hf0) (hinv g hg0) (criticalScale_pos h5).le
    refine h6.trans (le_of_eq (congrArg _ (funext fun σ => ?_)))
    rw [invPoly, polyAt_testsPoly]
    simp only [Fin.prod_univ_two]
    rfl
  rcases lt_or_gt_of_ne hC₀ with h4 | h4
  · nlinarith
  · exact h4

end Coupling

end IsingMag
