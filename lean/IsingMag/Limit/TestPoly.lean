-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.Smears
public import IsingMag.Lattice.LawLimit
public import IsingMag.Radial.Algebra

/-!
# Polynomials in smeared spins

A polynomial `P` in tests with compact support has a value `polyAt r x P` at every scale `r` and centre `x`,
and a value for the critical field.  Along a family of couplings for which the moments of smears converge
to those of the critical field, the means of all polynomials converge (`CriticalLimit.tendsto_polyAt`).
Scaling, translation and rotation of all tests do not change the mean in the limit.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped SchwartzMap

namespace IsingMag

/-- Polynomials whose variables are tests with compact support. -/
abbrev TestPoly := MvPolynomial CTest ℝ

/-- The value of a polynomial for the smears at the scale `r` about `x`. -/
noncomputable def polyAt (r : ℝ) (x : Site) (P : TestPoly) (σ : Site → Bool) : ℝ :=
  MvPolynomial.eval (fun f : CTest => smearAt r x f.1 σ) P

/-- The value of a polynomial for a distribution. -/
noncomputable def polyField (P : TestPoly) (ω : TemperedField) : ℝ := MvPolynomial.eval (fun f : CTest => ω f.1) P

/-- The mean of a polynomial for the critical field. -/
noncomputable def limitMean (P : TestPoly) : ℝ := ∫ ω, polyField P ω ∂criticalFieldLaw

section Values

variable {r : ℝ} {x : Site} {P Q : TestPoly} {f : CTest} {a : ℝ}

theorem polyAt_C : polyAt r x (MvPolynomial.C a) = fun _ => a := funext fun _ => MvPolynomial.eval_C _

theorem polyAt_X : polyAt r x (MvPolynomial.X f) = smearAt r x f.1 := funext fun _ => MvPolynomial.eval_X _

theorem polyAt_add : polyAt r x (P + Q) = fun σ => polyAt r x P σ + polyAt r x Q σ :=
  funext fun _ => map_add _ _ _

theorem polyAt_mul : polyAt r x (P * Q) = fun σ => polyAt r x P σ * polyAt r x Q σ :=
  funext fun _ => map_mul _ _ _

theorem polyAt_sub : polyAt r x (P - Q) = fun σ => polyAt r x P σ - polyAt r x Q σ :=
  funext fun _ => map_sub _ _ _

theorem isLocal_polyAt (hr : 0 < r) (x : Site) (P : TestPoly) : IsLocal (polyAt r x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [polyAt_C]; exact isLocal_const a
  | add P Q hP hQ => rw [polyAt_add]; exact hP.add' hQ
  | mul_X P f hP => rw [polyAt_mul, polyAt_X]; exact hP.mul' (smearAt_eq_sum hr x f)

end Values

variable {Δ : ℝ} {ι : Type*} {l : Filter ι} {J : ι → Site → Site → ℝ} {R : ι → ℝ}

theorem ScaledFamily.isLocal_polyAt (h : ScaledFamily l J R) (P : TestPoly) : ∀ᶠ i in l, IsLocal (polyAt (R i) 0 P) :=
  h.one_le.mono fun i hi => IsingMag.isLocal_polyAt (by linarith) 0 P

theorem ScaledFamily.tame_polyAt (h : ScaledFamily l J R) (hin : CriticalInputs Δ) (P : TestPoly) :
    Tame l J fun i => polyAt (R i) 0 P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [polyAt_C]; exact tame_const (C := |a|) (Eventually.of_forall fun _ => le_rfl)
  | add P Q hP hQ => simp only [polyAt_add]; exact hP.add hQ
  | mul_X P f hP => simp only [polyAt_mul, polyAt_X]; exact hP.mul (h.tame_smearAt hin f)

/-- A change of all smears to near ones changes the polynomial to a near one. -/
theorem ScaledFamily.near_polyAt (h : ScaledFamily l J R) (hin : CriticalInputs Δ) {ρ : ι → ℝ} {x : ι → Site}
    (m : CTest → CTest) (hm : ∀ f, IsNear l J (fun i => smearAt (ρ i) (x i) f.1) fun i => smearAt (R i) 0 (m f).1)
    (P : TestPoly) : IsNear l J (fun i => polyAt (ρ i) (x i) P) fun i => polyAt (R i) 0 (MvPolynomial.rename m P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.rename_C, polyAt_C]
    exact near_refl (Eventually.of_forall fun _ => isLocal_const a)
  | add P Q hP hQ => simp only [map_add, polyAt_add]; exact hP.add hQ
  | mul_X P f hP =>
    simp only [map_mul, MvPolynomial.rename_X, polyAt_mul, polyAt_X]
    exact hP.mul (hm f) (h.tame_polyAt hin _) (h.tame_smearAt hin _)

/-- A polynomial at a comparable scale and centre is near a fixed polynomial. -/
theorem ScaledFamily.near_polyAt_move (h : ScaledFamily l J R) (hin : CriticalInputs Δ) {ρ : ι → ℝ} {x : ι → Site}
    {a : ℝ} (ha : 0 < a) (hρ : Tendsto (fun i => ρ i / R i) l (𝓝 a)) {y : Space}
    (hx : Tendsto (fun i => scaled (R i) (x i)) l (𝓝 y)) (P : TestPoly) :
    IsNear l J (fun i => polyAt (ρ i) (x i) P) fun i => polyAt (R i) 0 (MvPolynomial.rename (moveTest Δ a y) P) :=
  h.near_polyAt hin _ (fun f => h.near_smearAt_move hin ha hρ hx f) P

/-- The moments of smears converge to those of the critical field. -/
structure CriticalLimit (l : Filter ι) (J : ι → Site → Site → ℝ) (R : ι → ℝ) : Prop extends ScaledFamily l J R where
  moments : ∀ (k : ℕ) (f : Fin k → CTest), Tendsto (fun i => couplingMean (J i) fun σ => ∏ j, smearAt (R i) 0 (f j).1 σ)
    l (𝓝 (∫ ω : TemperedField, ∏ j, ω (f j).1 ∂criticalFieldLaw))

theorem integrable_prod_field (hin : CriticalInputs Δ) {k : ℕ} (f : Fin k → CTest) :
    Integrable (fun ω : TemperedField => ∏ j, ω (f j).1) criticalFieldLaw :=
  (tendsto_moment hin Finset.univ (fun j => (f j).1) 0).1

theorem list_prod_eq {M : Type*} [CommMonoid M] {α : Type*} (L : List α) (g : α → M) :
    (L.map g).prod = ∏ j : Fin L.length, g L[j] := (Fin.prod_univ_fun_getElem L g).symm

theorem CriticalLimit.tendsto_polyAt_mul_list (h : CriticalLimit l J R) (hin : CriticalInputs Δ) (P : TestPoly) :
    ∀ L : List CTest, Integrable (fun ω => polyField P ω * (L.map fun f => ω f.1).prod) criticalFieldLaw ∧
      Tendsto (fun i => couplingMean (J i) fun σ => polyAt (R i) 0 P σ * (L.map fun f => smearAt (R i) 0 f.1 σ).prod)
        l (𝓝 (∫ ω, polyField P ω * (L.map fun f => ω f.1).prod ∂criticalFieldLaw)) := by
  have hlist : ∀ (L : List CTest), ∀ᶠ i in l, IsLocal fun σ => (L.map fun f => smearAt (R i) 0 f.1 σ).prod := by
    intro L
    filter_upwards [h.one_le] with i hi
    induction L with
    | nil => simp only [List.map_nil, List.prod_nil]; exact isLocal_const 1
    | cons f L ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (smearAt_eq_sum (by linarith) 0 f).mul' ih
  induction P using MvPolynomial.induction_on with
  | C a =>
    intro L
    have h1 : (fun ω : TemperedField => polyField (MvPolynomial.C a) ω * (L.map fun f => ω f.1).prod)
        = fun ω => a * ∏ j : Fin L.length, ω (L[j]).1 := funext fun ω => by
      rw [polyField, MvPolynomial.eval_C, list_prod_eq L fun f => ω f.1]
    rw [h1]
    refine ⟨(integrable_prod_field hin fun j : Fin L.length => L[j]).const_mul a, ?_⟩
    rw [integral_const_mul]
    refine ((h.moments L.length fun j => L[j]).const_mul a).congr fun i => ?_
    rw [← couplingMean_const_mul]
    refine congrArg _ (funext fun σ => ?_)
    rw [polyAt_C, list_prod_eq L fun f => smearAt (R i) 0 f.1 σ]
  | add P Q hP hQ =>
    intro L
    obtain ⟨h1, h2⟩ := hP L
    obtain ⟨h3, h4⟩ := hQ L
    have h5 : (fun ω => polyField (P + Q) ω * (L.map fun f => ω f.1).prod)
        = fun ω => polyField P ω * (L.map fun f => ω f.1).prod + polyField Q ω * (L.map fun f => ω f.1).prod :=
      funext fun ω => by rw [polyField, map_add, add_mul]; rfl
    rw [h5]
    refine ⟨h1.add h3, ?_⟩
    rw [integral_add h1 h3]
    refine (h2.add h4).congr' ?_
    filter_upwards [h.toScaledFamily.isLocal_polyAt P, h.toScaledFamily.isLocal_polyAt Q, hlist L] with i e1 e2 e3
    rw [← couplingMean_add _ (e1.mul' e3) (e2.mul' e3)]
    exact congrArg _ (funext fun σ => by rw [polyAt_add, add_mul])
  | mul_X P f hP =>
    intro L
    obtain ⟨h1, h2⟩ := hP (f :: L)
    have h5 : (fun ω => polyField (P * MvPolynomial.X f) ω * (L.map fun f => ω f.1).prod)
        = fun ω => polyField P ω * ((f :: L).map fun f => ω f.1).prod := funext fun ω => by
      rw [polyField, map_mul, MvPolynomial.eval_X, List.map_cons, List.prod_cons, mul_assoc]; rfl
    rw [h5]
    refine ⟨h1, h2.congr fun i => congrArg _ (funext fun σ => ?_)⟩
    rw [polyAt_mul, polyAt_X, List.map_cons, List.prod_cons, mul_assoc]

theorem CriticalLimit.tendsto_polyAt (h : CriticalLimit l J R) (hin : CriticalInputs Δ) (P : TestPoly) :
    Tendsto (fun i => couplingMean (J i) (polyAt (R i) 0 P)) l (𝓝 (limitMean P)) := by
  have h1 := (h.tendsto_polyAt_mul_list hin P []).2
  simp only [List.map_nil, List.prod_nil, mul_one] at h1
  exact h1

/-- The critical coupling, at scales that tend to infinity. -/
theorem criticalLimit_critical (hin : CriticalInputs Δ) (hR : Tendsto R l atTop) :
    CriticalLimit l (fun _ => coupling criticalCoupling) R := by
  refine ⟨⟨Eventually.of_forall fun _ => isCoupling_critical', hR⟩, fun k f => ?_⟩
  have h1 := (zero_field_moments hin k fun j => (f j).1).comp hR
  refine h1.congr' ?_
  filter_upwards [hR.eventually_ge_atTop 1] with i hi
  have h2 := integral_prod_smear criticalCoupling_nonneg (critical_plusMean hin) hi
    (f := fun j => ⇑(f j).1) fun j => test_schwartz _
  refine h2.symm.trans ?_
  change _ = ∫ σ, ∏ j, smearAt (R i) 0 (f j).1 σ ∂(fieldState criticalCoupling (fun _ => 0) : Measure (Site → Bool))
  refine integral_congr_ae (Eventually.of_forall fun σ => Finset.prod_congr rfl fun j _ => ?_)
  rw [smearAt_eq_spinSum]
  refine congrFun (congrArg spinSum (funext fun y => ?_)) σ
  rw [sub_zero]
  rfl

/-- The critical state is invariant under translations, so the centre of a polynomial does not matter. -/
theorem mean_polyAt_critical {r : ℝ} (hr : 0 < r) (x : Site) (P : TestPoly) :
    couplingMean (coupling criticalCoupling) (polyAt r x P) = couplingMean (coupling criticalCoupling) (polyAt r 0 P) := by
  rw [couplingMean_critical_translate x (isLocal_polyAt hr x P)]
  refine congrArg _ (funext fun σ => ?_)
  rw [polyAt, polyAt]
  congr 1
  refine congrArg _ (funext fun f => ?_)
  rw [smearAt, smearAt]
  congr 1
  rw [← (Equiv.addRight x).tsum_eq]
  refine tsum_congr fun y => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, sub_zero]

/-- Scaling and translation of all tests do not change the mean for the critical field. -/
theorem limitMean_move (hin : CriticalInputs Δ) {a : ℝ} (ha : 0 < a) (y : Space) (P : TestPoly) :
    limitMean (MvPolynomial.rename (moveTest Δ a y) P) = limitMean P := by
  have hR : Tendsto (fun R : ℝ => R) atTop atTop := tendsto_id
  have hcrit := criticalLimit_critical hin hR
  have hfl : Tendsto (fun R : ℝ => scaled R (latticePoint R y)) atTop (𝓝 y) := tendsto_rounded y
  have hnear := hcrit.toScaledFamily.near_polyAt_move hin ha (ρ := fun R => a * R)
    (by refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with R hR0
        field_simp) hfl P
  have h1 := hnear.symm.tendsto_mean (hcrit.toScaledFamily.isLocal_polyAt _)
    (by filter_upwards [eventually_gt_atTop 0] with R hR0 using isLocal_polyAt (by positivity) _ P)
    (a := limitMean P) (by
      have h2 := (criticalLimit_critical hin (tendsto_id.const_mul_atTop ha)).tendsto_polyAt hin P
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with R hR0
      exact (mean_polyAt_critical (by simpa using mul_pos ha hR0) _ P).symm)
  exact tendsto_nhds_unique (hcrit.tendsto_polyAt hin _) h1

theorem continuous_polyField (P : TestPoly) : Continuous (polyField P) :=
  (MvPolynomial.continuous_eval P).comp (continuous_pi fun f => continuous_field_apply f.1)

/-- The test `f ∘ g` for a rigid motion `g`. -/
noncomputable def pullCTest (g : Space ≃ᵃⁱ[ℝ] Space) (f : CTest) : CTest :=
  ⟨pullTest g f.1, f.2.comp_homeomorph g.toHomeomorph⟩

theorem limitMean_pull (hin : CriticalInputs Δ) (g : Space ≃ᵃⁱ[ℝ] Space) (P : TestPoly) :
    limitMean (MvPolynomial.rename (pullCTest g) P) = limitMean P := by
  have h1 : ∀ ω : TemperedField, polyField (MvPolynomial.rename (pullCTest g) P) ω = polyField P (pullField g ω) :=
    fun ω => by
      rw [polyField, MvPolynomial.eval_rename]
      rfl
  rw [limitMean, limitMean]
  simp only [h1]
  exact integral_map_field (E := ℝ) (continuous_pullField g) (euclidean_invariance hin 0 g) (continuous_polyField P)

end IsingMag
