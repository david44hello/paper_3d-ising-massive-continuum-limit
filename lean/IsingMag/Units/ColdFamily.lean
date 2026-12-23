-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.MassiveConvergence
public import IsingMag.Limit.MassiveLengths
public import IsingMag.Limit.ThermalLimit
public import IsingMag.Radial.PointVector
public import IsingMag.Radial.OverlapFilter

/-!
# States close to the critical one

`ColdFamily l β R`: the couplings `β i ≤ β_c` and the radii `R i → ∞` satisfy `(β_c - β i) W(R i) → 0`, where
`W(r) = r³ d_r`.  Along such a family the state looks critical at the scale `R i`: all moments of smears and
the law of the field converge to the critical ones, and bounded functions of smears are approximated by
polynomials.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E : ℝ} {ι : Type} {l : Filter ι} {β R : ι → ℝ}

/-- `(β_c - β i) W(R i) → 0` with `0 ≤ β i ≤ β_c` and `R i → ∞`. -/
structure ColdFamily (l : Filter ι) (β R : ι → ℝ) : Prop where
  nonneg : ∀ᶠ i in l, 0 ≤ β i
  le : ∀ᶠ i in l, β i ≤ criticalCoupling
  scale : Tendsto R l atTop
  time : Tendsto (fun i => (criticalCoupling - β i) * critWeight (R i)) l (𝓝 0)

/-- The same couplings at the radii `a R`. -/
theorem ColdFamily.rescale (h : ColdFamily l β R) (hin : ThermalInputs Δ E) {a : ℝ} (ha : 0 < a) :
    ColdFamily l β fun i => a * R i := by
  obtain ⟨D, hD, hcomp⟩ := mass_critWeight_compare hin (le_max_right a 1)
  obtain ⟨δ₀, t₁, R₁, C₁, hrb⟩ := exists_responseBounds hin
  have hs : Tendsto (fun i => a * R i) l atTop := h.scale.const_mul_atTop ha
  refine ⟨h.nonneg, h.le, hs, ?_⟩
  have h1 := h.time.const_mul D
  rw [mul_zero] at h1
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [h.le, hs.eventually_ge_atTop 0] with i hi hR
    exact mul_nonneg (by linarith) (critWeight_nonneg hrb hR)
  · filter_upwards [h.le, hs.eventually_ge_atTop 1, h.scale.eventually_ge_atTop 1] with i hi hR hR'
    have h2 := hcomp (a * R i) (R i) hR hR' (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    calc (criticalCoupling - β i) * critWeight (a * R i)
        ≤ (criticalCoupling - β i) * (D * critWeight (R i)) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = D * ((criticalCoupling - β i) * critWeight (R i)) := by ring

theorem ColdFamily.mono {l' : Filter ι} (h : ColdFamily l β R) (hl : l' ≤ l) : ColdFamily l' β R :=
  ⟨h.nonneg.filter_mono hl, h.le.filter_mono hl, h.scale.mono_left hl, h.time.mono_left hl⟩

theorem ColdFamily.time_of_weight (h : ColdFamily l β R) {θ : ℝ} {V : ℝ → ℝ}
    {M : (k : ℕ) → ℝ → (Fin k → CTest) → ℝ} (hM : ThermalMoments θ V M) :
    Tendsto (fun i => (criticalCoupling - β i) * V (R i)) l (𝓝 0) := by
  obtain ⟨c, C, hc, -, hcomp⟩ := hM.weight_compare
  have h1 := h.time.const_mul c⁻¹
  rw [mul_zero] at h1
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [h.le, (hM.weight_atTop.comp h.scale).eventually_ge_atTop 0] with i hi hV
    exact mul_nonneg (by linarith) hV
  · filter_upwards [h.le, h.scale.eventually hcomp] with i hi hV
    calc (criticalCoupling - β i) * V (R i) = c⁻¹ * ((criticalCoupling - β i) * (c * V (R i))) := by
          field_simp
      _ ≤ c⁻¹ * ((criticalCoupling - β i) * critWeight (R i)) := by
          have : 0 ≤ criticalCoupling - β i := by linarith
          have := hV.1
          gcongr

theorem ColdFamily.tendsto_beta (h : ColdFamily l β R) (hin : ThermalInputs Δ E) :
    Tendsto β l (𝓝 criticalCoupling) := by
  obtain ⟨δ₀, t₁, R₁, C₁, hrb⟩ := exists_responseBounds hin
  have hW := (tendsto_critWeight_atTop hin.bond hrb).comp h.scale
  have h1 : Tendsto (fun i => criticalCoupling - β i) l (𝓝 0) := by
    refine squeeze_zero' (h.le.mono fun i hi => by linarith) ?_ h.time
    filter_upwards [h.le, hW.eventually_ge_atTop 1] with i hi hV
    exact le_mul_of_one_le_right (by linarith) hV
  have h2 := h1.const_sub criticalCoupling
  simpa using h2

/-- Such a family is near critical: all moments of smears converge to the critical ones, and the pair
function is stable at every tolerance through every multiple of `R i`. -/
theorem ColdFamily.near (h : ColdFamily l β R) (hin : ThermalInputs Δ E) : NearCritical l β R where
  limit :=
    { coupling := by
        filter_upwards [h.nonneg, h.le] with i h0 h1
        exact isCoupling_coupling h0 h1
      scale := h.scale
      moments := fun k f => by
        obtain ⟨θ, V, M, hM⟩ := exists_thermalMoments hin
        have h1 := hM.convergence ι l β R 0 le_rfl h.le h.scale (h.time_of_weight hM) k f
        have h2 := hM.convergence ℝ atTop (fun _ => criticalCoupling) (fun r => r) 0 le_rfl
          (Eventually.of_forall fun _ => le_rfl) tendsto_id (by simp) k f
        have h3 := (criticalLimit_critical (R := fun r : ℝ => r) (l := atTop) hin.critical tendsto_id).moments k f
        rwa [tendsto_nhds_unique h2 h3] at h1 }
  le := h.le
  tends := h.tendsto_beta hin
  stable δ K hδ := by
    obtain ⟨δ₀, t₁, R₁, C₁, hrb⟩ := exists_responseBounds hin
    obtain ⟨α, t', hα, ht', -, hst⟩ := exists_stable_of_critWeight_le hin.critical hin.odds hin.bond hrb
      (lt_min hδ hrb.delta_pos) (min_le_right _ _)
    obtain ⟨D, hD, hcomp⟩ := mass_critWeight_compare hin (a := max K 1 + 1) (by linarith [le_max_right K 1])
    have h1 := h.time.const_mul D
    rw [mul_zero] at h1
    filter_upwards [h.le, h.scale.eventually_ge_atTop 1, h1.eventually (gt_mem_nhds hα),
      (h.tendsto_beta hin).eventually (lt_mem_nhds (show criticalCoupling - t' < criticalCoupling by linarith))]
      with i hi hR hsmall hβ
    have hK1 : 1 ≤ max K 1 := le_max_right _ _
    have hKR : 1 ≤ max K 1 * R i := one_le_mul_of_one_le_of_one_le hK1 hR
    have hN1 : (1 : ℝ) ≤ ⌈max K 1 * R i⌉₊ := hKR.trans (Nat.le_ceil _)
    refine ⟨⌈max K 1 * R i⌉₊, (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans
      (Nat.le_ceil _), ?_⟩
    have h2 := hcomp (⌈max K 1 * R i⌉₊ : ℝ) (R i) hN1 hR (by
      have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ max K 1 * R i)).le
      nlinarith)
    have h3 := hst (criticalCoupling - β i) (by linarith) (by linarith) ⌈max K 1 * R i⌉₊
      (by exact_mod_cast hN1) (by
        calc (criticalCoupling - β i) * critWeight (⌈max K 1 * R i⌉₊ : ℝ)
            ≤ (criticalCoupling - β i) * (D * critWeight (R i)) := mul_le_mul_of_nonneg_left h2 (by linarith)
          _ = D * ((criticalCoupling - β i) * critWeight (R i)) := by ring
          _ ≤ α := hsmall.le)
    rw [sub_sub_cancel] at h3
    exact h3.mono_tolerance (min_le_left _ _)

/-- Convergence in law of the field. -/
theorem ColdFamily.law (h : ColdFamily l β R) (hin : ThermalInputs Δ E) :
    Tendsto (fun i => zeroFieldLaw (β i) (R i)) l (𝓝 (magneticLimit 0)) := by
  obtain ⟨θ, V, M, hM⟩ := exists_thermalMoments hin
  obtain ⟨K, Q, hQ⟩ := exists_massFamily hin.critical hM
  have h1 := (hQ.law 0 le_rfl).comp (tendsto_massFilter h.le h.scale (h.time_of_weight hM))
  have h2 := strong_tendsto_map h1
  rw [hQ.zero hin.critical] at h2
  refine h2.congr fun i => ?_
  exact mass_law_toPointwise _ _

/-! ### Polynomials of one copy as functions on the lattice -/

/-- A test function that vanishes near the origin, as a test function. -/
def OffTest.toC (f : OffTest) : CTest := ⟨f.1, f.2.1⟩

/-- Polynomials in tests off the origin among all polynomials in tests. -/
noncomputable def toTest : FieldPoly (Fin 1) →ₐ[ℝ] TestPoly := MvPolynomial.rename fun x => OffTest.toC x.2

theorem polyField_toTest (p : FieldPoly (Fin 1)) (ω : TemperedField) :
    polyField (toTest p) ω = fieldEval p fun _ => ω := by
  rw [polyField, toTest, MvPolynomial.eval_rename, fieldEval]
  rfl

theorem limitMean_toTest (p : FieldPoly (Fin 1)) : limitMean (toTest p) = fieldMean p := by
  rw [fieldMean_one_copy, limitMean]
  simp only [polyField_toTest]

theorem polyAt_toTest_rename {m : ℕ} (s : MvPolynomial (Fin m) ℝ) (f : Fin m → OffTest) (r : ℝ) (x : Site)
    (σ : Site → Bool) : polyAt r x (toTest (MvPolynomial.rename (fun j => ((0 : Fin 1), f j)) s)) σ
      = MvPolynomial.eval (fun j => smearAt r x (f j).1 σ) s := by
  rw [toTest, MvPolynomial.rename_rename, polyAt, MvPolynomial.eval_rename]
  rfl

/-- A function of finitely many local functions is local. -/
theorem isLocal_family {m : ℕ} {F : Fin m → (Site → Bool) → ℝ} (hF : ∀ j, IsLocal (F j)) (Θ : (Fin m → ℝ) → ℝ) :
    IsLocal fun σ => Θ fun j => F j σ := by
  choose n hn using hF
  obtain ⟨N, hN⟩ := exists_subset_cube (Finset.univ.biUnion fun j => cube (n j))
  refine ⟨N, fun σ τ hστ => ?_⟩
  change Θ _ = Θ _
  congr 1
  funext j
  exact hn j fun x hx => hστ x (hN N le_rfl (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩))

/-- The smears of the block field. -/
theorem blockField_smearAt {r : ℝ} (hr : 1 ≤ r) (σ : Site → Bool) (f : 𝓢(Space, ℝ)) :
    blockField (criticalScale r) r σ f = smearAt r 0 f σ := by
  rw [blockField_eq_tsum _ hr, smearAt]
  simp only [sub_zero]

/-- The mean of a continuous function of finitely many smears with bounded second moments converges. -/
theorem ColdFamily.tendsto_function [l.NeBot] (h : ColdFamily l β R) (hin : ThermalInputs Δ E) {κ : Type} [Fintype κ]
    (f : κ → 𝓢(Space, ℝ)) {H : (κ → ℝ) → ℝ} (hH : Continuous H) {C : ℝ}
    (hC : ∀ᶠ i in l, (couplingMean (coupling (β i)) fun σ => H (fun k => smearAt (R i) 0 (f k) σ) ^ 2) ≤ C) :
    Tendsto (fun i => couplingMean (coupling (β i)) fun σ => H fun k => smearAt (R i) 0 (f k) σ) l
      (𝓝 (∫ ω, H (fun k => ω (f k)) ∂criticalFieldLaw)) := by
  have hcs : Continuous fun T : TemperedField => H fun k => T (f k) :=
    hH.comp (continuous_pi fun k => continuous_field_apply (f k))
  have hval : ∀ i, 1 ≤ R i → ∀ G : TemperedField → ℝ, Continuous G →
      ∫ T, G T ∂(zeroFieldLaw (β i) (R i) : Measure TemperedField)
        = couplingMean (coupling (β i)) fun σ => G (blockField (criticalScale (R i)) (R i) σ) := by
    intro i hi G hG
    rw [zeroFieldLaw, ProbabilityMeasure.toMeasure_map, couplingMean, couplingState_coupling]
    exact integral_map (continuous_blockField hi).measurable.aemeasurable hG.measurable.aestronglyMeasurable
  have hsq : ∀ᶠ i in l, Integrable (fun T : TemperedField => H (fun k => T (f k)) ^ 2)
        (zeroFieldLaw (β i) (R i) : Measure TemperedField) ∧
      ∫ T, H (fun k => T (f k)) ^ 2 ∂(zeroFieldLaw (β i) (R i) : Measure TemperedField) ≤ C := by
    filter_upwards [hC, h.scale.eventually_ge_atTop 1] with i hi hR
    constructor
    · rw [zeroFieldLaw, ProbabilityMeasure.toMeasure_map]
      refine (integrable_map_measure (hcs.pow 2).measurable.aestronglyMeasurable
        (continuous_blockField hR).measurable.aemeasurable).mpr ?_
      have hc : Continuous fun σ => H (fun k => blockField (criticalScale (R i)) (R i) σ (f k)) ^ 2 :=
        (hcs.pow 2).comp (continuous_blockField hR)
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      exact Integrable.of_bound hc.measurable.aestronglyMeasurable B
        (Eventually.of_forall fun σ => hB σ (mem_univ σ))
    · refine le_of_eq_of_le (hval i hR (fun T => H (fun k => T (f k)) ^ 2) (hcs.pow 2)) ?_
      simpa only [blockField_smearAt hR] using hi
  refine ((integrable_and_tendsto_of_sq_le (h.law hin) hcs hsq).2).congr' ?_
  filter_upwards [h.scale.eventually_ge_atTop 1] with i hR
  rw [hval i hR _ hcs]
  simp only [blockField_smearAt hR]

/-- The exponential moments of a vector of smears. -/
theorem integrable_exp_smears (hin : CriticalInputs Δ) {m : ℕ} (f : Fin m → 𝓢(Space, ℝ)) (c : ℝ) :
    Integrable (fun y : Fin m → ℝ => Real.exp (c * ∑ i, |y i|))
      (criticalFieldLaw.map fun ω i => ω (f i)) := by
  have hx : Measurable fun (ω : TemperedField) (i : Fin m) => ω (f i) :=
    measurable_pi_iff.mpr fun i => (continuous_field_apply _).measurable
  have hc : Continuous fun y : Fin m → ℝ => Real.exp (c * ∑ i, |y i|) := by fun_prop
  rw [integrable_map_measure hc.measurable.aestronglyMeasurable hx.aemeasurable]
  have h1 : ∀ i, Integrable (fun ω : TemperedField => Real.exp ((Finset.univ : Finset (Fin m)).card
      * (c * |ω (f i)|))) criticalFieldLaw := fun i => by
    refine (integrable_exp_smear hin (f i) ((Finset.univ : Finset (Fin m)).card * c)).congr
      (Eventually.of_forall fun ω => ?_)
    change Real.exp (_ * c * |ω (f i)|) = _
    rw [mul_assoc]
  refine ((integrable_const (1 : ℝ)).add (integrable_finsetSum Finset.univ fun i _ => h1 i)).mono'
    (hc.measurable.comp hx).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  change ‖Real.exp (c * ∑ i, |ω (f i)|)‖ ≤ 1 + ∑ i, _
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Finset.mul_sum]
  exact exp_sum_le Finset.univ

/-- A bounded continuous function of smears is close in mean square to a polynomial of the same smears,
along every family close to the critical state. -/
theorem exists_poly_near_smears (hin : ThermalInputs Δ E) {m : ℕ} (f : Fin m → OffTest)
    {Θ : (Fin m → ℝ) → ℝ} (hΘ : Continuous Θ) {C : ℝ} (hC : ∀ y, |Θ y| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : MvPolynomial (Fin m) ℝ, ∀ {ι : Type} {l : Filter ι} {β R : ι → ℝ} [l.NeBot], ColdFamily l β R →
      ∀ᶠ i in l, (couplingMean (coupling (β i)) fun σ => (Θ (fun j => smearAt (R i) 0 (f j).1 σ)
        - polyAt (R i) 0 (toTest (MvPolynomial.rename (fun j => ((0 : Fin 1), f j)) s)) σ) ^ 2) ≤ ε := by
  have hx : Measurable fun (ω : TemperedField) (i : Fin m) => ω (f i).1 :=
    measurable_pi_iff.mpr fun i => (continuous_field_apply _).measurable
  let ν : Measure (Fin m → ℝ) := criticalFieldLaw.map fun ω i => ω (f i).1
  have hν : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))
  obtain ⟨s, -, hs⟩ := exists_polynomial_near ν (integrable_exp_smears hin.critical fun i => (f i).1) Θ
    (MemLp.of_bound hΘ.measurable.aestronglyMeasurable C (Eventually.of_forall fun y => hC y)) hε
  refine ⟨s, fun {ι l β R} _ h => ?_⟩
  have hsf : ScaledFamily l (fun i => coupling (β i)) R := (h.near hin).limit.toScaledFamily
  let H : (Fin m → ℝ) → ℝ := fun y => (Θ y - MvPolynomial.eval y s) ^ 2
  have hH : Continuous H := (hΘ.sub (MvPolynomial.continuous_eval s)).pow 2
  have htame : Tame l (fun i => coupling (β i)) fun i σ => Θ (fun j => smearAt (R i) 0 (f j).1 σ)
      + (-1 : ℝ) * polyAt (R i) 0 (toTest (MvPolynomial.rename (fun j => ((0 : Fin 1), f j)) s)) σ := by
    refine Tame.add (tame_of_bound (C := C) ?_ (Eventually.of_forall fun i σ => hC _))
      ((tame_const (c := fun _ => (-1 : ℝ)) (C := 1) (Eventually.of_forall fun _ => by simp)).mul
        (hsf.tame_polyAt hin.critical _))
    filter_upwards [h.scale.eventually_ge_atTop 1] with i hi
    exact isLocal_family (fun j => smearAt_eq_sum (by linarith) 0 (OffTest.toC (f j))) Θ
  obtain ⟨B, hB⟩ := htame.bound 4
  have hlim := h.tendsto_function hin (fun j => (f j).1) hH (C := B) (hB.mono fun i hi => by
    refine le_of_eq_of_le ?_ hi
    congr 1
    funext σ
    rw [polyAt_toTest_rename, show |Θ (fun j => smearAt (R i) 0 (f j).1 σ)
      + -1 * MvPolynomial.eval (fun j => smearAt (R i) 0 (f j).1 σ) s| ^ 4
        = (|Θ (fun j => smearAt (R i) 0 (f j).1 σ)
      + -1 * MvPolynomial.eval (fun j => smearAt (R i) 0 (f j).1 σ) s| ^ 2) ^ 2 by ring, sq_abs]
    change ((_ - _) ^ 2) ^ 2 = _
    ring)
  have hval : ∫ ω, H (fun k => ω (f k).1) ∂criticalFieldLaw = ∫ y, H y ∂ν :=
    (integral_map hx.aemeasurable hH.measurable.aestronglyMeasurable).symm
  rw [hval] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hs)] with i hi
  simp only [polyAt_toTest_rename]
  exact hi.le

end IsingMag
