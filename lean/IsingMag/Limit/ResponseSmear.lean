-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.BlockFubini
public import IsingMag.Lattice.CellIntegral
public import IsingMag.Lattice.LatticeSumRule
public import IsingMag.Lattice.SpinSum
public import IsingMag.Lattice.SmearCovariance
public import IsingMag.Lattice.PointAssembly
public import IsingMag.Limit.OverlapDense

/-!
# The joint cumulant of smears as an integral over the differences

* `resp_jointCumulant_spinSum`: the joint cumulant of summable linear combinations of the spins is the sum
  of the cumulants of the spins.
* `resp_jointCumulant_reduced`: in a translation invariant state the sum over the first site can be carried
  out first.
* `resp_jointCumulant_smear`: so the joint cumulant of the smears `S⁻¹ ∑ f i (z / R) σ_z` is the integral
  over the differences `v` of `respOverlap R f v`, the overlap of the rounded tests, times the step function
  `respStep β S R v`.
* `resp_tendsto_overlap`: the overlaps of the rounded tests are bounded and converge to the overlaps of the
  tests.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped SchwartzMap

namespace IsingMag

/-! ### Linear combinations of the spins -/

theorem resp_pi_count (n : ℕ) :
    Measure.pi (fun _ : Fin n => (Measure.count : Measure Site)) = Measure.count :=
  Measure.ext_of_singleton fun z => by
    rw [Measure.pi_singleton, Measure.count_singleton]
    simp

theorem resp_integral_count {Z : Type*} [Countable Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {G : Z → ℝ} (hG : Summable G) : ∫ z, G z ∂(Measure.count : Measure Z) = ∑' z, G z := by
  have h := integral_comp_of_fibers (ν := (Measure.count : Measure Z)) (F := id) measurable_id zero_le_one
    (fun z => by simp) hG
  simpa using h

/-- **The joint cumulant is multilinear**, also for summable linear combinations of the spins. -/
theorem resp_jointCumulant_spinSum (μ : Measure (Site → Bool)) [IsProbabilityMeasure μ] {n : ℕ}
    {c : Fin n → Site → ℝ} (hc : ∀ i, Summable (c i)) :
    Summable (fun z : Fin n → Site => (∏ i, c i (z i))
        * jointCumulant μ fun (i : Fin n) (σ : Site → Bool) => spin (σ (z i))) ∧
      jointCumulant μ (fun i => spinSum (c i))
        = ∑' z : Fin n → Site, (∏ i, c i (z i))
            * jointCumulant μ fun (i : Fin n) (σ : Site → Bool) => spin (σ (z i)) := by
  let coef : Finpartition (Finset.univ : Finset (Fin n)) → ℝ := fun π =>
    (-1) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ)
  let T : Finpartition (Finset.univ : Finset (Fin n)) → (Fin n → Site) → ℝ := fun π z =>
    (∏ i, c i (z i)) * ∏ B ∈ π.parts, ∫ σ, ∏ i ∈ B, spin (σ (z i)) ∂μ
  have hY : Measurable (Function.uncurry fun (z : Site) (σ : Site → Bool) => spin (σ z)) :=
    measurable_from_prod_countable_right fun z => (continuous_spin_apply z).measurable
  have hT := fun π : Finpartition (Finset.univ : Finset (Fin n)) =>
    integrable_and_prod_integral_parts π (Measure.count : Measure Site) μ
      (fun i => integrable_count_iff.mpr (hc i).norm) hY fun x σ => (abs_spin _).le
  have hsummable : ∀ π, Summable (T π) := fun π => by
    have h1 := (hT π).1
    rw [resp_pi_count] at h1
    exact (integrable_count_iff.mp h1).of_norm
  have hvalue : ∀ π : Finpartition (Finset.univ : Finset (Fin n)),
      ∏ B ∈ π.parts, ∫ σ, ∏ i ∈ B, spinSum (c i) σ ∂μ = ∑' z, T π z := fun π => by
    have h1 := (hT π).2
    rw [resp_pi_count, resp_integral_count (hsummable π)] at h1
    rw [← h1]
    refine Finset.prod_congr rfl fun B _ => ?_
    congr 1
    funext σ
    exact Finset.prod_congr rfl fun i _ => (resp_integral_count (summable_mul_spin (hc i) σ)).symm
  have hsum : ∀ z : Fin n → Site, (∏ i, c i (z i))
      * jointCumulant μ (fun (i : Fin n) (σ : Site → Bool) => spin (σ (z i))) = ∑ π, coef π * T π z := by
    intro z
    rw [jointCumulant, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [coef, T]
    ring
  simp only [hsum]
  have hterm : ∀ π, Summable fun z => coef π * T π z := fun π => (hsummable π).mul_left _
  refine ⟨summable_sum fun π _ => hterm π, ?_⟩
  rw [Summable.tsum_finsetSum fun π _ => hterm π, jointCumulant]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [hvalue, tsum_mul_left]

section State

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- The cumulants of the spins do not change under translations. -/
theorem resp_spinCumulant_translate (h : ℝ) {n : ℕ} (z : Fin n → Site) (a : Site) :
    spinCumulant β h (fun i => a + z i) = spinCumulant β h z := by
  rw [spinCumulant, spinCumulant, jointCumulant, jointCumulant]
  refine Finset.sum_congr rfl fun π _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun B _ => ?_
  have h1 := stateExpect_translate hβ hplus h a (F := fun σ => ∏ i ∈ B, spin (σ (a + z i)))
    (isLocal_prod_spin B fun i => a + z i).continuous
  simp only [add_sub_cancel_left] at h1
  exact h1

/-- **The joint cumulant with the sum over the first site carried out first.** -/
theorem resp_jointCumulant_reduced (h : ℝ) {k : ℕ} {c : Fin (k + 1) → Site → ℝ}
    (hc : ∀ i, Summable (c i)) :
    Summable (fun w : Fin k → Site => (∑' x, c 0 x * ∏ i : Fin k, c i.succ (x + w i))
        * spinCumulant β h (Fin.cons 0 w : Fin (k + 1) → Site)) ∧
      jointCumulant (fieldState β (constField h) : Measure (Site → Bool)) (fun i => spinSum (c i))
        = ∑' w : Fin k → Site, (∑' x, c 0 x * ∏ i : Fin k, c i.succ (x + w i))
            * spinCumulant β h (Fin.cons 0 w : Fin (k + 1) → Site) := by
  obtain ⟨h1, h2⟩ := resp_jointCumulant_spinSum (fieldState β (constField h) : Measure (Site → Bool)) hc
  let e : (Fin k → Site) × Site ≃ (Fin (k + 1) → Site) :=
    (Equiv.prodComm _ _).trans ((Equiv.prodShear (Equiv.refl Site)
      fun x => Equiv.addLeft (fun _ : Fin k => x)).trans (Fin.consEquiv fun _ : Fin (k + 1) => Site))
  have he : ∀ w x, e (w, x) = (Fin.cons x (fun i => x + w i) : Fin (k + 1) → Site) := fun w x => rfl
  have hterm : ∀ w x, (∏ i, c i (e (w, x) i)) * jointCumulant
        (fieldState β (constField h) : Measure (Site → Bool))
        (fun (i : Fin (k + 1)) (σ : Site → Bool) => spin (σ (e (w, x) i)))
      = c 0 x * (∏ i : Fin k, c i.succ (x + w i))
          * spinCumulant β h (Fin.cons 0 w : Fin (k + 1) → Site) := fun w x => by
    have h3 : (Fin.cons x (fun i => x + w i) : Fin (k + 1) → Site)
        = fun i => x + (Fin.cons 0 w : Fin (k + 1) → Site) i := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero, add_zero]
      · simp only [Fin.cons_succ]
    have h4 := resp_spinCumulant_translate hβ hplus h (Fin.cons 0 w : Fin (k + 1) → Site) x
    rw [← h4, ← h3, he, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rfl
  have h5 := e.summable_iff.mpr h1
  have h6 : Summable fun p : (Fin k → Site) × Site => c 0 p.2 * (∏ i : Fin k, c i.succ (p.2 + p.1 i))
      * spinCumulant β h (Fin.cons 0 p.1 : Fin (k + 1) → Site) :=
    h5.congr fun p => hterm p.1 p.2
  have h7 := h6.prod
  simp only [tsum_mul_right] at h7
  refine ⟨h7, ?_⟩
  rw [h2, ← e.tsum_eq]
  have h8 : ∀ p : (Fin k → Site) × Site, _ = _ := fun p => hterm p.1 p.2
  rw [tsum_congr h8, h6.tsum_prod]
  simp only [tsum_mul_right]

end State

/-! ### Smears -/

/-- The overlap of the tests, rounded to the lattice of mesh `1 / R`, at the differences `v`. -/
noncomputable def respOverlap (R : ℝ) {k : ℕ} (f : Fin (k + 1) → 𝓢(Space, ℝ)) (v : Fin k → Space) : ℝ :=
  ∫ u : Space, f 0 (rounded R u) * ∏ i : Fin k, f i.succ (rounded R u + rounded R (v i))

/-- The step function `(R³ / S)^(k + 1)` times the cumulant of the spins at `0, ⌊R v 1⌋, …, ⌊R v k⌋`. -/
noncomputable def respStep (β S R : ℝ) {k : ℕ} (v : Fin k → Space) : ℝ :=
  (R ^ 3 / S) ^ (k + 1) * spinCumulant β 0 (Fin.cons 0 (latticeTuple R v) : Fin (k + 1) → Site)

theorem resp_scaled_add (R : ℝ) (x y : Site) : scaled R (x + y) = scaled R x + scaled R y := by
  ext i
  simp [scaled, add_div]

theorem resp_exists_schwartz_le (f : 𝓢(Space, ℝ)) : ∃ C : ℝ, 0 ≤ C ∧ (∀ x, |f x| ≤ C) ∧
    ∀ x, |f x| ≤ C * decay x := by
  obtain ⟨C, hC⟩ := (test_schwartz f).bound
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC 0)) (decay_pos 0)
  exact ⟨C, hC0, fun x => (hC x).trans (mul_le_of_le_one_right hC0 (decay_le_one x)), hC⟩

/-- The overlap of the rounded tests as a sum over the lattice. -/
theorem resp_overlap_eq_tsum {R : ℝ} (hR : 1 ≤ R) {k : ℕ} (f : Fin (k + 1) → 𝓢(Space, ℝ)) (w : Fin k → Site) :
    ∫ u : Space, f 0 (rounded R u) * ∏ i : Fin k, f i.succ (rounded R u + scaled R (w i))
      = (R ^ 3)⁻¹ * ∑' x : Site, f 0 (scaled R x) * ∏ i : Fin k, f i.succ (scaled R (x + w i)) := by
  have hR0 : 0 < R := by linarith
  choose C hC0 hC1 hC using fun i => resp_exists_schwartz_le (f i)
  have hsum : Summable fun x : Site => f 0 (scaled R x) * ∏ i : Fin k, f i.succ (scaled R (x + w i)) := by
    refine Summable.of_norm_bounded ((hasSum_scaled (test_schwartz (f 0)) hR).summable.norm.mul_right
      (∏ i : Fin k, C i.succ)) fun x => ?_
    rw [norm_mul, Real.norm_eq_abs (∏ i : Fin k, _), Finset.abs_prod]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => hC1 _ _)
      (norm_nonneg _)
  rw [← integral_comp_of_fibers (measurable_latticePoint R) (by positivity) (volume_latticePoint hR0) hsum]
  simp only [rounded_eq, resp_scaled_add]

theorem resp_measurable_overlap (R : ℝ) {k : ℕ} (f : Fin (k + 1) → 𝓢(Space, ℝ)) :
    Measurable (respOverlap R f : (Fin k → Space) → ℝ) :=
  (Measurable.of_discrete (f := fun w : Fin k → Site => ∫ u : Space, f 0 (rounded R u)
    * ∏ i : Fin k, f i.succ (rounded R u + scaled R (w i)))).comp (measurable_latticeTuple R k)

theorem resp_measurable_step (β S R : ℝ) (k : ℕ) : Measurable (respStep β S R : (Fin k → Space) → ℝ) :=
  (Measurable.of_discrete (f := fun w : Fin k → Site => (R ^ 3 / S) ^ (k + 1)
    * spinCumulant β 0 (Fin.cons 0 w : Fin (k + 1) → Site))).comp (measurable_latticeTuple R k)

/-- **The joint cumulant of the smears** `S⁻¹ ∑ f i (z / R) σ_z` as an integral over the differences. -/
theorem resp_jointCumulant_smear {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (S : ℝ)
    {R : ℝ} (hR : 1 ≤ R) {k : ℕ} (f : Fin (k + 1) → 𝓢(Space, ℝ)) :
    jointCumulant (fieldState β 0 : Measure (Site → Bool))
        (fun i => spinSum fun z => S⁻¹ * f i (scaled R z))
      = ∫ v : Fin k → Space, respOverlap R f v * respStep β S R v := by
  have hR0 : 0 < R := by linarith
  have hc : ∀ i, Summable fun z : Site => S⁻¹ * f i (scaled R z) := fun i =>
    (hasSum_scaled (test_schwartz (f i)) hR).summable.mul_left _
  obtain ⟨h1, h2⟩ := resp_jointCumulant_reduced hβ hplus 0 hc
  let G : (Fin k → Site) → ℝ := fun w => (∫ u : Space, f 0 (rounded R u)
      * ∏ i : Fin k, f i.succ (rounded R u + scaled R (w i)))
    * ((R ^ 3 / S) ^ (k + 1) * spinCumulant β 0 (Fin.cons 0 w : Fin (k + 1) → Site))
  have hG : ∀ w, G w = R ^ (3 * k) * ((∑' x, S⁻¹ * f 0 (scaled R x)
      * ∏ i : Fin k, S⁻¹ * f i.succ (scaled R (x + w i)))
        * spinCumulant β 0 (Fin.cons 0 w : Fin (k + 1) → Site)) := fun w => by
    have h3 : ∀ x, S⁻¹ * f 0 (scaled R x) * ∏ i : Fin k, S⁻¹ * f i.succ (scaled R (x + w i))
        = S⁻¹ ^ (k + 1) * (f 0 (scaled R x) * ∏ i : Fin k, f i.succ (scaled R (x + w i))) := fun x => by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    simp only [h3, tsum_mul_left]
    change (∫ u : Space, _) * _ = _
    rw [resp_overlap_eq_tsum hR]
    have h4 : (R ^ 3)⁻¹ * (R ^ 3 / S) ^ (k + 1) = R ^ (3 * k) * S⁻¹ ^ (k + 1) := by
      rw [div_eq_mul_inv, mul_pow, pow_succ (R ^ 3), pow_mul]
      field_simp
    linear_combination ((∑' x : Site, f 0 (scaled R x) * ∏ i : Fin k, f i.succ (scaled R (x + w i)))
      * spinCumulant β 0 (Fin.cons 0 w : Fin (k + 1) → Site)) * h4
  have hsum : Summable G := (h1.mul_left (R ^ (3 * k))).congr fun w => (hG w).symm
  have h3 := cell_integral k R hR G hsum
  have h4 : ∫ v : Fin k → Space, respOverlap R f v * respStep β S R v
      = ∫ v : Fin k → Space, G (latticeTuple R v) := rfl
  rw [h4, h3, tsum_congr hG, tsum_mul_left, mul_div_cancel_left₀ _ (by positivity)]
  exact h2

/-! ### The limit of the overlaps -/

theorem resp_exists_overlap_le {k : ℕ} (f : Fin (k + 1) → 𝓢(Space, ℝ)) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ R : ℝ, 1 ≤ R → ∀ v : Fin k → Space, |respOverlap R f v| ≤ C := by
  choose C hC0 hC1 hC using fun i => resp_exists_schwartz_le (f i)
  have hP : 0 ≤ ∏ i : Fin k, C i.succ := Finset.prod_nonneg fun i _ => hC0 _
  refine ⟨∫ u : Space, C 0 * 81 * decay u * ∏ i : Fin k, C i.succ,
    integral_nonneg fun u => mul_nonneg (mul_nonneg (by linarith [hC0 0]) (decay_pos u).le) hP,
    fun R hR v => ?_⟩
  refine norm_integral_le_of_norm_le (f := fun u : Space => f 0 (rounded R u)
    * ∏ i : Fin k, f i.succ (rounded R u + rounded R (v i)))
    ((decay_integrable.const_mul (C 0 * 81)).mul_const _) (Eventually.of_forall fun u => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Finset.abs_prod]
  exact mul_le_mul (abs_rounded_le (hC 0) hR u) (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
    fun i _ => hC1 _ _) (Finset.prod_nonneg fun i _ => abs_nonneg _)
    (mul_nonneg (by linarith [hC0 0]) (decay_pos u).le)

/-- The overlaps of the rounded tests converge to the overlaps of the tests. -/
theorem resp_tendsto_overlap {k : ℕ} (f : Fin (k + 1) → 𝓢(Space, ℝ)) (v : Fin k → Space) :
    Tendsto (fun R => respOverlap R f v) atTop (𝓝 (testOverlap f v)) := by
  choose C hC0 hC1 hC using fun i => resp_exists_schwartz_le (f i)
  have hP : 0 ≤ ∏ i : Fin k, C i.succ := Finset.prod_nonneg fun i _ => hC0 _
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u : Space => C 0 * 81 * decay u * ∏ i : Fin k, C i.succ)
    (Eventually.of_forall fun R => ?_) ?_ ((decay_integrable.const_mul (C 0 * 81)).mul_const _)
    (Eventually.of_forall fun u => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    refine ((f 0).continuous.measurable.comp (rounded_measurable R)).mul
      (Finset.measurable_prod _ fun i _ => ?_)
    exact (f i.succ).continuous.measurable.comp ((rounded_measurable R).add_const _)
  · filter_upwards [eventually_ge_atTop 1] with R hR
    refine Eventually.of_forall fun u => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Finset.abs_prod]
    exact mul_le_mul (abs_rounded_le (hC 0) hR u) (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
      fun i _ => hC1 _ _) (Finset.prod_nonneg fun i _ => abs_nonneg _)
      (mul_nonneg (by linarith [hC0 0]) (decay_pos u).le)
  · refine (((f 0).continuous.tendsto u).comp (tendsto_rounded u)).mul
      (tendsto_finsetProd _ fun i _ => ?_)
    exact ((f i.succ).continuous.tendsto (u + v i)).comp ((tendsto_rounded u).add (tendsto_rounded (v i)))

end IsingMag
