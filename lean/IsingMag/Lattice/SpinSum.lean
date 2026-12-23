-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Response

/-!
# Infinite linear combinations of spins and their exponential moments

* `spinSum d`: the linear combination `∑ d_z σ_z` with summable coefficients, a continuous function
  of the configuration.
* `integral_neg_field`: the state at the field `-g` is the flipped state at the field `g`.
* `integral_exp_abs_spinSum_le`: exponential moments of `spinSum d` in every field `g`.  If
  `|d| ≤ w` and `|g| + 2 w ≤ h`, then the mean of `exp |∑ d_z σ_z|` is at most
  `2 exp (2 m(h) ∑ w)`, where `m` is the magnetization.  The proof is Jensen's inequality in the
  state with the field `g + d`, and the monotonicity of the spin means in the field.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β : ℝ}

/-! ### The sum -/

theorem norm_mul_spin (a : ℝ) (b : Bool) : ‖a * spin b‖ = ‖a‖ := by
  rw [norm_mul, Real.norm_eq_abs (spin b), abs_spin, mul_one]

theorem summable_mul_spin {d : Site → ℝ} (hd : Summable d) (σ : Site → Bool) :
    Summable fun z => d z * spin (σ z) :=
  Summable.of_norm_bounded hd.norm fun z => (norm_mul_spin _ _).le

theorem continuous_spinSum {d : Site → ℝ} (hd : Summable d) : Continuous (spinSum d) :=
  continuous_tsum (fun z => continuous_const.mul (continuous_spin_apply z)) hd.norm
    fun _ _ => (norm_mul_spin _ _).le

theorem abs_spinSum_le {d : Site → ℝ} (hd : Summable d) (σ : Site → Bool) :
    |spinSum d σ| ≤ ∑' z, |d z| :=
  tsum_of_norm_bounded hd.norm.hasSum fun _ => (norm_mul_spin _ _).le

theorem tendsto_cube_atTop : Tendsto cube atTop (atTop : Filter (Finset Site)) :=
  tendsto_atTop_finset_of_monotone (fun _ _ h => cube_mono h) fun z =>
    ⟨_, (exists_cube fun _ : Fin 1 => z).choose_spec _ le_rfl 0⟩

theorem tendsto_linearSum_cube {d : Site → ℝ} (hd : Summable d) (σ : Site → Bool) :
    Tendsto (fun n => linearSum (cube n) d σ) atTop (𝓝 (spinSum d σ)) :=
  (summable_mul_spin hd σ).hasSum.comp tendsto_cube_atTop

theorem continuous_linearSum (A : Finset Site) (d : Site → ℝ) : Continuous (linearSum A d) :=
  continuous_finsetSum _ fun z _ => continuous_const.mul (continuous_spin_apply z)

theorem abs_linearSum_le (A : Finset Site) {d : Site → ℝ} (hd : Summable d) (σ : Site → Bool) :
    |linearSum A d σ| ≤ ∑' z, |d z| :=
  (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun _ _ => (norm_mul_spin _ _).le).trans <|
      hd.abs.sum_le_tsum _ fun _ _ => abs_nonneg _

theorem spinSum_eq_linearSum {A : Finset Site} {d : Site → ℝ} (h : ∀ z, z ∉ A → d z = 0)
    (σ : Site → Bool) : spinSum d σ = linearSum A d σ :=
  tsum_eq_sum fun z hz => by rw [h z hz, zero_mul]

theorem spinSum_const_mul (a : ℝ) (d : Site → ℝ) (σ : Site → Bool) :
    spinSum (fun z => a * d z) σ = a * spinSum d σ := by
  simp only [spinSum, mul_assoc, tsum_mul_left]

theorem spinSum_sub {d e : Site → ℝ} (hd : Summable d) (he : Summable e) (σ : Site → Bool) :
    spinSum (fun z => d z - e z) σ = spinSum d σ - spinSum e σ := by
  simp only [spinSum, sub_mul]
  exact (summable_mul_spin hd σ).tsum_sub (summable_mul_spin he σ)

/-! ### Spin flip -/

/-- The configuration with all spins reversed. -/
def flipAll (σ : Site → Bool) (x : Site) : Bool := !σ x

theorem continuous_flipAll : Continuous flipAll :=
  continuous_pi fun x => (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply x)

theorem spinSum_flipAll (d : Site → ℝ) (σ : Site → Bool) :
    spinSum d (flipAll σ) = -spinSum d σ := by
  simp only [spinSum, flipAll, spin_not, mul_neg, tsum_neg]

theorem gibbsMean_neg_field {V : Type*} [Fintype V] [DecidableEq V] (J : V → V → ℝ) (g : V → ℝ)
    (F : (V → Bool) → ℝ) :
    gibbsMean J (fun v => -g v) F = gibbsMean J g fun σ => F fun v => !σ v := by
  have hflip : Function.Involutive (fun (σ : V → Bool) v => !σ v) := fun σ => by
    funext v; simp
  have hnum : ∑ σ : V → Bool, weight J (fun v => -g v) σ * F σ
      = ∑ σ : V → Bool, weight J g σ * F fun v => !σ v := by
    rw [← Equiv.sum_comp hflip.toPerm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change weight J (fun v => -g v) (fun v => !σ v) * F (fun v => !σ v) = _
    rw [weight_flip]
  have hden : partitionFn J (fun v => -g v) = partitionFn J g := by
    unfold partitionFn
    rw [← Equiv.sum_comp hflip.toPerm]
    exact Finset.sum_congr rfl fun σ _ => weight_flip J g σ
  unfold gibbsMean
  rw [hnum, hden]

/-- Reversing the field in a box reverses the spins. -/
theorem boxExpect_neg_field (Λ : Finset Site) (g : Site → ℝ) {F : (Site → Bool) → ℝ}
    (hF : DependsOn F (Λ : Set Site)) :
    boxExpect β Λ (fun x => -g x) F = boxExpect β Λ g fun σ => F (flipAll σ) := by
  rw [boxExpect, gibbsMean_neg_field (fun u v : Λ => coupling β u v) (fun u : Λ => g u), boxExpect]
  congr 1
  funext σ
  refine hF fun x hx => ?_
  have hx' : x ∈ Λ := hx
  simp only [extend, flipAll, hx', dite_true]

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- The state at the field `-g` is the flipped state at the field `g`. -/
theorem fieldState_neg (g : Site → ℝ) :
    fieldState β (fun x => -g x) = (fieldState β g).map flipAll := by
  refine law_ext_of_local fun F hF => ?_
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map continuous_flipAll.measurable.aemeasurable hF.continuous.aestronglyMeasurable]
  obtain ⟨m, hm⟩ := hF
  have h1 := tendsto_boxExpect_cube hβ hplus (fun x => -g x) (IsLocal.continuous ⟨m, hm⟩)
  have h2 := tendsto_boxExpect_cube hβ hplus g
    ((IsLocal.continuous ⟨m, hm⟩).comp continuous_flipAll)
  refine tendsto_nhds_unique h1 (h2.congr' ((eventually_ge_atTop m).mono fun n hn => ?_))
  exact (boxExpect_neg_field _ g fun σ τ h => hm fun x hx => h x (cube_mono hn hx)).symm

theorem integral_neg_field (g : Site → ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {F : (Site → Bool) → E}
    (hF : Continuous F) :
    ∫ σ, F σ ∂(fieldState β (fun x => -g x) : Measure (Site → Bool))
      = ∫ σ, F (flipAll σ) ∂(fieldState β g : Measure (Site → Bool)) := by
  rw [fieldState_neg hβ hplus, ProbabilityMeasure.toMeasure_map,
    integral_map continuous_flipAll.measurable.aemeasurable hF.aestronglyMeasurable]

/-- At zero field the mean of every linear combination of spins vanishes. -/
theorem integral_spinSum_zero {d : Site → ℝ} (hd : Summable d) :
    ∫ σ, spinSum d σ ∂(fieldState β (fun _ => 0) : Measure (Site → Bool)) = 0 := by
  have h := integral_neg_field hβ hplus (fun _ => 0) (continuous_spinSum hd)
  simp only [neg_zero, spinSum_flipAll, integral_neg] at h
  linarith

theorem zero_le_magnetization {h : ℝ} (hh : 0 ≤ h) : 0 ≤ magnetization β h := by
  refine le_trans (le_of_eq ?_) (magnetization_mono dingSongSunComparison hβ hplus hh)
  refine tendsto_nhds_unique ?_ (tendsto_free_magnetization dingSongSunComparison hβ hplus 0)
  refine tendsto_const_nhds.congr fun n => ?_
  rw [boxMean_of_mem β _ (zero_mem_cube n)]
  exact (spinMean_zero_field _ _).symm

end State

/-! ### Tilting by a field -/

theorem linearSum_extend (Λ : Finset Site) (d : Site → ℝ) (σ : Λ → Bool) :
    linearSum Λ d (extend Λ σ) = linearSpin (fun v : Λ => d v) σ := by
  rw [linearSum, linearSpin, ← Finset.sum_coe_sort Λ]
  exact Finset.sum_congr rfl fun v _ => by rw [extend, dite_eq_left v.2]

/-- An additional field `d` is the density `exp (∑ d_z σ_z)`. -/
theorem boxExpect_add_field (Λ : Finset Site) (g d : Site → ℝ) (F : (Site → Bool) → ℝ) :
    boxExpect β Λ (fun y => g y + d y) F * boxExpect β Λ g (fun σ => Real.exp (linearSum Λ d σ))
      = boxExpect β Λ g fun σ => F σ * Real.exp (linearSum Λ d σ) := by
  let J : Λ → Λ → ℝ := fun u v => coupling β u v
  have hw : ∀ σ : Λ → Bool, weight J (fun v : Λ => g v + d v) σ
      = weight J (fun v : Λ => g v) σ * Real.exp (linearSum Λ d (extend Λ σ)) := fun σ => by
    have h := weight_add_smul J (fun v : Λ => g v) (fun v : Λ => d v) 1 σ
    simp only [one_mul] at h
    rw [h, linearSum_extend]
  have hZ := (partitionFn_pos J fun v : Λ => g v).ne'
  have hZ' := (partitionFn_pos J fun v : Λ => g v + d v).ne'
  have hZZ : ∑ σ : Λ → Bool, weight J (fun v : Λ => g v) σ
      * Real.exp (linearSum Λ d (extend Λ σ)) = partitionFn J fun v : Λ => g v + d v :=
    Finset.sum_congr rfl fun σ _ => (hw σ).symm
  change (∑ σ : Λ → Bool, weight J (fun v : Λ => g v + d v) σ * F (extend Λ σ))
      / partitionFn J (fun v : Λ => g v + d v)
      * ((∑ σ : Λ → Bool, weight J (fun v : Λ => g v) σ * Real.exp (linearSum Λ d (extend Λ σ)))
        / partitionFn J fun v : Λ => g v)
    = (∑ σ : Λ → Bool, weight J (fun v : Λ => g v) σ
        * (F (extend Λ σ) * Real.exp (linearSum Λ d (extend Λ σ)))) / partitionFn J fun v : Λ => g v
  rw [hZZ, div_mul_div_cancel₀ hZ']
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by rw [hw]; ring

theorem boxExpect_mono (Λ : Finset Site) (g : Site → ℝ) {F G : (Site → Bool) → ℝ}
    (h : ∀ σ, F σ ≤ G σ) : boxExpect β Λ g F ≤ boxExpect β Λ g G :=
  gibbsMean_mono _ _ fun σ => h (extend Λ σ)

theorem boxExpect_const (Λ : Finset Site) (g : Site → ℝ) (c : ℝ) :
    boxExpect β Λ g (fun _ => c) = c := gibbsMean_const _ _ _

/-- Jensen's inequality in the state with the additional field. -/
theorem boxExpect_exp_le (Λ : Finset Site) (g d : Site → ℝ) :
    boxExpect β Λ g (fun σ => Real.exp (linearSum Λ d σ))
      ≤ Real.exp (boxExpect β Λ (fun y => g y + d y) (linearSum Λ d)) := by
  set m := boxExpect β Λ (fun y => g y + d y) (linearSum Λ d) with hm
  set Z := boxExpect β Λ g fun σ => Real.exp (linearSum Λ d σ) with hZ
  have hZ0 : 0 ≤ Z := by
    have := boxExpect_mono (β := β) Λ g (F := fun _ => 0) (G := fun σ => Real.exp (linearSum Λ d σ))
      fun σ => (Real.exp_pos _).le
    rwa [boxExpect_const] at this
  have h1 := boxExpect_add_field (β := β) Λ g d fun σ => Real.exp (-linearSum Λ d σ)
  have h2 : (fun σ => Real.exp (-linearSum Λ d σ) * Real.exp (linearSum Λ d σ))
      = fun _ : Site → Bool => (1 : ℝ) := by
    funext σ
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h2, boxExpect_const] at h1
  have h3 : Real.exp (-m) ≤ boxExpect β Λ (fun y => g y + d y)
      fun σ => Real.exp (-linearSum Λ d σ) := by
    have hle : ∀ σ, Real.exp (-m) * (1 + m) + -Real.exp (-m) * linearSum Λ d σ
        ≤ Real.exp (-linearSum Λ d σ) := fun σ => by
      have h4 := Real.add_one_le_exp (m - linearSum Λ d σ)
      have h5 : Real.exp (-linearSum Λ d σ)
          = Real.exp (-m) * Real.exp (m - linearSum Λ d σ) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h5]
      nlinarith [mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-m)).le]
    refine le_trans (le_of_eq ?_) (boxExpect_mono Λ _ hle)
    rw [boxExpect_add, boxExpect_const, boxExpect_const_mul, ← hm]
    ring
  have h6 : Real.exp (-m) * Z ≤ 1 := (mul_le_mul_of_nonneg_right h3 hZ0).trans_eq h1
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos m), mul_one] at h6
  exact h6

/-! ### Exponential moments in infinite volume -/

section Exponential

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

theorem integral_exp_linearSum_le {g d : Site → ℝ} {h : ℝ} (A : Finset Site)
    (hd0 : ∀ z, 0 ≤ d z) (hA : ∀ z, z ∉ A → d z = 0) (hg : ∀ z, g z + d z ≤ h) :
    ∫ σ, Real.exp (linearSum A d σ) ∂(fieldState β g : Measure (Site → Bool))
      ≤ Real.exp (∑ z ∈ A, d z * magnetization β h) := by
  have h1 := tendsto_boxExpect_cube hβ hplus g (Real.continuous_exp.comp (continuous_linearSum A d))
  have h2 : Tendsto (fun n => Real.exp (∑ z ∈ A, d z * boxMean β (cube n) (fun _ => h) z)) atTop
      (𝓝 (Real.exp (∑ z ∈ A, d z * magnetization β h))) :=
    (Real.continuous_exp.tendsto _).comp
      (tendsto_finsetSum _ fun z _ => (tendsto_boxMean_const hβ hplus h z).const_mul _)
  obtain ⟨N, hN⟩ := exists_cube_superset A
  refine le_of_tendsto_of_tendsto h1 h2 ((eventually_ge_atTop N).mono fun n hn => ?_)
  have hsum : linearSum A d = linearSum (cube n) d := funext fun σ =>
    Finset.sum_subset (hN n hn) fun z _ hz => by rw [hA z hz, zero_mul]
  change boxExpect β (cube n) g (fun σ => Real.exp (linearSum A d σ)) ≤ _
  rw [hsum]
  refine (boxExpect_exp_le _ _ _).trans (Real.exp_le_exp.mpr ?_)
  rw [← hsum, boxExpect_linearSum]
  exact Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
    (boxMean_mono hβ _ (fun y _ => hg y) (hN n hn hz)) (hd0 z)

/-- Exponential moments for nonnegative coefficients. -/
theorem integral_exp_spinSum_le {g d : Site → ℝ} {h : ℝ} (hd : Summable d) (hd0 : ∀ z, 0 ≤ d z)
    (hg : ∀ z, g z + d z ≤ h) (hh : 0 ≤ h) :
    ∫ σ, Real.exp (spinSum d σ) ∂(fieldState β g : Measure (Site → Bool))
      ≤ Real.exp (magnetization β h * ∑' z, d z) := by
  have hlim : Tendsto (fun n => ∫ σ, Real.exp (linearSum (cube n) d σ)
      ∂(fieldState β g : Measure (Site → Bool))) atTop
      (𝓝 (∫ σ, Real.exp (spinSum d σ) ∂(fieldState β g : Measure (Site → Bool)))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (∑' z, |d z|))
      (fun n => (Real.continuous_exp.comp (continuous_linearSum _ d)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun σ => ?_)
      (Eventually.of_forall fun σ =>
        (Real.continuous_exp.tendsto _).comp (tendsto_linearSum_cube hd σ))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_linearSum_le _ hd σ))
  refine le_of_tendsto' hlim fun n => ?_
  let e : Site → ℝ := fun z => if z ∈ cube n then d z else 0
  have he : linearSum (cube n) d = linearSum (cube n) e := funext fun σ =>
    Finset.sum_congr rfl fun z hz => by simp only [e, ite_eq_left hz]
  have he0 : ∀ z, 0 ≤ e z := fun z => by
    by_cases hz : z ∈ cube n
    · simp only [e, ite_eq_left hz]; exact hd0 z
    · simp only [e, ite_eq_right hz]; exact le_rfl
  have hed : ∀ z, e z ≤ d z := fun z => by
    by_cases hz : z ∈ cube n
    · simp only [e, ite_eq_left hz]; exact le_rfl
    · simp only [e, ite_eq_right hz]; exact hd0 z
  rw [he]
  refine (integral_exp_linearSum_le hβ hplus (cube n) he0 (fun z hz => ite_eq_right hz)
    fun z => (add_le_add le_rfl (hed z)).trans (hg z)).trans (Real.exp_le_exp.mpr ?_)
  rw [← Finset.sum_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_magnetization hβ hplus hh)
  exact (Finset.sum_le_sum fun z _ => hed z).trans (hd.sum_le_tsum _ fun z _ => hd0 z)

/-- The same for the negative of the sum. -/
theorem integral_exp_neg_spinSum_le {g d : Site → ℝ} {h : ℝ} (hd : Summable d)
    (hd0 : ∀ z, 0 ≤ d z) (hg : ∀ z, -g z + d z ≤ h) (hh : 0 ≤ h) :
    ∫ σ, Real.exp (-spinSum d σ) ∂(fieldState β g : Measure (Site → Bool))
      ≤ Real.exp (magnetization β h * ∑' z, d z) := by
  have hflip := integral_neg_field hβ hplus g (Real.continuous_exp.comp (continuous_spinSum hd))
  simp only [Function.comp_apply, spinSum_flipAll] at hflip
  rw [← hflip]
  exact integral_exp_spinSum_le hβ hplus (g := fun z => -g z) hd hd0 hg hh

/-- **Exponential moments in every field.** -/
theorem integral_exp_abs_spinSum_le {g d w : Site → ℝ} {h : ℝ} (hw : Summable w)
    (hdw : ∀ z, |d z| ≤ w z) (hg : ∀ z, |g z| + 2 * w z ≤ h) :
    ∫ σ, Real.exp |spinSum d σ| ∂(fieldState β g : Measure (Site → Bool))
      ≤ 2 * Real.exp (magnetization β h * (2 * ∑' z, w z)) := by
  have hw0 : ∀ z, 0 ≤ w z := fun z => (abs_nonneg _).trans (hdw z)
  have hh : 0 ≤ h := (add_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (hw0 0))).trans (hg 0)
  let a : Site → ℝ := fun z => 2 * max (d z) 0
  let b : Site → ℝ := fun z => 2 * max (-d z) 0
  have ha0 : ∀ z, 0 ≤ a z := fun z => mul_nonneg zero_le_two (le_max_right _ _)
  have hb0 : ∀ z, 0 ≤ b z := fun z => mul_nonneg zero_le_two (le_max_right _ _)
  have haw : ∀ z, a z ≤ 2 * w z := fun z => mul_le_mul_of_nonneg_left
    (max_le ((le_abs_self _).trans (hdw z)) (hw0 z)) zero_le_two
  have hbw : ∀ z, b z ≤ 2 * w z := fun z => mul_le_mul_of_nonneg_left
    (max_le ((neg_le_abs _).trans (hdw z)) (hw0 z)) zero_le_two
  have ha : Summable a := Summable.of_nonneg_of_le ha0 haw (hw.mul_left 2)
  have hb : Summable b := Summable.of_nonneg_of_le hb0 hbw (hw.mul_left 2)
  have hsub : ∀ σ, 2 * spinSum d σ = spinSum a σ - spinSum b σ := fun σ => by
    rw [← spinSum_sub ha hb, ← spinSum_const_mul]
    congr 1
    funext z
    simp only [a, b]
    rcases le_total 0 (d z) with hz | hz
    · rw [max_eq_left hz, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hz, max_eq_left (by linarith)]; ring
  have hpoint : ∀ σ, Real.exp |spinSum d σ| ≤ (1 / 2) * ((Real.exp (spinSum a σ)
      + Real.exp (-spinSum b σ)) + (Real.exp (spinSum b σ) + Real.exp (-spinSum a σ))) := by
    intro σ
    have key : ∀ x y : ℝ, Real.exp ((x + y) / 2) ≤ (1 / 2) * (Real.exp x + Real.exp y) := by
      intro x y
      have h1 : Real.exp ((x + y) / 2) = Real.exp (x / 2) * Real.exp (y / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp x = Real.exp (x / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h3 : Real.exp y = Real.exp (y / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
      rw [h1, h2, h3]
      nlinarith [sq_nonneg (Real.exp (x / 2) - Real.exp (y / 2))]
    have h1 := key (spinSum a σ) (-spinSum b σ)
    have h2 := key (spinSum b σ) (-spinSum a σ)
    have h3 : (spinSum a σ + -spinSum b σ) / 2 = spinSum d σ := by linarith [hsub σ]
    have h4 : (spinSum b σ + -spinSum a σ) / 2 = -spinSum d σ := by linarith [hsub σ]
    rw [h3] at h1
    rw [h4] at h2
    have h5 := (Real.exp_pos (spinSum d σ)).le
    have h6 := (Real.exp_pos (-spinSum d σ)).le
    rcases abs_choice (spinSum d σ) with h | h <;> rw [h] <;> linarith
  have hca := continuous_spinSum ha
  have hcb := continuous_spinSum hb
  set μ : Measure (Site → Bool) := (fieldState β g : Measure (Site → Bool))
  have i1 : Integrable (fun σ => Real.exp (spinSum a σ)) μ :=
    integrable_of_continuous (by fun_prop) μ
  have i2 : Integrable (fun σ => Real.exp (-spinSum b σ)) μ :=
    integrable_of_continuous (by fun_prop) μ
  have i3 : Integrable (fun σ => Real.exp (spinSum b σ)) μ :=
    integrable_of_continuous (by fun_prop) μ
  have i4 : Integrable (fun σ => Real.exp (-spinSum a σ)) μ :=
    integrable_of_continuous (by fun_prop) μ
  have hd : Summable d := Summable.of_norm_bounded hw hdw
  have hcd := continuous_spinSum hd
  refine (integral_mono (integrable_of_continuous (by fun_prop) μ)
    (((i1.add i2).add (i3.add i4)).const_mul (1 / 2)) hpoint).trans ?_
  have hm := zero_le_magnetization hβ hplus hh
  have hsa : ∑' z, a z ≤ 2 * ∑' z, w z := by
    rw [← tsum_mul_left]; exact ha.tsum_le_tsum haw (hw.mul_left 2)
  have hsb : ∑' z, b z ≤ 2 * ∑' z, w z := by
    rw [← tsum_mul_left]; exact hb.tsum_le_tsum hbw (hw.mul_left 2)
  have hea := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsa hm)
  have heb := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsb hm)
  have j1 := (integral_exp_spinSum_le hβ hplus (g := g) ha ha0 (fun z => (add_le_add
    (le_abs_self _) (haw z)).trans (hg z)) hh).trans hea
  have j2 := (integral_exp_neg_spinSum_le hβ hplus (g := g) hb hb0 (fun z => (add_le_add
    (neg_le_abs _) (hbw z)).trans (hg z)) hh).trans heb
  have j3 := (integral_exp_spinSum_le hβ hplus (g := g) hb hb0 (fun z => (add_le_add
    (le_abs_self _) (hbw z)).trans (hg z)) hh).trans heb
  have j4 := (integral_exp_neg_spinSum_le hβ hplus (g := g) ha ha0 (fun z => (add_le_add
    (neg_le_abs _) (haw z)).trans (hg z)) hh).trans hea
  have hsplit : ∫ σ, (1 / 2) * ((Real.exp (spinSum a σ) + Real.exp (-spinSum b σ))
        + (Real.exp (spinSum b σ) + Real.exp (-spinSum a σ))) ∂μ
      = (1 / 2) * ((∫ σ, Real.exp (spinSum a σ) ∂μ + ∫ σ, Real.exp (-spinSum b σ) ∂μ)
        + (∫ σ, Real.exp (spinSum b σ) ∂μ + ∫ σ, Real.exp (-spinSum a σ) ∂μ)) := by
    have e1 := integral_add i1 i2
    have e2 := integral_add i3 i4
    have e3 := integral_add (i1.add i2) (i3.add i4)
    simp only [Pi.add_apply] at e3
    rw [integral_const_mul, e3, e1, e2]
  change ∫ σ, (1 / 2) * ((Real.exp (spinSum a σ) + Real.exp (-spinSum b σ))
        + (Real.exp (spinSum b σ) + Real.exp (-spinSum a σ))) ∂μ ≤ _
  rw [hsplit]
  linarith

end Exponential

end IsingMag
