-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.GapSmear

/-!
# The gap of the limit law of a scaling family and the upper bound for the lattice mass

* `gap_smearCov_decay`: for a Lipschitz function of finitely many smears in the half space, the
  covariance of its mirror image and its translate decays on the lattice at least with the rate of the
  lattice mass, without a further constant.
* `ScalingFamily.norm_evolution_le`: if `R` times the lattice mass exceeds `ν` for arbitrarily late
  members of the family, then on the complement of the vacuum the time evolution by the time one has a
  norm of at most `exp (-ν)`.
* `ScalingFamily.exists_mass_gap`: the vacuum is simple and there is a positive gap.
* `ScalingFamily.mass_le_gap`: `R` times the lattice mass is eventually at most `ν`, for every `ν` above
  the gap.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate InnerProductSpace NNReal

namespace IsingMag

/-! ### Decay on the lattice -/

/-- The covariance of `φ` of the reflected smears and `φ` of the smears moved by the time `u`, in the
zero-field state at the coupling `β`. -/
noncomputable def zeroSmearCov (β R : ℝ) {n : ℕ} (f : Fin n → 𝓢(Space, ℝ)) (φ : (Fin n → ℝ) → ℝ)
    (u : ℝ) : ℝ :=
  covar β (constField 0)
    (fun σ => φ fun i => blockField (criticalScale R) R σ (pullTest timeReflection (f i)))
    fun σ => φ fun i => blockField (criticalScale R) R σ (pullTest (timeShift u) (f i))

/-- The covariances of Lipschitz functions of smears decay on the lattice at least with the rate of the
lattice mass, without a further constant. -/
theorem gap_smearCov_decay {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) {μ : ℝ}
    (hμ : 0 < μ)
    (hlim : Tendsto (fun j : ℕ => -Real.log (pairCov β 0 (axisPoint j)) / j) atTop (𝓝 μ)) {R : ℝ}
    (hR1 : 1 ≤ R) {n : ℕ} (f : Fin n → 𝓢(Space, ℝ)) (hf : ∀ i, HasCompactSupport (f i))
    (hf' : ∀ i, tsupport (f i) ⊆ {x | 0 < x 0}) (φ : (Fin n → ℝ) → ℝ) (K : ℝ≥0)
    (hφ : LipschitzWith K φ) (i : ℕ) :
    0 ≤ zeroSmearCov β R f φ 0 ∧
      zeroSmearCov β R f φ ((2 * i : ℕ) / R)
        ≤ Real.exp (-(2 * i * μ)) * zeroSmearCov β R f φ 0 := by
  classical
  have hRpos : 0 < R := by linarith
  have hs : 0 < criticalScale R := blockScale_pos criticalCoupling_nonneg hR1
  obtain ⟨ρ, M, -, hM0, -, hM⟩ := exists_ball_bound f hf
  set A : Finset Site := Finset.univ.biUnion fun j => testSites (f j) R with hAdef
  have hdom := dominated_smear hf hM0 hM hs hR1 (A := A)
    (fun j => Finset.subset_biUnion_of_mem (fun j => testSites (f j) R) (Finset.mem_univ j)) hφ
  have hA : ∀ z ∈ A, 0 < z 0 := fun z hz => by
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hz
    have h1 : 0 < scaled R z 0 := hf' j (subset_tsupport _ ((mem_testSites (hf j) hRpos).mp hj))
    have h2 : 0 < (z 0 : ℝ) / R := h1
    have h3 : (0 : ℝ) < (z 0 : ℝ) := (div_pos_iff_of_pos_right hRpos).mp h2
    exact_mod_cast h3
  have key := mirror_covar_decay hβ hplus hμ hlim hdom hA i
  have hmirror : (fun σ : Site → Bool => φ fun j =>
      blockField (criticalScale R) R (fun z => σ (mirror z)) (f j))
      = fun σ => φ fun j => blockField (criticalScale R) R σ (pullTest timeReflection (f j)) := by
    funext σ
    rw [blockField_mirror _ hR1]
    rfl
  have hstep : (fun σ : Site → Bool => φ fun j =>
      blockField (criticalScale R) R (timeStep (2 * i) σ) (f j))
      = fun σ => φ fun j => blockField (criticalScale R) R σ
        (pullTest (timeShift ((2 * i : ℕ) / R)) (f j)) := by
    funext σ
    rw [blockField_timeStep _ hR1]
    rfl
  have hzero : ∀ j, pullTest (timeShift 0) (f j) = f j := fun j => by
    ext x
    rw [pullTest_apply, shift_zero]
  simp only [zeroSmearCov, hzero]
  rw [← hmirror, ← hstep]
  exact key

/-- A bounded factor and a small factor have a small covariance. -/
theorem gap_abs_covar_le (β : ℝ) (g : Site → ℝ) {X Z : (Site → Bool) → ℝ} (hX : Continuous X)
    (hZ : Continuous Z) {B : ℝ} (hB : ∀ σ, |X σ| ≤ B) :
    |covar β g X Z| ≤ 2 * B * stateExpect β g fun σ => |Z σ| := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB fun _ => true)
  have hEX : |stateExpect β g X| ≤ B := by
    have h1 := norm_integral_le_of_norm_le_const
      (μ := (fieldState β g : Measure (Site → Bool))) (f := X) (C := B)
      (Eventually.of_forall fun σ => hB _)
    rwa [probReal_univ, mul_one] at h1
  have hEZ : |stateExpect β g Z| ≤ stateExpect β g fun σ => |Z σ| := abs_integral_le_integral_abs
  rw [covar_eq _ _ hX hZ]
  calc |stateExpect β g (fun σ => X σ * Z σ) - stateExpect β g X * stateExpect β g Z|
      ≤ |stateExpect β g fun σ => X σ * Z σ| + |stateExpect β g X * stateExpect β g Z| := abs_sub _ _
    _ ≤ B * stateExpect β g (fun σ => |Z σ|) + B * stateExpect β g fun σ => |Z σ| := by
        refine add_le_add (abs_stateExpect_mul_le _ _ hX hZ hB) ?_
        rw [abs_mul]
        exact mul_le_mul hEX hEZ (abs_nonneg _) hB0
    _ = _ := by ring

section Family

variable {ι : Type*} {l : Filter ι} {β R : ι → ℝ} {Q : ProbabilityMeasure TemperedField} {Δ : ℝ}

theorem ScalingFamily.tendsto_smearCov (hF : ScalingFamily l β R Q) {n : ℕ}
    (f : Fin n → 𝓢(Space, ℝ)) {φ : (Fin n → ℝ) → ℝ} (hφ : Continuous φ) {B : ℝ}
    (hB : ∀ y, |φ y| ≤ B) (u : ℝ) :
    Tendsto (fun i => zeroSmearCov (β i) (R i) f φ u) l
      (𝓝 (fieldCov (Q : Measure TemperedField) f φ u)) := by
  have hXc : Continuous fun T : TemperedField => φ fun i => T (pullTest timeReflection (f i)) :=
    hφ.comp (continuous_smears _)
  have hYc : Continuous fun T : TemperedField => φ fun i => T (pullTest (timeShift u) (f i)) :=
    hφ.comp (continuous_smears _)
  have h1 := hF.tendsto_integral
    (G := fun T => φ (fun i => T (pullTest timeReflection (f i)))
      * φ fun i => T (pullTest (timeShift u) (f i))) (hXc.mul hYc) (C := B * B) fun T => by
      rw [abs_mul]
      exact mul_le_mul (hB _) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hB fun _ => 0))
  have h2 := hF.tendsto_integral hXc fun T => hB _
  have h3 := hF.tendsto_integral hYc fun T => hB _
  exact (h1.sub (h2.mul h3)).congr fun i =>
    (covar_eq (β i) _ (hXc.comp (blockField_continuous _ _))
      (hYc.comp (blockField_continuous _ _))).symm

/-- A small change of the time changes the covariance on the lattice by little, uniformly in the
member of the family. -/
theorem ScalingFamily.tendsto_smearCov_sub (hF : ScalingFamily l β R Q) (hin : CriticalInputs Δ)
    {n : ℕ} (f : Fin n → 𝓢(Space, ℝ)) (hf : ∀ i, HasCompactSupport (f i)) {φ : (Fin n → ℝ) → ℝ}
    {K : ℝ≥0} (hφ : LipschitzWith K φ) {B : ℝ} (hB : ∀ y, |φ y| ≤ B) {v : ι → ℝ} {u : ℝ}
    (hv : Tendsto v l (𝓝 u)) :
    Tendsto (fun j => |zeroSmearCov (β j) (R j) f φ (v j) - zeroSmearCov (β j) (R j) f φ u|) l
      (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := gap_exists_abs_blockField_le hin
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB fun _ => 0)
  set p : ℝ → Fin n → ℝ := fun w i =>
    decaySeminorm (pullTest (timeShift w) (f i) - pullTest (timeShift u) (f i)) with hp
  have hlim : Tendsto (fun j => 2 * B * (K * ∑ i, C * p (v j) i)) l (𝓝 0) := by
    have h1 : ∀ i, Tendsto (fun j => C * p (v j) i) l (𝓝 0) := fun i => by
      have h2 : Continuous fun w => p w i :=
        continuous_decaySeminorm.comp ((continuous_shift (hf i)).sub continuous_const)
      have h3 : p u i = 0 := by
        simp only [hp, sub_self, map_zero]
      have h4 := ((h2.tendsto u).comp hv).const_mul C
      rwa [h3, mul_zero] at h4
    have h5 := ((tendsto_finsetSum Finset.univ fun i _ => h1 i).const_mul (K : ℝ)).const_mul (2 * B)
    simpa using h5
  refine squeeze_zero' (Eventually.of_forall fun j => abs_nonneg _) ?_ hlim
  filter_upwards [hF.eventually_state hin] with j hstate
  obtain ⟨hβ, hβi, -, hR⟩ := hstate
  set w := v j with hw
  set X : (Site → Bool) → ℝ := fun σ =>
    φ fun i => blockField (criticalScale (R j)) (R j) σ (pullTest timeReflection (f i)) with hX
  set Y : ℝ → (Site → Bool) → ℝ := fun w σ =>
    φ fun i => blockField (criticalScale (R j)) (R j) σ (pullTest (timeShift w) (f i)) with hY
  have hXc : Continuous X :=
    hφ.continuous.comp ((continuous_smears _).comp (blockField_continuous _ _))
  have hYc : ∀ w, Continuous (Y w) := fun w =>
    hφ.continuous.comp ((continuous_smears _).comp (blockField_continuous _ _))
  have hWc : ∀ k : 𝓢(Space, ℝ), Continuous fun σ => blockField (criticalScale (R j)) (R j) σ k :=
    fun k => (continuous_eval k).comp (blockField_continuous _ _)
  have hdiff : zeroSmearCov (β j) (R j) f φ w - zeroSmearCov (β j) (R j) f φ u
      = covar (β j) (constField 0) X fun σ => Y w σ - Y u σ := by
    change covar (β j) (constField 0) X (Y w) - covar (β j) (constField 0) X (Y u) = _
    rw [covar_symm _ _ X (Y w), covar_symm _ _ X (Y u), covar_symm _ _ X,
      covar_sub_left _ _ (hYc w) (hYc u) hXc]
  have hZle : ∀ σ, |Y w σ - Y u σ| ≤ K * ∑ i, |blockField (criticalScale (R j)) (R j) σ
      (pullTest (timeShift w) (f i) - pullTest (timeShift u) (f i))| := fun σ => by
    have h1 := hφ.dist_le_mul
      (fun i => blockField (criticalScale (R j)) (R j) σ (pullTest (timeShift w) (f i)))
      fun i => blockField (criticalScale (R j)) (R j) σ (pullTest (timeShift u) (f i))
    rw [Real.dist_eq] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.2)
    refine (dist_pi_le_iff (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr fun i => ?_
    rw [Real.dist_eq, ← map_sub]
    exact Finset.single_le_sum (f := fun i => |blockField (criticalScale (R j)) (R j) σ
      (pullTest (timeShift w) (f i) - pullTest (timeShift u) (f i))|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hcomp : ∀ i, HasCompactSupport
      ⇑(pullTest (timeShift w) (f i) - pullTest (timeShift u) (f i)) := fun i =>
    HasCompactSupport.sub (hasCompactSupport_pullTest (timeShift w) (hf i))
      (hasCompactSupport_pullTest (timeShift u) (hf i))
  have hZmean : stateExpect (β j) (constField 0) (fun σ => |Y w σ - Y u σ|)
      ≤ K * ∑ i, C * p w i := by
    have h1 : stateExpect (β j) (constField 0) (fun σ => |Y w σ - Y u σ|)
        ≤ stateExpect (β j) (constField 0) fun σ => K * ∑ i, |blockField (criticalScale (R j)) (R j) σ
          (pullTest (timeShift w) (f i) - pullTest (timeShift u) (f i))| :=
      integral_mono (integrable_of_continuous ((hYc w).sub (hYc u)).abs _) (integrable_of_continuous
        (continuous_const.mul (continuous_finsetSum _ fun i _ => (hWc _).abs)) _) hZle
    refine h1.trans ?_
    unfold stateExpect
    rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_of_continuous (hWc _).abs _]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => hC _ hβ.le hβi _ hR _ (hcomp i)) K.2
  rw [hdiff]
  exact (gap_abs_covar_le _ _ hXc ((hYc w).sub (hYc u)) fun σ => hB _).trans
    (mul_le_mul_of_nonneg_left hZmean (by positivity))

/-! ### The limit -/

/-- If `R` times the lattice mass exceeds `ν` for arbitrarily late members, then the covariances of the
limit law at the time `2` are at most `exp (-2 ν)` times those at the time `0`. -/
theorem ScalingFamily.fieldCov_two_le (hF : ScalingFamily l β R Q) (hin : CriticalInputs Δ) {ν : ℝ}
    (hfreq : ∃ᶠ i in l, ν < R i * thermalMass (β i)) {n : ℕ}
    (f : Fin n → 𝓢(Space, ℝ)) (hf : ∀ i, HasCompactSupport (f i))
    (hf' : ∀ i, tsupport (f i) ⊆ {x | 0 < x 0}) {φ : (Fin n → ℝ) → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) {B : ℝ} (hB : ∀ y, |φ y| ≤ B) :
    fieldCov (Q : Measure TemperedField) f φ 2
      ≤ Real.exp (-(2 * ν)) * fieldCov (Q : Measure TemperedField) f φ 0 := by
  obtain ⟨c, hc, hmass⟩ := hF.axis_mass hin
  set v : ι → ℝ := fun i => ((2 * ⌊R i⌋₊ : ℕ) : ℝ) / R i with hv
  have hvlim : Tendsto v l (𝓝 2) := by
    have h1 := ((tendsto_nat_floor_div_atTop (R := ℝ)).const_mul 2).comp hF.scale
    rw [mul_one] at h1
    refine h1.congr fun i => ?_
    simp only [hv, Function.comp_apply]
    push_cast
    ring
  have hexp : Tendsto (fun i => Real.exp (-(v i * ν))) l (𝓝 (Real.exp (-(2 * ν)))) :=
    (Real.continuous_exp.tendsto _).comp (hvlim.mul_const ν).neg
  have hright := (hexp.mul (hF.tendsto_smearCov f hφ.continuous hB 0)).add
    (hF.tendsto_smearCov_sub hin f hf hφ hB hvlim)
  rw [add_zero] at hright
  refine le_of_tendsto_of_tendsto_of_frequently (hF.tendsto_smearCov f hφ.continuous hB 2)
    hright ((hfreq.and_eventually (hmass.and (hF.eventually_state hin))).mono fun i hi => ?_)
  obtain ⟨hRν, ⟨hlim, hlow⟩, hβ, -, hplus, hR⟩ := hi
  have hRpos : 0 < R i := by linarith
  have hμ : 0 < thermalMass (β i) := (div_pos hc hRpos).trans_le hlow
  obtain ⟨h0, h1⟩ := gap_smearCov_decay hβ.le hplus hμ hlim hR f hf hf' φ K hφ ⌊R i⌋₊
  have h2 : Real.exp (-(2 * ⌊R i⌋₊ * thermalMass (β i))) ≤ Real.exp (-(v i * ν)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have h3 : v i * (R i * thermalMass (β i)) = 2 * ⌊R i⌋₊ * thermalMass (β i) := by
      simp only [hv]
      push_cast
      field_simp
    rw [← h3]
    exact mul_le_mul_of_nonneg_left hRν.le (by positivity)
  have h4 := neg_abs_le (zeroSmearCov (β i) (R i) f φ (v i) - zeroSmearCov (β i) (R i) f φ 2)
  have h5 := h1.trans (mul_le_mul_of_nonneg_right h2 h0)
  change zeroSmearCov (β i) (R i) f φ (v i) ≤ _ at h5
  linarith

/-! ### The Hilbert space -/

/-- If `R` times the lattice mass exceeds `ν` for arbitrarily late members, then on the complement of
the vacuum the evolution by the time one has a norm of at most `exp (-ν)`. -/
theorem ScalingFamily.norm_evolution_le [l.NeBot] (hF : ScalingFamily l β R Q)
    (hin : CriticalInputs Δ) {ν : ℝ} (hfreq : ∃ᶠ i in l, ν < R i * thermalMass (β i)) {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {vec : halfSpaceCylinders →ₗ[ℂ] H}
    {T : ℝ → H →L[ℂ] H} (hT : IsTimeEvolution (Q : Measure TemperedField) vec T) {v : H}
    (hv : ⟪vec oneCylinder, v⟫_ℂ = 0) : ‖T 1 v‖ ≤ Real.exp (-ν) * ‖v‖ := by
  set μ : Measure TemperedField := (Q : Measure TemperedField) with hμ
  have h : IsReflectionLaw μ := hF.isReflectionLaw hin
  -- the vectors of centred Lipschitz cylinders
  have hdense : ∀ v ∈ centredVectors μ vec, ‖T 1 v‖ ≤ Real.exp (-ν) * ‖v‖ := by
    rintro v ⟨F, ⟨n, f, φ, K, hf, hf', hφ, ⟨B, hB⟩, hFφ⟩, hmean, rfl⟩
    have hre : LipschitzWith (‖Complex.reCLM‖₊ * K) fun y => (φ y).re :=
      Complex.reCLM.lipschitzWith.comp hφ
    have him : LipschitzWith (‖Complex.imCLM‖₊ * K) fun y => (φ y).im :=
      Complex.imCLM.lipschitzWith.comp hφ
    have h1 := hF.fieldCov_two_le hin hfreq f hf hf' hre
      fun y => (Complex.abs_re_le_norm _).trans (hB y)
    have h2 := hF.fieldCov_two_le hin hfreq f hf hf' him
      fun y => (Complex.abs_im_le_norm _).trans (hB y)
    have hform : (fieldForm μ F (shiftCylinder 2 F)).re
        ≤ Real.exp (-(2 * ν)) * (fieldForm μ F (shiftCylinder 0 F)).re := by
      rw [re_fieldForm_shift h hφ.continuous hB hFφ hmean zero_le_two,
        re_fieldForm_shift h hφ.continuous hB hFφ hmean le_rfl, mul_add]
      exact add_le_add h1 h2
    have hnorm : ∀ w : H, ‖w‖ ^ 2 = (⟪w, w⟫_ℂ).re := fun w =>
      (inner_self_eq_norm_sq (𝕜 := ℂ) w).symm
    have hleft : ‖T 1 (vec F)‖ ^ 2 = (fieldForm μ F (shiftCylinder 2 F)).re := by
      have h3 : T 1 (T 1 (vec F)) = vec (shiftCylinder 2 F) := by
        rw [← ContinuousLinearMap.comp_apply, ← hT.semigroup 1 1 zero_le_one zero_le_one,
          one_add_one_eq_two]
        exact hT.shift 2 zero_le_two F _ (shiftCylinder_apply zero_le_two F)
      rw [hnorm, hT.symmetric 1 zero_le_one, h3, hT.inner_vec]
      rfl
    have hright : ‖vec F‖ ^ 2 = (fieldForm μ F (shiftCylinder 0 F)).re := by
      rw [hnorm, hT.inner_vec, shiftCylinder_zero]
      rfl
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hleft, mul_pow, hright, ← Real.exp_nat_mul]
    refine hform.trans (le_of_eq ?_)
    congr 2
    push_cast
    ring
  exact closure_minimal hdense
    (isClosed_le (T 1).continuous.norm (continuous_const.mul continuous_norm))
    (mem_closure_centred h hT hv)

/-- A bound for the evolution by the time one gives exponential decay for all times. -/
theorem gap_norm_evolution_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : ℝ → H →L[ℂ] H} {Ω : H} (h : Semigroup.IsSymmetricSemigroup T Ω) {ν : ℝ} (hν : 0 ≤ ν)
    (hone : ∀ v, ⟪Ω, v⟫_ℂ = 0 → ‖T 1 v‖ ≤ Real.exp (-ν) * ‖v‖) {u : ℝ} (hu : 1 ≤ u) {v : H}
    (hv : ⟪Ω, v⟫_ℂ = 0) : ‖T u v‖ ≤ Real.exp ν * Real.exp (-(ν * u)) * ‖v‖ := by
  have hnat : ∀ n : ℕ, ∀ v, ⟪Ω, v⟫_ℂ = 0 → ‖T ((n + 1 : ℕ) : ℝ) v‖
      ≤ Real.exp (-(ν * (n + 1 : ℕ))) * ‖v‖ := fun n => by
    induction n with
    | zero => intro v hv; simpa using hone v hv
    | succ n ih =>
      intro v hv
      have h1 : T ((n + 1 + 1 : ℕ) : ℝ) v = T ((n + 1 : ℕ) : ℝ) (T 1 v) := by
        rw [Nat.cast_succ, h.semigroup _ 1 (Nat.cast_nonneg _) zero_le_one,
          ContinuousLinearMap.comp_apply]
      rw [h1]
      refine (ih _ (Semigroup.inner_vacuum_apply h zero_le_one hv)).trans ?_
      refine (mul_le_mul_of_nonneg_left (hone v hv) (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      push_cast
      ring
  obtain ⟨n, hn⟩ : ∃ n, ⌊u⌋₊ = n + 1 := Nat.exists_eq_succ_of_ne_zero
    (Nat.one_le_iff_ne_zero.mp (Nat.le_floor (by simpa using hu)))
  have h1 : ((n + 1 : ℕ) : ℝ) ≤ u := hn ▸ Nat.floor_le (by linarith)
  have h2 : u < ((n + 1 : ℕ) : ℝ) + 1 := hn ▸ Nat.lt_floor_add_one u
  have h3 : T u v = T (u - (n + 1 : ℕ)) (T ((n + 1 : ℕ) : ℝ) v) := by
    rw [← ContinuousLinearMap.comp_apply, ← h.semigroup _ _ (by linarith) (Nat.cast_nonneg _),
      sub_add_cancel]
  rw [h3]
  refine ((T (u - (n + 1 : ℕ))).le_of_opNorm_le (h.contraction _ (by linarith)) _).trans ?_
  rw [one_mul]
  refine (hnat n v hv).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith

/-- **Simple vacuum and mass gap** of the limit law. -/
theorem ScalingFamily.exists_mass_gap [l.NeBot] (hF : ScalingFamily l β R Q)
    (hin : CriticalInputs Δ) : ∃ m : ℝ, 0 < m ∧ HasMassGap (Q : Measure TemperedField) m := by
  have h := hF.isReflectionLaw hin
  obtain ⟨c, hc, hmass⟩ := hF.axis_mass hin
  have hfreq : ∃ᶠ i in l, c / 2 < R i * thermalMass (β i) := by
    refine Eventually.frequently ?_
    filter_upwards [hmass, hF.eventually_state hin] with i hi hstate
    have hR : 0 < R i := by linarith [hstate.2.2.2]
    have h1 := hi.2
    rw [div_le_iff₀ hR, mul_comm] at h1
    linarith
  obtain ⟨H, i₁, i₂, i₃, vec, T, ht⟩ := exists_time_evolution h
  obtain ⟨F, hFc⟩ := hF.exists_correlated_cylinder hin
  have hc2 : 0 < c / 2 := by positivity
  have hsym := isSymmetricSemigroup ht
  obtain ⟨m, hcm, hvac, hgap⟩ := Semigroup.exists_gap hsym
    (exists_apply_ne_zero ht (exists_orthogonal_ne_zero ht hFc))
    {v | ⟪vec oneCylinder, v⟫_ℂ = 0} (fun v hv => hv) (fun v hv => subset_closure hv) hc2
    (fun v hv => ⟨‖v‖ * (Real.exp (c / 2) * ‖v‖), fun u hu => by
      refine (norm_inner_le_norm _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (gap_norm_evolution_le hsym hc2.le
        (fun w hw => hF.norm_evolution_le hin hfreq ht hw) hu hv) (norm_nonneg v)).trans
        (le_of_eq ?_)
      ring⟩)
  exact ⟨m, hc2.trans_le hcm, H, i₁, i₂, i₃, vec, T, ht, hvac, hgap⟩

/-- **The upper bound for the lattice mass.**  For every `ν` above the gap of the limit law, `R` times
the lattice mass is at most `ν` for all late members of the family. -/
theorem ScalingFamily.mass_le_gap [l.NeBot] (hF : ScalingFamily l β R Q) (hin : CriticalInputs Δ)
    {m : ℝ} (hgap : HasMassGap (Q : Measure TemperedField) m) {ν : ℝ} (hν : m < ν) :
    ∀ᶠ i in l, R i * thermalMass (β i) ≤ ν := by
  by_contra hcon
  have hfreq : ∃ᶠ i in l, ν < R i * thermalMass (β i) :=
    (not_eventually.mp hcon).mono fun i hi => not_le.mp hi
  obtain ⟨H, i₁, i₂, i₃, vec, T, hT, -, hlub⟩ := hgap
  have hexp : Real.exp (-(m * 1)) ≤ Real.exp (-ν) := (hlub 1 zero_le_one).2 (by
    rintro r ⟨v, hv, hv1, rfl⟩
    exact (hF.norm_evolution_le hin hfreq hT hv).trans
      (mul_le_of_le_one_right (Real.exp_pos _).le hv1))
  rw [Real.exp_le_exp] at hexp
  linarith

end Family

end IsingMag
