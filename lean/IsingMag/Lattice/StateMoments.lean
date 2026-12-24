-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.SmearBounds

/-!
# Moments at zero field, and the density of a compactly supported field

* `integral_prod_smear`: the joint moments of `X_R` in the infinite-volume state at zero field are
  the lattice sums `latticeMoment`.
* `integral_add_field`: an additional field `e` of finite support has the density
  `exp (∑ e_z σ_z)` in infinite volume, up to normalization.
* `tendsto_integral_exp`: means of exponentials converge if all mixed moments converge and an
  exponential moment is bounded.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset
open scoped SchwartzMap

namespace IsingMag

local notation:10000 n " !" => Nat.factorial n

variable {β Δ : ℝ}

theorem summable_smearCoef {R : ℝ} (hR : 1 ≤ R) {f : Space → ℝ} (hf : Test f) :
    Summable (smearCoef β R f) :=
  (hasSum_scaled hf hR).summable.mul_left _

/-! ### Products of sums -/

theorem summable_prod_abs {k : ℕ} {c : Fin k → Site → ℝ} (hc : ∀ i, Summable (c i)) :
    Summable fun z : Fin k → Site => ∏ i, |c i (z i)| := by
  refine summable_of_sum_le (c := ∏ i, ∑' z, |c i z|)
    (fun z => Finset.prod_nonneg fun i _ => abs_nonneg _) fun s => ?_
  have hsub : s ⊆ Fintype.piFinset fun i => s.image fun z => z i := fun z hz =>
    Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hz
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ =>
    Finset.prod_nonneg fun i _ => abs_nonneg _).trans ?_
  rw [← Finset.prod_univ_sum (fun i => s.image fun z : Fin k → Site => z i) fun i z => |c i z|]
  exact Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun z _ => abs_nonneg _)
    fun i _ => (hc i).abs.sum_le_tsum _ fun z _ => abs_nonneg _

theorem tendsto_piCube (k : ℕ) :
    Tendsto (fun n => Fintype.piFinset fun _ : Fin k => cube n) atTop atTop :=
  tendsto_atTop_finset_of_monotone
    (fun _ _ h => Fintype.piFinset_subset _ _ fun _ => cube_mono h) fun z => by
      obtain ⟨N, hN⟩ := exists_cube z
      exact ⟨N, Fintype.mem_piFinset.mpr (hN N le_rfl)⟩

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

theorem integral_prod_spin {k : ℕ} (z : Fin k → Site) :
    ∫ σ, ∏ i, spin (σ (z i)) ∂(fieldState β (fun _ => 0) : Measure (Site → Bool))
      = stateCorr β k z :=
  tendsto_nhds_unique (tendsto_boxExpect_cube hβ hplus (fun _ => 0)
    (continuous_finsetProd _ fun i _ => continuous_spin_apply (z i))) (tendsto_boxCorr hβ z)

theorem integral_prod_spinSum {k : ℕ} {c : Fin k → Site → ℝ} (hc : ∀ i, Summable (c i)) :
    ∫ σ, ∏ i, spinSum (c i) σ ∂(fieldState β (fun _ => 0) : Measure (Site → Bool))
      = ∑' z : Fin k → Site, (∏ i, c i (z i)) * stateCorr β k z := by
  set μ : Measure (Site → Bool) := (fieldState β (fun _ => 0) : Measure (Site → Bool))
  have h1 : Tendsto (fun n => ∫ σ, ∏ i, linearSum (cube n) (c i) σ ∂μ) atTop
      (𝓝 (∫ σ, ∏ i, spinSum (c i) σ ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ∏ i, ∑' z, |c i z|)
      (fun n => (continuous_finsetProd _ fun i _ =>
        continuous_linearSum _ (c i)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun σ => ?_)
      (Eventually.of_forall fun σ => tendsto_finsetProd _ fun i _ =>
        tendsto_linearSum_cube (hc i) σ)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => abs_linearSum_le _ (hc i) σ
  have hsum : Summable fun z : Fin k → Site => (∏ i, c i (z i)) * stateCorr β k z := by
    refine Summable.of_norm_bounded (summable_prod_abs hc) fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => abs_nonneg _)
      (abs_stateCorr_le_one hβ z)
  refine tendsto_nhds_unique h1 ((hsum.hasSum.comp (tendsto_piCube k)).congr fun n => ?_)
  have h2 : ∀ σ, ∏ i, linearSum (cube n) (c i) σ
      = ∑ z ∈ Fintype.piFinset fun _ : Fin k => cube n,
          (∏ i, c i (z i)) * ∏ i, spin (σ (z i)) := fun σ => by
    simp only [linearSum, Finset.prod_univ_sum, Finset.prod_mul_distrib]
  have hint : ∀ z : Fin k → Site,
      Integrable (fun σ : Site → Bool => (∏ i, c i (z i)) * ∏ i, spin (σ (z i))) μ := fun z =>
    integrable_of_continuous (continuous_const.mul
      (continuous_finsetProd _ fun i _ => continuous_spin_apply (z i))) _
  simp only [h2]
  rw [integral_finsetSum _ fun z _ => hint z]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_const_mul, integral_prod_spin hβ hplus]

/-- The joint moments of `X_R` in the state at zero field. -/
theorem integral_prod_smear {R : ℝ} (hR : 1 ≤ R) {k : ℕ} {f : Fin k → Space → ℝ}
    (hf : ∀ i, Test (f i)) :
    ∫ σ, ∏ i, spinSum (smearCoef β R (f i)) σ
        ∂(fieldState β (fun _ => 0) : Measure (Site → Bool))
      = latticeMoment (stateCorr β) R f := by
  rw [integral_prod_spinSum hβ hplus fun i => summable_smearCoef hR (hf i), latticeMoment,
    ← tsum_mul_left]
  refine tsum_congr fun z => ?_
  simp only [smearCoef, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring

/-! ### The density of an additional field -/

theorem integral_add_field {g e : Site → ℝ} {A : Finset Site} (he : ∀ z, z ∉ A → e z = 0)
    {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    (∫ σ, F σ ∂(fieldState β (fun y => g y + e y) : Measure (Site → Bool)))
        * ∫ σ, Real.exp (spinSum e σ) ∂(fieldState β g : Measure (Site → Bool))
      = ∫ σ, F σ * Real.exp (spinSum e σ) ∂(fieldState β g : Measure (Site → Bool)) := by
  have hs : ∀ σ, spinSum e σ = linearSum A e σ := spinSum_eq_linearSum he
  have hc : Continuous fun σ => Real.exp (spinSum e σ) := by
    simp only [hs]
    exact Real.continuous_exp.comp (continuous_linearSum A e)
  have h1 := (tendsto_boxExpect_cube hβ hplus (fun y => g y + e y) hF).mul
    (tendsto_boxExpect_cube hβ hplus g hc)
  have h2 := tendsto_boxExpect_cube hβ hplus g (hF.mul hc)
  obtain ⟨N, hN⟩ := exists_cube_superset A
  refine tendsto_nhds_unique h1 (h2.congr' ((eventually_ge_atTop N).mono fun n hn => ?_))
  have hsum : ∀ σ, spinSum e σ = linearSum (cube n) e σ :=
    spinSum_eq_linearSum fun z hz => he z fun hA => hz (hN n hn hA)
  simp only [hsum]
  exact (boxExpect_add_field _ g e F).symm

theorem integral_add_field_complex {g e : Site → ℝ} {A : Finset Site} (he : ∀ z, z ∉ A → e z = 0)
    {F : (Site → Bool) → ℂ} (hF : Continuous F) :
    (∫ σ, F σ ∂(fieldState β (fun y => g y + e y) : Measure (Site → Bool)))
        * ((∫ σ, Real.exp (spinSum e σ) ∂(fieldState β g : Measure (Site → Bool)) : ℝ) : ℂ)
      = ∫ σ, F σ * Real.exp (spinSum e σ) ∂(fieldState β g : Measure (Site → Bool)) := by
  have hs : ∀ σ, spinSum e σ = linearSum A e σ := spinSum_eq_linearSum he
  have hc : Continuous fun σ => Real.exp (spinSum e σ) := by
    simp only [hs]
    exact Real.continuous_exp.comp (continuous_linearSum A e)
  have hint : ∀ (μ : Measure (Site → Bool)) [IsFiniteMeasure μ] {G : (Site → Bool) → ℂ},
      Continuous G → Integrable G μ := fun μ _ {G} hG => by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
    exact Integrable.of_bound hG.aestronglyMeasurable M (Eventually.of_forall fun σ => hM σ trivial)
  have hG : Continuous fun σ => F σ * ((Real.exp (spinSum e σ) : ℝ) : ℂ) :=
    hF.mul (Complex.continuous_ofReal.comp hc)
  have h1 := integral_add_field hβ hplus (g := g) he (Complex.continuous_re.comp hF)
  have h2 := integral_add_field hβ hplus (g := g) he (Complex.continuous_im.comp hF)
  apply Complex.ext
  · rw [Complex.re_mul_ofReal]
    have e1 : (∫ σ, F σ ∂(fieldState β (fun y => g y + e y) : Measure (Site → Bool))).re
        = ∫ σ, (F σ).re ∂(fieldState β (fun y => g y + e y) : Measure (Site → Bool)) :=
      (integral_re (hint _ hF)).symm
    have e2 : (∫ σ, F σ * ((Real.exp (spinSum e σ) : ℝ) : ℂ)
          ∂(fieldState β g : Measure (Site → Bool))).re
        = ∫ σ, (F σ * ((Real.exp (spinSum e σ) : ℝ) : ℂ)).re
          ∂(fieldState β g : Measure (Site → Bool)) := (integral_re (hint _ hG)).symm
    rw [e1, e2]
    simp only [Complex.re_mul_ofReal]
    exact h1
  · rw [Complex.im_mul_ofReal]
    have e1 : (∫ σ, F σ ∂(fieldState β (fun y => g y + e y) : Measure (Site → Bool))).im
        = ∫ σ, (F σ).im ∂(fieldState β (fun y => g y + e y) : Measure (Site → Bool)) :=
      (integral_im (hint _ hF)).symm
    have e2 : (∫ σ, F σ * ((Real.exp (spinSum e σ) : ℝ) : ℂ)
          ∂(fieldState β g : Measure (Site → Bool))).im
        = ∫ σ, (F σ * ((Real.exp (spinSum e σ) : ℝ) : ℂ)).im
          ∂(fieldState β g : Measure (Site → Bool)) := (integral_im (hint _ hG)).symm
    rw [e1, e2]
    simp only [Complex.im_mul_ofReal]
    exact h2

end State

/-! ### Exponentials as series of mixed moments -/

theorem integrable_complex_of_continuous {F : (Site → Bool) → ℂ} (hF : Continuous F)
    (μ : Measure (Site → Bool)) [IsFiniteMeasure μ] : Integrable F μ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact Integrable.of_bound hF.aestronglyMeasurable M (Eventually.of_forall fun σ => hM σ trivial)

/-- The term of order `n` in the expansion of `E exp (c X + Y)` for the mixed moments
`M j m = E X^j Y^m`. -/
noncomputable def momentTerm (M : ℕ → ℕ → ℝ) (c : ℂ) (n : ℕ) : ℂ :=
  (∑ j ∈ range (n + 1), c ^ j * (M j (n - j) : ℂ) * (n.choose j : ℂ)) / (n ! : ℂ)

/-- The series for `E exp (c X + Y)`. -/
noncomputable def momentSeries (M : ℕ → ℕ → ℝ) (c : ℂ) : ℂ := ∑' n, momentTerm M c n

section Series

variable (μ : Measure (Site → Bool)) [IsProbabilityMeasure μ]

theorem integral_pow_eq {X Y : (Site → Bool) → ℝ} (hX : Continuous X) (hY : Continuous Y) (c : ℂ)
    (n : ℕ) : ∫ σ, (c * X σ + Y σ) ^ n / (n ! : ℂ) ∂μ
      = momentTerm (fun j m => ∫ σ, X σ ^ j * Y σ ^ m ∂μ) c n := by
  rw [integral_div, momentTerm]
  congr 1
  simp only [add_pow]
  rw [integral_finsetSum _ fun j _ => integrable_complex_of_continuous (by fun_prop) μ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const]
  congr 1
  have h : ∀ σ, (c * (X σ : ℂ)) ^ j * (Y σ : ℂ) ^ (n - j)
      = c ^ j * ((X σ ^ j * Y σ ^ (n - j) : ℝ) : ℂ) := fun σ => by push_cast; ring
  simp only [h]
  rw [integral_const_mul, integral_complex_ofReal]

theorem norm_pow_div_le {c : ℂ} (hc : ‖c‖ ≤ 1) (x y : ℝ) (n : ℕ) :
    ‖(c * x + y) ^ n / (n ! : ℂ)‖ ≤ (1 / 2) ^ n * Real.exp (2 * |x| + 2 * |y|) := by
  have h1 : ‖c * x + y‖ ≤ |x| + |y| := by
    refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [Complex.norm_real, Real.norm_eq_abs]))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) hc
  have h2 := Real.pow_div_factorial_le_exp (x := 2 * |x| + 2 * |y|) (by positivity) n
  rw [norm_div, norm_pow, Complex.norm_natCast]
  calc ‖c * x + y‖ ^ n / n ! ≤ (|x| + |y|) ^ n / n ! := by gcongr
    _ = (1 / 2) ^ n * ((2 * |x| + 2 * |y|) ^ n / n !) := by
        rw [← mul_add, mul_pow, one_div, inv_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

theorem norm_momentTerm_le {X Y : (Site → Bool) → ℝ} (hX : Continuous X) (hY : Continuous Y)
    {c : ℂ} (hc : ‖c‖ ≤ 1) {C : ℝ} (hC : ∫ σ, Real.exp (2 * |X σ| + 2 * |Y σ|) ∂μ ≤ C) (n : ℕ) :
    ‖momentTerm (fun j m => ∫ σ, X σ ^ j * Y σ ^ m ∂μ) c n‖ ≤ C * (1 / 2) ^ n := by
  rw [← integral_pow_eq μ hX hY, mul_comm]
  refine (norm_integral_le_of_norm_le (integrable_of_continuous (by fun_prop) μ)
    (Eventually.of_forall fun σ => norm_pow_div_le hc (X σ) (Y σ) n)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hC (by positivity)

theorem integral_exp_eq_series {X Y : (Site → Bool) → ℝ} (hX : Continuous X) (hY : Continuous Y)
    {c : ℂ} (hc : ‖c‖ ≤ 1) : ∫ σ, Complex.exp (c * X σ + Y σ) ∂μ
      = momentSeries (fun j m => ∫ σ, X σ ^ j * Y σ ^ m ∂μ) c := by
  have hsum : Summable fun n : ℕ => ∫ σ, ‖(c * X σ + Y σ) ^ n / (n ! : ℂ)‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun σ => norm_nonneg _) (fun n => ?_)
      (summable_half (∫ σ, Real.exp (2 * |X σ| + 2 * |Y σ|) ∂μ))
    rw [mul_comm, ← integral_const_mul]
    exact integral_mono (integrable_complex_of_continuous (by fun_prop) μ).norm
      (integrable_of_continuous (by fun_prop) μ) fun σ => norm_pow_div_le hc (X σ) (Y σ) n
  have h := hasSum_integral_of_summable_integral_norm
    (fun n : ℕ => integrable_complex_of_continuous (F := fun σ => (c * X σ + Y σ) ^ n / (n ! : ℂ))
      (by fun_prop) μ) hsum
  have hexp : ∀ σ, ∑' n : ℕ, (c * X σ + Y σ) ^ n / (n ! : ℂ) = Complex.exp (c * X σ + Y σ) :=
    fun σ => by
      have h1 := NormedSpace.expSeries_div_hasSum_exp (c * (X σ : ℂ) + (Y σ : ℂ))
      rw [← Complex.exp_eq_exp_ℂ] at h1
      exact h1.tsum_eq
  simp only [hexp] at h
  rw [← h.tsum_eq, momentSeries]
  exact tsum_congr fun n => integral_pow_eq μ hX hY c n

/-- Means of exponentials converge if all mixed moments converge and an exponential moment stays
bounded. -/
theorem tendsto_integral_exp {ι : Type*} {l : Filter ι} {X Y : ι → (Site → Bool) → ℝ}
    {M : ℕ → ℕ → ℝ}
    (hM : ∀ j m, Tendsto (fun i => ∫ σ, X i σ ^ j * Y i σ ^ m ∂μ) l (𝓝 (M j m))) {C : ℝ}
    (hXY : ∀ᶠ i in l, Continuous (X i) ∧ Continuous (Y i) ∧
      ∫ σ, Real.exp (2 * |X i σ| + 2 * |Y i σ|) ∂μ ≤ C) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    Tendsto (fun i => ∫ σ, Complex.exp (c * X i σ + Y i σ) ∂μ) l (𝓝 (momentSeries M c)) := by
  have h : Tendsto (fun i => momentSeries (fun j m => ∫ σ, X i σ ^ j * Y i σ ^ m ∂μ) c) l
      (𝓝 (momentSeries M c)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_half C) (fun n => ?_)
      (hXY.mono fun i hi n => norm_momentTerm_le μ hi.1 hi.2.1 hc hi.2.2 n)
    refine (tendsto_finsetSum _ fun j _ => ?_).div_const _
    exact (((Complex.continuous_ofReal.tendsto _).comp (hM j (n - j))).const_mul _).mul_const _
  exact h.congr' (hXY.mono fun i hi => (integral_exp_eq_series μ hi.1 hi.2.1 hc).symm)

end Series

end IsingMag
