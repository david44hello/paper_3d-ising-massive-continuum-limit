-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.StateMoments

/-!
# Characteristic numbers in a cut-off field

`charNum g d` is the mean of `exp (i ∑ d_z σ_z)` at the field `g`.

* `tendsto_charNum_cutoff`: at the field `t_R φ(z / R) / s_R` with `φ` of compact support, the
  characteristic numbers of `X_R(f)` converge as `R → ∞` and `t_R → t`.  The limit `cutoffLimit` is
  an explicit function of `t` and of the limits of the zero-field moments of `f` and `φ`.
* `exists_cutoff_error`: if `φ = 1` on a large ball, then the constant field `t / s_R` and the
  field `t φ(z / R) / s_R` give nearly the same characteristic number.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset
open scoped SchwartzMap

namespace IsingMag

variable {β Δ : ℝ}

/-- The mean of `exp (i ∑ d_z σ_z)` at the field `g`. -/
noncomputable def charNum (β : ℝ) (g d : Site → ℝ) : ℂ :=
  ∫ σ, Complex.exp (spinSum d σ * Complex.I) ∂(fieldState β g : Measure (Site → Bool))

/-! ### The limit at a fixed cutoff -/

/-- The list with `j` entries `f` and `m` entries `φ`. -/
noncomputable def mixedTest (f φ : 𝓢(Space, ℝ)) (j m : ℕ) : Fin (j + m) → 𝓢(Space, ℝ) :=
  Fin.append (fun _ => f) fun _ => φ

/-- The limit of the zero-field moments `E X_R(f)^j X_R(φ)^m`. -/
noncomputable def limMixed (β : ℝ) (f φ : 𝓢(Space, ℝ)) (j m : ℕ) : ℝ :=
  limUnder atTop fun R => latticeMoment (stateCorr β) R fun i => ⇑(mixedTest f φ j m i)

theorem tendsto_mixed (hmom : ZeroFieldMoments (stateCorr β) Δ) (f φ : 𝓢(Space, ℝ)) (j m : ℕ) :
    Tendsto (fun R => latticeMoment (stateCorr β) R fun i => ⇑(mixedTest f φ j m i)) atTop
      (𝓝 (limMixed β f φ j m)) :=
  tendsto_nhds_limUnder (hmom.moments _ _)

/-- The limit of the characteristic numbers of `X_R(f)` at the field `t φ(z / R) / s_R`. -/
noncomputable def cutoffLimit (β : ℝ) (f φ : 𝓢(Space, ℝ)) (t : ℝ) : ℂ :=
  momentSeries (fun j m => t ^ m * limMixed β f φ j m) Complex.I
    / momentSeries (fun j m => t ^ m * limMixed β f φ j m) 0

theorem integral_mixed (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) {R : ℝ}
    (hR : 1 ≤ R) (f φ : 𝓢(Space, ℝ)) (j m : ℕ) :
    ∫ σ, spinSum (smearCoef β R f) σ ^ j * spinSum (smearCoef β R φ) σ ^ m
        ∂(fieldState β (fun _ => 0) : Measure (Site → Bool))
      = latticeMoment (stateCorr β) R fun i => ⇑(mixedTest f φ j m i) := by
  rw [← integral_prod_smear hβ hplus hR fun i => test_schwartz _]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp [mixedTest, Fin.prod_univ_add]

theorem one_le_integral_exp (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    {d : Site → ℝ} (hd : Summable d) :
    1 ≤ ∫ σ, Real.exp (spinSum d σ) ∂(fieldState β (fun _ => 0) : Measure (Site → Bool)) := by
  have hc := continuous_spinSum hd
  have hi := integrable_of_continuous hc (fieldState β (fun _ => 0) : Measure (Site → Bool))
  calc (1 : ℝ) = ∫ σ, (spinSum d σ + 1) ∂(fieldState β (fun _ => 0) : Measure (Site → Bool)) := by
        rw [integral_add hi (integrable_const 1), integral_spinSum_zero hβ hplus hd,
          integral_const, probReal_univ, one_smul, zero_add]
    _ ≤ _ := integral_mono (hi.add (integrable_const 1))
        (integrable_of_continuous (by fun_prop) _) fun σ => Real.add_one_le_exp _

/-- **The limit at a fixed cutoff.** -/
theorem tendsto_charNum_cutoff (hβ : 0 ≤ β) (hmom : ZeroFieldMoments (stateCorr β) Δ)
    (hplusb : PlusBoundaryBound (stateCorr β) (plusMean β)) (f φ : 𝓢(Space, ℝ))
    (hφ : HasCompactSupport φ) (t : ℝ) :
    Tendsto (fun p : ℝ × ℝ => charNum β (fun z => p.2 * smearCoef β p.1 φ z) (smearCoef β p.1 f))
      (atTop ×ˢ 𝓝 t) (𝓝 (cutoffLimit β f φ t)) := by
  have hplus := tendsto_plusMean hβ hmom hplusb
  set l : Filter (ℝ × ℝ) := atTop ×ˢ 𝓝 t
  set μ : Measure (Site → Bool) := (fieldState β (fun _ => 0) : Measure (Site → Bool)) with hμ
  let X : ℝ × ℝ → (Site → Bool) → ℝ := fun p => spinSum (smearCoef β p.1 f)
  let Y : ℝ × ℝ → (Site → Bool) → ℝ := fun p σ => p.2 * spinSum (smearCoef β p.1 φ) σ
  let M : ℕ → ℕ → ℝ := fun j m => t ^ m * limMixed β f φ j m
  have hR : ∀ᶠ p in l, 1 ≤ p.1 := tendsto_fst.eventually (eventually_ge_atTop 1)
  have ht : ∀ᶠ p in l, |p.2| ≤ |t| + 1 := by
    have h1 : Tendsto (fun p : ℝ × ℝ => |p.2|) l (𝓝 |t|) := tendsto_snd.abs
    exact (h1.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  have hM : ∀ j m, Tendsto (fun p => ∫ σ, X p σ ^ j * Y p σ ^ m ∂μ) l (𝓝 (M j m)) := by
    intro j m
    have h1 : Tendsto (fun p : ℝ × ℝ => p.2 ^ m
        * latticeMoment (stateCorr β) p.1 fun i => ⇑(mixedTest f φ j m i)) l (𝓝 (M j m)) :=
      (tendsto_snd.pow m).mul ((tendsto_mixed hmom f φ j m).comp tendsto_fst)
    refine h1.congr' (hR.mono fun p hp => ?_)
    rw [← integral_mixed hβ hplus hp, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [X, Y, mul_pow]
    ring
  obtain ⟨Nf, hNf⟩ := (test_schwartz f).bound
  obtain ⟨Nφ, hNφ⟩ := (test_schwartz φ).bound
  have hNf0 : 0 ≤ Nf := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hNf 0)) (decay_pos 0)
  have hNφ0 : 0 ≤ Nφ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hNφ 0)) (decay_pos 0)
  set N := 2 * Nf + 2 * ((|t| + 1) * Nφ) with hN
  obtain ⟨C, -, hC⟩ := exists_exp_sum_smear_le hβ hmom hplusb 0 N le_rfl (by positivity)
    (univ : Finset (Fin 2))
  have hXY : ∀ᶠ p in l, Continuous (X p) ∧ Continuous (Y p) ∧
      ∫ σ, Real.exp (2 * |X p σ| + 2 * |Y p σ|) ∂μ ≤ C := by
    filter_upwards [hR, ht] with p hp hpt
    have hs := blockScale_pos hβ hp
    refine ⟨continuous_spinSum (summable_smearCoef hp (test_schwartz f)),
      continuous_const.mul (continuous_spinSum (summable_smearCoef hp (test_schwartz φ))), ?_⟩
    have h1 := hC p.1 (fun _ => 0) (fun _ => 0)
      ![fun z => 2 * smearCoef β p.1 f z, fun z => (2 * p.2) * smearCoef β p.1 φ z] hp
      (fun z => by simp) fun i _ => ?_
    · refine le_trans (le_of_eq ?_) h1
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, spinSum_const_mul,
        abs_mul, abs_two, X, Y, mul_assoc]
    · have e1 := isSmear_smearCoef (β := β) hβ hp (y := 0) (f := fun x => 2 * f x) (N := N)
        fun x => by
          rw [abs_mul, abs_two, sub_zero]
          have := decay_pos x
          have h2 : 0 ≤ (2 * ((|t| + 1) * Nφ)) * decay x := by positivity
          calc 2 * |f x| ≤ 2 * (Nf * decay x) := by linarith [hNf x]
            _ ≤ N * decay x := by rw [hN]; linarith
      have e2 := isSmear_smearCoef (β := β) hβ hp (y := 0) (f := fun x => (2 * p.2) * φ x) (N := N)
        fun x => by
          rw [abs_mul, abs_mul, abs_two, sub_zero]
          have hx := decay_pos x
          have h2 : 0 ≤ (2 * Nf) * decay x := by positivity
          calc 2 * |p.2| * |φ x| ≤ 2 * (|t| + 1) * (Nφ * decay x) :=
                mul_le_mul (by linarith) (hNφ x) (abs_nonneg _) (by positivity)
            _ ≤ N * decay x := by rw [hN]; linarith
      fin_cases i
      · intro z
        refine le_trans (le_of_eq ?_) (e1 z)
        change |2 * smearCoef β p.1 f z| = |smearCoef β p.1 (fun x => 2 * f x) z|
        simp only [smearCoef]
        congr 1; ring
      · intro z
        refine le_trans (le_of_eq ?_) (e2 z)
        change |2 * p.2 * smearCoef β p.1 φ z| = |smearCoef β p.1 (fun x => 2 * p.2 * φ x) z|
        simp only [smearCoef]
        congr 1; ring
  have hnum := tendsto_integral_exp μ hM hXY (c := Complex.I) (by simp)
  have hden := tendsto_integral_exp μ hM hXY (c := 0) (by simp)
  have hden' : ∀ p : ℝ × ℝ, ∫ σ, Complex.exp ((0 : ℂ) * X p σ + Y p σ) ∂μ
      = ((∫ σ, Real.exp (Y p σ) ∂μ : ℝ) : ℂ) := fun p => by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp
  have hY1 : ∀ᶠ p in l, 1 ≤ ∫ σ, Real.exp (Y p σ) ∂μ := hR.mono fun p hp => by
    have h1 := one_le_integral_exp hβ hplus
      ((summable_smearCoef (β := β) hp (test_schwartz φ)).mul_left p.2)
    simpa only [spinSum_const_mul] using h1
  have hne : momentSeries M 0 ≠ 0 := by
    intro h0
    have h1 : Tendsto (fun p => ∫ σ, Real.exp (Y p σ) ∂μ) l (𝓝 (momentSeries M 0).re) := by
      refine ((Complex.continuous_re.tendsto _).comp hden).congr fun p => ?_
      rw [Function.comp_apply, hden', Complex.ofReal_re]
    have h2 := ge_of_tendsto h1 hY1
    rw [h0, Complex.zero_re] at h2
    linarith
  refine (hnum.div hden hne).congr' ?_
  filter_upwards [hR, hY1] with p hp hp1
  obtain ⟨ρ, hρ⟩ := hφ.isCompact.isBounded.exists_norm_le
  have hsupp : ∀ z, z ∉ smearBox ρ p.1 → p.2 * smearCoef β p.1 φ z = 0 := fun z hz => by
    rw [smearCoef_eq_zero (by linarith) (fun x hx => ?_) hz, mul_zero]
    exact image_eq_zero_of_notMem_tsupport fun hx' => absurd (hρ x hx') (not_le.mpr hx)
  have htilt := integral_add_field_complex hβ hplus (g := fun _ => 0) hsupp
    (F := fun σ => Complex.exp (spinSum (smearCoef β p.1 f) σ * Complex.I)) (by
      have := continuous_spinSum (summable_smearCoef (β := β) hp (test_schwartz f))
      fun_prop)
  simp only [zero_add, spinSum_const_mul] at htilt
  rw [Pi.div_apply, hden', div_eq_iff (by exact_mod_cast (one_pos.trans_le hp1).ne')]
  refine Eq.trans ?_ htilt.symm
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [X, Y]
  rw [Complex.exp_add, mul_comm Complex.I]
  push_cast
  rfl

end IsingMag
