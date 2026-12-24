-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Scalar.RimPoly
public import IsingMag.Radial.OverlapMoments

/-!
# The variable of the critical bond on the unit sphere

* `tendsto_critMean_continuous`: means of bounded continuous functions of polynomials in smears converge.
* `BondRule.exists_variable`: there is a bounded measurable function `V` of the critical field that is, in square
  mean, the limit of the polynomials that approximate the prediction of a bond from the rim.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace ENNReal

namespace IsingMag

variable {Δ E b c C : ℝ} {φ : CTest} {Dn : ℝ → ℝ}

theorem blockField_eq_smearAt {r : ℝ} (hr : 1 ≤ r) (σ : Site → Bool) (f : 𝓢(Space, ℝ)) :
    blockField (criticalScale r) r σ f = smearAt r 0 f σ := by
  rw [smearAt, show blockField (criticalScale r) r σ f = (criticalScale r)⁻¹ * ∑' z : Site, f (scaled r z) * spin (σ z)
    from strongField_apply _ hr σ f]
  simp only [sub_zero]

theorem polyField_blockField {r : ℝ} (hr : 1 ≤ r) (P : TestPoly) (σ : Site → Bool) :
    polyField P (blockField (criticalScale r) r σ) = polyAt r 0 P σ := by
  rw [polyField, polyAt]
  congr 1
  refine congrArg _ (funext fun f => blockField_eq_smearAt hr σ f.1)

theorem criticalState_zero : criticalState 0 = couplingState (coupling criticalCoupling) := by
  rw [criticalState, fieldState, couplingState]
  rfl

/-- Means of bounded continuous functions of the field converge. -/
theorem tendsto_critMean_continuous (hin : CriticalInputs Δ) {G : TemperedField → ℝ} (hG : Continuous G) {K : ℝ}
    (hK : ∀ ω, |G ω| ≤ K) : Tendsto (fun r : ℝ => critMean fun σ => G (blockField (criticalScale r) r σ)) atTop
      (𝓝 (∫ ω, G ω ∂criticalFieldLaw)) := by
  have h1 := tendsto_magneticLaw_const hin 0
  have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h1
    (BoundedContinuousFunction.ofNormedAddCommGroup G hG K hK)
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have h3 := integral_magneticLaw_zero hr hG
  rw [criticalState_zero] at h3
  exact h3

theorem integrable_polyField (hin : CriticalInputs Δ) (P : TestPoly) : Integrable (polyField P) criticalFieldLaw := by
  have h1 := ((criticalLimit_critical hin (tendsto_id (α := ℝ) (x := atTop))).tendsto_polyAt_mul_list hin P []).1
  simpa using h1

theorem polyField_mul (P Q : TestPoly) (ω : TemperedField) : polyField (P * Q) ω = polyField P ω * polyField Q ω :=
  map_mul _ _ _

theorem polyField_sub (P Q : TestPoly) (ω : TemperedField) : polyField (P - Q) ω = polyField P ω - polyField Q ω :=
  map_sub _ _ _

theorem memLp_polyField (hin : CriticalInputs Δ) (P : TestPoly) : MemLp (polyField P) 2 criticalFieldLaw := by
  refine (memLp_two_iff_integrable_sq (integrable_polyField hin P).aestronglyMeasurable).mpr ?_
  refine (integrable_polyField hin (P * P)).congr (Eventually.of_forall fun ω => ?_)
  simp only [polyField_mul, sq]

/-- The square mean of a polynomial is the limit of the lattice square means. -/
theorem tendsto_cNorm_polyAt (hin : CriticalInputs Δ) (P : TestPoly) :
    Tendsto (fun r => cNorm (polyAt r 0 P)) atTop (𝓝 √(∫ ω, polyField P ω ^ 2 ∂criticalFieldLaw)) := by
  have hcrit := criticalLimit_critical hin (tendsto_id (α := ℝ) (x := atTop))
  have h1 := (hcrit.tendsto_polyAt hin (P * P)).sqrt
  have h2 : limitMean (P * P) = ∫ ω, polyField P ω ^ 2 ∂criticalFieldLaw := by
    simp only [limitMean, polyField_mul, sq]
  rw [h2] at h1
  refine h1.congr fun r => ?_
  simp only [polyAt_mul, id_eq, cNorm, couplingNorm, stateNorm, sq]
  rfl

theorem norm_toLp_polyField (hin : CriticalInputs Δ) (P : TestPoly) :
    ‖(memLp_polyField hin P).toLp‖ = √(∫ ω, polyField P ω ^ 2 ∂criticalFieldLaw) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(memLp_polyField hin P).coeFn_toLp] with ω h1
  rw [h1]
  simp [sq]

/-- The excess of `|x|` over `M`, cut at one. -/
noncomputable def excess (M x : ℝ) : ℝ := min 1 (max 0 (|x| - M))

theorem excess_nonneg (M x : ℝ) : 0 ≤ excess M x := le_min zero_le_one (le_max_left _ _)

theorem excess_le_one (M x : ℝ) : excess M x ≤ 1 := min_le_left _ _

theorem excess_zero {M x : ℝ} (h : |x| ≤ M) : excess M x = 0 := by
  rw [excess, max_eq_left (by linarith), min_eq_right zero_le_one]

theorem le_of_excess {M x : ℝ} (h : excess M x = 0) : |x| ≤ M := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : 0 < excess M x := lt_min one_pos (lt_max_of_lt_right (by linarith))
  linarith

theorem continuous_excessOver (M : ℝ) : Continuous (excess M) :=
  continuous_const.min (continuous_const.max (continuous_abs.sub continuous_const))

theorem excess_sub_le (M x y : ℝ) : excess M x ≤ excess M y + |x - y| := by
  have h1 : |x| ≤ |y| + |x - y| := by
    have := abs_add_le y (x - y)
    rwa [add_sub_cancel] at this
  have h0 := abs_nonneg (x - y)
  rw [excess, excess]
  rcases le_total 1 (max 0 (|y| - M)) with h2 | h2
  · rw [min_eq_left h2]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h2]
    refine (min_le_right _ _).trans (max_le ?_ ?_)
    · linarith [le_max_left 0 (|y| - M)]
    · linarith [le_max_right 0 (|y| - M)]

theorem cNorm_abs_mean_le {F : (Site → Bool) → ℝ} (hF : IsLocal F) : critMean (fun σ => |F σ|) ≤ cNorm F :=
  integral_abs_le_stateNorm hF

/-- **The variable of the bond.** -/
theorem BondRule.exists_variable (h : BondRule b φ Dn c C) (hin : ThermalInputs Δ E) :
    ∃ (V : TemperedField → ℝ) (M : ℝ), Measurable V ∧ 0 < M ∧ (∀ ω, |V ω| ≤ M) ∧
      (∀ᶠ r in atTop, ∀ e : Site × Fin 3, ∀ σ, |rimBond r e σ| ≤ M * Dn r) ∧
      ∀ κ : ℝ, 0 < κ → ∃ W : TestPoly, W ∈ MvPolynomial.supported ℝ outTests ∧
        √(∫ ω, (V ω - polyField W ω) ^ 2 ∂criticalFieldLaw) ≤ κ ∧
        ∀ᶠ r in atTop, ∀ i : Fin 3, cNorm (fun σ => rimBond r (0, i) σ - Dn r * polyAt r 0 W σ) ≤ κ * Dn r := by
  have hcri := hin.critical
  obtain ⟨M, hM, hrim⟩ := h.exists_rim_bound hin one_pos
  simp only [one_mul] at hrim
  have hpow : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun n => by positivity
  choose W hWs hW using fun n : ℕ => h.exists_rim_poly hin (hpow n)
  have hcrit := criticalLimit_critical hcri (tendsto_id (α := ℝ) (x := atTop))
  have hloc := fun n => hcrit.toScaledFamily.isLocal_polyAt (W n)
  -- the distance of two of the polynomials
  have hdist : ∀ n m : ℕ, ‖(memLp_polyField hcri (W n - W m)).toLp‖ ≤ (1 / 2) ^ n + (1 / 2) ^ m := by
    intro n m
    rw [norm_toLp_polyField hcri]
    refine le_of_tendsto (tendsto_cNorm_polyAt hcri (W n - W m)) ?_
    filter_upwards [hW n, hW m, h.pos, hloc n, hloc m] with r h1 h2 h3 h4 h5
    simp only [id_eq] at h4 h5
    have hu := isLocal_rimBond r ((0 : Site), (0 : Fin 3))
    have h6 := cNorm_add_le (isLocal_minus hu (h5.const_mul' (Dn r)))
      ((isLocal_minus hu (h4.const_mul' (Dn r))).const_mul' (-1))
    rw [cNorm_const_mul, abs_neg, abs_one, one_mul] at h6
    have h7 : (fun σ => rimBond r (0, 0) σ - Dn r * polyAt r 0 (W m) σ
        + -1 * (rimBond r (0, 0) σ - Dn r * polyAt r 0 (W n) σ)) = fun σ => Dn r * polyAt r 0 (W n - W m) σ := by
      funext σ
      simp only [polyAt_sub]
      ring
    rw [h7, cNorm_const_mul, abs_of_pos h3] at h6
    have h8 : Dn r * cNorm (polyAt r 0 (W n - W m)) ≤ Dn r * ((1 / 2) ^ n + (1 / 2) ^ m) := by
      linarith [h1 0, h2 0]
    exact le_of_mul_le_mul_left h8 h3
  let F : ℕ → Lp ℝ 2 criticalFieldLaw := fun n => (memLp_polyField hcri (W n)).toLp
  have hsub : ∀ n m, F n - F m = (memLp_polyField hcri (W n - W m)).toLp := by
    intro n m
    refine ((memLp_polyField hcri (W n)).toLp_sub (memLp_polyField hcri (W m))).symm.trans ?_
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => (polyField_sub (W n) (W m) ω).symm)
  have hcauchy : CauchySeq F := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨n, fun m hm => ?_⟩
    rw [dist_eq_norm, hsub]
    have h1 : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    linarith [hdist m n]
  obtain ⟨U, hU⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hUn : ∀ n, ‖U - F n‖ ≤ (1 / 2) ^ n := by
    intro n
    have h1 : Tendsto (fun m => ‖F m - F n‖) atTop (𝓝 ‖U - F n‖) := (hU.sub_const (F n)).norm
    have h2 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m + (1 / 2) ^ n) atTop (𝓝 (0 + (1 / 2) ^ n)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).add_const _
    rw [zero_add] at h2
    refine le_of_tendsto_of_tendsto' h1 h2 fun m => ?_
    rw [hsub]
    exact hdist m n
  have hUnorm : ∀ n, √(∫ ω, (U ω - polyField (W n) ω) ^ 2 ∂criticalFieldLaw) = ‖U - F n‖ := by
    intro n
    rw [← Real.sqrt_sq (norm_nonneg (U - F n)), ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub U (F n), (memLp_polyField hcri (W n)).coeFn_toLp] with ω h1 h2
    have h3 : (F n) ω = polyField (W n) ω := h2
    rw [h1, Pi.sub_apply, h3]
    simp [sq]
  -- the bound
  have hae : ∀ᵐ ω ∂criticalFieldLaw, |U ω| ≤ M := by
    have hUm : AEStronglyMeasurable (⇑U) criticalFieldLaw := (Lp.memLp U).aestronglyMeasurable
    have hexU : Integrable (fun ω => excess M (U ω)) criticalFieldLaw :=
      Integrable.of_bound ((continuous_excessOver M).comp_aestronglyMeasurable hUm) 1 (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (excess_nonneg _ _)]; exact excess_le_one _ _)
    have hsmall : ∀ n : ℕ, ∫ ω, excess M (U ω) ∂criticalFieldLaw ≤ (1 / 2) ^ n + (1 / 2) ^ n := by
      intro n
      have hcont : Continuous fun ω => excess M (polyField (W n) ω) :=
        (continuous_excessOver M).comp (continuous_polyField (W n))
      have hb : ∀ ω, |excess M (polyField (W n) ω)| ≤ 1 := fun ω => by
        rw [abs_of_nonneg (excess_nonneg _ _)]; exact excess_le_one _ _
      have h1 : ∫ ω, excess M (polyField (W n) ω) ∂criticalFieldLaw ≤ (1 / 2) ^ n := by
        refine le_of_tendsto (tendsto_critMean_continuous hcri hcont hb) ?_
        filter_upwards [hW n, hrim, hloc n, eventually_ge_atTop 1] with r h1 h2 h3 h4
        simp only [id_eq, polyField_blockField h4] at h3 ⊢
        have hu := isLocal_rimBond r ((0 : Site), (0 : Fin 3))
        have h5 : IsLocal fun σ => polyAt r 0 (W n) σ - (Dn r)⁻¹ * rimBond r (0, 0) σ :=
          isLocal_minus h3 (hu.const_mul' _)
        have h6 : cNorm (fun σ => polyAt r 0 (W n) σ - (Dn r)⁻¹ * rimBond r (0, 0) σ) ≤ (1 / 2) ^ n := by
          have h7 : (fun σ => polyAt r 0 (W n) σ - (Dn r)⁻¹ * rimBond r (0, 0) σ)
              = fun σ => -(Dn r)⁻¹ * (rimBond r (0, 0) σ - Dn r * polyAt r 0 (W n) σ) := by
            funext σ
            have := h2.1.ne'
            field_simp
            ring
          rw [h7, cNorm_const_mul, abs_neg, abs_of_pos (inv_pos.mpr h2.1), inv_mul_le_iff₀ h2.1, mul_comm]
          exact h1 0
        refine le_trans (couplingMean_mono _ (h3.comp_real (excess M)) h5.abs fun σ => ?_)
          ((cNorm_abs_mean_le h5).trans h6)
        have h8 := excess_sub_le M (polyAt r 0 (W n) σ) ((Dn r)⁻¹ * rimBond r (0, 0) σ)
        rwa [excess_zero (x := (Dn r)⁻¹ * rimBond r (0, 0) σ), zero_add] at h8
        rw [abs_mul, abs_of_pos (inv_pos.mpr h2.1), inv_mul_le_iff₀ h2.1, mul_comm]
        exact h2.2 _ _
      have hWm := memLp_polyField hcri (W n)
      have hdiff : Integrable (fun ω => |U ω - polyField (W n) ω|) criticalFieldLaw :=
        (((Lp.memLp U).sub hWm).integrable one_le_two).abs
      have h2 : ∫ ω, |U ω - polyField (W n) ω| ∂criticalFieldLaw ≤ (1 / 2) ^ n := by
        refine le_trans ?_ ((hUnorm n).le.trans (hUn n))
        refine Real.le_sqrt_of_sq_le ?_
        have h3 := ProbabilityTheory.variance_nonneg |⇑U - polyField (W n)| criticalFieldLaw
        rw [ProbabilityTheory.variance_eq_sub ((Lp.memLp U).sub hWm).abs] at h3
        simp only [Pi.pow_apply, Pi.abs_apply, Pi.sub_apply, sq_abs] at h3
        linarith
      calc _ ≤ ∫ ω, (excess M (polyField (W n) ω) + |U ω - polyField (W n) ω|) ∂criticalFieldLaw := by
            refine integral_mono hexU ?_ fun ω => excess_sub_le M _ _
            exact (Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall hb)).add hdiff
        _ = _ + _ := integral_add (Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall hb)) hdiff
        _ ≤ _ := add_le_add h1 h2
    have hzero : ∫ ω, excess M (U ω) ∂criticalFieldLaw = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun ω => excess_nonneg _ _)
      have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n + (1 / 2) ^ n) atTop (𝓝 (0 + 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).add
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      rw [add_zero] at h1
      exact ge_of_tendsto' h1 hsmall
    have h1 := (integral_eq_zero_iff_of_nonneg (fun ω => excess_nonneg _ _) hexU).mp hzero
    filter_upwards [h1] with ω h2 using le_of_excess h2
  refine ⟨fun ω => max (-M) (min M (U ω)), M, ?_, hM, fun ω => ?_, hrim.mono fun r hr => hr.2, fun κ hκ => ?_⟩
  · exact measurable_const.max (measurable_const.min (Lp.stronglyMeasurable U).measurable)
  · exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hκ (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨W n, hWs n, ?_, ?_⟩
    · have h1 : ∫ ω, (max (-M) (min M (U ω)) - polyField (W n) ω) ^ 2 ∂criticalFieldLaw
          = ∫ ω, (U ω - polyField (W n) ω) ^ 2 ∂criticalFieldLaw := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with ω h2
        rw [min_eq_right (abs_le.mp h2).2, max_eq_right (abs_le.mp h2).1]
      rw [h1, hUnorm n]
      exact (hUn n).trans hn.le
    · filter_upwards [hW n, h.pos] with r h2 h3 i
      exact (h2 i).trans (mul_le_mul_of_nonneg_right hn.le h3.le)

end IsingMag
