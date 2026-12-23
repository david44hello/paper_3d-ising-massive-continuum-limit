-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.MassiveConvergence
public import IsingMag.Limit.MassivePair

/-!
# The second moment length as the scale

* `ThermalUnits.pairFamily`: the total masses and the fourth moments of the pair function in units of a
  multiple of `ξ`.
* `MassFamily.exists_scaled_measure`: along every filter on which `(β_c - β) V(a ξ)` converges to `s`, the
  covariance measure of `Q s` has the second moment `6 / a²` times its mass.
* `MassFamily.exists_weight_limit`: `(β_c - β) V(ξ)` converges to a positive number as `β ↑ β_c`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ θ : ℝ} {V K : ℝ → ℝ} {M : (k : ℕ) → ℝ → (Fin k → CTest) → ℝ}
  {Q : ℝ → ProbabilityMeasure StrongField}

theorem mass_eventually_coupling (hin : CriticalInputs Δ) :
    ∀ᶠ β in 𝓝[<] criticalCoupling, 0 < β ∧ β < criticalCoupling :=
  ((eventually_gt_nhds (criticalCoupling_pos hin)).filter_mono nhdsWithin_le_nhds).and
    self_mem_nhdsWithin

theorem mass_scaled_eq (R : ℝ) (x : Site) : scaled R x = R⁻¹ • scaled 1 x := by
  ext i
  simp [scaled, div_eq_inv_mul]

theorem mass_norm_scaled (R : ℝ) (hR : 0 < R) (x : Site) : ‖scaled R x‖ = ‖scaled 1 x‖ / R := by
  rw [mass_scaled_eq, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le, div_eq_inv_mul]

/-- The pair function has the second moment `6 χ ξ²`. -/
theorem mass_second_moment {β : ℝ} (hβ : 0 ≤ β) (hχ : 0 < thermalChi β) (hξ : 0 < thermalLength β) :
    ∑' x : Site, ‖scaled 1 x‖ ^ 2 * thermalPair β x = 6 * thermalChi β * thermalLength β ^ 2 := by
  have h0 : 0 ≤ (∑' x : Site, ‖scaled 1 x‖ ^ 2 * thermalPair β x) / (6 * thermalChi β) :=
    div_nonneg (tsum_nonneg fun x => mul_nonneg (sq_nonneg _) (gap_thermalPair_nonneg hβ x)) (by positivity)
  rw [thermalLength, Real.sq_sqrt h0, mul_div_cancel₀ _ (by positivity)]

namespace ThermalUnits

/-- The total mass of the pair function in units of `ξ`. -/
theorem massRatio_bounds (hU : ThermalUnits) (hin : CriticalInputs Δ) : ∃ c C : ℝ, 0 < c ∧
    ∀ᶠ β in 𝓝[<] criticalCoupling, 0 < thermalChi β ∧
      c ≤ massRatio β (thermalLength β) ∧ massRatio β (thermalLength β) ≤ C := by
  have hβc := criticalCoupling_nonneg
  obtain ⟨ε, D, hA⟩ := exists_avgBounds hβc hin.pair hin.ratio
  obtain ⟨c₂, hc₂, hlow⟩ := hA.exists_le_blockScale_sq hβc
  obtain ⟨C₂, hC₂, hup⟩ := hA.exists_blockScale_sq_le hβc
  obtain ⟨c, C, hc, hχ⟩ := hU.chi
  refine ⟨c / C₂, C / c₂, by positivity, ?_⟩
  filter_upwards [hχ, hU.length_atTop.eventually_ge_atTop 1] with β hβ hξ
  have hs := criticalScale_pos hξ
  have hξ0 : 0 < thermalLength β := by linarith
  have hl := hlow _ hξ
  have hu := hup _ hξ
  have hA0 : 0 < cubeAverage criticalCorr ⌊thermalLength β⌋₊ := avg_pos hβc (Nat.one_le_floor_iff _ |>.mpr hξ)
  change c₂ * (thermalLength β ^ 6 * cubeAverage criticalCorr ⌊thermalLength β⌋₊)
    ≤ criticalScale (thermalLength β) ^ 2 at hl
  change criticalScale (thermalLength β) ^ 2
    ≤ C₂ * (thermalLength β ^ 6 * cubeAverage criticalCorr ⌊thermalLength β⌋₊) at hu
  set ξ := thermalLength β
  set A := cubeAverage criticalCorr ⌊ξ⌋₊
  have hχ0 : 0 < thermalChi β := lt_of_lt_of_le (by positivity) hβ.1
  refine ⟨hχ0, ?_, ?_⟩
  · rw [massRatio, div_mul_eq_mul_div, div_le_div_iff₀ hC₂ (by positivity)]
    calc c * criticalScale ξ ^ 2 ≤ c * (C₂ * (ξ ^ 6 * A)) := by gcongr
      _ = ξ ^ 3 * (c * (ξ ^ 3 * A)) * C₂ := by ring
      _ ≤ ξ ^ 3 * thermalChi β * C₂ := by gcongr; exact hβ.1
  · have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left (hχ0.le.trans hβ.2) (by positivity)
    rw [massRatio, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hc₂]
    calc ξ ^ 3 * thermalChi β * c₂ ≤ ξ ^ 3 * (C * (ξ ^ 3 * A)) * c₂ := by gcongr; exact hβ.2
      _ = C * (c₂ * (ξ ^ 6 * A)) := by ring
      _ ≤ C * criticalScale ξ ^ 2 := by gcongr

/-- The pair function is summable, because its sum is not zero. -/
theorem summable (hU : ThermalUnits) (hin : CriticalInputs Δ) :
    ∀ᶠ β in 𝓝[<] criticalCoupling, Summable (thermalPair β) := by
  obtain ⟨c, C, -, h⟩ := hU.massRatio_bounds hin
  refine h.mono fun β hβ => ?_
  by_contra hcon
  have h1 := hβ.1
  rw [thermalChi, tsum_eq_zero_of_not_summable hcon] at h1
  exact lt_irrefl _ h1

/-- The fourth moments of the pair function in units of `a ξ`. -/
theorem fourth_le (hU : ThermalUnits) (hin : CriticalInputs Δ) {a : ℝ} (ha : 0 < a) : ∃ C : ℝ,
    ∀ᶠ β in 𝓝[<] criticalCoupling,
      Summable (fun x => thermalPair β x * ‖scaled (a * thermalLength β) x‖ ^ 4) ∧
      ∑' x, thermalPair β x * ‖scaled (a * thermalLength β) x‖ ^ 4 ≤ C * thermalChi β := by
  have hβc := criticalCoupling_nonneg
  obtain ⟨c, C, hc, hC, htail⟩ := hU.tail
  obtain ⟨c₁, C₁, hc₁, hχ⟩ := hU.chi
  set e : ℝ := c * a / 2 with he
  have he0 : 0 < e := by positivity
  have htest := test_pow_mul_exp he0
  set I : ℝ := ∫ v : Space, ‖v‖ ^ 4 * Real.exp (-(e * ‖v‖)) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun v => by positivity
  have hscale : Tendsto (fun β => a * thermalLength β) (𝓝[<] criticalCoupling) atTop :=
    hU.length_atTop.const_mul_atTop ha
  refine ⟨(2 * C / a) ^ 4 + C * (I + 1) * a ^ 3 / c₁, ?_⟩
  filter_upwards [htail, hχ, hU.summable hin, mass_eventually_coupling hin,
    hU.length_atTop.eventually_ge_atTop 1, hscale.eventually_ge_atTop 1,
    hscale.eventually ((tendsto_riemann htest).eventually_lt_const (lt_add_one I))]
    with β ht hχβ hsum hβ hξ hR hri
  have hξ0 : 0 < thermalLength β := by linarith
  set ξ := thermalLength β
  set A := cubeAverage criticalCorr ⌊ξ⌋₊
  have hA0 : 0 < A := avg_pos hβc (Nat.one_le_floor_iff _ |>.mpr hξ)
  have hR0 : 0 < a * ξ := by positivity
  have hK := gap_thermalPair_nonneg hβ.1.le
  have hb : ∀ x : Site, thermalPair β x * ‖scaled (a * ξ) x‖ ^ 4 ≤ (2 * C / a) ^ 4 * thermalPair β x
      + C * A * (‖scaled (a * ξ) x‖ ^ 4 * Real.exp (-(e * ‖scaled (a * ξ) x‖))) := fun x => by
    have hr := norm_scaled_le hR0 x
    have hr0 : 0 ≤ ‖scaled (a * ξ) x‖ := norm_nonneg _
    rcases lt_or_ge ‖x‖ (C * ξ) with hx | hx
    · have h1 : ‖scaled (a * ξ) x‖ ≤ 2 * C / a := by
        refine hr.trans ?_
        calc 2 * (‖x‖ / (a * ξ)) ≤ 2 * (C * ξ / (a * ξ)) := by gcongr
          _ = 2 * C / a := by field_simp
      have h2 : 0 ≤ C * A * (‖scaled (a * ξ) x‖ ^ 4 * Real.exp (-(e * ‖scaled (a * ξ) x‖))) := by positivity
      have h3 : thermalPair β x * ‖scaled (a * ξ) x‖ ^ 4 ≤ thermalPair β x * (2 * C / a) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 h1 4) (hK x)
      linarith
    · have h1 : Real.exp (-(c * ‖x‖ / ξ)) ≤ Real.exp (-(e * ‖scaled (a * ξ) x‖)) := by
        refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        calc e * ‖scaled (a * ξ) x‖ ≤ e * (2 * (‖x‖ / (a * ξ))) := by gcongr
          _ = c * ‖x‖ / ξ := by rw [he]; field_simp
      have h2 : thermalPair β x ≤ C * A * Real.exp (-(e * ‖scaled (a * ξ) x‖)) :=
        (ht x hx).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hr0 4)
      have h4 : 0 ≤ (2 * C / a) ^ 4 * thermalPair β x := mul_nonneg (by positivity) (hK x)
      linarith
  have hsum1 := hsum.mul_left ((2 * C / a) ^ 4)
  have hsum2 := (hasSum_scaled htest hR).summable.mul_left (C * A)
  have hs : Summable fun x => thermalPair β x * ‖scaled (a * ξ) x‖ ^ 4 :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (hK x) (by positivity)) hb (hsum1.add hsum2)
  refine ⟨hs, (hs.tsum_le_tsum hb (hsum1.add hsum2)).trans ?_⟩
  rw [hsum1.tsum_add hsum2, tsum_mul_left, tsum_mul_left, add_mul]
  refine add_le_add le_rfl ?_
  rw [div_lt_iff₀ (by positivity)] at hri
  calc C * A * ∑' x : Site, ‖scaled (a * ξ) x‖ ^ 4 * Real.exp (-(e * ‖scaled (a * ξ) x‖))
      ≤ C * A * ((I + 1) * (a * ξ) ^ 3) := mul_le_mul_of_nonneg_left hri.le (by positivity)
    _ = C * (I + 1) * a ^ 3 / c₁ * (c₁ * (ξ ^ 3 * A)) := by field_simp
    _ ≤ C * (I + 1) * a ^ 3 / c₁ * thermalChi β := mul_le_mul_of_nonneg_left hχβ.1 (by positivity)

/-- The pair functions close to the critical coupling, in units of a multiple of `ξ`. -/
theorem pairFamily (hU : ThermalUnits) (hin : CriticalInputs Δ) {a : ℝ} (ha : 0 < a) :
    PairFamily (𝓝[<] criticalCoupling) (fun β => β) fun β => a * thermalLength β := by
  obtain ⟨c, C, hc, hm⟩ := hU.massRatio_bounds hin
  obtain ⟨C₄, h4⟩ := hU.fourth_le hin ha
  have hscale : Tendsto (fun β => a * thermalLength β) (𝓝[<] criticalCoupling) atTop :=
    hU.length_atTop.const_mul_atTop ha
  refine ⟨(mass_eventually_coupling hin).mono fun β hβ => ⟨hβ.1, hβ.2.le⟩, hscale, ?_,
    ⟨C₄, (hU.summable hin).and h4⟩⟩
  -- the factor between the scales `ξ` and `a ξ`
  have hratio : Tendsto (fun β => (criticalScale (a * thermalLength β) / criticalScale (thermalLength β))⁻¹ ^ 2
      * a ^ 3) (𝓝[<] criticalCoupling) (𝓝 ((a ^ yh Δ)⁻¹ ^ 2 * a ^ 3)) := by
    refine Tendsto.mul_const _ (Tendsto.pow (Tendsto.inv₀ ?_ (Real.rpow_pos_of_pos ha _).ne') 2)
    refine tendsto_criticalScale_ratio hin hU.length_atTop ha (tendsto_const_nhds.congr' ?_)
    filter_upwards [hU.length_atTop.eventually_gt_atTop 0] with β hβ
    rw [mul_div_cancel_right₀ _ hβ.ne']
  set F : ℝ := (a ^ yh Δ)⁻¹ ^ 2 * a ^ 3 with hF
  have hF0 : 0 < F := by positivity
  refine ⟨c * (F / 2), |C| * (2 * F), by positivity, ?_⟩
  filter_upwards [hm, hratio.eventually_const_lt (half_lt_self hF0),
    hratio.eventually_lt_const (by linarith : F < 2 * F), hU.length_atTop.eventually_ge_atTop 1,
    hscale.eventually_ge_atTop 1] with β hmβ h1 h2 hξ hR
  have hs := criticalScale_pos hξ
  have hs' := criticalScale_pos hR
  have h3 : massRatio β (a * thermalLength β) = massRatio β (thermalLength β)
      * ((criticalScale (a * thermalLength β) / criticalScale (thermalLength β))⁻¹ ^ 2 * a ^ 3) := by
    rw [massRatio, massRatio]
    field_simp
  rw [h3]
  have h4 : 0 ≤ massRatio β (thermalLength β) := hc.le.trans hmβ.2.1
  exact ⟨mul_le_mul hmβ.2.1 h1.le (by positivity) h4,
    mul_le_mul (hmβ.2.2.trans (le_abs_self C)) h2.le ((half_pos hF0).trans h1).le (abs_nonneg C)⟩

/-- `β_c - β` times the weight at the scale `ξ` stays between positive constants. -/
theorem weight_bounds (hU : ThermalUnits) (hM : ThermalMoments θ V M) : ∃ c C : ℝ, 0 < c ∧
    ∀ᶠ β in 𝓝[<] criticalCoupling, (criticalCoupling - β) * V (thermalLength β) ∈ Icc c C := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hV⟩ := hM.weight_compare
  obtain ⟨c, C, hc, hw⟩ := hU.weight
  refine ⟨c / C₁, C / c₁, by positivity, ?_⟩
  filter_upwards [hU.length_atTop.eventually hV, hw, self_mem_nhdsWithin] with β h1 h2 h3
  have ht : 0 ≤ criticalCoupling - β := by
    have : β < criticalCoupling := h3
    linarith
  constructor
  · rw [div_le_iff₀ hC₁]
    calc c ≤ (criticalCoupling - β) * critWeight (thermalLength β) := h2.1
      _ ≤ (criticalCoupling - β) * (C₁ * V (thermalLength β)) := mul_le_mul_of_nonneg_left h1.2 ht
      _ = _ := by ring
  · rw [le_div_iff₀ hc₁]
    calc (criticalCoupling - β) * V (thermalLength β) * c₁
        = (criticalCoupling - β) * (c₁ * V (thermalLength β)) := by ring
      _ ≤ (criticalCoupling - β) * critWeight (thermalLength β) := mul_le_mul_of_nonneg_left h1.1 ht
      _ ≤ C := h2.2

end ThermalUnits

namespace MassFamily

/-- The mean of the limit laws vanishes. -/
theorem mean_zero (hQ : MassFamily V K Q) (hin : CriticalInputs Δ) (hV : Tendsto V atTop atTop) {s : ℝ}
    (hs : 0 ≤ s) (f : 𝓢(Space, ℝ)) : ∫ T : StrongField, T f ∂(Q s : Measure StrongField) = 0 := by
  have := massFilter_neBot hV hs
  have h1 := (hQ.moment s hs 1 fun _ => f).2
  simp only [Finset.univ_unique, Finset.prod_singleton] at h1
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  exact (massFilter_good hin hV).mono fun p hp => (mass_mean_zero hin hp.1.le hp.2.1 hp.2.2 f).symm

theorem _root_.IsingMag.mass_prod_two (T : StrongField) (f g : 𝓢(Space, ℝ)) :
    ∏ i, T ((![f, g] : Fin 2 → 𝓢(Space, ℝ)) i) = T f * T g := by
  rw [Fin.prod_univ_two]
  rfl

theorem moment_pair (hQ : MassFamily V K Q) {s : ℝ} (hs : 0 ≤ s) (f g : 𝓢(Space, ℝ)) :
    Integrable (fun T : StrongField => T f * T g) (Q s : Measure StrongField) ∧
    Tendsto (fun p : ℝ × ℝ => ∫ T : StrongField, T f * T g ∂(massLaw p.1 p.2 : Measure StrongField))
      (massFilter V s) (𝓝 (∫ T : StrongField, T f * T g ∂(Q s : Measure StrongField))) := by
  have h1 := hQ.moment s hs 2 ![f, g]
  simp only [mass_prod_two] at h1
  exact h1

/-- Convergence of the covariances of two smears along a family. -/
theorem tendsto_pair (hQ : MassFamily V K Q) {s : ℝ} (hs : 0 ≤ s) {ι : Type*} {l : Filter ι} {β R : ι → ℝ}
    (hβ : ∀ᶠ i in l, β i ≤ criticalCoupling) (hR : Tendsto R l atTop)
    (hw : Tendsto (fun i => (criticalCoupling - β i) * V (R i)) l (𝓝 s)) (f g : 𝓢(Space, ℝ)) :
    Tendsto (fun i => ∫ T : StrongField, T f * T g ∂(massLaw (β i) (R i) : Measure StrongField)) l
      (𝓝 (∫ T : StrongField, T f * T g ∂(Q s : Measure StrongField))) := by
  have h : Tendsto (fun i => (β i, R i)) l (massFilter V s) := tendsto_massFilter hβ hR hw
  have h1 := (hQ.moment_pair hs f g).2.comp h
  simp only [Function.comp_def] at h1
  exact h1

/-- If `(β_c - β) V(a ξ)` converges to `s`, then the covariance measure of `Q s` has a positive mass, the
limit of the total masses of the pair functions in units of `a ξ`, and its second moment is `6 / a²` times
its mass. -/
theorem exists_scaled_measure (hQ : MassFamily V K Q) (hin : CriticalInputs Δ) (hV : Tendsto V atTop atTop)
    (hU : ThermalUnits) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[<] criticalCoupling) {a s : ℝ} (ha : 0 < a)
    (hs : 0 ≤ s) (hw : Tendsto (fun β => (criticalCoupling - β) * V (a * thermalLength β)) l (𝓝 s)) :
    ∃ Γ : Measure Space, IsCovarianceMeasure ((Q s).map toPointwise : ProbabilityMeasure TemperedField) Γ ∧
      Integrable (fun v : Space => ‖v‖ ^ 2) Γ ∧ 0 < Γ.real univ ∧
      Tendsto (fun β => massRatio β (a * thermalLength β)) l (𝓝 (Γ.real univ)) ∧
      ∫ v : Space, ‖v‖ ^ 2 ∂Γ = 6 / a ^ 2 * Γ.real univ := by
  have hF := (hU.pairFamily hin ha).mono hl
  have hP := hQ.expBound s hs
  obtain ⟨Γ, hΓ, hint, hmass, hsecond⟩ := hF.exists_covarianceMeasure hin (P := Q s) hP.memLp
    (hQ.mean_zero hin hV hs) fun f g =>
      (hQ.tendsto_pair hs (hF.coupling.mono fun _ h => h.2) hF.scale hw f g)
  obtain ⟨c, C, hc, hm⟩ := hF.mass
  refine ⟨Γ, hΓ, hint, hc.trans_le (ge_of_tendsto hmass (hm.mono fun _ h => h.1)), hmass, ?_⟩
  refine tendsto_nhds_unique hsecond ((hmass.const_mul (6 / a ^ 2)).congr' ?_)
  obtain ⟨c', C', -, hm'⟩ := hU.massRatio_bounds hin
  filter_upwards [hF.coupling, (hU.length_atTop.mono_left hl).eventually_ge_atTop 1, hm'.filter_mono hl]
    with β hβ hξ hχ
  have hξ0 : 0 < thermalLength β := by linarith
  have h1 : ∑' x, thermalPair β x * ‖scaled (a * thermalLength β) x‖ ^ 2
      = 6 * thermalChi β / a ^ 2 := by
    have h2 : ∀ x : Site, thermalPair β x * ‖scaled (a * thermalLength β) x‖ ^ 2
        = ((a * thermalLength β) ^ 2)⁻¹ * (‖scaled 1 x‖ ^ 2 * thermalPair β x) := fun x => by
      rw [mass_norm_scaled _ (by positivity), div_pow, div_eq_inv_mul]
      ring
    simp only [h2]
    rw [tsum_mul_left, mass_second_moment hβ.1.le hχ.1 hξ0]
    field_simp
  rw [h1, massRatio]
  ring

/-- **One value of `s`.**  `(β_c - β) V(ξ)` converges to a positive number. -/
theorem exists_weight_limit (hQ : MassFamily V K Q) (hin : CriticalInputs Δ) (hM : ThermalMoments θ V M)
    (hU : ThermalUnits) : ∃ s : ℝ, 0 < s ∧
      Tendsto (fun β => (criticalCoupling - β) * V (thermalLength β)) (𝓝[<] criticalCoupling) (𝓝 s) := by
  have hV := hM.weight_atTop
  obtain ⟨c, C, hc, hmem⟩ := hU.weight_bounds hM
  have hlim : ∀ U : Ultrafilter ℝ, (U : Filter ℝ) ≤ 𝓝[<] criticalCoupling → ∃ s ∈ Icc c C,
      Tendsto (fun β => (criticalCoupling - β) * V (thermalLength β)) U (𝓝 s) := fun U hUl =>
    isCompact_Icc.ultrafilter_le_nhds (U.map _) (le_principal_iff.mpr (hUl hmem))
  -- two limits agree
  have huniq : ∀ (U U' : Ultrafilter ℝ) (s s' : ℝ), (U : Filter ℝ) ≤ 𝓝[<] criticalCoupling →
      (U' : Filter ℝ) ≤ 𝓝[<] criticalCoupling → 0 < s → 0 < s' →
      Tendsto (fun β => (criticalCoupling - β) * V (thermalLength β)) U (𝓝 s) →
      Tendsto (fun β => (criticalCoupling - β) * V (thermalLength β)) U' (𝓝 s') → s' = s := by
    intro U U' s s' hUl hUl' hs hs' h h'
    have hθ := hM.exponent_pos
    set a : ℝ := (s / s') ^ θ⁻¹ with ha
    have ha0 : 0 < a := Real.rpow_pos_of_pos (by positivity) _
    have haθ : a ^ θ = s / s' := by rw [ha, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hθ.ne', Real.rpow_one]
    have hξ' := hU.length_atTop.mono_left hUl'
    have h1 : Tendsto (fun β => (criticalCoupling - β) * V (a * thermalLength β)) U' (𝓝 s) := by
      have h2 := ((hM.weight_ratio a ha0).comp hξ').mul h'
      rw [haθ, div_mul_cancel₀ _ hs'.ne'] at h2
      refine h2.congr' ?_
      filter_upwards [(hV.comp hξ').eventually_gt_atTop 0] with β hβ
      have hβ' : V (thermalLength β) ≠ 0 := ne_of_gt hβ
      simp only [Function.comp_apply]
      field_simp
    obtain ⟨Γ, hΓ, -, hpos, -, hsec⟩ := hQ.exists_scaled_measure hin hV hU hUl one_pos hs.le
      (by simpa only [one_mul] using h)
    obtain ⟨Γ', hΓ', -, -, -, hsec'⟩ := hQ.exists_scaled_measure hin hV hU hUl' ha0 hs.le h1
    rw [mass_covarianceMeasure_unique hΓ' hΓ, hsec] at hsec'
    have h3 := mul_right_cancel₀ hpos.ne' hsec'
    have h4 : a ^ 2 = 1 := by
      field_simp at h3
      linarith
    have h5 : a = 1 := (pow_eq_one_iff_of_nonneg ha0.le two_ne_zero).mp h4
    rw [h5, Real.one_rpow] at haθ
    exact ((div_eq_one_iff_eq hs'.ne').mp haθ.symm).symm
  obtain ⟨s, hs, h⟩ := hlim (Ultrafilter.of _) (Ultrafilter.of_le _)
  have hs0 := hc.trans_le hs.1
  refine ⟨s, hs0, (tendsto_iff_ultrafilter _ _ _).mpr fun U hUl => ?_⟩
  obtain ⟨s', hs', h'⟩ := hlim U hUl
  rw [← huniq _ U s s' (Ultrafilter.of_le _) hUl hs0 (hc.trans_le hs'.1) h h']
  exact h'

end MassFamily

end IsingMag
