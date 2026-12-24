-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PointWeighted
public import IsingMag.Lattice.FieldMaps
public import IsingMag.Limit.ResponseCluster
public import IsingMag.Limit.ResponseFamily
public import IsingMag.Limit.ResponseFourth
public import IsingMag.Limit.ResponsePressure
public import IsingMag.Limit.ResponseSmear

/-!
# The connected functions of the limit law and the nonlinear responses

* `resp_exists_majorant`: the step functions `respStep` of all couplings close to the critical one have one
  integrable majorant.
* `ThermalFamily.exists_density`: the limit law has a connected `(k + 1)`-point function `U`, and the
  integrals of the step functions against bounded measurable functions converge to those of `U`.
* `resp_reduced_unique`: `U` is unique almost everywhere.
* `ThermalFamily.exists_response`: the rescaled derivatives of the pressure converge to the integrals of
  the connected functions.
* `ThermalFamily.fourth_neg`: the integral of the connected four-point function is negative.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Function
open scoped SchwartzMap

namespace IsingMag

variable {Δ c₀ C₀ β : ℝ}

theorem ThermalPoint.massPoint (h : ThermalPoint c₀ C₀ β) (h8 : 8 ≤ thermalLength β) :
    MassPoint c₀ β (thermalLength β) :=
  ⟨h.nonneg, h.le, h.plus, h8, h.exists_mass⟩

/-! ### The majorant -/

/-- **One integrable majorant** for the step functions of all couplings close to the critical one. -/
theorem resp_exists_majorant (hin : CriticalInputs Δ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (k : ℕ) :
    ∃ m : (Fin k → Space) → ℝ, Integrable m ∧ (∀ v, 0 < m v) ∧
      ∀ β, ThermalPoint c₀ C₀ β → 8 ≤ thermalLength β → ∀ v : Fin k → Space,
        Injective (Fin.cons (0 : Space) v : Fin (k + 1) → Space) →
          |respStep β (thermalScale β) (thermalLength β) v| ≤ m v := by
  obtain ⟨c, C, hc, hC, hdecay⟩ := resp_cumulant_decay hin hc₀ (k + 1)
  set a : ℝ := c / (2 * (k + 1)) with ha_def
  have ha : 0 < a := by positivity
  set D : ℝ := C₀ ^ (k + 1) * (C * Real.exp c * 3 ^ (k + 1)) with hD_def
  have hD : 0 < D := by positivity
  let E : (Fin k → Space) → ℝ := fun v => ∏ i, Real.exp (-(a * ‖v i‖))
  have hE : ∀ v, 0 < E v := fun v => Finset.prod_pos fun i _ => Real.exp_pos _
  have hE1 : Integrable E := Integrable.fintype_prod (μ := fun _ : Fin k => (volume : Measure Space))
    (f := fun _ x => Real.exp (-(a * ‖x‖))) fun _ => integrable_exp_neg_norm ha
  have hE2 := integrable_weighted_pairing_cons (k := k) (ρ := fun x => Real.exp (-(a * ‖x‖)))
    (by fun_prop) (fun x => (Real.exp_pos _).le)
    (fun x => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    (integrable_exp_neg_norm ha) (by simp)
  refine ⟨fun v => D * (E v * spacePairing (Fin.cons (0 : Space) v : Fin (k + 1) → Space) + E v),
    (hE2.add hE1).const_mul D, fun v => ?_, fun β hβ h8 v hv => ?_⟩
  · have := spacePairing_nonneg (Fin.cons (0 : Space) v : Fin (k + 1) → Space)
    have := hE v
    positivity
  set R := thermalLength β with hR_def
  set S := thermalScale β with hS_def
  have hR0 : 0 < R := hβ.length_pos
  have hR1 : 1 ≤ R := hβ.one_le
  have hS : 0 < S := hβ.scale_pos
  have hs : 0 < criticalScale R := hβ.critical_pos
  have hb0 : 0 < bScale criticalScale R := div_pos (by positivity) hs
  set z : Fin (k + 1) → Site := Fin.cons 0 (latticeTuple R v) with hz
  have hz' : z = latticeTuple R (Fin.cons (0 : Space) v : Fin (k + 1) → Space) :=
    (latticeTuple_cons R v).symm
  -- the exponent
  have hexp : ∃ j : Fin (k + 1), Real.exp (-(c * ‖z j - z 0‖ / R)) ≤ Real.exp c * E v := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨0, ?_⟩
      have h1 : E v = 1 := Finset.prod_of_isEmpty _
      rw [h1, mul_one, sub_self, norm_zero, mul_zero, zero_div, neg_zero, Real.exp_zero]
      exact Real.one_le_exp hc.le
    · haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      obtain ⟨j, hj⟩ := Finite.exists_max fun j => ‖v j‖
      refine ⟨j.succ, ?_⟩
      have h1 := norm_sub_le_latticePoint hR0 (v j) 0
      have h2 : z j.succ - z 0 = latticePoint R (v j) - latticePoint R 0 := by
        rw [hz']
        rfl
      rw [sub_zero, ← h2, add_div] at h1
      have h3 : 1 / R ≤ 1 := by rw [div_le_one hR0]; exact hR1
      have h4 : ∑ i, a * ‖v i‖ ≤ c / 2 * ‖v j‖ := by
        calc ∑ i, a * ‖v i‖ ≤ ∑ _i : Fin k, a * ‖v j‖ :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hj i) ha.le
          _ = k * a * ‖v j‖ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
          _ ≤ c / 2 * ‖v j‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              rw [ha_def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
      have h5 : ‖v j‖ / 2 - 1 ≤ ‖z j.succ - z 0‖ / R := by linarith
      have h6 := mul_le_mul_of_nonneg_left h5 hc.le
      simp only [E]
      rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, Finset.sum_neg_distrib, mul_div_assoc]
      linarith
  obtain ⟨j, hj⟩ := hexp
  have hpw : pairingWeight R z Finset.univ
      ≤ 3 ^ (k + 1) * spacePairing (Fin.cons (0 : Space) v : Fin (k + 1) → Space) := by
    have h1 := pairingWeight_floor_le hR0 hv
    rw [Fintype.card_fin] at h1
    rw [hz']
    exact h1
  have hpw0 : 0 ≤ pairingWeight R z Finset.univ := pairingWeight_nonneg hR0.le z _
  have hbS : R ^ 3 / S ≤ C₀ * bScale criticalScale R := by
    rw [bScale, mul_div_assoc', div_le_div_iff₀ hS hs]
    have h1 := mul_le_mul_of_nonneg_left hβ.scale (show (0 : ℝ) ≤ R ^ 3 by positivity)
    calc R ^ 3 * criticalScale R ≤ R ^ 3 * (C₀ * S) := h1
      _ = C₀ * R ^ 3 * S := by ring
  have hmain := hdecay β R (hβ.massPoint h8) z j 0
  have hEv := hE v
  calc |respStep β S R v| = (R ^ 3 / S) ^ (k + 1) * |spinCumulant β 0 z| := by
        rw [respStep, abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (C₀ * bScale criticalScale R) ^ (k + 1) * |spinCumulant β 0 z| :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbS _) (abs_nonneg _)
    _ = C₀ ^ (k + 1) * (bScale criticalScale R ^ (k + 1) * |spinCumulant β 0 z|) := by
        rw [mul_pow, mul_assoc]
    _ ≤ C₀ ^ (k + 1) * (C * Real.exp (-(c * ‖z j - z 0‖ / R)) * pairingWeight R z Finset.univ) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ ≤ C₀ ^ (k + 1) * (C * (Real.exp c * E v)
          * (3 ^ (k + 1) * spacePairing (Fin.cons (0 : Space) v : Fin (k + 1) → Space))) := by
        gcongr
    _ = D * (E v * spacePairing (Fin.cons (0 : Space) v : Fin (k + 1) → Space)) := by
        rw [hD_def]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hD.le
        linarith

/-! ### Overlaps -/

theorem resp_measurable_testOverlap {k : ℕ} (f : Fin (k + 1) → 𝓢(Space, ℝ)) :
    Measurable (testOverlap f : (Fin k → Space) → ℝ) :=
  measurable_of_tendsto_metrizable' (atTop : Filter ℝ) (fun R => resp_measurable_overlap R f)
    (tendsto_pi_nhds.mpr fun v => resp_tendsto_overlap f v)

theorem resp_exists_testOverlap_le {k : ℕ} (f : Fin (k + 1) → 𝓢(Space, ℝ)) : ∃ C : ℝ, 0 ≤ C ∧
    (∀ R : ℝ, 1 ≤ R → ∀ v : Fin k → Space, |respOverlap R f v| ≤ C) ∧
    ∀ v : Fin k → Space, |testOverlap f v| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := resp_exists_overlap_le f
  exact ⟨C, hC0, hC, fun v => le_of_tendsto (resp_tendsto_overlap f v).abs
    ((eventually_ge_atTop 1).mono fun R hR => hC R hR v)⟩

/-- **The connected function is unique** almost everywhere. -/
theorem resp_reduced_unique {μ : Measure TemperedField} {k : ℕ} {U U' : (Fin k → Space) → ℝ}
    (hU : IsReducedCumulant μ k U) (hU' : IsReducedCumulant μ k U') : U' =ᵐ[volume] U := by
  have h1 := ae_eq_zero_of_testOverlap (hU'.integrable.sub hU.integrable) fun f _ => by
    obtain ⟨C, -, -, hC⟩ := resp_exists_testOverlap_le f
    have hint : ∀ V : (Fin k → Space) → ℝ, Integrable V → Integrable fun v => testOverlap f v * V v :=
      fun V hV => hV.bdd_mul (resp_measurable_testOverlap f).aestronglyMeasurable
        (Eventually.of_forall hC)
    have h2 := (hU.cumulant f).symm.trans (hU'.cumulant f)
    simp only [Pi.sub_apply, mul_sub]
    rw [integral_sub (hint _ hU'.integrable) (hint _ hU.integrable), sub_eq_zero]
    exact h2.symm
  filter_upwards [h1] with v hv
  exact sub_eq_zero.mp hv

/-! ### The cumulants of the limit law -/

theorem resp_continuous_toPointwise : Continuous toPointwise :=
  (ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) 𝓢(Space, ℝ) ℝ).continuous

theorem resp_integral_toPointwise (𝒳 : ProbabilityMeasure StrongField) {k : ℕ} (f : Fin k → 𝓢(Space, ℝ))
    (B : Finset (Fin k)) : ∫ ω : TemperedField, ∏ i ∈ B, ω (f i) ∂(𝒳 : Measure StrongField).map toPointwise
      = ∫ T : StrongField, ∏ i ∈ B, T (f i) ∂(𝒳 : Measure StrongField) := by
  have hc : Continuous fun ω : TemperedField => ∏ i ∈ B, ω (f i) :=
    continuous_finsetProd _ fun i _ => continuous_eval (f i)
  exact integral_map resp_continuous_toPointwise.measurable.aemeasurable
    hc.measurable.aestronglyMeasurable

namespace ThermalFamily

variable {𝒳 : ProbabilityMeasure StrongField} (h : ThermalFamily 𝒳)

include h

/-- The moments over a finite set of labels converge. -/
theorem tendsto_moment {k : ℕ} (f : Fin k → 𝓢(Space, ℝ)) (B : Finset (Fin k)) :
    Tendsto (fun β => ∫ σ, ∏ i ∈ B, thermalSmear β (f i) σ ∂(fieldState β 0 : Measure (Site → Bool)))
      (𝓝[<] criticalCoupling) (𝓝 (∫ T : StrongField, ∏ i ∈ B, T (f i) ∂(𝒳 : Measure StrongField))) := by
  have h1 := h.moments B.card fun j => f (B.equivFin.symm j)
  have h2 : ∀ g : Fin k → ℝ, ∏ j : Fin B.card, g (B.equivFin.symm j) = ∏ i ∈ B, g i := fun g => by
    rw [Equiv.prod_comp B.equivFin.symm fun i : B => g i, Finset.prod_coe_sort B g]
  have h3 : ∀ β σ, ∏ j : Fin B.card, thermalSmear β (f (B.equivFin.symm j)) σ
      = ∏ i ∈ B, thermalSmear β (f i) σ := fun β σ => h2 fun i => thermalSmear β (f i) σ
  have h4 : ∀ T : StrongField, ∏ j : Fin B.card, T (f (B.equivFin.symm j)) = ∏ i ∈ B, T (f i) :=
    fun T => h2 fun i => T (f i)
  simp only [h3, h4] at h1
  exact h1

/-- The joint cumulants of the smears converge to those of the limit law. -/
theorem tendsto_cumulant {k : ℕ} (f : Fin k → 𝓢(Space, ℝ)) :
    Tendsto (fun β => jointCumulant (fieldState β 0 : Measure (Site → Bool)) fun i => thermalSmear β (f i))
      (𝓝[<] criticalCoupling)
      (𝓝 (jointCumulant ((𝒳 : Measure StrongField).map toPointwise)
        fun (i : Fin k) (ω : TemperedField) => ω (f i))) := by
  simp only [jointCumulant, resp_integral_toPointwise]
  exact tendsto_finsetSum _ fun π _ =>
    (tendsto_finsetProd _ fun B _ => h.tendsto_moment f B).const_mul _

/-- The means of the limit law vanish. -/
theorem mean_zero (hin : CriticalInputs Δ) (f : 𝓢(Space, ℝ)) :
    ∫ T : StrongField, T f ∂(𝒳 : Measure StrongField) = 0 := by
  obtain ⟨c₀, C₀, -, -, hpoint⟩ := h.exists_point hin
  have h1 := h.moments 1 fun _ => f
  simp only [Fin.prod_univ_one] at h1
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [hpoint] with β hβ
  exact (integral_spinSum_zero hβ.nonneg hβ.plus
    ((hasSum_scaled (test_schwartz f) hβ.one_le).summable.mul_left _)).symm

/-- **The connected functions of the limit law.**  They are the weak limits of the step functions. -/
theorem exists_density (hin : CriticalInputs Δ) (k : ℕ) : ∃ U : (Fin k → Space) → ℝ,
    IsReducedCumulant ((𝒳 : Measure StrongField).map toPointwise) k U ∧
    ∀ φ : (Fin k → Space) → ℝ, Measurable φ → (∃ C, ∀ v, |φ v| ≤ C) →
      Tendsto (fun β => ∫ v, φ v * respStep β (thermalScale β) (thermalLength β) v)
        (𝓝[<] criticalCoupling) (𝓝 (∫ v, φ v * U v)) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hpoint⟩ := h.exists_point hin
  obtain ⟨m, hm, hm0, hmaj⟩ := resp_exists_majorant hin hc₀ hC₀ k
  have hae := ae_injective_cons k
  have hbound : ∀ᶠ β in 𝓝[<] criticalCoupling, ∀ v : Fin k → Space,
      Injective (Fin.cons (0 : Space) v : Fin (k + 1) → Space) →
        |respStep β (thermalScale β) (thermalLength β) v| ≤ m v := by
    filter_upwards [hpoint, h.length.eventually_ge_atTop 8] with β h1 h2 using hmaj β h1 h2
  -- the integrals against the overlaps converge to the cumulants
  have hoverlap : ∀ f : Fin (k + 1) → 𝓢(Space, ℝ),
      Tendsto (fun β => ∫ v, testOverlap f v * respStep β (thermalScale β) (thermalLength β) v)
        (𝓝[<] criticalCoupling) (𝓝 (jointCumulant ((𝒳 : Measure StrongField).map toPointwise)
          fun (i : Fin (k + 1)) (ω : TemperedField) => ω (f i))) := by
    intro f
    obtain ⟨C, hC0, hC, hC'⟩ := resp_exists_testOverlap_le f
    have hmeas : ∀ β, Measurable fun v : Fin k → Space =>
        respStep β (thermalScale β) (thermalLength β) v := fun β => resp_measurable_step _ _ _ k
    have hdiff : Tendsto (fun β => ∫ v : Fin k → Space,
        (testOverlap f v - respOverlap (thermalLength β) f v)
          * respStep β (thermalScale β) (thermalLength β) v) (𝓝[<] criticalCoupling)
        (𝓝 (∫ _v : Fin k → Space, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun v => 2 * C * m v)
        (Eventually.of_forall fun β => ?_) ?_ (hm.const_mul _) ?_
      · exact (((resp_measurable_testOverlap f).sub (resp_measurable_overlap _ f)).mul
          (hmeas β)).aestronglyMeasurable
      · filter_upwards [hbound, h.length.eventually_ge_atTop 1] with β h1 h2
        filter_upwards [hae] with v hv
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        refine mul_le_mul ?_ (h1 v hv) (abs_nonneg _) (by linarith)
        have h3 := abs_sub (testOverlap f v) (respOverlap (thermalLength β) f v)
        linarith [hC _ h2 v, hC' v]
      · filter_upwards [hae] with v hv
        have h3 : Tendsto (fun β => |testOverlap f v - respOverlap (thermalLength β) f v| * m v)
            (𝓝[<] criticalCoupling) (𝓝 0) := by
          have h4 := (((resp_tendsto_overlap f v).comp h.length).const_sub (testOverlap f v)).abs.mul_const
            (m v)
          simpa using h4
        refine squeeze_zero_norm' ?_ h3
        filter_upwards [hbound] with β h1
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (h1 v hv) (abs_nonneg _)
    rw [integral_zero] at hdiff
    have hsum := hdiff.add (h.tendsto_cumulant f)
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [hbound, hpoint] with β h1 h2
    have hint : ∀ φ : (Fin k → Space) → ℝ, Measurable φ → (∀ v, |φ v| ≤ C) →
        Integrable fun v => φ v * respStep β (thermalScale β) (thermalLength β) v := fun φ hφ hφC => by
      have h3 : Integrable fun v : Fin k → Space => respStep β (thermalScale β) (thermalLength β) v :=
        hm.mono' (hmeas β).aestronglyMeasurable (hae.mono fun v hv => h1 v hv)
      exact h3.bdd_mul hφ.aestronglyMeasurable (Eventually.of_forall hφC)
    have h4 : jointCumulant (fieldState β 0 : Measure (Site → Bool)) (fun i => thermalSmear β (f i))
        = ∫ v : Fin k → Space, respOverlap (thermalLength β) f v
          * respStep β (thermalScale β) (thermalLength β) v :=
      resp_jointCumulant_smear h2.nonneg h2.plus (thermalScale β) h2.one_le f
    rw [h4, ← integral_add]
    · refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      ring
    · have h5 := (hint _ (resp_measurable_testOverlap f) hC').sub
        (hint _ (resp_measurable_overlap _ f) (hC _ h2.one_le))
      refine h5.congr (Eventually.of_forall fun v => ?_)
      simp only [Pi.sub_apply]
      ring
    · exact hint _ (resp_measurable_overlap _ f) (hC _ h2.one_le)
  obtain ⟨U, hU, -, hlim⟩ := exists_dominated_weak_limit (l := 𝓝[<] criticalCoupling)
    (w := fun β => respStep β (thermalScale β) (thermalLength β)) hm hm0
    (hbound.mono fun β h1 => ⟨(resp_measurable_step _ _ _ k).aestronglyMeasurable,
      hae.mono fun v hv => h1 v hv⟩) fun f _ => ⟨_, hoverlap f⟩
  refine ⟨U, ⟨hU, fun f => ?_⟩, hlim⟩
  obtain ⟨C, -, -, hC⟩ := resp_exists_testOverlap_le f
  exact tendsto_nhds_unique (hoverlap f) (hlim _ (resp_measurable_testOverlap f) ⟨C, hC⟩)

end ThermalFamily

/-! ### The nonlinear responses -/

theorem resp_response_factor {R S χ : ℝ} (hR : 0 < R) (hS : 0 < S) (hχ : 0 < χ) (hs : S ^ 2 = χ * R ^ 3)
    {k j : ℕ} (hk : k + 1 = 2 * j) (hj : 1 ≤ j) (D : ℝ) :
    (R ^ 3 / S) ^ (k + 1) * D / R ^ (3 * k) = D / (χ ^ j * R ^ (3 * (j - 1))) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain rfl : k = 2 * i + 1 := by omega
  have h1 : (R ^ 3 / S) ^ (2 * i + 1 + 1) = (R ^ 3 / χ) ^ (i + 1) := by
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, pow_mul, div_pow, hs]
    congr 1
    field_simp
  rw [h1, Nat.add_sub_cancel, div_pow, div_mul_eq_mul_div, div_div, div_eq_div_iff (by positivity)
    (by positivity)]
  ring

theorem resp_integral_step {S R : ℝ} (hR : 1 ≤ R) {k : ℕ}
    (hsum : Summable fun w : Fin k → Site => spinCumulant β 0 (Fin.cons 0 w : Fin (k + 1) → Site)) :
    ∫ v : Fin k → Space, respStep β S R v
      = (R ^ 3 / S) ^ (k + 1) * (∑' w : Fin k → Site, spinCumulant β 0 (Fin.cons 0 w : Fin (k + 1) → Site))
        / R ^ (3 * k) := by
  have h1 := cell_integral k R hR (fun w : Fin k → Site => (R ^ 3 / S) ^ (k + 1)
    * spinCumulant β 0 (Fin.cons 0 w : Fin (k + 1) → Site)) (hsum.mul_left _)
  rw [tsum_mul_left] at h1
  exact h1

/-- The integral of the step function is a rescaled derivative of the pressure. -/
theorem ThermalPoint.integral_step (h : ThermalPoint c₀ C₀ β) {k j : ℕ} (hk : k + 1 = 2 * j)
    (hj : 1 ≤ j) : ∫ v : Fin k → Space, respStep β (thermalScale β) (thermalLength β) v
      = iteratedDeriv (2 * j) (pressure β) 0 / (thermalChi β ^ j * thermalLength β ^ (3 * (j - 1))) := by
  obtain ⟨A, hA, hle⟩ := h.exists_pair_le
  have ha : 0 < c₀ / thermalLength β := div_pos h.rate_pos h.length_pos
  have hG : ∀ x : Site, stateCorr β 2 ![0, x] ≤ A * Real.exp (-(c₀ / thermalLength β * ‖x‖)) := fun x => by
    refine (hle x).trans (le_of_eq ?_)
    congr 2
    ring
  obtain ⟨b, hb, hbound⟩ := resp_exists_cumulant_majorant h.nonneg h.plus ha hA hG k
  have h1 := resp_integral_step (β := β) (S := thermalScale β) h.one_le
    (Summable.of_norm_bounded hb fun w : Fin k → Site => hbound 0 w)
  have h2 := resp_iteratedDeriv_pressure h.nonneg h.plus ha hA hG k 0
  have h3 := resp_response_factor h.length_pos h.scale_pos h.chi_pos h.scale_sq hk hj
    (iteratedDeriv (k + 1) (pressure β) 0)
  rw [← h2] at h1
  rw [← hk]
  exact h1.trans h3

namespace ThermalFamily

variable {𝒳 : ProbabilityMeasure StrongField} (h : ThermalFamily 𝒳)

include h

/-- **The nonlinear responses.** -/
theorem exists_response (hin : CriticalInputs Δ) {j : ℕ} (hj : 1 ≤ j) :
    ∃ U : (Fin (2 * j - 1) → Space) → ℝ,
      IsReducedCumulant ((𝒳 : Measure StrongField).map toPointwise) (2 * j - 1) U ∧
      (∀ U', IsReducedCumulant ((𝒳 : Measure StrongField).map toPointwise) (2 * j - 1) U' →
        U' =ᵐ[volume] U) ∧
      Tendsto (fun β => iteratedDeriv (2 * j) (pressure β) 0
        / (thermalChi β ^ j * thermalLength β ^ (3 * (j - 1)))) (𝓝[<] criticalCoupling)
        (𝓝 (∫ v, U v)) := by
  obtain ⟨U, hU, hlim⟩ := h.exists_density hin (2 * j - 1)
  obtain ⟨c₀, C₀, -, -, hpoint⟩ := h.exists_point hin
  refine ⟨U, hU, fun U' hU' => resp_reduced_unique hU hU', ?_⟩
  have h1 := hlim (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
  simp only [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [hpoint] with β hβ
  exact hβ.integral_step (by omega) hj

/-- **The integral of the connected four-point function is negative.** -/
theorem fourth_neg (hin : CriticalInputs Δ) (U : (Fin 3 → Space) → ℝ)
    (hU : IsReducedCumulant ((𝒳 : Measure StrongField).map toPointwise) 3 U) : ∫ v, U v < 0 := by
  obtain ⟨V, hV, hlim⟩ := h.exists_density hin 3
  obtain ⟨c₀, C₀, -, -, hpoint⟩ := h.exists_point hin
  have hUV : U =ᵐ[volume] V := resp_reduced_unique hV hU
  rw [integral_congr_ae hUV]
  -- the limit is not positive
  have hnonpos : V ≤ᵐ[volume] 0 := by
    refine ae_le_of_forall_setIntegral_le hV.integrable (integrable_zero _ _ _) fun s hs _ => ?_
    have h1 := hlim (s.indicator fun _ => 1) (measurable_const.indicator hs)
      ⟨1, fun v => by by_cases hv : v ∈ s <;> simp [hv]⟩
    have h2 : ∀ W : (Fin 3 → Space) → ℝ, (fun v => s.indicator (fun _ => (1 : ℝ)) v * W v)
        = s.indicator W := fun W => funext fun v => by by_cases hv : v ∈ s <;> simp [hv]
    rw [h2, integral_indicator hs] at h1
    simp only [Pi.zero_apply, integral_zero]
    refine le_of_tendsto h1 ?_
    filter_upwards [hpoint] with β hβ
    refine integral_nonpos fun v => mul_nonpos_of_nonneg_of_nonpos ?_ ?_
    · exact Set.indicator_nonneg (fun _ _ => zero_le_one) v
    · have := hβ.length_pos
      have := hβ.scale_pos
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (resp_fourth_nonpos hin hβ.nonneg hβ.le _)
  refine lt_of_le_of_ne (integral_nonpos_of_ae hnonpos) fun hzero => ?_
  -- otherwise all fourth cumulants vanish
  have hV0 : V =ᵐ[volume] 0 := by
    have h1 : 0 ≤ᵐ[volume] fun v => -V v := hnonpos.mono fun v hv => by
      simp only [Pi.zero_apply] at hv ⊢
      linarith
    have h2 := (integral_eq_zero_iff_of_nonneg_ae h1 hV.integrable.neg).mp (by
      rw [integral_neg, hzero, neg_zero])
    exact h2.mono fun v hv => by
      simp only [Pi.zero_apply] at hv ⊢
      linarith
  obtain ⟨f, hf⟩ := h.fourth
  have h1 := hV.cumulant f
  have h2 : ∫ v : Fin 3 → Space, (∫ u : Space, f 0 u * ∏ i : Fin 3, f i.succ (u + v i)) * V v = 0 :=
    integral_eq_zero_of_ae (hV0.mono fun v hv => by
      simp only [Pi.zero_apply] at hv ⊢
      rw [hv, mul_zero])
  rw [h2, jointCumulant_eq_cumulantOf] at h1
  simp only [resp_integral_toPointwise] at h1
  rw [resp_cumulantOf_four _ fun i => by
    simp only [Finset.prod_singleton]
    exact h.mean_zero hin (f i)] at h1
  have hpair : ∀ i j : Fin 4, i ≠ j → ∀ T : StrongField, ∏ l ∈ {i, j}, T (f l) = T (f i) * T (f j) :=
    fun i j hij T => Finset.prod_pair hij
  simp only [hpair 0 1 (by decide), hpair 2 3 (by decide), hpair 0 2 (by decide), hpair 1 3 (by decide),
    hpair 0 3 (by decide), hpair 1 2 (by decide)] at h1
  exact hf (by linarith)

end ThermalFamily

end IsingMag
