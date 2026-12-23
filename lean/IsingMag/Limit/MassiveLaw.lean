-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.ThermalInterfaces
public import IsingMag.Limit.StrongMoments
public import IsingMag.Limit.GapSmear

/-!
# The laws of the rescaled field up to the critical coupling

* `massLaw β R`: the law of `f ↦ s_R⁻¹ ∑ f(z / R) σ_z` in the zero-field state at `β`, for the strong
  topology.
* `mass_exists_expBound`: its exponential moments are bounded, uniformly in `β ≤ β_c` and `R ≥ 1`.
* `mass_exists_pow_sub_le`: the moments of one smear depend continuously on the test, uniformly in the law.
* `mass_law_ext`: a law with exponential moments is determined by its moments.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

/-! ### The field on the lattice -/

/-- The law of `f ↦ s_R⁻¹ ∑ f(z / R) σ_z` in the zero-field state at the coupling `β`, with the critical
scale `s_R` and the strong topology. -/
noncomputable def massLaw (β R : ℝ) : ProbabilityMeasure StrongField :=
  (fieldState β 0).map (strongField (criticalScale R) R)

theorem mass_toPointwise (s R : ℝ) (σ : Site → Bool) :
    toPointwise (strongField s R σ) = blockField s R σ := rfl

theorem mass_apply_eq (s R : ℝ) (σ : Site → Bool) (f : 𝓢(Space, ℝ)) :
    strongField s R σ f = blockField s R σ f := by
  rw [← toPointwise_apply, mass_toPointwise]

theorem mass_apply (s : ℝ) {R : ℝ} (hR : 1 ≤ R) (σ : Site → Bool) (f : 𝓢(Space, ℝ)) :
    strongField s R σ f = s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z) := by
  rw [mass_apply_eq, blockField_eq_tsum s hR]

theorem mass_continuous_apply (s R : ℝ) (f : 𝓢(Space, ℝ)) :
    Continuous fun σ : Site → Bool => strongField s R σ f := by
  simp only [mass_apply_eq]
  exact (continuous_eval f).comp (blockField_continuous s R)

theorem mass_measurable (s R : ℝ) : Measurable (strongField s R) :=
  strong_measurable_of_apply fun f => (mass_continuous_apply s R f).measurable

theorem mass_integral (β s R : ℝ) {G : StrongField → ℝ} (hG : Measurable G) :
    ∫ T, G T ∂((fieldState β 0).map (strongField s R) : Measure StrongField)
      = ∫ σ, G (strongField s R σ) ∂(fieldState β 0 : Measure (Site → Bool)) := by
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (mass_measurable s R).aemeasurable hG.aestronglyMeasurable]

theorem mass_integrable (β s R : ℝ) {G : StrongField → ℝ} (hG : Measurable G)
    (hc : Continuous fun σ => G (strongField s R σ)) :
    Integrable G ((fieldState β 0).map (strongField s R) : Measure StrongField) := by
  rw [ProbabilityMeasure.toMeasure_map,
    integrable_map_measure hG.aestronglyMeasurable (mass_measurable s R).aemeasurable]
  exact integrable_of_continuous hc _

theorem mass_integral_map {Θ : StrongField → StrongField} (hΘ : Measurable Θ)
    (P : ProbabilityMeasure StrongField) {G : StrongField → ℝ} (hG : Measurable G) :
    ∫ T, G T ∂(P.map Θ : Measure StrongField) = ∫ T, G (Θ T) ∂(P : Measure StrongField) := by
  rw [ProbabilityMeasure.toMeasure_map, integral_map hΘ.aemeasurable hG.aestronglyMeasurable]

theorem mass_integrable_map {Θ : StrongField → StrongField} (hΘ : Measurable Θ)
    {P : ProbabilityMeasure StrongField} {G : StrongField → ℝ} (hG : Measurable G)
    (h : Integrable (fun T => G (Θ T)) (P : Measure StrongField)) :
    Integrable G (P.map Θ : Measure StrongField) := by
  rw [ProbabilityMeasure.toMeasure_map, integrable_map_measure hG.aestronglyMeasurable hΘ.aemeasurable]
  exact h

theorem mass_measurable_pow (f : 𝓢(Space, ℝ)) (n : ℕ) : Measurable fun T : StrongField => T f ^ n :=
  ((strong_continuous_apply f).pow n).measurable

theorem mass_law_toPointwise (β R : ℝ) : (massLaw β R).map toPointwise = zeroFieldLaw β R := by
  refine Subtype.ext ?_
  change ((massLaw β R).map toPointwise : Measure TemperedField) = (zeroFieldLaw β R : Measure TemperedField)
  rw [massLaw, zeroFieldLaw, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map,
    Measure.map_map strong_measurable_toPointwise (mass_measurable _ _)]
  congr 1

/-! ### Exponential moments -/

theorem mass_exp_abs_le (x : ℝ) : Real.exp |x| ≤ 2 * Real.cosh x := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  linarith [Real.exp_pos (-|x|)]

theorem mass_cosh_le (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have h1 : Real.exp (-|x|) ≤ Real.exp |x| := Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
  linarith

/-- Exponential moments grow with the coupling, up to a factor two. -/
theorem mass_integral_exp_le {β : ℝ} (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) {R L N : ℝ}
    {e : Site → ℝ} (h : SmearBound R L N e) (hR : 0 < R) :
    ∫ σ, Real.exp |spinSum e σ| ∂(fieldState β 0 : Measure (Site → Bool))
      ≤ 2 * ∫ σ, Real.exp |spinSum (fun z => |e z|) σ|
          ∂(fieldState criticalCoupling 0 : Measure (Site → Bool)) := by
  have hcont : ∀ d : Site → ℝ, SmearBound R L N d → Continuous (spinSum d) := fun d hd =>
    continuous_spinSum (summable_of_ne_finset_zero fun z hz => hd.off hR hz)
  have hX := hcont e h
  have hY := hcont _ h.abs
  set X := spinSum e
  set Y := spinSum fun z => |e z|
  have hpow : ∀ n : ℕ, ∫ σ, X σ ^ n ∂(fieldState β 0 : Measure (Site → Bool))
      ≤ ∫ σ, Y σ ^ n ∂(fieldState criticalCoupling 0 : Measure (Site → Bool)) := fun n => by
    have h1 := h.mean_pow_le hR (gap_isCoupling hβ hβc) n
    rwa [couplingMean, couplingMean, couplingState_coupling, couplingState_coupling] at h1
  have hterm : ∀ (Z : (Site → Bool) → ℝ) (_ : Continuous Z) (μ : Measure (Site → Bool))
      [IsFiniteMeasure μ] (m : ℕ), ∫ σ, ∑ n ∈ Finset.range m, Z σ ^ (2 * n) / (2 * n).factorial ∂μ
        = ∑ n ∈ Finset.range m, (∫ σ, Z σ ^ (2 * n) ∂μ) / (2 * n).factorial := fun Z hZ μ _ m => by
    have hi : ∀ n ∈ Finset.range m, Integrable (fun σ => Z σ ^ (2 * n) / ((2 * n).factorial : ℝ)) μ :=
      fun n _ => integrable_of_continuous (by fun_prop) μ
    rw [integral_finsetSum _ hi]
    exact Finset.sum_congr rfl fun n _ => integral_div _ _
  have hpart : ∀ (m : ℕ) (x : ℝ),
      ∑ n ∈ Finset.range m, x ^ (2 * n) / (2 * n).factorial ≤ Real.cosh x := fun m x =>
    (Real.hasSum_cosh x).summable.sum_le_tsum _ (fun n _ => by
      rw [pow_mul]; positivity) |>.trans_eq (Real.hasSum_cosh x).tsum_eq
  have hsum : ∀ m : ℕ, ∫ σ, ∑ n ∈ Finset.range m, X σ ^ (2 * n) / (2 * n).factorial
        ∂(fieldState β 0 : Measure (Site → Bool))
      ≤ ∫ σ, Real.exp |Y σ| ∂(fieldState criticalCoupling 0 : Measure (Site → Bool)) := fun m => by
    calc _ = _ := hterm X hX _ m
      _ ≤ ∑ n ∈ Finset.range m, (∫ σ, Y σ ^ (2 * n)
            ∂(fieldState criticalCoupling 0 : Measure (Site → Bool))) / (2 * n).factorial :=
          Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right (hpow _) (by positivity)
      _ = _ := (hterm Y hY _ m).symm
      _ ≤ _ := integral_mono (integrable_of_continuous (by fun_prop) _)
          (integrable_of_continuous (by fun_prop) _) fun σ => (hpart m _).trans (mass_cosh_le _)
  have hlim : Tendsto (fun m : ℕ => ∫ σ, ∑ n ∈ Finset.range m, X σ ^ (2 * n) / (2 * n).factorial
        ∂(fieldState β 0 : Measure (Site → Bool))) atTop
      (𝓝 (∫ σ, Real.cosh (X σ) ∂(fieldState β 0 : Measure (Site → Bool)))) := by
    refine tendsto_integral_of_dominated_convergence (fun σ => Real.cosh (X σ)) (fun m => ?_)
      (integrable_of_continuous (Real.continuous_cosh.comp hX) _)
      (fun m => Eventually.of_forall fun σ => ?_)
      (Eventually.of_forall fun σ => (Real.hasSum_cosh (X σ)).tendsto_sum_nat)
    · exact (integrable_of_continuous (by fun_prop) _).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun n _ => by rw [pow_mul]; positivity)]
      exact hpart m _
  have h1 := le_of_tendsto' hlim hsum
  calc _ ≤ ∫ σ, 2 * Real.cosh (X σ) ∂(fieldState β 0 : Measure (Site → Bool)) :=
        integral_mono (integrable_of_continuous (by fun_prop) _)
          (integrable_of_continuous (continuous_const.mul (Real.continuous_cosh.comp hX)) _)
          fun σ => mass_exp_abs_le _
    _ = 2 * ∫ σ, Real.cosh (X σ) ∂(fieldState β 0 : Measure (Site → Bool)) := integral_const_mul _ _
    _ ≤ _ := by linarith

/-- The exponential moments of the smears of a law are bounded by `K a` for all tests with
`decaySeminorm f ≤ a`. -/
def ExpBound (K : ℝ → ℝ) (P : ProbabilityMeasure StrongField) : Prop :=
  ∀ (a : ℝ) (f : 𝓢(Space, ℝ)), decaySeminorm f ≤ a →
    Integrable (fun T : StrongField => Real.exp |T f|) (P : Measure StrongField) ∧
      ∫ T : StrongField, Real.exp |T f| ∂(P : Measure StrongField) ≤ K a

theorem mass_continuous_exp (f : 𝓢(Space, ℝ)) : Continuous fun T : StrongField => Real.exp |T f| :=
  Real.continuous_exp.comp (strong_continuous_apply f).abs

/-- The exponential moments of the rescaled field, uniformly up to the critical coupling. -/
theorem mass_exists_expBound {Δ : ℝ} (hin : CriticalInputs Δ) : ∃ K : ℝ → ℝ, ∀ β R : ℝ, 0 ≤ β →
    β ≤ criticalCoupling → 1 ≤ R → ExpBound K (massLaw β R) := by
  choose C _ hC using fun a : ℝ => exists_exp_smear_le criticalCoupling_nonneg
    hin.limit.toZeroFieldMoments hin.plus 0 (max a 0) le_rfl (le_max_right _ _)
  refine ⟨fun a => 2 * C a, fun β R hβ hβc hR a f hf => ?_⟩
  have hR0 : 0 < R := by linarith
  have hs := criticalScale_pos hR
  refine ⟨mass_integrable β _ R (mass_continuous_exp f).measurable
    (Real.continuous_exp.comp (mass_continuous_apply _ R f).abs), ?_⟩
  rw [massLaw, mass_integral β _ R (mass_continuous_exp f).measurable]
  set d : Site → ℝ := smearCoef criticalCoupling R f with hd
  have hsum : Summable d := summable_smearCoef hR (test_schwartz f)
  have hXd : ∀ σ, strongField (criticalScale R) R σ f = spinSum d σ := fun σ => by
    rw [mass_apply_eq, blockField_apply hR]
  simp only [hXd]
  have hdle : ∀ z, |d z| ≤ max a 0 / criticalScale R * decay (scaled R z) := fun z => by
    have h1 : |f (scaled R z)| ≤ max a 0 * decay (scaled R z) :=
      (abs_le_decaySeminorm f _).trans
        (mul_le_mul_of_nonneg_right (hf.trans (le_max_left _ _)) (decay_pos _).le)
    calc |d z| = (criticalScale R)⁻¹ * |f (scaled R z)| := by
          rw [hd, smearCoef, abs_mul]
          exact congrArg (· * _) (abs_of_pos (inv_pos.mpr hs))
      _ ≤ (criticalScale R)⁻¹ * (max a 0 * decay (scaled R z)) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hs).le
      _ = _ := by ring
  have hdec : ∀ x : Space, decay x ≤ 1 := fun x => by
    rw [decay_eq]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg x]))
  let e : ℕ → Site → ℝ := fun m z => if z ∈ cube m then d z else 0
  have hele : ∀ m z, |e m z| ≤ |d z| := fun m z => by
    by_cases hz : z ∈ cube m
    · simp only [e, if_pos hz]; exact le_rfl
    · simp only [e, if_neg hz, abs_zero]; exact abs_nonneg _
  have he : ∀ m : ℕ, SmearBound R (2 * (m / R)) (max a 0) (e m) := fun m => by
    refine ⟨fun z hz => ?_, fun z => (hele m z).trans ((hdle z).trans ?_)⟩
    · refine if_neg fun hz' => hz.not_ge ((norm_scaled_le hR0 z).trans ?_)
      have := mem_cube_iff_norm.mp hz'
      gcongr
    · exact mul_le_of_le_one_right (div_nonneg (le_max_right _ _) hs.le) (hdec _)
  have hbound : ∀ m : ℕ, ∫ σ, Real.exp |spinSum (e m) σ| ∂(fieldState β 0 : Measure (Site → Bool))
      ≤ 2 * C a := fun m => by
    refine (mass_integral_exp_le hβ hβc (he m) hR0).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    refine hC a R 0 (fun _ => 0) _ hR (fun z => by simp) fun z => ?_
    rw [abs_abs, sub_zero]
    exact (hele m z).trans (hdle z)
  have hlim : Tendsto (fun m : ℕ => ∫ σ, Real.exp |spinSum (e m) σ|
        ∂(fieldState β 0 : Measure (Site → Bool))) atTop
      (𝓝 (∫ σ, Real.exp |spinSum d σ| ∂(fieldState β 0 : Measure (Site → Bool)))) := by
    have hle : ∀ m, Summable fun z => |e m z| := fun m =>
      Summable.of_nonneg_of_le (fun z => abs_nonneg _) (hele m) hsum.abs
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (∑' z, |d z|)) (fun m => ?_)
      (integrable_const _) (fun m => Eventually.of_forall fun σ => ?_)
      (Eventually.of_forall fun σ => ?_)
    · exact (Real.continuous_exp.comp
        (continuous_spinSum (hle m).of_abs).abs).measurable.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((abs_spinSum_le (hle m).of_abs σ).trans
        ((hle m).tsum_le_tsum (hele m) hsum.abs))
    · refine (Real.continuous_exp.tendsto _).comp (Tendsto.abs ?_)
      refine tendsto_tsum_of_dominated_convergence (bound := fun z => |d z|) hsum.abs (fun z => ?_)
        (Eventually.of_forall fun m z => ?_)
      · obtain ⟨N, hN⟩ := exists_cube fun _ : Fin 1 => z
        refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun m hm => ?_)
        simp only [e, if_pos (hN m hm 0)]
      · rw [Real.norm_eq_abs, abs_mul]
        have h1 : |spin (σ z)| = 1 := by cases σ z <;> simp [spin]
        rw [h1, mul_one]
        exact hele m z
  exact le_of_tendsto' hlim hbound

section ExpBound

variable {K : ℝ → ℝ} {P : ProbabilityMeasure StrongField}

theorem ExpBound.integrable (h : ExpBound K P) (f : 𝓢(Space, ℝ)) :
    Integrable (fun T : StrongField => Real.exp |T f|) (P : Measure StrongField) :=
  (h _ f le_rfl).1

theorem ExpBound.nonneg (h : ExpBound K P) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ K a := by
  have h1 := (h a 0 (by rwa [map_zero])).2
  exact (integral_nonneg fun T => (Real.exp_pos _).le).trans h1

/-- Limits in law keep the bound of the exponential moments. -/
theorem ExpBound.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {μ : ι → ProbabilityMeasure StrongField}
    (hμ : ∀ᶠ i in l, ExpBound K (μ i)) (h : Tendsto μ l (𝓝 P)) : ExpBound K P := by
  intro a f hf
  have h1 := integrable_and_tendsto_of_sq_le h (mass_continuous_exp f) (C := K (2 * a))
    (hμ.mono fun i hi => by
      have h2 : ∀ T : StrongField, Real.exp |T f| ^ 2 = Real.exp |T ((2 : ℝ) • f)| := fun T => by
        rw [map_smul, smul_eq_mul, abs_mul, abs_two, ← Real.exp_nat_mul]
        norm_num
      simp only [h2]
      refine hi (2 * a) _ ?_
      rw [map_smul_eq_mul, Real.norm_of_nonneg zero_le_two]
      linarith)
  exact ⟨h1.1, le_of_tendsto h1.2 (hμ.mono fun i hi => (hi a f hf).2)⟩

/-- The second moments of the smears. -/
theorem ExpBound.sq_le (h : ExpBound K P) (f : 𝓢(Space, ℝ)) :
    Integrable (fun T : StrongField => T f ^ 2) (P : Measure StrongField) ∧
      ∫ T : StrongField, T f ^ 2 ∂(P : Measure StrongField) ≤ (√(2 * K 1) * decaySeminorm f) ^ 2 :=
  strong_sq_moment_of_exp (h.nonneg zero_le_one) (fun g hg => h 1 g hg) f

theorem ExpBound.memLp (h : ExpBound K P) (f : 𝓢(Space, ℝ)) :
    MemLp (fun T : StrongField => T f) 2 (P : Measure StrongField) :=
  (memLp_two_iff_integrable_sq (strong_continuous_apply f).measurable.aestronglyMeasurable).mpr (h.sq_le f).1

theorem ExpBound.integrable_pow (h : ExpBound K P) (f : 𝓢(Space, ℝ)) (n : ℕ) :
    Integrable (fun T : StrongField => T f ^ n) (P : Measure StrongField) := by
  refine ((h.integrable f).const_mul (n.factorial : ℝ)).mono'
    ((strong_continuous_apply f).pow n).measurable.aestronglyMeasurable (Eventually.of_forall fun T => ?_)
  have h1 := Real.pow_div_factorial_le_exp (x := |T f|) (abs_nonneg _) n
  rw [Real.norm_eq_abs, abs_pow]
  rwa [div_le_iff₀' (by positivity)] at h1

theorem mass_integrable_exp_smul (h : ∀ f : 𝓢(Space, ℝ),
    Integrable (fun T : StrongField => Real.exp |T f|) (P : Measure StrongField)) (a : ℝ)
    (f : 𝓢(Space, ℝ)) : Integrable (fun T : StrongField => Real.exp |a * T f|) (P : Measure StrongField) :=
  (h (a • f)).congr (Eventually.of_forall fun T => by
    change Real.exp |T (a • f)| = _
    rw [map_smul, smul_eq_mul])

end ExpBound

/-- The seminorm is bounded by the best factor in front of the decay. -/
theorem mass_decaySeminorm_le {f : 𝓢(Space, ℝ)} {a : ℝ} (ha : 0 ≤ a) (h : ∀ x, |f x| ≤ a * decay x) :
    decaySeminorm f ≤ 16 * a := by
  have h1 : ((Finset.Iic (4, 0)).sup fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2 :
      Seminorm ℝ 𝓢(Space, ℝ)) f ≤ a := by
    refine Seminorm.finset_sup_apply_le ha fun m hm => ?_
    obtain ⟨hm1, hm2⟩ := Finset.mem_Iic.mp hm
    have hm2' : m.2 = 0 := Nat.le_zero.mp hm2
    refine SchwartzMap.seminorm_le_bound ℝ _ _ f ha fun x => ?_
    rw [hm2', norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have h2 := h x
    rw [decay_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h2
    refine le_trans ?_ h2
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc ‖x‖ ^ m.1 ≤ (1 + ‖x‖) ^ m.1 := by gcongr; linarith
      _ ≤ (1 + ‖x‖) ^ 4 := pow_le_pow_right₀ (by linarith [norm_nonneg x]) hm1
  calc decaySeminorm f = 16 * _ := by
        rw [decaySeminorm, Seminorm.smul_apply, NNReal.smul_def, smul_eq_mul]
        norm_num
        rfl
    _ ≤ 16 * a := by linarith

/-- A Schwartz function is close to a smooth function with compact support. -/
theorem mass_exists_near (f : 𝓢(Space, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : CTest, decaySeminorm (f - g.1) ≤ ε := by
  obtain ⟨A, hA, hf⟩ := exists_tail_le f (ε := ε / 32) (by positivity)
  have hA0 : 0 < A := by linarith
  have hc : HasCompactSupport fun x => bumpSchwartz A hA0 x * f x := (bumpSchwartz_compact hA0).mul_right
  have hs : ContDiff ℝ (⊤ : ℕ∞) fun x => bumpSchwartz A hA0 x * f x :=
    ((bumpSchwartz A hA0).smooth').mul f.smooth'
  refine ⟨⟨hc.toSchwartzMap hs, hc⟩, (mass_decaySeminorm_le (a := ε / 16) (by positivity) fun x => ?_).trans
    (by linarith)⟩
  have h1 : (f - hc.toSchwartzMap hs : 𝓢(Space, ℝ)) x = f x - bumpSchwartz A hA0 x * f x := rfl
  change |(f - hc.toSchwartzMap hs : 𝓢(Space, ℝ)) x| ≤ _
  rw [h1]
  rcases le_or_gt ‖x‖ A with hx | hx
  · rw [bumpSchwartz_eq_one hA0 hx, one_mul, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (decay_pos _).le
  · have h2 := abs_bumpSchwartz_le hA0 x
    have h3 := hf x hx
    calc |f x - bumpSchwartz A hA0 x * f x| ≤ |f x| + |bumpSchwartz A hA0 x| * |f x| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ |f x| + 1 * |f x| := by gcongr
      _ ≤ _ := by linarith

/-- The moments of one smear depend continuously on the test, uniformly for all laws with a common bound
of the exponential moments. -/
theorem mass_exists_pow_sub_le (K : ℝ → ℝ) (a : ℝ) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ P : ProbabilityMeasure StrongField, ExpBound K P → ∀ f g : 𝓢(Space, ℝ), decaySeminorm f ≤ a →
      decaySeminorm g ≤ a → |∫ T : StrongField, T f ^ n ∂(P : Measure StrongField)
        - ∫ T : StrongField, T g ^ n ∂(P : Measure StrongField)| ≤ C * decaySeminorm (f - g) := by
  refine ⟨n * (n - 1).factorial * (|K 2| + |K (2 * a)|), by positivity, fun P hP f g hf hg => ?_⟩
  set δ := decaySeminorm (f - g) with hδ
  have hδ0 : 0 ≤ δ := apply_nonneg _ _
  rcases hδ0.eq_or_lt with h0 | hpos
  · have h1 : f = g := by
      ext x
      have h2 := abs_le_decaySeminorm (f - g) x
      rw [← hδ, ← h0, zero_mul] at h2
      have h3 : (f - g) x = 0 := abs_nonpos_iff.mp h2
      exact sub_eq_zero.mp h3
    rw [h1, sub_self, abs_zero, ← h0, mul_zero]
  let u : 𝓢(Space, ℝ) := δ⁻¹ • (f - g)
  have hu : decaySeminorm u = 1 := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_pos.mpr hpos).le, ← hδ, inv_mul_cancel₀ hpos.ne']
  have hsub : ∀ T : StrongField, T f - T g = δ * T u := fun T => by
    rw [map_smul, map_sub, smul_eq_mul, mul_inv_cancel_left₀ hpos.ne']
  have h2 : ∀ k : 𝓢(Space, ℝ), ∀ T : StrongField, T ((2 : ℝ) • k) = 2 * T k := fun k T => by
    rw [map_smul, smul_eq_mul]
  have hds : ∀ k : 𝓢(Space, ℝ), decaySeminorm ((2 : ℝ) • k) = 2 * decaySeminorm k := fun k => by
    rw [map_smul_eq_mul, Real.norm_of_nonneg zero_le_two]
  obtain ⟨iu, bu⟩ := hP 2 ((2 : ℝ) • u) (by rw [hds, hu, mul_one])
  obtain ⟨jf, bf⟩ := hP (2 * a) ((2 : ℝ) • f) (by rw [hds]; linarith)
  obtain ⟨jg, bg⟩ := hP (2 * a) ((2 : ℝ) • g) (by rw [hds]; linarith)
  simp only [h2] at iu bu jf bf jg bg
  have hpt : ∀ T : StrongField, ‖T f ^ n - T g ^ n‖ ≤ δ * (n * (n - 1).factorial)
      * (Real.exp |2 * T u| + (Real.exp |2 * T f| + Real.exp |2 * T g|) / 2) := fun T => by
    have e1 := abs_pow_sub_pow_le (T f) (T g) n
    have e2 : max |T f| |T g| ^ (n - 1) ≤ (n - 1).factorial * (Real.exp |T f| + Real.exp |T g|) := by
      have e3 := Real.pow_div_factorial_le_exp (x := max |T f| |T g|)
        (le_max_of_le_left (abs_nonneg _)) (n - 1)
      rw [div_le_iff₀' (by positivity)] at e3
      refine e3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rcases le_total |T f| |T g| with h | h
      · rw [max_eq_right h]; linarith [Real.exp_pos |T f|]
      · rw [max_eq_left h]; linarith [Real.exp_pos |T g|]
    have e4 : |T u| ≤ Real.exp |T u| := by linarith [Real.add_one_le_exp |T u|]
    have e5 : ∀ x y : ℝ, Real.exp |x| * Real.exp |y| ≤ (Real.exp |2 * x| + Real.exp |2 * y|) / 2 := by
      intro x y
      have s : ∀ z : ℝ, Real.exp |2 * z| = Real.exp |z| ^ 2 := fun z => by
        rw [abs_mul, abs_two, ← Real.exp_nat_mul]; norm_num
      rw [s, s]
      nlinarith [sq_nonneg (Real.exp |x| - Real.exp |y|)]
    rw [Real.norm_eq_abs]
    calc |T f ^ n - T g ^ n| ≤ |T f - T g| * n * max |T f| |T g| ^ (n - 1) := e1
      _ = δ * n * (|T u| * max |T f| |T g| ^ (n - 1)) := by
          rw [hsub, abs_mul, abs_of_pos hpos]; ring
      _ ≤ δ * n * (Real.exp |T u| * ((n - 1).factorial * (Real.exp |T f| + Real.exp |T g|))) := by
          gcongr
      _ = δ * (n * (n - 1).factorial)
            * (Real.exp |T u| * Real.exp |T f| + Real.exp |T u| * Real.exp |T g|) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [e5 (T u) (T f), e5 (T u) (T g)]
  have hint : Integrable (fun T : StrongField => δ * (n * (n - 1).factorial : ℝ)
      * (Real.exp |2 * T u| + (Real.exp |2 * T f| + Real.exp |2 * T g|) / 2)) (P : Measure StrongField) :=
    (iu.add ((jf.add jg).div_const 2)).const_mul _
  rw [← integral_sub (hP.integrable_pow f n) (hP.integrable_pow g n), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall hpt)).trans ?_
  have e6 : ∫ T : StrongField, (Real.exp |2 * T u| + (Real.exp |2 * T f| + Real.exp |2 * T g|) / 2)
      ∂(P : Measure StrongField) ≤ |K 2| + |K (2 * a)| := by
    have e7 : ∫ T : StrongField, (Real.exp |2 * T f| + Real.exp |2 * T g|) / 2
        ∂(P : Measure StrongField) = ((∫ T : StrongField, Real.exp |2 * T f| ∂(P : Measure StrongField))
          + ∫ T : StrongField, Real.exp |2 * T g| ∂(P : Measure StrongField)) / 2 := by
      rw [integral_div, integral_add jf jg]
    have e8 : Integrable (fun T : StrongField => (Real.exp |2 * T f| + Real.exp |2 * T g|) / 2)
        (P : Measure StrongField) := (jf.add jg).div_const 2
    rw [integral_add iu e8, e7]
    linarith [le_abs_self (K 2), le_abs_self (K (2 * a))]
  rw [integral_const_mul]
  calc _ ≤ δ * (n * (n - 1).factorial : ℝ) * (|K 2| + |K (2 * a)|) :=
        mul_le_mul_of_nonneg_left e6 (by positivity)
    _ = _ := by ring

/-- A law with exponential moments is determined by the moments of its smears. -/
theorem mass_law_ext {P Q : ProbabilityMeasure StrongField}
    (hP : ∀ f : 𝓢(Space, ℝ), Integrable (fun T : StrongField => Real.exp |T f|) (P : Measure StrongField))
    (hQ : ∀ f : 𝓢(Space, ℝ), Integrable (fun T : StrongField => Real.exp |T f|) (Q : Measure StrongField))
    (h : ∀ (f : 𝓢(Space, ℝ)) (n : ℕ), ∫ T : StrongField, T f ^ n ∂(P : Measure StrongField)
      = ∫ T : StrongField, T f ^ n ∂(Q : Measure StrongField)) : P = Q :=
  strong_law_eq_of_char fun f => by
    rw [(strong_char_eq_tsum P f ⟨hP _, le_rfl⟩).2, (strong_char_eq_tsum Q f ⟨hQ _, le_rfl⟩).2]
    exact tsum_congr fun n => by rw [h f n]

end IsingMag
