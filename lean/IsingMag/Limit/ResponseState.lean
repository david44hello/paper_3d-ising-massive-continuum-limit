-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PointDensity
public import IsingMag.Limit.ResponseDensity
public import IsingMag.Limit.ResponseField

/-!
# The equation of state below the critical coupling

* `scaledMag β u`: the rescaled magnetization `√(ξ³ / χ) m(β, u / √(χ ξ³))`.  It is nondecreasing and
  `1`-Lipschitz on `u ≥ 0`.
* `ThermalFamily.exists_cut_limit`: in a field that is cut off at a multiple of `ξ` the mean of a smear
  converges, by the convergence of the moments and the exponential bounds.
* `ThermalPoint.abs_cut_sub_le`: the cut-off changes the mean by an exponentially small amount, uniformly in
  the coupling.
* `ThermalFamily.exists_equation_of_state`: so the rescaled magnetization and the rescaled pressure
  differences converge locally uniformly.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ c₀ C₀ β : ℝ}

/-- The rescaled magnetization `√(ξ³ / χ) m(β, u / √(χ ξ³))`. -/
noncomputable def scaledMag (β u : ℝ) : ℝ :=
  √(thermalLength β ^ 3 / thermalChi β) * thermalMagnetization β (u / thermalScale β)

/-! ### Two tests and a criterion for convergence -/

theorem resp_exists_unit_test : ∃ f : 𝓢(Space, ℝ), (∀ x, 0 ≤ f x) ∧ ∫ x, f x = 1 ∧ ∀ x, 1 < ‖x‖ → f x = 0 := by
  let bump : ContDiffBump (0 : Space) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let f : 𝓢(Space, ℝ) :=
    (bump.hasCompactSupport_normed (μ := volume)).toSchwartzMap bump.contDiff_normed
  have hf : ∀ u, f u = bump.normed volume u := fun u => rfl
  refine ⟨f, fun x => bump.nonneg_normed x, bump.integral_normed, fun x hx => ?_⟩
  rw [hf]
  by_contra hne
  have h1 : x ∈ Function.support (bump.normed volume) := hne
  rw [bump.support_normed_eq, Metric.mem_ball, dist_zero_right] at h1
  have h2 : bump.rOut = 1 := rfl
  linarith

theorem resp_exists_cutoff {M : ℝ} (hM : 0 < M) : ∃ η : 𝓢(Space, ℝ), HasCompactSupport η ∧
    (∀ x, 0 ≤ η x) ∧ (∀ x, η x ≤ 1) ∧ ∀ x, ‖x‖ ≤ M → η x = 1 := by
  let bump : ContDiffBump (0 : Space) := ⟨M, M + 1, hM, by linarith⟩
  let η : 𝓢(Space, ℝ) := bump.hasCompactSupport.toSchwartzMap bump.contDiff
  exact ⟨η, bump.hasCompactSupport, fun x => bump.nonneg, fun x => bump.le_one,
    fun x hx => bump.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff])⟩

/-- A real family that is eventually close to some number, at every precision, converges. -/
theorem resp_exists_limit_of_approx {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℝ}
    (h : ∀ ε > 0, ∃ a : ℝ, ∀ᶠ i in l, |F i - a| ≤ ε) : ∃ L : ℝ, Tendsto F l (𝓝 L) := by
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩)
  obtain ⟨a, ha⟩ := h (ε / 3) (by positivity)
  refine ⟨F '' {i | |F i - a| ≤ ε / 3}, image_mem_map ha, ?_⟩
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  simp only [mem_setOf_eq] at hi hj
  rw [Real.dist_eq]
  have h1 := abs_sub_le (F i) a (F j)
  rw [abs_sub_comm a (F j)] at h1
  linarith

/-! ### The rescaled magnetization at one coupling -/

/-- The mean of a summable linear combination of the spins in any field. -/
theorem resp_expect_spinSum (β : ℝ) (g : Site → ℝ) {d : Site → ℝ} (hd : Summable d) :
    ∫ σ, spinSum d σ ∂(fieldState β g : Measure (Site → Bool))
      = ∑' z, d z * stateExpect β g fun σ => spin (σ z) := by
  have hc : ∀ z, Continuous fun σ : Site → Bool => d z * spin (σ z) := fun z =>
    continuous_const.mul (continuous_spin_apply z)
  have h1 := hasSum_integral_of_summable_integral_norm (μ := (fieldState β g : Measure (Site → Bool)))
    (F := fun z σ => d z * spin (σ z)) (fun z => integrable_of_continuous (hc z) _) (by
      simp only [norm_mul_spin, integral_const, probReal_univ, one_smul]
      exact hd.norm)
  simp only [integral_const_mul] at h1
  exact h1.tsum_eq.symm

namespace ThermalPoint

variable (h : ThermalPoint c₀ C₀ β)

include h

theorem prefactor_eq : √(thermalLength β ^ 3 / thermalChi β) = thermalLength β ^ 3 / thermalScale β := by
  have hR := h.length_pos
  have hS := h.scale_pos
  have hχ := h.chi_pos
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← sq, div_pow, h.scale_sq]
  field_simp

/-- The rise of the magnetization is at most `χ` times the rise of the field. -/
theorem magnetization_rise {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ thermalMagnetization β b - thermalMagnetization β a ∧
      thermalMagnetization β b - thermalMagnetization β a ≤ (b - a) * thermalChi β := by
  have h1 := resp_rise h.nonneg h.plus (g := constField a) (k := constField b) (fun _ => ha)
    (fun _ => hab) 0 (h.summable_pair.mul_left (b - a))
  have h2 : ∑' y : Site, (constField b y - constField a y) * stateCorr β 2 ![0, y] = (b - a) * thermalChi β :=
    tsum_mul_left (a := b - a) (f := thermalPair β)
  rw [h2] at h1
  exact h1

/-- **The rescaled magnetization is nondecreasing and `1`-Lipschitz** on `u ≥ 0`. -/
theorem scaledMag_rise {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    0 ≤ scaledMag β v - scaledMag β u ∧ scaledMag β v - scaledMag β u ≤ v - u := by
  have hR := h.length_pos
  have hS := h.scale_pos
  obtain ⟨h1, h2⟩ := h.magnetization_rise (a := u / thermalScale β) (b := v / thermalScale β)
    (by positivity) (by gcongr)
  have h3 : scaledMag β v - scaledMag β u = thermalLength β ^ 3 / thermalScale β
      * (thermalMagnetization β (v / thermalScale β) - thermalMagnetization β (u / thermalScale β)) := by
    rw [scaledMag, scaledMag, h.prefactor_eq]; ring
  rw [h3]
  refine ⟨mul_nonneg (by positivity) h1, ?_⟩
  calc _ ≤ thermalLength β ^ 3 / thermalScale β
        * ((v / thermalScale β - u / thermalScale β) * thermalChi β) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (v - u) * (thermalChi β * thermalLength β ^ 3) / thermalScale β ^ 2 := by ring
    _ = v - u := by
        rw [h.scale_sq]
        have := h.chi_pos
        field_simp

theorem scaledMag_zero : scaledMag β 0 = 0 := by
  have h1 := gap_expect_spin h.nonneg h.le 0
  rw [scaledMag, zero_div]
  change _ * stateExpect β (constField 0) (fun σ => spin (σ 0)) = 0
  rw [h1, mul_zero]

theorem abs_scaledMag_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |scaledMag β v - scaledMag β u| ≤ |v - u| := by
  rcases le_total u v with huv | huv
  · obtain ⟨h1, h2⟩ := h.scaledMag_rise hu huv
    rw [abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact h2
  · obtain ⟨h1, h2⟩ := h.scaledMag_rise hv huv
    rw [abs_sub_comm, abs_sub_comm v u, abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact h2

theorem abs_scaledMag_le {u : ℝ} (hu : 0 ≤ u) : |scaledMag β u| ≤ u := by
  have h1 := h.abs_scaledMag_sub_le le_rfl hu
  rwa [h.scaledMag_zero, sub_zero, sub_zero, abs_of_nonneg hu] at h1

theorem continuous_scaledMag : Continuous (scaledMag β) :=
  continuous_const.mul ((resp_continuous_magnetization h.nonneg h.plus).comp (continuous_id.div_const _))

/-- The rescaled pressure difference is the integral of the rescaled magnetization. -/
theorem scaled_pressure_eq (u : ℝ) :
    thermalLength β ^ 3 * (pressure β (u / thermalScale β) - pressure β 0)
      = ∫ v in (0 : ℝ)..u, scaledMag β v := by
  have hS := h.scale_pos
  have h1 := intervalIntegral.integral_comp_div (a := 0) (b := u) (thermalMagnetization β) hS.ne'
  rw [zero_div, smul_eq_mul] at h1
  rw [resp_pressure_eq h.nonneg h.plus (u / thermalScale β), add_sub_cancel_left]
  simp only [scaledMag, intervalIntegral.integral_const_mul, h1, h.prefactor_eq]
  field_simp

end ThermalPoint

/-! ### The field with a cut-off -/

/-- The field `u / √(χ ξ³)`, multiplied by the cut-off `η (z / ξ)`. -/
noncomputable def cutField (β u : ℝ) (η : Space → ℝ) (z : Site) : ℝ :=
  u / thermalScale β * η (scaled (thermalLength β) z)

/-- Exponential moments of the rescaled smears, uniformly in the coupling. -/
theorem resp_exists_exp_smear (hin : CriticalInputs Δ) (hC₀ : 0 < C₀) (f : 𝓢(Space, ℝ)) (a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β, ThermalPoint c₀ C₀ β →
      ∫ σ, Real.exp |a * thermalSmear β f σ| ∂(fieldState β 0 : Measure (Site → Bool)) ≤ C := by
  obtain ⟨A, hA0, -, hA⟩ := resp_exists_schwartz_le f
  obtain ⟨C, hC, hle⟩ := resp_exists_exp_le hin (N := |a| * C₀ * A) (by positivity)
  refine ⟨C, hC, fun β h => ?_⟩
  have h1 : ∀ σ, a * thermalSmear β f σ
      = spinSum (fun z => a * ((thermalScale β)⁻¹ * f (scaled (thermalLength β) z))) σ := fun σ =>
    (spinSum_const_mul _ _ _).symm
  simp only [h1]
  refine hle β (thermalLength β) h.nonneg h.le h.one_le _ fun z => ?_
  have hS := h.scale_pos
  have hs := h.critical_pos
  have h2 : (thermalScale β)⁻¹ ≤ C₀ / criticalScale (thermalLength β) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hS hs, one_mul]
    exact h.scale
  have hd := (decay_pos (scaled (thermalLength β) z)).le
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hS)]
  calc |a| * ((thermalScale β)⁻¹ * |f (scaled (thermalLength β) z)|)
      ≤ |a| * (C₀ / criticalScale (thermalLength β) * (A * decay (scaled (thermalLength β) z))) := by
        have := hA (scaled (thermalLength β) z)
        gcongr
    _ = _ := by ring

namespace ThermalFamily

variable {𝒳 : ProbabilityMeasure StrongField} (h : ThermalFamily 𝒳)

include h

/-- The means of `X(f) exp (u X(η))` converge, and so do those of `exp (u X(η))`. -/
theorem exists_exp_limit (hin : CriticalInputs Δ) (f η : 𝓢(Space, ℝ)) (u : ℝ) :
    (∃ a : ℝ, Tendsto (fun β => ∫ σ, thermalSmear β f σ * Real.exp (u * thermalSmear β η σ)
        ∂(fieldState β 0 : Measure (Site → Bool))) (𝓝[<] criticalCoupling) (𝓝 a)) ∧
      ∃ b : ℝ, Tendsto (fun β => ∫ σ, Real.exp (u * thermalSmear β η σ)
        ∂(fieldState β 0 : Measure (Site → Bool))) (𝓝[<] criticalCoupling) (𝓝 b) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hpoint⟩ := h.exists_point hin
  have hcont : ∀ β, ThermalPoint c₀ C₀ β → ∀ k : 𝓢(Space, ℝ), Continuous (thermalSmear β k) :=
    fun β hβ k => continuous_spinSum ((hasSum_scaled (test_schwartz k) hβ.one_le).summable.mul_left _)
  obtain ⟨A, hA, hA'⟩ := resp_exists_exp_smear (c₀ := c₀) hin hC₀ f 2
  obtain ⟨B, hB, hB'⟩ := resp_exists_exp_smear (c₀ := c₀) hin hC₀ η (4 * u)
  have hexp : ∀ x y : ℝ, Real.exp (|x| + 2 * |u * y|) ≤ Real.exp |2 * x| + Real.exp |4 * u * y| := by
    intro x y
    have h1 : |2 * x| = 2 * |x| := by rw [abs_mul, abs_two]
    have h2 : |4 * u * y| = 4 * |u * y| := by
      rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h3 := Real.exp_pos |2 * x|
    have h4 := Real.exp_pos |4 * u * y|
    rcases le_total |x| (2 * |u * y|) with h5 | h5
    · have h6 : Real.exp (|x| + 2 * |u * y|) ≤ Real.exp |4 * u * y| :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    · have h6 : Real.exp (|x| + 2 * |u * y|) ≤ Real.exp |2 * x| := Real.exp_le_exp.mpr (by linarith)
      linarith
  constructor
  · refine ⟨_, resp_tendsto_mul_exp (X := fun β => thermalSmear β f)
      (Y := fun β σ => u * thermalSmear β η σ) (C := A + B)
      (a := fun n => u ^ n * ∫ T : StrongField, ∏ i, T ((Fin.cons f fun _ => η : Fin (n + 1) → 𝓢(Space, ℝ)) i)
        ∂(𝒳 : Measure StrongField)) ?_ (fun n => ?_) ?_⟩
    · filter_upwards [hpoint] with β hβ using ⟨hcont β hβ f, continuous_const.mul (hcont β hβ η)⟩
    · have h1 := (h.moments (n + 1) (Fin.cons f fun _ => η)).const_mul (u ^ n)
      refine h1.congr fun β => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mul_pow]
      ring
    · filter_upwards [hpoint] with β hβ
      have c1 := hcont β hβ f
      have c2 := hcont β hβ η
      have i1 : Continuous fun σ => Real.exp |2 * thermalSmear β f σ| := by fun_prop
      have i2 : Continuous fun σ => Real.exp |4 * u * thermalSmear β η σ| := by fun_prop
      have i3 : Continuous fun σ => Real.exp (|thermalSmear β f σ| + 2 * |u * thermalSmear β η σ|) := by
        fun_prop
      calc _ ≤ ∫ σ, (Real.exp |2 * thermalSmear β f σ| + Real.exp |4 * u * thermalSmear β η σ|)
            ∂(fieldState β 0 : Measure (Site → Bool)) :=
            integral_mono (integrable_of_continuous i3 _)
              ((integrable_of_continuous i1 _).add (integrable_of_continuous i2 _)) fun σ => hexp _ _
        _ = _ := integral_add (integrable_of_continuous i1 _) (integrable_of_continuous i2 _)
        _ ≤ A + B := add_le_add (hA' β hβ) (hB' β hβ)
  · have h2 := resp_tendsto_mul_exp (l := 𝓝[<] criticalCoupling)
      (μ := fun β => (fieldState β 0 : Measure (Site → Bool))) (X := fun _ _ => 1)
      (Y := fun β σ => u * thermalSmear β η σ) (C := Real.exp 2 + B)
      (a := fun n => u ^ n * ∫ T : StrongField, ∏ _i : Fin n, T η ∂(𝒳 : Measure StrongField)) ?_
      (fun n => ?_) ?_
    · simp only [one_mul] at h2
      exact ⟨_, h2⟩
    · filter_upwards [hpoint] with β hβ using ⟨continuous_const, continuous_const.mul (hcont β hβ η)⟩
    · have h1 := (h.moments n fun _ => η).const_mul (u ^ n)
      refine h1.congr fun β => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, one_mul]
    · filter_upwards [hpoint] with β hβ
      have c2 := hcont β hβ η
      have i2 : Continuous fun σ => Real.exp |4 * u * thermalSmear β η σ| := by fun_prop
      have i3 : Continuous fun σ => Real.exp (|(1 : ℝ)| + 2 * |u * thermalSmear β η σ|) := by fun_prop
      have hone : Real.exp |2 * (1 : ℝ)| = Real.exp 2 := by norm_num
      calc _ ≤ ∫ σ, (Real.exp 2 + Real.exp |4 * u * thermalSmear β η σ|)
            ∂(fieldState β 0 : Measure (Site → Bool)) :=
            integral_mono (integrable_of_continuous i3 _)
              ((integrable_const _).add (integrable_of_continuous i2 _)) fun σ => by
                have := hexp 1 (thermalSmear β η σ)
                rwa [hone] at this
        _ = Real.exp 2 + ∫ σ, Real.exp |4 * u * thermalSmear β η σ|
            ∂(fieldState β 0 : Measure (Site → Bool)) := by
            rw [integral_add (integrable_const _) (integrable_of_continuous i2 _), integral_const,
              probReal_univ, one_smul]
        _ ≤ Real.exp 2 + B := by linarith [hB' β hβ]

/-- **The mean of a smear in the field with a cut-off converges.** -/
theorem exists_cut_limit (hin : CriticalInputs Δ) (f : 𝓢(Space, ℝ)) {η : 𝓢(Space, ℝ)}
    (hη : HasCompactSupport η) (u : ℝ) : ∃ a : ℝ,
      Tendsto (fun β => ∫ σ, thermalSmear β f σ ∂(fieldState β (cutField β u η) : Measure (Site → Bool)))
        (𝓝[<] criticalCoupling) (𝓝 a) := by
  obtain ⟨c₀, C₀, -, -, hpoint⟩ := h.exists_point hin
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h.exists_exp_limit hin f η u
  -- the denominator is at least one
  have hden : ∀ β, ThermalPoint c₀ C₀ β → 1 ≤ ∫ σ, Real.exp (u * thermalSmear β η σ)
      ∂(fieldState β 0 : Measure (Site → Bool)) := fun β hβ => by
    have hsum : Summable fun z : Site => (thermalScale β)⁻¹ * η (scaled (thermalLength β) z) :=
      (hasSum_scaled (test_schwartz η) hβ.one_le).summable.mul_left _
    have hc : Continuous (thermalSmear β η) := continuous_spinSum hsum
    have h0 : ∫ σ, thermalSmear β η σ ∂(fieldState β 0 : Measure (Site → Bool)) = 0 :=
      integral_spinSum_zero hβ.nonneg hβ.plus hsum
    have i1 : Continuous fun σ => u * thermalSmear β η σ + 1 := by fun_prop
    have i2 : Continuous fun σ => Real.exp (u * thermalSmear β η σ) := by fun_prop
    have i3 : Continuous fun σ => u * thermalSmear β η σ := by fun_prop
    calc (1 : ℝ) = ∫ σ, (u * thermalSmear β η σ + 1) ∂(fieldState β 0 : Measure (Site → Bool)) := by
          rw [integral_add (integrable_of_continuous i3 _) (integrable_const _), integral_const_mul, h0,
            integral_const, probReal_univ]
          simp
      _ ≤ _ := integral_mono (integrable_of_continuous i1 _) (integrable_of_continuous i2 _)
          fun σ => Real.add_one_le_exp _
  have hb1 : 1 ≤ b := ge_of_tendsto hb (hpoint.mono hden)
  refine ⟨a / b, (ha.div hb (by linarith)).congr' ?_⟩
  filter_upwards [hpoint] with β hβ
  have hoff : ∀ z, z ∉ testSites η (thermalLength β) → cutField β u η z = 0 := fun z hz => by
    rw [mem_testSites hη hβ.length_pos, not_not] at hz
    rw [cutField, hz, mul_zero]
  have hspin : ∀ σ, spinSum (cutField β u η) σ = u * thermalSmear β η σ := fun σ => by
    rw [thermalSmear, ← spinSum_const_mul]
    congr 1
    funext z
    rw [cutField]
    ring
  have key := integral_add_field hβ.nonneg hβ.plus (g := 0) hoff (F := thermalSmear β f)
    (continuous_spinSum ((hasSum_scaled (test_schwartz f) hβ.one_le).summable.mul_left _))
  simp only [hspin, Pi.zero_apply, zero_add] at key
  have hpos : (∫ σ, Real.exp (u * thermalSmear β η σ) ∂(fieldState β 0 : Measure (Site → Bool))) ≠ 0 := by
    linarith [hden β hβ]
  rw [Pi.div_apply, div_eq_iff hpos]
  exact key.symm

end ThermalFamily

/-- The Riemann sum `ξ⁻³ ∑ f(z / ξ)`. -/
noncomputable def thermalMean (β : ℝ) (f : Space → ℝ) : ℝ :=
  (∑' z : Site, f (scaled (thermalLength β) z)) / thermalLength β ^ 3

/-- **The cut-off changes the mean of a smear by an exponentially small amount**, uniformly in the
coupling. -/
theorem ThermalPoint.abs_cut_sub_le (hin : CriticalInputs Δ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    {f : 𝓢(Space, ℝ)} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, 1 < ‖x‖ → f x = 0) : ∃ C : ℝ, 0 < C ∧
    ∀ β, ThermalPoint c₀ C₀ β → ∀ K : ℝ, C₀ ≤ K → ∀ η : 𝓢(Space, ℝ), (∀ x, 0 ≤ η x) → (∀ x, η x ≤ 1) →
      (∀ x, ‖x‖ ≤ 2 * K + 1 → η x = 1) → ∀ u : ℝ, 0 ≤ u →
        |thermalMean β f * scaledMag β u
            - ∫ σ, thermalSmear β f σ ∂(fieldState β (cutField β u η) : Measure (Site → Bool))|
          ≤ u * thermalMean β f * (C * Real.exp (-(c₀ * K / 2))) := by
  obtain ⟨C, hC, htail⟩ := ThermalPoint.exists_tail hin hc₀ hC₀
  refine ⟨C, hC, fun β h K hK η hη0 hη1 hη u hu => ?_⟩
  have hβ := h.nonneg
  have hR := h.length_pos
  have hS := h.scale_pos
  have hχ := h.chi_pos
  set R := thermalLength β with hR_def
  set S := thermalScale β with hS_def
  set E := Real.exp (-(c₀ * K / 2)) with hE
  have hfs : Summable fun z : Site => f (scaled R z) := (hasSum_scaled (test_schwartz f) h.one_le).summable
  have hds : Summable fun z : Site => S⁻¹ * f (scaled R z) := hfs.mul_left _
  -- the difference at one site
  have hsite : ∀ z : Site, f (scaled R z) ≠ 0 →
      0 ≤ thermalMagnetization β (u / S) - stateExpect β (cutField β u η) (fun σ => spin (σ z)) ∧
      thermalMagnetization β (u / S) - stateExpect β (cutField β u η) (fun σ => spin (σ z))
        ≤ u / S * (C * thermalChi β * E) := by
    intro z hz
    have hz1 : ‖scaled R z‖ ≤ 1 := not_lt.mp fun hlt => hz (hf1 _ hlt)
    obtain ⟨h1, h2⟩ := htail β h K hK z (fun y => 1 - η (scaled R y)) (fun y => sub_nonneg.mpr (hη1 _))
      (fun y => by linarith [hη0 (scaled R y)]) fun y hy => by
        have h3 : ‖scaled R (y - z)‖ ≤ 2 * K := by
          refine (norm_scaled_le hR _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
          rw [div_le_iff₀ hR]
          exact hy.le
        have h4 : ‖scaled R y‖ ≤ 2 * K + 1 := by
          have h5 : scaled R y = scaled R (y - z) + scaled R z := by rw [scaled_sub, sub_add_cancel]
          rw [h5]
          exact (norm_add_le _ _).trans (add_le_add h3 hz1)
        rw [hη _ h4, sub_self]
    have hfield : ∀ y, (constField (u / S) y - cutField β u η y) * stateCorr β 2 ![z, y]
        = u / S * ((1 - η (scaled R y)) * stateCorr β 2 ![z, y]) := fun y => by
      rw [cutField]; ring
    have h6 := resp_rise hβ h.plus (g := cutField β u η) (k := constField (u / S))
      (fun y => mul_nonneg (by positivity) (hη0 _))
      (fun y => mul_le_of_le_one_right (by positivity) (hη1 _)) z
      ((h1.mul_left (u / S)).congr fun y => (hfield y).symm)
    rw [tsum_congr hfield, tsum_mul_left] at h6
    have h7 : stateExpect β (constField (u / S)) (fun σ => spin (σ z)) = thermalMagnetization β (u / S) := by
      rw [stateExpect_spin hβ h.plus, resp_magnetization_eq hβ h.plus]
    rw [h7] at h6
    exact ⟨h6.1, h6.2.trans (mul_le_mul_of_nonneg_left h2 (by positivity))⟩
  set m := thermalMagnetization β (u / S) with hm
  set e : Site → ℝ := fun z => stateExpect β (cutField β u η) fun σ => spin (σ z) with he
  have he1 : ∀ z, |e z| ≤ 1 := fun z => by
    have h3 := norm_integral_le_of_norm_le_const
      (μ := (fieldState β (cutField β u η) : Measure (Site → Bool))) (f := fun σ => spin (σ z)) (C := 1)
      (Eventually.of_forall fun σ => (Real.norm_eq_abs _).trans_le (abs_spin _).le)
    rw [probReal_univ, mul_one] at h3
    exact h3
  have hcut : ∫ σ, thermalSmear β f σ ∂(fieldState β (cutField β u η) : Measure (Site → Bool))
      = ∑' z, S⁻¹ * f (scaled R z) * e z := resp_expect_spinSum β _ hds
  have hconst : thermalMean β f * scaledMag β u = ∑' z, S⁻¹ * f (scaled R z) * m := by
    rw [tsum_mul_right, tsum_mul_left, thermalMean, scaledMag, h.prefactor_eq, ← hR_def, ← hS_def, ← hm]
    field_simp
  have hs1 : Summable fun z => S⁻¹ * f (scaled R z) * m := hds.mul_right m
  have hs2 : Summable fun z => S⁻¹ * f (scaled R z) * e z :=
    Summable.of_norm_bounded hds.norm fun z => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (he1 z)
  have hterm : ∀ z, 0 ≤ S⁻¹ * f (scaled R z) * m - S⁻¹ * f (scaled R z) * e z ∧
      S⁻¹ * f (scaled R z) * m - S⁻¹ * f (scaled R z) * e z
        ≤ S⁻¹ * f (scaled R z) * (u / S * (C * thermalChi β * E)) := fun z => by
    by_cases hz : f (scaled R z) = 0
    · rw [hz]; simp
    · obtain ⟨h1, h2⟩ := hsite z hz
      have h3 : 0 ≤ S⁻¹ * f (scaled R z) := mul_nonneg (by positivity) (hf0 _)
      rw [← mul_sub]
      exact ⟨mul_nonneg h3 h1, mul_le_mul_of_nonneg_left h2 h3⟩
  rw [hcut, hconst, ← hs1.tsum_sub hs2, abs_of_nonneg (tsum_nonneg fun z => (hterm z).1)]
  refine ((hs1.sub hs2).tsum_le_tsum (fun z => (hterm z).2) (hds.mul_right _)).trans (le_of_eq ?_)
  rw [tsum_mul_right, tsum_mul_left, thermalMean, ← hR_def]
  have hsq : S ^ 2 = thermalChi β * R ^ 3 := h.scale_sq
  have h8 : S⁻¹ * (u / S * (C * thermalChi β * E)) = u * (C * E) / R ^ 3 := by
    have h9 : S⁻¹ * (u / S * (C * thermalChi β * E)) = u * (C * E) * thermalChi β / S ^ 2 := by
      field_simp
    rw [h9, hsq]
    field_simp
  linear_combination (∑' z : Site, f (scaled R z)) * h8

/-! ### The limit of the rescaled magnetization -/

namespace ThermalFamily

variable {𝒳 : ProbabilityMeasure StrongField} (h : ThermalFamily 𝒳)

include h

/-- The rescaled magnetization converges at every `u ≥ 0`. -/
theorem exists_scaledMag_limit (hin : CriticalInputs Δ) {u : ℝ} (hu : 0 ≤ u) :
    ∃ a : ℝ, Tendsto (fun β => scaledMag β u) (𝓝[<] criticalCoupling) (𝓝 a) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hpoint⟩ := h.exists_point hin
  obtain ⟨f, hf0, hfint, hf1⟩ := resp_exists_unit_test
  obtain ⟨C, hC, hcut⟩ := ThermalPoint.abs_cut_sub_le hin hc₀ hC₀ hf0 hf1
  have hmean : Tendsto (fun β => thermalMean β f) (𝓝[<] criticalCoupling) (𝓝 1) := by
    have h1 := (tendsto_riemann (test_schwartz f)).comp h.length
    rw [hfint] at h1
    exact h1
  have hprod : ∃ b : ℝ, Tendsto (fun β => thermalMean β f * scaledMag β u) (𝓝[<] criticalCoupling)
      (𝓝 b) := by
    refine resp_exists_limit_of_approx fun ε hε => ?_
    -- the cut-off
    have hexp : Tendsto (fun K : ℝ => u * 2 * (C * Real.exp (-(c₀ * K / 2)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun K : ℝ => c₀ * K / 2) atTop atTop :=
        (tendsto_id.const_mul_atTop hc₀).atTop_div_const two_pos
      have h2 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C).const_mul (u * 2)
      simpa using h2
    obtain ⟨K, hK1, hK2⟩ := ((hexp.eventually_lt_const (half_pos hε)).and
      (eventually_ge_atTop C₀)).exists
    obtain ⟨η, hηc, hη0, hη1, hη⟩ := resp_exists_cutoff (M := 2 * K + 1) (by linarith)
    obtain ⟨a, ha⟩ := h.exists_cut_limit hin f hηc u
    refine ⟨a, ?_⟩
    filter_upwards [hpoint, hmean.eventually_lt_const (show (1 : ℝ) < 2 by norm_num),
      Metric.tendsto_nhds.mp ha (ε / 2) (half_pos hε)] with β hβ h1 h2
    rw [Real.dist_eq] at h2
    have h3 := hcut β hβ K hK2 η hη0 hη1 hη u hu
    have h4 : u * thermalMean β f * (C * Real.exp (-(c₀ * K / 2)))
        ≤ u * 2 * (C * Real.exp (-(c₀ * K / 2))) := by gcongr
    have h5 := abs_sub_le (thermalMean β f * scaledMag β u)
      (∫ σ, thermalSmear β f σ ∂(fieldState β (cutField β u η) : Measure (Site → Bool))) a
    linarith
  obtain ⟨b, hb⟩ := hprod
  refine ⟨b / 1, (hb.div hmean one_ne_zero).congr' ?_⟩
  filter_upwards [hmean.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)] with β hβ
  rw [Pi.div_apply, mul_div_cancel_left₀ _ hβ.ne']

/-- **The equation of state.**  The limit of the rescaled magnetization is nondecreasing and
`1`-Lipschitz, the convergence is locally uniform on `u ≥ 0`, and the rescaled pressure differences
converge to the integral of the limit. -/
theorem exists_equation_of_state (hin : CriticalInputs Δ) : ∃ 𝓜 : ℝ → ℝ, Monotone 𝓜 ∧ LipschitzWith 1 𝓜 ∧
    𝓜 0 = 0 ∧ TendstoLocallyUniformlyOn scaledMag 𝓜 (𝓝[<] criticalCoupling) (Ici 0) ∧
    TendstoLocallyUniformlyOn (fun β u => thermalLength β ^ 3
        * (pressure β (u / thermalScale β) - pressure β 0))
      (fun u => ∫ v in (0 : ℝ)..u, 𝓜 v) (𝓝[<] criticalCoupling) (Ici 0) := by
  obtain ⟨c₀, C₀, -, -, hpoint⟩ := h.exists_point hin
  choose 𝓜 h𝓜 using fun u : ℝ => h.exists_scaledMag_limit hin (le_max_right u 0)
  have hlim : ∀ u, 0 ≤ u → Tendsto (fun β => scaledMag β u) (𝓝[<] criticalCoupling) (𝓝 (𝓜 u)) :=
    fun u hu => by
      have h1 := h𝓜 u
      rwa [max_eq_left hu] at h1
  have hlip : LipschitzWith 1 𝓜 := LipschitzWith.of_dist_le_mul fun u v => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    refine (le_of_tendsto ((h𝓜 u).sub (h𝓜 v)).abs ?_).trans (abs_max_sub_max_le_abs u v 0)
    filter_upwards [hpoint] with β hβ
    exact hβ.abs_scaledMag_sub_le (le_max_right _ _) (le_max_right _ _)
  have hmono : Monotone 𝓜 := fun u v huv => by
    refine le_of_tendsto_of_tendsto (h𝓜 u) (h𝓜 v) ?_
    filter_upwards [hpoint] with β hβ
    exact sub_nonneg.mp (hβ.scaledMag_rise (le_max_right _ _) (max_le_max_right 0 huv)).1
  have hzero : 𝓜 0 = 0 := by
    refine tendsto_nhds_unique (hlim 0 le_rfl) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hpoint] with β hβ using hβ.scaledMag_zero.symm
  refine ⟨𝓜, hmono, hlip, hzero, ?_, ?_⟩
  · rw [tendstoLocallyUniformlyOn_iff_joint hlip.continuous.continuousOn]
    intro x hx
    rw [tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun p : ℝ × ℝ => |p.2 - x| + |scaledMag p.1 x - 𝓜 x|)
        (𝓝[<] criticalCoupling ×ˢ 𝓝[Ici 0] x) (𝓝 (0 + 0)) := by
      refine Tendsto.add ?_ ?_
      · have h2 : Tendsto (fun y : ℝ => |y - x|) (𝓝[Ici 0] x) (𝓝 0) := by
          have h3 : Continuous fun y : ℝ => |y - x| := by fun_prop
          simpa using (h3.tendsto x).mono_left nhdsWithin_le_nhds
        exact h2.comp tendsto_snd
      · have h2 := ((hlim x hx).sub_const (𝓜 x)).abs
        rw [sub_self, abs_zero] at h2
        exact h2.comp tendsto_fst
    rw [add_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun p => dist_nonneg) ?_ h1
    filter_upwards [hpoint.prod_mk self_mem_nhdsWithin] with p hp
    rw [Real.dist_eq]
    exact (abs_sub_le _ (scaledMag p.1 x) _).trans
      (add_le_add (hp.1.abs_scaledMag_sub_le hx hp.2) le_rfl)
  · have hprim : Continuous fun u : ℝ => ∫ v in (0 : ℝ)..u, 𝓜 v :=
      intervalIntegral.continuous_primitive (fun a b => hlip.continuous.intervalIntegrable a b) 0
    -- convergence at one point
    have hpt : ∀ x : ℝ, 0 ≤ x → Tendsto (fun β => ∫ v in (0 : ℝ)..x, scaledMag β v)
        (𝓝[<] criticalCoupling) (𝓝 (∫ v in (0 : ℝ)..x, 𝓜 v)) := fun x hx => by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => x) ?_ ?_
        intervalIntegrable_const ?_
      · filter_upwards [hpoint] with β hβ using hβ.continuous_scaledMag.aestronglyMeasurable
      · filter_upwards [hpoint] with β hβ
        refine Eventually.of_forall fun v hv => ?_
        rw [uIoc_of_le hx] at hv
        exact (hβ.abs_scaledMag_le hv.1.le).trans hv.2
      · refine Eventually.of_forall fun v hv => ?_
        rw [uIoc_of_le hx] at hv
        exact hlim v hv.1.le
    rw [tendstoLocallyUniformlyOn_iff_joint hprim.continuousOn]
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := hx
    rw [tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun p : ℝ × ℝ => (x + 1) * |p.2 - x|
          + |(∫ v in (0 : ℝ)..x, scaledMag p.1 v) - ∫ v in (0 : ℝ)..x, 𝓜 v|)
        (𝓝[<] criticalCoupling ×ˢ 𝓝[Ici 0] x) (𝓝 (0 + 0)) := by
      refine Tendsto.add ?_ ?_
      · have h2 : Tendsto (fun y : ℝ => (x + 1) * |y - x|) (𝓝[Ici 0] x) (𝓝 0) := by
          have h3 : Continuous fun y : ℝ => (x + 1) * |y - x| := by fun_prop
          simpa using (h3.tendsto x).mono_left nhdsWithin_le_nhds
        exact h2.comp tendsto_snd
      · have h2 := ((hpt x hx).sub_const (∫ v in (0 : ℝ)..x, 𝓜 v)).abs
        rw [sub_self, abs_zero] at h2
        exact h2.comp tendsto_fst
    rw [add_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun p => dist_nonneg) ?_ h1
    have hnear : ∀ᶠ y in 𝓝[Ici 0] x, y ∈ Ici (0 : ℝ) ∧ y ≤ x + 1 :=
      eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Iic_mem_nhds (by linarith)))
    filter_upwards [hpoint.prod_mk hnear] with p hp
    obtain ⟨hβ, hy0, hy1⟩ := hp
    have hy0' : (0 : ℝ) ≤ p.2 := hy0
    rw [Real.dist_eq, hβ.scaled_pressure_eq]
    refine (abs_sub_le _ (∫ v in (0 : ℝ)..x, scaledMag p.1 v) _).trans (add_le_add ?_ le_rfl)
    have hc := hβ.continuous_scaledMag
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    have hv0 : 0 ≤ v := by
      rcases le_total x p.2 with h2 | h2
      · rw [uIoc_of_le h2] at hv; linarith [hv.1]
      · rw [uIoc_of_ge h2] at hv; linarith [hv.1]
    have hv1 : v ≤ x + 1 := by
      rcases le_total x p.2 with h2 | h2
      · rw [uIoc_of_le h2] at hv; linarith [hv.2]
      · rw [uIoc_of_ge h2] at hv; linarith [hv.2]
    exact (hβ.abs_scaledMag_le hv0).trans hv1

end ThermalFamily

end IsingMag
