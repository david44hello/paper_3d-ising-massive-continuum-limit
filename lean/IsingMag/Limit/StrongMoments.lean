-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.StrongConvergence
public import IsingMag.Limit.StrongTightness

/-!
# Convergence in law for the strong topology from characteristic functionals and from moments

* `strong_exists_limit_of_char`: tight laws whose characteristic functionals converge have a limit in
  law for the strong topology.
* `strong_exists_limit_of_moments`: if the exponential moments are bounded and all moments
  `E (T f)^n` converge, then the laws converge for the strong topology, and so do all joint moments.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ENNReal

namespace IsingMag

/-! ### Convergence from characteristic functionals -/

/-- Laws for which polar sets carry almost all of the mass are tight. -/
theorem strong_isTight {S : Set (ProbabilityMeasure StrongField)}
    (hS : ∀ ε : ℝ, 0 < ε → ∃ p : Seminorm ℝ 𝓢(Space, ℝ), Continuous p ∧
      ∀ Q ∈ S, 1 - ε ≤ (Q : Measure StrongField).real (strongPolar p)) :
    IsTightMeasureSet {μ : Measure StrongField | ∃ Q ∈ S, (Q : Measure StrongField) = μ} := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  rcases eq_or_ne ε ∞ with rfl | hε'
  · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
  obtain ⟨p, hp, h⟩ := hS ε.toReal (ENNReal.toReal_pos hε.ne' hε')
  refine ⟨strongPolar p, strong_isCompact_polar p hp, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) hε').mp ?_
  change (Q : Measure StrongField).real (strongPolar p)ᶜ ≤ ε.toReal
  rw [probReal_compl_eq_one_sub (strong_isClosed_polar p).measurableSet]
  linarith [h Q hQ]

section Limit

variable {ι : Type*} {l : Filter ι} [l.NeBot] {μ : ι → ProbabilityMeasure StrongField}

/-- **Convergence from characteristic functionals.**  If the late laws `μ i` belong to a tight set and
their characteristic functionals converge, then the laws converge for the strong topology. -/
theorem strong_exists_limit_of_char {S : Set (ProbabilityMeasure StrongField)}
    (hS : ∀ ε : ℝ, 0 < ε → ∃ p : Seminorm ℝ 𝓢(Space, ℝ), Continuous p ∧
      ∀ Q ∈ S, 1 - ε ≤ (Q : Measure StrongField).real (strongPolar p))
    (hμ : ∀ᶠ i in l, μ i ∈ S) {φ : 𝓢(Space, ℝ) → ℂ}
    (hφ : ∀ f, Tendsto (fun i => strongChar f (μ i)) l (𝓝 (φ f))) :
    ∃ 𝒳 : ProbabilityMeasure StrongField, Tendsto μ l (𝓝 𝒳) ∧ ∀ f, strongChar f 𝒳 = φ f := by
  have hcomp : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet (strong_isTight hS)
  have hmem : ∀ᶠ i in l, μ i ∈ closure S := hμ.mono fun i hi => subset_closure hi
  have hchar : ∀ Q, MapClusterPt Q l μ → ∀ f, strongChar f Q = φ f := fun Q hQ f => by
    have h1 := hQ.continuousAt_comp (strong_continuous_char f).continuousAt
    exact eq_of_nhds_neBot (ClusterPt.mono h1 (hφ f))
  obtain ⟨Q, -, hQ⟩ := hcomp.exists_mapClusterPt_of_frequently hmem.frequently
  exact ⟨Q, hcomp.tendsto_nhds_of_unique_mapClusterPt hmem fun Q' _ hQ' =>
    strong_law_eq_of_char fun f => (hchar Q' hQ' f).trans (hchar Q hQ f).symm, hchar Q hQ⟩

end Limit

/-! ### Exponential moments -/

theorem strong_abs_pow_le (x : ℝ) (n : ℕ) :
    |x| ^ n / n.factorial ≤ (1 / 2) ^ n * Real.exp |2 * x| := by
  have h1 := Real.pow_div_factorial_le_exp (x := |2 * x|) (abs_nonneg _) n
  have h2 : |x| ^ n / n.factorial = (1 / 2) ^ n * (|2 * x| ^ n / n.factorial) := by
    rw [abs_mul, abs_two, mul_pow, ← mul_div_assoc, ← mul_assoc, ← mul_pow]
    norm_num
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- With a bounded exponential moment, the characteristic functional is the sum of the moments. -/
theorem strong_char_eq_tsum (P : ProbabilityMeasure StrongField) (f : 𝓢(Space, ℝ)) {C : ℝ}
    (h : Integrable (fun T : StrongField => Real.exp |T ((2 : ℝ) • f)|) (P : Measure StrongField) ∧
      ∫ T : StrongField, Real.exp |T ((2 : ℝ) • f)| ∂(P : Measure StrongField) ≤ C) :
    (∀ n : ℕ, ‖Complex.I ^ n / n.factorial *
        ((∫ T : StrongField, T f ^ n ∂(P : Measure StrongField) : ℝ) : ℂ)‖ ≤ (1 / 2) ^ n * C) ∧
      strongChar f P = ∑' n : ℕ, Complex.I ^ n / n.factorial *
        ((∫ T : StrongField, T f ^ n ∂(P : Measure StrongField) : ℝ) : ℂ) := by
  have h2 : ∀ T : StrongField, T ((2 : ℝ) • f) = 2 * T f := fun T => by rw [map_smul, smul_eq_mul]
  simp only [h2] at h
  let F : ℕ → StrongField → ℂ := fun n T => Complex.I ^ n / n.factorial * ((T f ^ n : ℝ) : ℂ)
  have hFc : ∀ n, Continuous (F n) := fun n =>
    continuous_const.mul (Complex.continuous_ofReal.comp ((strong_continuous_apply f).pow n))
  have hFn : ∀ n T, ‖F n T‖ = |T f| ^ n / n.factorial := fun n T => by
    change ‖Complex.I ^ n / n.factorial * ((T f ^ n : ℝ) : ℂ)‖ = _
    rw [norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs, abs_pow]
    ring
  have hle : ∀ n T, ‖F n T‖ ≤ (1 / 2) ^ n * Real.exp |2 * T f| := fun n T =>
    (hFn n T).trans_le (strong_abs_pow_le _ n)
  have hFi : ∀ n, Integrable (F n) (P : Measure StrongField) := fun n =>
    (h.1.const_mul _).mono' (hFc n).measurable.aestronglyMeasurable (Eventually.of_forall (hle n))
  have hnorm : ∀ n, ∫ T, ‖F n T‖ ∂(P : Measure StrongField) ≤ (1 / 2) ^ n * C := fun n => by
    refine (integral_mono (hFi n).norm (h.1.const_mul _) (hle n)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.2 (by positivity)
  have hint : ∀ n, ∫ T, F n T ∂(P : Measure StrongField) = Complex.I ^ n / n.factorial *
      ((∫ T : StrongField, T f ^ n ∂(P : Measure StrongField) : ℝ) : ℂ) := fun n => by
    change ∫ T : StrongField, Complex.I ^ n / n.factorial * ((T f ^ n : ℝ) : ℂ) ∂_ = _
    rw [integral_const_mul, integral_complex_ofReal]
  have hgeo : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n * C :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right C
  have hsum : Summable fun n => ∫ T, ‖F n T‖ ∂(P : Measure StrongField) :=
    hgeo.of_nonneg_of_le (fun n => integral_nonneg fun T => norm_nonneg _) hnorm
  refine ⟨fun n => ?_, ?_⟩
  · rw [← hint]
    exact (norm_integral_le_integral_norm _).trans (hnorm n)
  · have h3 := hasSum_integral_of_summable_integral_norm hFi hsum
    simp only [hint] at h3
    rw [h3.tsum_eq]
    refine integral_congr_ae (Eventually.of_forall fun T => ?_)
    change Complex.exp ((T f : ℝ) * Complex.I) = ∑' n, F n T
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    refine tsum_congr fun n => ?_
    change _ = Complex.I ^ n / n.factorial * ((T f ^ n : ℝ) : ℂ)
    rw [Complex.ofReal_pow, mul_pow]
    ring

/-- The square of a product is bounded by a sum of exponentials. -/
theorem strong_prod_sq_le {κ : Type*} (s : Finset κ) (x : κ → ℝ) :
    (∏ i ∈ s, x i) ^ 2 ≤ 1 + ∑ i ∈ s, Real.exp |2 * s.card * x i| := by
  have hnn : 0 ≤ ∑ i ∈ s, Real.exp |2 * s.card * x i| :=
    Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i => |x i|) hs
  have h1 : (∏ i ∈ s, x i) ^ 2 ≤ Real.exp |2 * s.card * x j| := by
    calc (∏ i ∈ s, x i) ^ 2 = ∏ i ∈ s, |x i| ^ 2 := by
          rw [← Finset.prod_pow]
          exact Finset.prod_congr rfl fun i _ => (sq_abs _).symm
      _ ≤ ∏ _i ∈ s, Real.exp |x j| ^ 2 := by
          refine Finset.prod_le_prod₀ (fun i _ => sq_nonneg _) fun i hi => ?_
          refine pow_le_pow_left₀ (abs_nonneg _) ((hmax i hi).trans ?_) 2
          linarith [Real.add_one_le_exp |x j|]
      _ = Real.exp |2 * s.card * x j| := by
          rw [Finset.prod_const, ← pow_mul, ← Real.exp_nat_mul, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * s.card)]
          push_cast
          ring_nf
  have h2 := Finset.single_le_sum (f := fun i => Real.exp |2 * s.card * x i|)
    (fun i _ => (Real.exp_pos _).le) hj
  linarith

section Moments

variable {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure StrongField}

/-- Bounded exponential moments bound the second moments of products. -/
theorem strong_exists_sq_prod_le
    (hE : ∀ f : 𝓢(Space, ℝ), ∃ C : ℝ, ∀ᶠ i in l,
      Integrable (fun T : StrongField => Real.exp |T f|) (μ i : Measure StrongField) ∧
        ∫ T : StrongField, Real.exp |T f| ∂(μ i : Measure StrongField) ≤ C)
    {κ : Type*} (s : Finset κ) (f : κ → 𝓢(Space, ℝ)) :
    ∃ C : ℝ, ∀ᶠ i in l,
      Integrable (fun T : StrongField => (∏ j ∈ s, T (f j)) ^ 2) (μ i : Measure StrongField) ∧
        ∫ T : StrongField, (∏ j ∈ s, T (f j)) ^ 2 ∂(μ i : Measure StrongField) ≤ C := by
  choose C hC using fun j => hE ((2 * s.card : ℝ) • f j)
  refine ⟨1 + ∑ j ∈ s, C j, ?_⟩
  filter_upwards [(Finset.eventually_all s).mpr fun j _ => hC j] with i hi
  have hsmul : ∀ (T : StrongField) j, T ((2 * s.card : ℝ) • f j) = 2 * s.card * T (f j) :=
    fun T j => by rw [map_smul, smul_eq_mul]
  simp only [hsmul] at hi
  have hb : Integrable (fun T : StrongField => 1 + ∑ j ∈ s, Real.exp |2 * s.card * T (f j)|)
      (μ i : Measure StrongField) :=
    (integrable_const 1).add (integrable_finsetSum s fun j hj => (hi j hj).1)
  have hc : Continuous fun T : StrongField => (∏ j ∈ s, T (f j)) ^ 2 :=
    (continuous_finsetProd s fun j _ => strong_continuous_apply (f j)).pow 2
  have hle : ∀ T : StrongField, (∏ j ∈ s, T (f j)) ^ 2
      ≤ 1 + ∑ j ∈ s, Real.exp |2 * s.card * T (f j)| := fun T => strong_prod_sq_le s fun j => T (f j)
  have hint : Integrable (fun T : StrongField => (∏ j ∈ s, T (f j)) ^ 2) (μ i : Measure StrongField) :=
    hb.mono' hc.measurable.aestronglyMeasurable (Eventually.of_forall fun T => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle T)
  refine ⟨hint, (integral_mono hint hb hle).trans ?_⟩
  rw [integral_add (integrable_const 1) (integrable_finsetSum s fun j hj => (hi j hj).1),
    integral_finsetSum s fun j hj => (hi j hj).1]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  linarith [Finset.sum_le_sum fun j hj => (hi j hj).2]

variable [l.NeBot]

/-- **Convergence from moments, for tight laws.**  Suppose that the late laws belong to a tight set,
that for every `f` the exponential moment `E exp |T f|` is bounded, and that all moments `E (T f)^n`
converge.  Then the laws converge for the strong topology, and all joint moments converge to those of the
limit law. -/
theorem strong_exists_limit_of_tight_moments {S : Set (ProbabilityMeasure StrongField)}
    (hS : ∀ ε : ℝ, 0 < ε → ∃ p : Seminorm ℝ 𝓢(Space, ℝ), Continuous p ∧
      ∀ Q ∈ S, 1 - ε ≤ (Q : Measure StrongField).real (strongPolar p))
    (hμ : ∀ᶠ i in l, μ i ∈ S)
    (hE : ∀ f : 𝓢(Space, ℝ), ∃ C : ℝ, ∀ᶠ i in l,
      Integrable (fun T : StrongField => Real.exp |T f|) (μ i : Measure StrongField) ∧
        ∫ T : StrongField, Real.exp |T f| ∂(μ i : Measure StrongField) ≤ C)
    {M : 𝓢(Space, ℝ) → ℕ → ℝ}
    (hM : ∀ f n, Tendsto (fun i => ∫ T : StrongField, T f ^ n ∂(μ i : Measure StrongField)) l
      (𝓝 (M f n))) :
    ∃ 𝒳 : ProbabilityMeasure StrongField, Tendsto μ l (𝓝 𝒳) ∧
      (∀ f n, ∫ T : StrongField, T f ^ n ∂(𝒳 : Measure StrongField) = M f n) ∧
      ∀ {κ : Type} (s : Finset κ) (f : κ → 𝓢(Space, ℝ)),
        Integrable (fun T : StrongField => ∏ j ∈ s, T (f j)) (𝒳 : Measure StrongField) ∧
        Tendsto (fun i => ∫ T : StrongField, ∏ j ∈ s, T (f j) ∂(μ i : Measure StrongField)) l
          (𝓝 (∫ T : StrongField, ∏ j ∈ s, T (f j) ∂(𝒳 : Measure StrongField))) := by
  have hφ : ∀ f, Tendsto (fun i => strongChar f (μ i)) l
      (𝓝 (∑' n : ℕ, Complex.I ^ n / n.factorial * ((M f n : ℝ) : ℂ))) := fun f => by
    obtain ⟨C, hC⟩ := hE ((2 : ℝ) • f)
    have h1 : Tendsto (fun i => ∑' n : ℕ, Complex.I ^ n / n.factorial *
        ((∫ T : StrongField, T f ^ n ∂(μ i : Measure StrongField) : ℝ) : ℂ)) l
        (𝓝 (∑' n : ℕ, Complex.I ^ n / n.factorial * ((M f n : ℝ) : ℂ))) := by
      refine tendsto_tsum_of_dominated_convergence (bound := fun n : ℕ => (1 / 2 : ℝ) ^ n * C)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right C) (fun n => ?_)
        (hC.mono fun i hi => (strong_char_eq_tsum (μ i) f hi).1)
      exact ((Complex.continuous_ofReal.tendsto _).comp (hM f n)).const_mul _
    exact h1.congr' (hC.mono fun i hi => (strong_char_eq_tsum (μ i) f hi).2.symm)
  obtain ⟨𝒳, h𝒳, -⟩ := strong_exists_limit_of_char hS hμ hφ
  have hjoint : ∀ {κ : Type} (s : Finset κ) (f : κ → 𝓢(Space, ℝ)),
      Integrable (fun T : StrongField => ∏ j ∈ s, T (f j)) (𝒳 : Measure StrongField) ∧
      Tendsto (fun i => ∫ T : StrongField, ∏ j ∈ s, T (f j) ∂(μ i : Measure StrongField)) l
        (𝓝 (∫ T : StrongField, ∏ j ∈ s, T (f j) ∂(𝒳 : Measure StrongField))) := fun s f => by
    obtain ⟨C, hC⟩ := strong_exists_sq_prod_le hE s f
    exact integrable_and_tendsto_of_sq_le h𝒳
      (continuous_finsetProd s fun j _ => strong_continuous_apply (f j)) hC
  refine ⟨𝒳, h𝒳, fun f n => ?_, hjoint⟩
  have h2 := (hjoint (Finset.range n) fun _ => f).2
  simp only [Finset.prod_const, Finset.card_range] at h2
  exact tendsto_nhds_unique h2 (hM f n)

omit [l.NeBot] in
/-- Exponential moments that are bounded on the unit ball of a seminorm give a bound of the second
moments by a multiple of this seminorm. -/
theorem strong_sq_moment_of_exp {p : Seminorm ℝ 𝓢(Space, ℝ)} {P : ProbabilityMeasure StrongField}
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f, p f ≤ 1 → Integrable (fun T : StrongField => Real.exp |T f|) (P : Measure StrongField) ∧
      ∫ T : StrongField, Real.exp |T f| ∂(P : Measure StrongField) ≤ C) (f : 𝓢(Space, ℝ)) :
    Integrable (fun T : StrongField => T f ^ 2) (P : Measure StrongField) ∧
      ∫ T : StrongField, T f ^ 2 ∂(P : Measure StrongField) ≤ (√(2 * C) * p f) ^ 2 := by
  have hsq : ∀ x : ℝ, x ^ 2 ≤ 2 * Real.exp |x| := fun x => by
    have h1 := Real.pow_div_factorial_le_exp (x := |x|) (abs_nonneg _) 2
    rw [sq_abs, Nat.factorial_two] at h1
    push_cast at h1
    linarith
  have key : ∀ a : ℝ, p f < a →
      Integrable (fun T : StrongField => T f ^ 2) (P : Measure StrongField) ∧
        ∫ T : StrongField, T f ^ 2 ∂(P : Measure StrongField) ≤ 2 * C * a ^ 2 := fun a ha => by
    have ha0 : 0 < a := (apply_nonneg p f).trans_lt ha
    have hpa : p (a⁻¹ • f) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_pos.mpr ha0).le, inv_mul_le_iff₀ ha0, mul_one]
      exact ha.le
    obtain ⟨h1, h2⟩ := h (a⁻¹ • f) hpa
    have hb : Integrable (fun T : StrongField => a ^ 2 * (2 * Real.exp |T (a⁻¹ • f)|))
        (P : Measure StrongField) := (h1.const_mul 2).const_mul _
    have hle : ∀ T : StrongField, T f ^ 2 ≤ a ^ 2 * (2 * Real.exp |T (a⁻¹ • f)|) := fun T => by
      have h3 : T f = a * T (a⁻¹ • f) := by
        rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ ha0.ne']
      conv_lhs => rw [h3, mul_pow]
      exact mul_le_mul_of_nonneg_left (hsq _) (sq_nonneg a)
    have hint : Integrable (fun T : StrongField => T f ^ 2) (P : Measure StrongField) :=
      hb.mono' ((strong_continuous_apply f).pow 2).measurable.aestronglyMeasurable
        (Eventually.of_forall fun T => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hle T)
    refine ⟨hint, (integral_mono hint hb hle).trans ?_⟩
    rw [integral_const_mul, integral_const_mul]
    nlinarith [sq_nonneg a]
  refine ⟨(key (p f + 1) (lt_add_one _)).1, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hlim : Tendsto (fun a : ℝ => 2 * C * a ^ 2) (𝓝[>] (p f)) (𝓝 (2 * C * p f ^ 2)) :=
    ((continuous_const.mul (continuous_pow 2)).tendsto (p f)).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun a ha => (key a ha).2)

/-- **Convergence from moments.**  Let `p` be a continuous seminorm such that the exponential moments
`E exp |T f|` of the late laws are bounded uniformly in all `f` with `p(f) ≤ a`, for every `a`.  If all
moments `E (T f)^n` converge, then the laws converge for the strong topology, and all joint moments
converge to those of the limit law. -/
theorem strong_exists_limit_of_moments (p : Seminorm ℝ 𝓢(Space, ℝ)) (hp : Continuous p)
    (hE : ∀ a : ℝ, ∃ C : ℝ, ∀ᶠ i in l, ∀ f : 𝓢(Space, ℝ), p f ≤ a →
      Integrable (fun T : StrongField => Real.exp |T f|) (μ i : Measure StrongField) ∧
        ∫ T : StrongField, Real.exp |T f| ∂(μ i : Measure StrongField) ≤ C)
    {M : 𝓢(Space, ℝ) → ℕ → ℝ}
    (hM : ∀ f n, Tendsto (fun i => ∫ T : StrongField, T f ^ n ∂(μ i : Measure StrongField)) l
      (𝓝 (M f n))) :
    ∃ 𝒳 : ProbabilityMeasure StrongField, Tendsto μ l (𝓝 𝒳) ∧
      (∀ f n, ∫ T : StrongField, T f ^ n ∂(𝒳 : Measure StrongField) = M f n) ∧
      ∀ {κ : Type} (s : Finset κ) (f : κ → 𝓢(Space, ℝ)),
        Integrable (fun T : StrongField => ∏ j ∈ s, T (f j)) (𝒳 : Measure StrongField) ∧
        Tendsto (fun i => ∫ T : StrongField, ∏ j ∈ s, T (f j) ∂(μ i : Measure StrongField)) l
          (𝓝 (∫ T : StrongField, ∏ j ∈ s, T (f j) ∂(𝒳 : Measure StrongField))) := by
  obtain ⟨C, hC⟩ := hE 1
  let c : NNReal := ⟨√(2 * |C|), Real.sqrt_nonneg _⟩
  have hc : Continuous (c • p) := continuous_const.mul hp
  refine strong_exists_limit_of_tight_moments (S := {P : ProbabilityMeasure StrongField |
      ∀ f, Integrable (fun T : StrongField => T f ^ 2) (P : Measure StrongField) ∧
        ∫ T : StrongField, T f ^ 2 ∂(P : Measure StrongField) ≤ (c • p) f ^ 2})
    (fun ε hε => strong_exists_polar_of_sq_moment (c • p) hc hε) (hC.mono fun i hi f => ?_)
    (fun f => ?_) hM
  · exact strong_sq_moment_of_exp (abs_nonneg C)
      (fun g hg => ⟨(hi g hg).1, (hi g hg).2.trans (le_abs_self C)⟩) f
  · obtain ⟨D, hD⟩ := hE (p f)
    exact ⟨D, hD.mono fun i hi => hi f le_rfl⟩

end Moments

end IsingMag
