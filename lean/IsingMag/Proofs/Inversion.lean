-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Proofs.StieltjesContinuity
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Stieltjes continuity by polynomial approximation

Weight by the kernel at one and use the compact coordinate `v = 1 / (1 + x)`.
Differences of resolvents give all moments, and continuous tests then recover
interval masses by approximation from both sides.
-/

open Filter Topology Set MeasureTheory
namespace IsingMag
namespace Stieltjes

noncomputable section

private def coord (y : ℝ) : ℝ := 1 / (1 + y)

private theorem coord_mem {y : ℝ} (hy : 0 ≤ y) : coord y ∈ Icc (0 : ℝ) 1 := by
  unfold coord
  exact ⟨by positivity, (div_le_self zero_le_one (le_add_of_nonneg_right hy))⟩

/-- Integrate against a density in a nonnegative coordinate `y`. -/
private structure Sample where
  μ : Measure ℝ
  y : ℝ → ℝ
  density : ℝ → ℝ

private def Sample.weight (s : Sample) (x : ℝ) : ℝ := s.density x / (1 + s.y x)

private structure Sample.Valid (s : Sample) : Prop where
  meas : Measurable s.y
  support : ∀ᵐ x ∂s.μ, 0 ≤ s.y x
  pos : ∀ᵐ x ∂s.μ, 0 ≤ s.weight x
  integ : Integrable s.weight s.μ

private def Sample.test (s : Sample) (g : ℝ → ℝ) : ℝ :=
  ∫ x, s.weight x * g (coord (s.y x)) ∂s.μ

variable {s : Sample}

private theorem Sample.Valid.integrable (hs : s.Valid) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun x => s.weight x * g (coord (s.y x))) s.μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc (0 : ℝ) 1))
  have hm : Measurable (fun x => coord (s.y x)) :=
    measurable_const.div (measurable_const.add hs.meas)
  refine hs.integ.mul_bdd (hg.measurable.comp hm).aestronglyMeasurable (c := C) ?_
  filter_upwards [hs.support] with x hx
  exact hC _ (coord_mem hx)

private theorem Sample.test_const (s : Sample) :
    s.test (fun _ => 1) = ∫ x, s.weight x ∂s.μ := by simp [test]

private theorem Sample.Valid.test_add (hs : s.Valid) {g h : ℝ → ℝ}
    (hg : Continuous g) (hh : Continuous h) :
    s.test (fun v => g v + h v) = s.test g + s.test h := by
  unfold Sample.test
  simp only [mul_add, integral_add (hs.integrable hg) (hs.integrable hh)]

private theorem Sample.test_mul (s : Sample) (c : ℝ) (g : ℝ → ℝ) :
    s.test (fun v => c * g v) = c * s.test g := by
  unfold test
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => mul_left_comm _ _ _)

private theorem Sample.Valid.dist_le (hs : s.Valid) {g h : ℝ → ℝ}
    (hg : Continuous g) (hh : Continuous h) {δ : ℝ}
    (hd : ∀ v ∈ Icc (0 : ℝ) 1, |g v - h v| ≤ δ) :
    dist (s.test g) (s.test h) ≤ s.test (fun _ => 1) * δ := by
  rw [Sample.test_const, dist_eq_norm, Sample.test, Sample.test,
    ← integral_sub (hs.integrable hg) (hs.integrable hh), ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hs.integ.mul_const δ) ?_
  filter_upwards [hs.support, hs.pos] with x hx hp
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg hp, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hd _ (coord_mem hx)) hp

private def Converges (S : ℝ → Sample) (T : Sample) (g : ℝ → ℝ) : Prop :=
  Tendsto (fun R => (S R).test g) atTop (𝓝 (T.test g))

variable {S : ℝ → Sample} {T : Sample}

/-- The mass bound lets us pass from a uniformly dense class to its closure. -/
private theorem converge_approx (hS : ∀ᶠ R in atTop, (S R).Valid) (hT : T.Valid)
    (hone : Converges S T (fun _ => 1)) {g : ℝ → ℝ} (hg : Continuous g)
    (hap : ∀ δ : ℝ, 0 < δ → ∃ h, Continuous h ∧ Converges S T h ∧
      ∀ v ∈ Icc (0 : ℝ) 1, |h v - g v| ≤ δ) : Converges S T g := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := |T.test (fun _ => 1)| + 1
  have hm : T.test (fun _ => 1) < M := lt_add_of_le_of_pos (le_abs_self _) one_pos
  have hM : 0 < M := by unfold M; positivity
  let δ := ε / 3 / M
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : M * δ = ε / 3 := mul_div_cancel₀ _ hM.ne'
  obtain ⟨h, hh, hconv, hap'⟩ := hap δ hd
  unfold Converges at hone hconv
  filter_upwards [hS, hone.eventually (gt_mem_nhds hm),
    Metric.tendsto_nhds.mp hconv (ε / 3) (by positivity)] with R hs hmR hdR
  have h₁ := (hs.dist_le hh hg hap').trans (mul_le_mul_of_nonneg_right hmR.le hd.le)
  have h₂ := (hT.dist_le hh hg hap').trans (mul_le_mul_of_nonneg_right hm.le hd.le)
  rw [hδ, dist_comm] at h₁
  rw [hδ] at h₂
  calc
    _ ≤ dist ((S R).test g) ((S R).test h) + dist ((S R).test h) (T.test g) :=
      dist_triangle _ _ _
    _ < ε := by linarith [dist_triangle ((S R).test h) (T.test h) (T.test g)]

/-- On the unit interval this is the monomial times the shifted resolvent.
The maximum gives a continuous extension to negative arguments. -/
private def kernel (n : ℕ) (u v : ℝ) : ℝ := v ^ n / (1 + u * max v 0)

private theorem kernel_continuous (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Continuous (kernel n u) := by
  unfold kernel
  refine Continuous.div (by fun_prop) (by fun_prop) ?_
  intro v
  have : 0 ≤ max v 0 := le_max_right _ _
  positivity

private theorem kernel_near (n : ℕ) {u v : ℝ} (hu : 0 < u) (hv : v ∈ Icc (0 : ℝ) 1) :
    |kernel n u v - v ^ n| ≤ u := by
  obtain ⟨hv₀, hv₁⟩ := hv
  unfold kernel
  rw [max_eq_left hv₀, abs_sub_comm,
    show v ^ n - v ^ n / (1 + u * v) = u * v ^ (n + 1) / (1 + u * v) by
      rw [pow_succ]
      field_simp
      ring, abs_of_nonneg (by positivity)]
  exact (div_le_self (by positivity) (le_add_of_nonneg_right (mul_nonneg hu.le hv₀))).trans
    (mul_le_of_le_one_right hu.le (pow_le_one₀ hv₀ hv₁))

private theorem Sample.Valid.next_kernel (hs : s.Valid) (n : ℕ) {u : ℝ} (hu : 0 < u) :
    s.test (kernel (n + 1) u) = (s.test (fun v => v ^ n) - s.test (kernel n u)) / u := by
  have hc : Continuous (fun v : ℝ => v ^ n) := by fun_prop
  unfold Sample.test
  rw [← integral_sub (hs.integrable hc) (hs.integrable (kernel_continuous n hu.le)),
    ← integral_div]
  apply integral_congr_ae
  filter_upwards [hs.support] with x hx
  have hv := (coord_mem hx).1
  unfold kernel
  rw [max_eq_left hv, pow_succ]
  field_simp
  ring

private theorem moments (hS : ∀ᶠ R in atTop, (S R).Valid) (hT : T.Valid)
    (hbase : ∀ u : ℝ, 0 ≤ u → Converges S T (kernel 0 u)) (n : ℕ) :
    Converges S T (fun v => v ^ n) ∧ ∀ u : ℝ, 0 < u → Converges S T (kernel n u) := by
  have hone : Converges S T (fun _ => 1) := by
    rw [show (fun _ : ℝ => (1 : ℝ)) = kernel 0 0 by ext; simp [kernel]]
    exact hbase 0 le_rfl
  induction n with
  | zero => exact ⟨by simpa only [pow_zero] using hone, fun u hu => hbase u hu.le⟩
  | succ n ih =>
    have hk (u : ℝ) (hu : 0 < u) : Converges S T (kernel (n + 1) u) := by
      have hpow := ih.1
      have hres := ih.2 u hu
      unfold Converges at hpow hres ⊢
      rw [hT.next_kernel n hu]
      refine ((hpow.sub hres).div_const u).congr' ?_
      filter_upwards [hS] with R hs
      exact (hs.next_kernel n hu).symm
    refine ⟨converge_approx hS hT hone (by fun_prop) ?_, hk⟩
    intro δ hδ
    exact ⟨kernel (n + 1) δ, kernel_continuous _ hδ.le, hk δ hδ,
      fun _ hv => kernel_near _ hδ hv⟩

private theorem polynomials (hS : ∀ᶠ R in atTop, (S R).Valid) (hT : T.Valid)
    (hbase : ∀ u : ℝ, 0 ≤ u → Converges S T (kernel 0 u)) (p : Polynomial ℝ) :
    Converges S T (fun v => p.eval v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    unfold Converges at hp hq ⊢
    simp only [Polynomial.eval_add, hT.test_add p.continuous q.continuous]
    refine (hp.add hq).congr' ?_
    filter_upwards [hS] with R hs
    exact (hs.test_add p.continuous q.continuous).symm
  | monomial n a =>
    have hn := (moments hS hT hbase n).1
    unfold Converges at hn ⊢
    simp only [Polynomial.eval_monomial, Sample.test_mul]
    exact hn.const_mul a

private theorem continuous_tests (hS : ∀ᶠ R in atTop, (S R).Valid) (hT : T.Valid)
    (hbase : ∀ u : ℝ, 0 ≤ u → Converges S T (kernel 0 u)) {g : ℝ → ℝ} (hg : Continuous g) :
    Converges S T g := by
  have hone := (moments hS hT hbase 0).1
  simp only [pow_zero] at hone
  apply converge_approx hS hT hone hg
  intro δ hδ
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg.continuousOn δ hδ
  exact ⟨_, p.continuous, polynomials hS hT hbase p, fun x hx => (hp x hx).le⟩

private theorem Sample.Valid.resolvent (hs : s.Valid) {u : ℝ} (hu : 0 ≤ u) :
    s.test (kernel 0 u) = ∫ x, s.density x / (1 + u + s.y x) ∂s.μ := by
  apply integral_congr_ae
  filter_upwards [hs.support] with x hx
  simp only [kernel, pow_zero, max_eq_left (coord_mem hx).1]
  unfold Sample.weight coord
  field_simp
  ring

private def scaled (μ : Measure ℝ) (a b : ℝ) : Sample :=
  ⟨μ, fun x => b * x, fun _ => a⟩

private def target (f : ℝ → ℝ) : Sample :=
  ⟨volume.restrict (Ioi 0), id, f⟩

private theorem scaled_valid {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (scaled μ a b).Valid := by
  have hs : ∀ᵐ x ∂μ, 0 ≤ b * x := hμ.mono fun _ hx => mul_nonneg hb.le hx
  refine ⟨measurable_const.mul measurable_id, hs, ?_, ?_⟩
  · filter_upwards [hs] with x hx
    change 0 ≤ a / (1 + b * x)
    positivity
  · change Integrable (fun x => a / (1 + b * x)) μ
    have hm : Measurable (fun x : ℝ => a / (1 + b * x)) :=
      measurable_const.div (measurable_const.add (measurable_const.mul measurable_id))
    refine (integrable_const a).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hs] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self ha.le (le_add_of_nonneg_right hx)

private theorem target_valid {f : ℝ → ℝ} (hpos : ∀ x, 0 < x → 0 ≤ f x)
    (hint : IntegrableOn (fun x => f x / (1 + x)) (Ioi 0)) :
    (target f).Valid := by
  refine ⟨measurable_id, ?_, ?_, hint⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (le_of_lt hx)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact div_nonneg (hpos x hx) (add_nonneg zero_le_one (le_of_lt hx))

private theorem kernel_convergence {μ : Measure ℝ} {a b f : ℝ → ℝ}
    (hS : ∀ᶠ R in atTop, (scaled μ (a R) (b R)).Valid) (hT : (target f).Valid)
    (hlim : ∀ z : ℝ, 0 < z →
      Tendsto (fun R => a R * ∫ x, 1 / (z + b R * x) ∂μ)
        atTop (𝓝 (∫ x in Ioi (0 : ℝ), f x / (z + x)))) (u : ℝ) (hu : 0 ≤ u) :
    Converges (fun R => scaled μ (a R) (b R)) (target f) (kernel 0 u) := by
  unfold Converges
  rw [hT.resolvent hu]
  refine (hlim (1 + u) (by positivity)).congr' ?_
  filter_upwards [hS] with R hs
  rw [hs.resolvent hu, ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun x => mul_one_div _ _

private def clip (r : ℝ) : ℝ := max 0 (min 1 r)

private theorem clip_mem (r : ℝ) : clip r ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem clip_zero {r : ℝ} (hr : r ≤ 0) : clip r = 0 :=
  max_eq_left ((min_le_right _ _).trans hr)

private theorem clip_one {r : ℝ} (hr : 1 ≤ r) : clip r = 1 := by
  rw [clip, min_eq_left hr, max_eq_right zero_le_one]

/-- With offsets zero and one the two ramps bracket the closed interval.
The denominator undoes the weight on that interval and stays positive outside. -/
private def ramp (t n k v : ℝ) : ℝ :=
  clip (n * (v - coord t) + k) / max v (coord t)

private theorem coord_pos {t : ℝ} (ht : 0 < t) : 0 < coord t := by
  unfold coord
  positivity

private theorem ramp_continuous {t : ℝ} (ht : 0 < t) (n k : ℝ) :
    Continuous (ramp t n k) := by
  unfold ramp clip
  refine Continuous.div (by fun_prop) (by fun_prop) ?_
  exact fun v => (lt_max_of_lt_right (coord_pos ht)).ne'

private theorem ramp_bounds {t : ℝ} (ht : 0 < t) (n k v : ℝ) :
    ramp t n k v ∈ Icc (0 : ℝ) (1 / coord t) := by
  have h := coord_pos ht
  have hm : 0 < max v (coord t) := lt_max_of_lt_right h
  unfold ramp
  exact ⟨div_nonneg (clip_mem _).1 hm.le,
    div_le_div₀ zero_le_one (clip_mem _).2 h (le_max_right _ _)⟩

private theorem coord_le {t y : ℝ} (hy : 0 ≤ y) (hyt : y ≤ t) : coord t ≤ coord y :=
  one_div_le_one_div_of_le (by linarith) (add_le_add_right hyt 1)

private theorem coord_lt {t y : ℝ} (ht : 0 < t) (hty : t < y) : coord y < coord t :=
  one_div_lt_one_div_of_lt (by linarith) (add_lt_add_right hty 1)

private theorem ramp_inside {t y : ℝ} (hy : 0 ≤ y) (hyt : y ≤ t) (d n k : ℝ) :
    d / (1 + y) * ramp t n k (coord y) = d * clip (n * (coord y - coord t) + k) := by
  rw [ramp, max_eq_left (coord_le hy hyt)]
  unfold coord
  field_simp

private theorem ramp_bracket {a b t n x : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hn : 0 ≤ n) (hx : 0 ≤ x) :
    a / (1 + b * x) * ramp t n 0 (coord (b * x)) ≤
      (Icc 0 (t / b)).indicator (fun _ => a) x ∧
    (Icc 0 (t / b)).indicator (fun _ => a) x ≤
      a / (1 + b * x) * ramp t n 1 (coord (b * x)) := by
  have hy := mul_nonneg hb.le hx
  by_cases h : x ≤ t / b
  · have hyt : b * x ≤ t := (le_div_iff₀' hb).mp h
    rw [indicator_of_mem (show x ∈ Icc 0 (t / b) from ⟨hx, h⟩),
      ramp_inside hy hyt, ramp_inside hy hyt,
      clip_one (le_add_of_nonneg_left (mul_nonneg hn (sub_nonneg.mpr (coord_le hy hyt)))),
      mul_one]
    exact ⟨mul_le_of_le_one_right ha.le (clip_mem _).2, le_rfl⟩
  · have hty : t < b * x := (div_lt_iff₀' hb).mp (lt_of_not_ge h)
    rw [indicator_of_notMem (show x ∉ Icc 0 (t / b) from fun hx' => h hx'.2)]
    constructor
    · rw [ramp, add_zero, clip_zero (mul_nonpos_of_nonneg_of_nonpos hn
        (sub_nonpos.mpr (coord_lt ht hty).le)), zero_div, mul_zero]
    · exact mul_nonneg (by positivity) (ramp_bounds ht _ _ _).1

private theorem scaled_bracket {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) {a b t n : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hn : 0 ≤ n) :
    (scaled μ a b).test (ramp t n 0) ≤ a * μ.real (Icc 0 (t / b)) ∧
    a * μ.real (Icc 0 (t / b)) ≤ (scaled μ a b).test (ramp t n 1) := by
  have hs := scaled_valid hμ ha hb
  have hi := (integrable_const (μ := μ) a).indicator (measurableSet_Icc (a := 0) (b := t / b))
  have h := hμ.mono fun _ hx => ramp_bracket ha hb ht hn hx
  rw [mul_comm a, ← smul_eq_mul, ← integral_indicator_const a measurableSet_Icc]
  exact ⟨integral_mono_ae (hs.integrable (ramp_continuous ht n 0)) hi (h.mono fun _ hx => hx.1),
    integral_mono_ae hi (hs.integrable (ramp_continuous ht n 1)) (h.mono fun _ hx => hx.2)⟩

private theorem ramp_pointwise {t x : ℝ} (ht : 0 < t) (hx : 0 < x) (hne : x ≠ t)
    (f : ℝ → ℝ) (k : ℝ) :
    Tendsto (fun n => f x / (1 + x) * ramp t n k (coord x)) atTop
      (𝓝 ((Iic t).indicator f x)) := by
  have hn : Tendsto (fun n : ℝ => n) atTop atTop := tendsto_id
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne hne with h | h
  · have hv := sub_pos.mpr (coord_lt hx h)
    filter_upwards [(hn.atTop_mul_const hv).eventually (eventually_ge_atTop (1 - k))] with n hn'
    rw [indicator_of_mem (mem_Iic.mpr h.le), ramp_inside hx.le h.le,
      clip_one (sub_le_iff_le_add.mp hn'), mul_one]
  · have hv := sub_pos.mpr (coord_lt ht h)
    filter_upwards [(hn.atTop_mul_const hv).eventually (eventually_ge_atTop k)] with n hn'
    have hzero : n * (coord x - coord t) + k ≤ 0 := by linarith
    have hout : x ∉ Iic t := not_le.mpr h
    rw [indicator_of_notMem hout, ramp, clip_zero hzero, zero_div, mul_zero]

/-- The two offsets can differ at `t`, a null set for the limiting density. -/
private theorem target_ramp {f : ℝ → ℝ} (hT : (target f).Valid)
    {t : ℝ} (ht : 0 < t) (k : ℝ) :
    Tendsto (fun n => (target f).test (ramp t n k)) atTop (𝓝 (∫ x in Ioc (0 : ℝ) t, f x)) := by
  rw [← Ioi_inter_Iic, ← setIntegral_indicator measurableSet_Iic]
  unfold Sample.test
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => (target f).weight x * (1 / coord t)) ?_ ?_
    (hT.integ.mul_const _) ?_
  · exact .of_forall fun n => (hT.integrable (ramp_continuous ht n k)).aestronglyMeasurable
  · refine .of_forall fun n => ?_
    filter_upwards [hT.pos] with x hx
    have h := ramp_bounds ht n k (coord ((target f).y x))
    rw [norm_mul, Real.norm_of_nonneg hx, Real.norm_of_nonneg h.1]
    exact mul_le_mul_of_nonneg_left h.2 hx
  · have hne : ∀ᵐ x : ℝ, x ≠ t := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hne] with x hx hx'
    exact ramp_pointwise ht hx hx' f k

end
end Stieltjes

open Stieltjes

/-- Section 7.3, continuity of the Stieltjes transform in the form used
by the counting proof. This discharges the analysis input in thm_1_3_zeros. -/
public theorem sec7_3_stieltjes_continuity_proof : StieltjesContinuity := by
  intro μ _ a b f hμ hab _ hpos hint hlim t ht
  have hS : ∀ᶠ R in atTop, (scaled μ (a R) (b R)).Valid :=
    hab.mono fun _ h => scaled_valid hμ h.1 h.2
  have hT := target_valid hpos (hint 1 one_pos)
  have tests (n k : ℝ) :
      Tendsto (fun R => (scaled μ (a R) (b R)).test (ramp t n k)) atTop
        (𝓝 ((target f).test (ramp t n k))) :=
    continuous_tests hS hT (kernel_convergence hS hT hlim) (ramp_continuous ht n k)
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨n, hn, hcn⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      ((target_ramp hT ht 0).eventually (lt_mem_nhds hc))).exists
    filter_upwards [hab, (tests n 0).eventually (lt_mem_nhds hcn)] with R hR h
    exact h.trans_le (scaled_bracket hμ hR.1 hR.2 ht hn).1
  · intro c hc
    obtain ⟨n, hn, hnc⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      ((target_ramp hT ht 1).eventually (gt_mem_nhds hc))).exists
    filter_upwards [hab, (tests n 1).eventually (gt_mem_nhds hnc)] with R hR h
    exact (scaled_bracket hμ hR.1 hR.2 ht hn).2.trans_lt h

end IsingMag

