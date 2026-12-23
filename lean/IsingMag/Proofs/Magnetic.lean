-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Objects
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Passage between magnetic and lattice scales, and the real equation of state. -/

open Filter Topology Set MeasureTheory Real

namespace IsingMag

/-! ### The scale retains its slowly varying factor -/

/-- On an exponential grid the successive differences of the logarithms
converge. Their Cesàro averages give the logarithmic growth on that grid. -/
private theorem grid_growth {s : ℝ → ℝ} {y : ℝ}
    (hp : ∀ R, 1 ≤ R → 0 < s R)
    (hrv : ∀ a, 0 < a → Tendsto (fun R => s (a * R) / s R) atTop (𝓝 (a ^ y))) :
    Tendsto (fun n : ℕ => log (s (exp n)) / n) atTop (𝓝 y) := by
  let L := fun n : ℕ => log (s (exp n))
  have hrv' := hrv (exp 1) (exp_pos 1)
  rw [exp_one_rpow] at hrv'
  have hd : Tendsto (fun n : ℕ => L (n + 1) - L n) atTop (𝓝 y) := by
    have h := (hrv'.log (exp_pos y).ne').comp
      (tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [log_exp] at h
    apply h.congr'
    filter_upwards with n
    have he (u : ℝ) (hu : 0 ≤ u) : 0 < s (exp u) := hp _ (one_le_exp_iff.mpr hu)
    simp only [Function.comp_apply, L, Nat.cast_add, Nat.cast_one]
    rw [← exp_add, add_comm (1 : ℝ), log_div (he _ (by positivity)).ne' (he _ (by positivity)).ne']
  have hc := hd.cesaro
  simp_rw [Finset.sum_range_sub] at hc
  have h0 : Tendsto (fun n : ℕ => L 0 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [← add_zero y]
  apply (hc.add h0).congr'
  filter_upwards with n
  change (n : ℝ)⁻¹ * (L n - L 0) + L 0 / n = L n / n
  ring

/-- Interpolate between consecutive grid points using monotonicity. -/
private theorem scale_growth {s : ℝ → ℝ} {y : ℝ}
    (hp : ∀ R, 1 ≤ R → 0 < s R) (hs : StrictMonoOn s (Ici 1))
    (hrv : ∀ a, 0 < a → Tendsto (fun R => s (a * R) / s R) atTop (𝓝 (a ^ y))) :
    Tendsto (fun R => log (s R) / log R) atTop (𝓝 y) := by
  let N := fun R => ⌊log R⌋₊
  have hn : Tendsto N atTop atTop := tendsto_nat_floor_atTop.comp tendsto_log_atTop
  have hr : Tendsto (fun R => (N R : ℝ) / log R) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp tendsto_log_atTop
  have hr' : Tendsto (fun R => ((N R + 1 : ℕ) : ℝ) / log R) atTop (𝓝 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using
      hr.add (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop tendsto_log_atTop)
  have haux (n : ℝ → ℕ) (ht : Tendsto n atTop atTop)
      (h : Tendsto (fun R => (n R : ℝ) / log R) atTop (𝓝 1)) :
      Tendsto (fun R => log (s (exp (n R))) / log R) atTop (𝓝 y) := by
    have hprod := ((grid_growth hp hrv).comp ht).mul h
    rw [mul_one] at hprod
    apply hprod.congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with R hR
    simp only [Function.comp_apply]
    exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hR.ne')
  refine (haux N hn hr).squeeze' (haux _ ((tendsto_add_atTop_nat 1).comp hn) hr') ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have he : 1 ≤ exp (N R) := one_le_exp_iff.mpr (by positivity)
    apply div_le_div_of_nonneg_right _ (log_nonneg hR)
    apply log_le_log (hp _ he)
    apply hs.monotoneOn he hR
    exact (le_log_iff_exp_le (by linarith : 0 < R)).mp (Nat.floor_le (log_nonneg hR))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    apply div_le_div_of_nonneg_right _ (log_nonneg hR)
    apply log_le_log (hp _ hR)
    have hle : R ≤ exp ((N R + 1 : ℕ) : ℝ) := by
      rw [← log_le_iff_le_exp (by linarith : 0 < R), Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one (log R)).le
    exact hs.monotoneOn hR (hR.trans hle) hle

/-- Transfer a limit along the magnetic scale to the full punctured right
neighborhood. For each tail of scales, continuity supplies every small field. -/
public theorem from_scale {s : ℝ → ℝ} {y : ℝ} (hy : 0 < y)
    (hp : ∀ R, 1 ≤ R → 0 < s R) (hc : ContinuousOn s (Ici 1)) (hs : StrictMonoOn s (Ici 1))
    (hrv : ∀ a, 0 < a → Tendsto (fun R => s (a * R) / s R) atTop (𝓝 (a ^ y)))
    {F : ℝ → ℝ} {b : ℝ} (h : Tendsto (fun R => F (1 / s R)) atTop (𝓝 b)) :
    Tendsto F (𝓝[>] 0) (𝓝 b) := by
  have hg := scale_growth hp hs hrv
  have htop : Tendsto s atTop atTop := by
    refine tendsto_atTop_mono' _ ?_
      (tendsto_exp_atTop.comp (tendsto_log_atTop.const_mul_atTop (half_pos hy)))
    filter_upwards [eventually_gt_atTop (1 : ℝ), hg.eventually_const_lt (half_lt_self hy)]
      with R hR hlog
    exact (le_log_iff_exp_le (hp _ hR.le)).mp ((lt_div_iff₀ (log_pos hR)).mp hlog).le
  apply tendsto_def.mpr
  intro U hU
  obtain ⟨A, hA⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℝ)).and (h.eventually hU))
  have hA1 := (hA A le_rfl).1
  filter_upwards [(tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually (eventually_ge_atTop (s A))]
    with x hx
  obtain ⟨B, hAB, hB⟩ := ((eventually_ge_atTop A).and (htop.eventually (eventually_ge_atTop x⁻¹))).exists
  obtain ⟨R, hR, he⟩ := intermediate_value_Icc hAB
    (hc.mono (fun _ hz => hA1.trans hz.1)) (show x⁻¹ ∈ Icc (s A) (s B) from ⟨hx, hB⟩)
  have hu : F (1 / s R) ∈ U := (hA R hR.1).2
  change F x ∈ U
  simpa only [he, one_div, inv_inv] using hu

/-! ### Derivatives on the scale -/

/-- For a scalar dilation the derivative identity holds even when the
function has no assumed regularity away from the evaluation point. -/
private theorem dilate_deriv (m : ℝ → ℝ) (c : ℝ) (j : ℕ) :
    iteratedDeriv j (fun x => m (c * x)) = fun x => c ^ j * iteratedDeriv j m (c * x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, pow_succ,
      iteratedDeriv_succ, mul_assoc]

private theorem power_deriv (p : ℝ) (j : ℕ) (t : ℝ) (ht : 0 < t) :
    iteratedDeriv j (fun x => x ^ p) t =
      (∏ i ∈ Finset.range j, (p - i)) * t ^ (p - j) := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    have he : iteratedDeriv j (fun x => x ^ p) =ᶠ[𝓝 t]
        fun x => (∏ i ∈ Finset.range j, (p - i)) * x ^ (p - j) := by
      filter_upwards [lt_mem_nhds ht] with x hx
      exact ih x hx
    rw [iteratedDeriv_succ, he.deriv_eq, deriv_const_mul_field,
      (Real.hasDerivAt_rpow_const (p := p - j) (Or.inl ht.ne')).deriv,
      Finset.prod_range_succ, Nat.cast_succ, ← sub_sub, mul_assoc]

/-- Read off the limiting derivative ratios at scaled parameter one. -/
public theorem sec7_3_derivatives_proof (Δ : ℝ) (_hΔ0 : 0 < Δ) (hΔ3 : Δ < 3) (s : ℝ → ℝ)
    (hs_pos : ∀ R, 1 ≤ R → 0 < s R) (hs_cont : ContinuousOn s (Ici 1))
    (hs_mono : StrictMonoOn s (Ici 1))
    (hs_rv : ∀ a, 0 < a → Tendsto (fun R => s (a * R) / s R) atTop (𝓝 (a ^ yh Δ)))
    (m : ℝ → ℝ) (M : ℝ) (hM : 0 < M)
    (hderiv : ∀ j : ℕ, ∀ t, 0 < t →
      Tendsto (fun R => iteratedDeriv j (fun τ => bScale s R * m (τ / s R)) t) atTop
        (𝓝 (iteratedDeriv j (fun τ => M * τ ^ pExp Δ) t))) :
    ∀ j : ℕ, 1 ≤ j → Tendsto (fun h => h ^ j * iteratedDeriv j m h / m h) (𝓝[>] 0)
      (𝓝 (∏ i ∈ Finset.range j, (pExp Δ - i))) := by
  intro j _
  have hzero : Tendsto (fun R => bScale s R * m (1 / s R)) atTop (𝓝 M) := by
    simpa only [iteratedDeriv_zero, one_rpow, mul_one] using hderiv 0 1 one_pos
  have hj := hderiv j 1 one_pos
  simp only [iteratedDeriv_const_mul_field, power_deriv _ _ _ one_pos,
    one_rpow, mul_one] at hj
  have h := hj.div hzero hM.ne'
  rw [mul_div_cancel_left₀ _ hM.ne'] at h
  apply from_scale (show 0 < yh Δ from sub_pos.mpr hΔ3) hs_pos hs_cont hs_mono hs_rv
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hb : 0 < bScale s R := div_pos (pow_pos (zero_lt_one.trans_le hR) _) (hs_pos R hR)
  have he : (fun x => m (x / s R)) = fun x => m ((1 / s R) * x) := by
    funext x
    rw [one_div, inv_mul_eq_div]
  simp only [Pi.div_apply, he, dilate_deriv, mul_one, mul_div_mul_left _ _ hb.ne']

/-! ### Magnetization -/

/-- Recover the value at each positive parameter along a moving argument,
by rescaling the lattice by a fixed factor. -/
private theorem rescaled_parameters {Δ M : ℝ} {s m : ℝ → ℝ} (hy : 0 < yh Δ)
    (hp : ∀ R, 1 ≤ R → 0 < s R)
    (hrv : ∀ a, 0 < a → Tendsto (fun R => s (a * R) / s R) atTop (𝓝 (a ^ yh Δ)))
    (hl : Tendsto (fun R => bScale s R * m (1 / s R)) atTop (𝓝 M))
    (u : ℝ) (hu : 0 < u) :
    ∃ v : ℝ → ℝ, Tendsto v atTop (𝓝 u) ∧
      Tendsto (fun R => bScale s R * m (v R / s R)) atTop (𝓝 (M * u ^ pExp Δ)) := by
  let a := u ^ (-1 / yh Δ)
  have ha : 0 < a := rpow_pos_of_pos hu _
  have ha₁ : a ^ yh Δ = u⁻¹ := by
    dsimp [a]
    rw [← rpow_mul hu.le, div_mul_cancel₀ _ hy.ne', rpow_neg_one]
  have ha₂ : a ^ yh Δ / a ^ 3 = u ^ pExp Δ := by
    rw [← Real.rpow_natCast a 3, ← rpow_sub ha]
    unfold a
    rw [← rpow_mul hu.le]
    congr 1
    norm_num [pExp, yh]
    ring
  have ht := tendsto_id.const_mul_atTop ha
  refine ⟨fun R => (s (a * R) / s R)⁻¹, ?_, ?_⟩
  · have h := (hrv a ha).inv₀ (rpow_pos_of_pos ha _).ne'
    rwa [ha₁, inv_inv] at h
  · have h := (hl.comp ht).mul ((hrv a ha).div_const (a ^ 3))
    rw [ha₂] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ), ht.eventually (eventually_ge_atTop 1)]
      with R hR hR'
    have hs := hp R hR
    have hs' := hp (a * R) hR'
    simp only [Function.comp_apply, id_eq, bScale, inv_div, div_right_comm _ (s (a * R)) (s R),
      div_self hs.ne']
    field_simp

/-- For monotone functions it suffices to recover each value along a moving
argument. Approach the test point from below and from above. -/
private theorem squeeze_parameters {F : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hmono : ∀ᶠ R in atTop, MonotoneOn (F R) (Ioi 0))
    (hrec : ∀ u, 0 < u → ∃ v : ℝ → ℝ, Tendsto v atTop (𝓝 u) ∧
      Tendsto (fun R => F R (v R)) atTop (𝓝 (g u)))
    {t : ℝ} (ht : 0 < t) (hg : ContinuousAt g t)
    {ι : Type} {l : Filter ι} {r w : ι → ℝ} (hr : Tendsto r l atTop) (hw : Tendsto w l (𝓝 t)) :
    Tendsto (fun i => F (r i) (w i)) l (𝓝 (g t)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have h : ∀ᶠ u in 𝓝[<] t, 0 < u ∧ b < g u ∧ u < t := by
      filter_upwards [(lt_mem_nhds ht).filter_mono nhdsWithin_le_nhds,
        (hg.tendsto.eventually_const_lt hb).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with u hu hbu hut
      exact ⟨hu, hbu, hut⟩
    obtain ⟨u, hu, hbu, hut⟩ := h.exists
    obtain ⟨v, hv, hfv⟩ := hrec u hu
    filter_upwards [hr.eventually hmono, (hfv.comp hr).eventually_const_lt hbu,
      (hv.comp hr).eventually_const_lt hu, (hv.comp hr).eventually_lt hw hut,
      hw.eventually_const_lt ht] with i hi hi' hv0 hvw hw0
    exact hi'.trans_le (hi hv0 hw0 hvw.le)
  · intro b hb
    have h : ∀ᶠ u in 𝓝[>] t, g u < b ∧ t < u := by
      filter_upwards [(hg.tendsto.eventually_lt_const hb).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with u hub htu
      exact ⟨hub, htu⟩
    obtain ⟨u, hub, htu⟩ := h.exists
    obtain ⟨v, hv, hfv⟩ := hrec u (ht.trans htu)
    filter_upwards [hr.eventually hmono, (hfv.comp hr).eventually_lt_const hub,
      (hv.comp hr).eventually_const_lt (ht.trans htu), hw.eventually_lt (hv.comp hr) htu,
      hw.eventually_const_lt ht] with i hi hi' hv0 hwv hw0
    exact (hi hw0 hv0 hwv.le).trans_lt hi'

private theorem magnetic_mono {s m : ℝ → ℝ}
    (hs_pos : ∀ R, 1 ≤ R → 0 < s R) (hm_mono : MonotoneOn m (Ici 0))
    {R : ℝ} (hR : 1 ≤ R) :
    MonotoneOn (fun t => bScale s R * m (t / s R)) (Ici 0) := by
  have hs := hs_pos R hR
  have hb : 0 < bScale s R := div_pos (pow_pos (zero_lt_one.trans_le hR) _) hs
  intro x hx y hy hxy
  exact mul_le_mul_of_nonneg_left (hm_mono (div_nonneg hx hs.le)
    (div_nonneg hy hs.le) (div_le_div_of_nonneg_right hxy hs.le)) hb.le

/-- The full equation of state for the magnetization, including locally
uniform convergence and the limit at arbitrary small positive fields. -/
public theorem thm_1_3_magnetization_proof (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ3 : Δ < 3) (s : ℝ → ℝ)
    (hs_pos : ∀ R, 1 ≤ R → 0 < s R) (hs_cont : ContinuousOn s (Ici 1))
    (hs_mono : StrictMonoOn s (Ici 1))
    (hs_rv : ∀ a, 0 < a → Tendsto (fun R => s (a * R) / s R) atTop (𝓝 (a ^ yh Δ)))
    (m : ℝ → ℝ) (hm_mono : MonotoneOn m (Ici 0)) (_hm0 : 0 ≤ m 0) (M : ℝ) (hM : 0 < M)
    (hM_lim : Tendsto (fun R => bScale s R * m (1 / s R)) atTop (𝓝 M)) :
    (∀ t, 0 < t → Tendsto (fun R => bScale s R * m (t / s R)) atTop (𝓝 (M * t ^ pExp Δ))) ∧
      TendstoLocallyUniformlyOn (fun R t => bScale s R * m (t / s R)) (fun t => M * t ^ pExp Δ)
        atTop (Ioi 0) ∧
      ∀ t, 0 < t → Tendsto (fun h => m (t * h) / m h) (𝓝[>] 0) (𝓝 (t ^ pExp Δ)) := by
  let F := fun R t => bScale s R * m (t / s R)
  let g := fun t : ℝ => M * t ^ pExp Δ
  have hy : 0 < yh Δ := sub_pos.mpr hΔ3
  have hp : 0 < pExp Δ := div_pos hΔ0 hy
  have hg (t : ℝ) : ContinuousAt g t :=
    continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr hp.le))
  have hmono : ∀ᶠ R in atTop, MonotoneOn (F R) (Ioi 0) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact (magnetic_mono hs_pos hm_mono hR).mono Ioi_subset_Ici_self
  have hrec := rescaled_parameters hy hs_pos hs_rv hM_lim
  have hpt (t : ℝ) (ht : 0 < t) : Tendsto (fun R => F R t) atTop (𝓝 (g t)) :=
    squeeze_parameters hmono hrec ht (hg t) tendsto_id tendsto_const_nhds
  refine ⟨hpt, isOpen_Ioi.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr ?_, ?_⟩
  · intro t ht
    exact (((hg t).tendsto.comp tendsto_snd).prodMk_nhds
      (squeeze_parameters hmono hrec ht (hg t) tendsto_fst tendsto_snd)).mono_right
      (nhds_le_uniformity _)
  · intro t ht
    apply from_scale hy hs_pos hs_cont hs_mono hs_rv
    have h := (hpt t ht).div hM_lim hM.ne'
    unfold g at h
    rw [mul_div_cancel_left₀ _ hM.ne'] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hb : 0 < bScale s R := div_pos (pow_pos (zero_lt_one.trans_le hR) _) (hs_pos R hR)
    simp only [Pi.div_apply, F, mul_div_mul_left _ _ hb.ne', mul_one_div]

/-! ### Pressure -/

/-- Right continuity of pressure suffices at the lower endpoint. -/
private theorem pressure_integral {m P : ℝ → ℝ}
    (hm_mono : MonotoneOn m (Ici 0)) (hP : ∀ h, 0 < h → HasDerivAt P (m h) h)
    (hP0 : ContinuousWithinAt P (Ici 0) 0) {s : ℝ → ℝ} {R t : ℝ} (ht : 0 < t)
    (hs : 0 < s R) :
    (∫ x in Ioc 0 t, bScale s R * m (x / s R)) = R ^ 3 * (P (t / s R) - P 0) := by
  have hts := div_pos ht hs
  have hcont : ContinuousOn P (Icc 0 (t / s R)) := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · subst x
      exact hP0.mono Icc_subset_Ici_self
    · exact (hP x h).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable m volume 0 (t / s R) := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le hts.le]
    exact hm_mono.mono Icc_subset_Ici_self
  rw [← intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div m hs.ne', zero_div,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hts.le hcont
      (fun x hx => hP x hx.1) hint, smul_eq_mul, bScale, ← mul_assoc,
    div_mul_cancel₀ _ hs.ne']

/-- Integrate the pointwise equation of state. Positivity and monotonicity
give a single integrable bound on each interval from its upper endpoint. -/
public theorem thm_1_3_pressure_proof (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ3 : Δ < 3) (s : ℝ → ℝ)
    (hs_pos : ∀ R, 1 ≤ R → 0 < s R) (hs_cont : ContinuousOn s (Ici 1))
    (hs_mono : StrictMonoOn s (Ici 1))
    (hs_rv : ∀ a, 0 < a → Tendsto (fun R => s (a * R) / s R) atTop (𝓝 (a ^ yh Δ)))
    (m : ℝ → ℝ) (hm_mono : MonotoneOn m (Ici 0)) (hm0 : 0 ≤ m 0) (M : ℝ) (hM : 0 < M)
    (hM_lim : Tendsto (fun R => bScale s R * m (1 / s R)) atTop (𝓝 M)) (P : ℝ → ℝ)
    (hP : ∀ h, 0 < h → HasDerivAt P (m h) h) (hP0 : ContinuousWithinAt P (Ici 0) 0) :
    ∀ t, 0 < t → Tendsto (fun R => R ^ 3 * (P (t / s R) - P 0)) atTop
      (𝓝 (M / (1 + pExp Δ) * t ^ (1 + pExp Δ))) := by
  intro t ht
  let F := fun R x => bScale s R * m (x / s R)
  let g := fun x : ℝ => M * x ^ pExp Δ
  have hp : 0 < pExp Δ := div_pos hΔ0 (sub_pos.mpr hΔ3)
  have hpt := (thm_1_3_magnetization_proof Δ hΔ0 hΔ3 s hs_pos hs_cont hs_mono hs_rv m
    hm_mono hm0 M hM hM_lim).1
  have hlim : Tendsto (fun R => ∫ x in Ioc 0 t, F R x) atTop (𝓝 (∫ x in Ioc 0 t, g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => g t + 1) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hi : IntervalIntegrable (F R) volume 0 t := by
        apply MonotoneOn.intervalIntegrable
        rw [uIcc_of_le ht.le]
        exact (magnetic_mono hs_pos hm_mono hR).mono Icc_subset_Ici_self
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hi).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ),
        (hpt t ht).eventually_lt_const (lt_add_one (g t))] with R hR hbound
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hmono : MonotoneOn (F R) (Ici 0) := magnetic_mono hs_pos hm_mono hR
      have hzero : 0 ≤ F R 0 := by
        have hb : 0 < bScale s R := div_pos (pow_pos (zero_lt_one.trans_le hR) _) (hs_pos R hR)
        simpa only [F, zero_div] using mul_nonneg hb.le hm0
      rw [Real.norm_of_nonneg (hzero.trans (hmono le_rfl hx.1.le hx.1.le))]
      exact (hmono hx.1.le ht.le hx.2).trans hbound.le
    · exact integrableOn_const (measure_Ioc_lt_top.ne)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hpt x hx.1
  have hval : (∫ x in Ioc 0 t, g x) = M / (1 + pExp Δ) * t ^ (1 + pExp Δ) := by
    dsimp [g]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le ht.le,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by positivity : pExp Δ + 1 ≠ 0),
      add_comm (pExp Δ) 1]
    ring
  rw [hval] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  exact pressure_integral hm_mono hP hP0 ht (hs_pos R hR)

end IsingMag
