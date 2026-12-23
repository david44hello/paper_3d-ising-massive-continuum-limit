-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Proofs.Magnetic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Locally uniform convergence of the equation of state with all derivatives

On a smaller disk a Cauchy estimate gives equicontinuity. Compactness for
pointwise convergence and the identity theorem then give locally uniform
convergence from the real values. No complex limit is prescribed.
-/

open Filter Topology Set Metric

namespace IsingMag

/-- A uniform bound in the larger disk gives a common Lipschitz estimate
in the smaller disk. -/
private theorem inner_disk_bound {f : ℂ → ℂ} {c : ℂ} {r B : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (ball c (2 * r)))
    (hb : ∀ z ∈ ball c (2 * r), ‖f z‖ ≤ B) :
    ∀ x ∈ ball c r, ∀ y ∈ ball c r, dist (f x) (f y) ≤ B / r * dist x y := by
  have hs : ball c r ⊆ ball c (2 * r) := ball_subset_ball (by linarith)
  have hder (z : ℂ) (hz : z ∈ ball c r) : ‖deriv f z‖ ≤ B / r := by
    have hcl : closedBall z r ⊆ ball c (2 * r) :=
      closedBall_subset_ball' (by linarith only [mem_ball.mp hz])
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      (hd.diffContOnCl_ball hcl) (fun w hw => hb w (hcl (sphere_subset_closedBall hw)))
  intro x hx y hy
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_ball c r).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => hd.differentiableAt (isOpen_ball.mem_nhds (hs hz))) hder hy hx

/-- Under a common Lipschitz bound, pointwise cluster limits are locally uniform. -/
private theorem lipschitz_limit {E : Type} [PseudoMetricSpace E] {l : Filter ℝ} [l.NeBot]
    {F : ℝ → E → E} {g : E → E} {D : Set E} {K : ℝ}
    (hb : ∀ᶠ R in l, ∀ x ∈ D, ∀ y ∈ D, dist (F R x) (F R y) ≤ K * dist x y)
    (hp : ∀ z ∈ D, Tendsto (fun R => F R z) l (𝓝 (g z))) :
    TendstoLocallyUniformlyOn F g l D := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hnear : ∀ᶠ y in 𝓝[D] x, y ∈ D ∧ K * dist y x < ε / 3 := by
    have h : ContinuousAt (fun y => K * dist y x) x := by fun_prop
    exact eventually_mem_nhdsWithin.and
      ((h.tendsto.eventually_lt_const (show K * dist x x < ε / 3 by
        rw [dist_self, mul_zero]; positivity)).filter_mono nhdsWithin_le_nhds)
  refine ⟨_, hnear, ?_⟩
  filter_upwards [hb, Metric.tendsto_nhds.mp (hp x hx) (ε / 3) (by positivity)] with R hR hclose
  rintro y ⟨hy, hxy⟩
  have hlim : dist (g y) (g x) ≤ K * dist y x :=
    le_of_tendsto ((hp y hy).dist (hp x hx)) (hb.mono fun _ h => h y hy x hx)
  have hr := hR y hy x hx
  apply lt_of_le_of_lt (dist_triangle4 (g y) (g x) (F R x) (F R y))
  rw [dist_comm (g x) (F R x), dist_comm (F R x) (F R y)]
  linarith only [hlim, hr, hxy, hclose]

/-- A disk version of the Vitali convergence argument. Use pointwise
compactness on the disk, and identify all possible limits on a real segment. -/
private theorem disk_convergence {F : ℝ → ℂ → ℂ} {g : ℝ → ℝ} {t r B : ℝ}
    (hr : 0 < r) (hB : 0 < B)
    (hF : ∀ᶠ R in atTop, DifferentiableOn ℂ (F R) (ball (t : ℂ) (2 * r)) ∧
      ∀ z ∈ ball (t : ℂ) (2 * r), ‖F R z‖ ≤ B)
    (hreal : ∀ᶠ x : ℝ in 𝓝 t, Tendsto (fun R => F R x) atTop (𝓝 (g x : ℂ))) :
    ∃ f : ℂ → ℂ, TendstoLocallyUniformlyOn F f atTop (ball (t : ℂ) r) := by
  let D := ball (t : ℂ) r
  have hs : D ⊆ ball (t : ℂ) (2 * r) := ball_subset_ball (by linarith)
  have hlip := hF.mono fun _ h => inner_disk_bound hr h.1 h.2
  let G := fun R => D.indicator (F R)
  let K : Set (ℂ → ℂ) := {f | ∀ z, f z ∈ closedBall (0 : ℂ) B}
  have hc : IsCompact K := isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have hmem : ∀ᶠ R in atTop, G R ∈ K := by
    filter_upwards [hF] with R hR
    intro z
    rw [mem_closedBall, dist_zero_right]
    by_cases hz : z ∈ D
    · simpa only [G, indicator_of_mem hz] using hR.2 z (hs hz)
    · simp only [G, indicator_of_notMem hz, norm_zero, hB.le]
  have hcluster (f : ℂ → ℂ) (hf : MapClusterPt f atTop G) :
      AnalyticOnNhd ℂ f D ∧ (∀ᶠ x : ℝ in 𝓝 t, f x = (g x : ℂ)) ∧ ∀ z ∉ D, f z = 0 := by
    let l := comap G (𝓝 f) ⊓ atTop
    have : l.NeBot := neBot_inf_comap_iff_map'.mpr hf
    have hle : l ≤ atTop := inf_le_right
    have hpt := tendsto_pi_nhds.mp (show Tendsto G l (𝓝 f) from tendsto_comap.mono_left inf_le_left)
    have hv (z : ℂ) (hz : z ∈ D) : Tendsto (fun R => F R z) l (𝓝 (f z)) := by
      simpa only [G, indicator_of_mem hz] using hpt z
    have hu := lipschitz_limit (hlip.filter_mono hle) hv
    have hd : ∀ᶠ R in l, DifferentiableOn ℂ (F R) D :=
      (hF.filter_mono hle).mono fun _ h => h.1.mono hs
    refine ⟨(hu.differentiableOn hd isOpen_ball).analyticOnNhd isOpen_ball, ?_, ?_⟩
    · filter_upwards [hreal, Complex.continuous_ofReal.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self hr : (t : ℂ) ∈ D))] with x hx hxD
      exact tendsto_nhds_unique (hv _ hxD) (hx.mono_left hle)
    · intro z hz
      exact tendsto_nhds_unique (hpt z) (by simpa only [G, indicator_of_notMem hz] using
        (tendsto_const_nhds (f := l) (x := (0 : ℂ))))
  obtain ⟨f, _, hf⟩ := hc.exists_mapClusterPt (le_principal_iff.mpr (mem_map.mpr hmem))
  obtain ⟨hfa, hfr, hfz⟩ := hcluster f hf
  have ht : Tendsto G atTop (𝓝 f) := by
    refine hc.tendsto_nhds_of_unique_mapClusterPt hmem ?_
    intro q _ hq
    obtain ⟨hqa, hqr, hqz⟩ := hcluster q hq
    have hcast : Tendsto Complex.ofReal (𝓝[≠] t) (𝓝[≠] (t : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact fun h => hx (Complex.ofReal_injective h)
    have he : EqOn q f D := by
      apply hqa.eqOn_of_preconnected_of_frequently_eq hfa (convex_ball _ _).isPreconnected
        (mem_ball_self hr : (t : ℂ) ∈ D)
      apply hcast.frequently
      exact (((hqr.and hfr).mono fun x h => h.1.trans h.2.symm).filter_mono
        nhdsWithin_le_nhds).frequently
    funext z
    by_cases hz : z ∈ D
    · exact he hz
    · exact (hqz _ hz).trans (hfz _ hz).symm
  refine ⟨f, lipschitz_limit hlip ?_⟩
  intro z hz
  change z ∈ D at hz
  simpa only [G, indicator_of_mem hz] using tendsto_pi_nhds.mp ht z

/-- Differentiate locally uniformly on the complex neighborhood, then take
the real part of each derivative on the real interval. -/
private theorem real_derivatives {U : Set ℂ} {S : Set ℝ} (hU : IsOpen U) (hS : IsOpen S)
    (hi : MapsTo Complex.ofReal S U) {F : ℝ → ℂ → ℂ} {f : ℂ → ℂ}
    (hu : TendstoLocallyUniformlyOn F f atTop U)
    (hd : ∀ᶠ R in atTop, DifferentiableOn ℂ (F R) U)
    {G : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (he : ∀ᶠ R in atTop, ∀ x ∈ S, (F R x).re = G R x)
    (he' : ∀ x ∈ S, (f x).re = g x) (j : ℕ) :
    TendstoLocallyUniformlyOn (fun R => iteratedDeriv j (G R)) (iteratedDeriv j g) atTop S := by
  induction j generalizing F f G g with
  | zero =>
    simp only [iteratedDeriv_zero]
    have h := Complex.uniformContinuous_re.comp_tendstoLocallyUniformlyOn
      (hu.comp _ hi Complex.continuous_ofReal.continuousOn)
    exact (h.congr_inseparable (he.mono fun R hR x hx => .of_eq (hR x hx))).congr_right
      fun x hx => he' x hx
  | succ j ih =>
    have hres (H : ℂ → ℂ) (u : ℝ → ℝ) (hH : DifferentiableOn ℂ H U)
        (hu' : ∀ x ∈ S, (H x).re = u x) (x : ℝ) (hx : x ∈ S) :
        (deriv H x).re = deriv u x := by
      have hde := (hH.differentiableAt (hU.mem_nhds (hi hx))).hasDerivAt.real_of_complex
      exact (hde.congr_of_eventuallyEq
        (show u =ᶠ[𝓝 x] fun y : ℝ => (H y).re from
          eventually_of_mem (hS.mem_nhds hx) fun y hy => (hu' y hy).symm)).deriv.symm
    simp only [iteratedDeriv_succ']
    exact ih (hu.deriv hd hU) (hd.mono fun _ hR => hR.deriv hU)
      ((hd.and he).mono fun _ hR => hres _ _ hR.1 hR.2)
      (hres _ _ (hu.differentiableOn hd hU) he')

/-- A real pointwise limit on positive intervals and locally bounded
holomorphic extensions suffice for locally uniform limits of every derivative. -/
private theorem bounded_extension_limit {G : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hl : ∀ x, 0 < x → Tendsto (fun R => G R x) atTop (𝓝 (g x)))
    (hext : ∀ a b : ℝ, 0 < a → a < b →
      ∃ U : Set ℂ, IsOpen U ∧ (∀ t ∈ Icc a b, (t : ℂ) ∈ U) ∧
        ∃ B : ℝ, 0 < B ∧ ∃ F : ℝ → ℂ → ℂ, ∀ᶠ R in atTop,
          DifferentiableOn ℂ (F R) U ∧ (∀ z ∈ U, ‖F R z‖ ≤ B) ∧
          ∀ t ∈ Icc a b, F R t = (G R t : ℂ)) (j : ℕ) :
    TendstoLocallyUniformlyOn (fun R => iteratedDeriv j (G R)) (iteratedDeriv j g) atTop (Ioi 0) := by
  apply isOpen_Ioi.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro t ht
  obtain ⟨a, ha, hat⟩ := exists_between (mem_Ioi.mp ht)
  obtain ⟨b, htb⟩ := exists_gt t
  obtain ⟨U, hU, hi, B, hB, F, hF⟩ := hext a b ha (hat.trans htb)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU _ (hi t ⟨hat.le, htb.le⟩)
  let r := ρ / 2
  have hr : 0 < r := half_pos hρ
  have hs : ball (t : ℂ) (2 * r) ⊆ U := by rwa [show 2 * r = ρ by unfold r; ring]
  have hreal (x : ℝ) (hx : x ∈ Ioo a b) :
      Tendsto (fun R => F R x) atTop (𝓝 (g x : ℂ)) := by
    apply (Complex.continuous_ofReal.continuousAt.tendsto.comp (hl x (ha.trans hx.1))).congr'
    filter_upwards [hF] with R hR
    exact (hR.2.2 x ⟨hx.1.le, hx.2.le⟩).symm
  obtain ⟨f, hu⟩ := disk_convergence hr hB
    (hF.mono fun R hR => ⟨hR.1.mono hs, fun z hz => hR.2.1 z (hs hz)⟩)
    (eventually_of_mem (Ioo_mem_nhds hat htb) hreal)
  let D := ball (t : ℂ) r
  let S := Ioo a b ∩ Complex.ofReal ⁻¹' D
  have hS : IsOpen S := isOpen_Ioo.inter (isOpen_ball.preimage Complex.continuous_ofReal)
  have htS : t ∈ S := ⟨⟨hat, htb⟩, mem_ball_self hr⟩
  have hd : ∀ᶠ R in atTop, DifferentiableOn ℂ (F R) D :=
    hF.mono fun _ hR => hR.1.mono ((ball_subset_ball (by linarith : r ≤ 2 * r)).trans hs)
  have hlim : TendstoLocallyUniformlyOn (fun R => iteratedDeriv j (G R))
      (iteratedDeriv j g) atTop S := by
    refine real_derivatives isOpen_ball hS (fun _ hx => hx.2) hu hd ?_ ?_ j
    · filter_upwards [hF] with R hR
      intro x hx
      rw [hR.2.2 x ⟨hx.1.1.le, hx.1.2.le⟩, Complex.ofReal_re]
    · intro x hx
      rw [tendsto_nhds_unique (hu.tendsto_at hx.2) (hreal x hx.1), Complex.ofReal_re]
  exact hS.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp hlim t htS

/-- Recover the zeroth-order pressure limit locally uniformly using the
endpoint value of its increasing nonnegative derivative. Higher orders
are obtained by shifting the order of the derivative by one. -/
private theorem pressure_derivatives {F Q : ℝ → ℝ → ℝ} {g q : ℝ → ℝ}
    (hQ : ∀ᶠ R in atTop, (∀ t > 0, HasDerivAt (Q R) (F R t) t) ∧
      (∀ t > 0, 0 ≤ F R t) ∧ MonotoneOn (F R) (Ioi 0))
    (hq : ∀ t > 0, HasDerivAt q (g t) t)
    (hpt : ∀ t > 0, Tendsto (fun R => Q R t) atTop (𝓝 (q t)))
    (hmag : ∀ j : ℕ, TendstoLocallyUniformlyOn (fun R => iteratedDeriv j (F R))
      (iteratedDeriv j g) atTop (Ioi 0)) (j : ℕ) :
    TendstoLocallyUniformlyOn (fun R => iteratedDeriv j (Q R)) (iteratedDeriv j q)
      atTop (Ioi 0) := by
  cases j with
  | zero =>
    simp only [iteratedDeriv_zero]
    apply isOpen_Ioi.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro t ht
    obtain ⟨b, htb⟩ := exists_gt t
    have hb := (mem_Ioi.mp ht).trans htb
    have hlim : Tendsto (fun R => F R b) atTop (𝓝 (g b)) := by
      simpa only [iteratedDeriv_zero] using (hmag 0).tendsto_at hb
    have hu : TendstoLocallyUniformlyOn Q q atTop (Ioo 0 b) := by
      refine lipschitz_limit (K := g b + 1) ?_ (fun x hx => hpt x hx.1)
      filter_upwards [hQ, hlim.eventually_lt_const (lt_add_one (g b))] with R hR hbound
      have hd (x : ℝ) (hx : x ∈ Ioo 0 b) : ‖deriv (Q R) x‖ ≤ g b + 1 := by
        rw [(hR.1 x hx.1).deriv, Real.norm_of_nonneg (hR.2.1 x hx.1)]
        exact (hR.2.2 hx.1 hb hx.2.le).trans hbound.le
      intro x hx y hy
      rw [dist_eq_norm, dist_eq_norm]
      exact (convex_Ioo 0 b).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (hR.1 z hz.1).differentiableAt) hd hy hx
    exact isOpen_Ioo.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp hu t ⟨ht, htb⟩
  | succ j =>
    simp only [iteratedDeriv_succ']
    refine ((hmag j).congr_inseparable ?_).congr_right ?_
    · filter_upwards [hQ] with R hR
      have he : EqOn (F R) (deriv (Q R)) (Ioi 0) := fun x hx => (hR.1 x hx).deriv.symm
      exact fun x hx => .of_eq (he.iteratedDeriv_of_isOpen isOpen_Ioi j hx)
    · have he : EqOn g (deriv q) (Ioi 0) := fun x hx => (hq x hx).deriv.symm
      exact he.iteratedDeriv_of_isOpen isOpen_Ioi j

/-- Bounded holomorphic extensions on fixed neighborhoods of positive
intervals yield locally uniform convergence of all derivatives in the
equation of state, and the limiting derivative ratios at small field. -/
public theorem thm_1_3_all_derivatives_proof (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ3 : Δ < 3) (s : ℝ → ℝ)
    (hs_pos : ∀ R, 1 ≤ R → 0 < s R) (hs_cont : ContinuousOn s (Ici 1))
    (hs_mono : StrictMonoOn s (Ici 1))
    (hs_rv : ∀ a, 0 < a → Tendsto (fun R => s (a * R) / s R) atTop (𝓝 (a ^ yh Δ)))
    (m : ℝ → ℝ) (hm_mono : MonotoneOn m (Ici 0)) (hm0 : 0 ≤ m 0) (M : ℝ) (hM : 0 < M)
    (hM_lim : Tendsto (fun R => bScale s R * m (1 / s R)) atTop (𝓝 M)) (P : ℝ → ℝ)
    (hP : ∀ h, 0 < h → HasDerivAt P (m h) h) (hP0 : ContinuousWithinAt P (Ici 0) 0)
    (hext : ∀ a b : ℝ, 0 < a → a < b →
      ∃ U : Set ℂ, IsOpen U ∧ (∀ t ∈ Icc a b, (t : ℂ) ∈ U) ∧
        ∃ B : ℝ, 0 < B ∧ ∃ F : ℝ → ℂ → ℂ, ∀ᶠ R in atTop,
          DifferentiableOn ℂ (F R) U ∧ (∀ z ∈ U, ‖F R z‖ ≤ B) ∧
          ∀ t ∈ Icc a b, F R t = ((bScale s R * m (t / s R) : ℝ) : ℂ)) :
    (∀ j : ℕ,
      TendstoLocallyUniformlyOn (fun R => iteratedDeriv j (fun t => bScale s R * m (t / s R)))
        (iteratedDeriv j (fun t : ℝ => M * t ^ pExp Δ)) atTop (Ioi 0) ∧
      TendstoLocallyUniformlyOn (fun R => iteratedDeriv j (fun t => R ^ 3 * (P (t / s R) - P 0)))
        (iteratedDeriv j (fun t : ℝ => M / (1 + pExp Δ) * t ^ (1 + pExp Δ))) atTop (Ioi 0)) ∧
      ∀ j : ℕ, 1 ≤ j → Tendsto (fun h => h ^ j * iteratedDeriv j m h / m h) (𝓝[>] 0)
        (𝓝 (∏ i ∈ Finset.range j, (pExp Δ - i))) := by
  let F := fun R t => bScale s R * m (t / s R)
  let g := fun t : ℝ => M * t ^ pExp Δ
  let Q := fun R t => R ^ 3 * (P (t / s R) - P 0)
  let q := fun t : ℝ => M / (1 + pExp Δ) * t ^ (1 + pExp Δ)
  have hp : 0 < pExp Δ := div_pos hΔ0 (sub_pos.mpr hΔ3)
  have hpt := (thm_1_3_magnetization_proof Δ hΔ0 hΔ3 s hs_pos hs_cont hs_mono hs_rv
    m hm_mono hm0 M hM hM_lim).1
  have hmag := bounded_extension_limit hpt hext
  have hpres := thm_1_3_pressure_proof Δ hΔ0 hΔ3 s hs_pos hs_cont hs_mono hs_rv
    m hm_mono hm0 M hM hM_lim P hP hP0
  have hQ : ∀ᶠ R in atTop, (∀ t > 0, HasDerivAt (Q R) (F R t) t) ∧
      (∀ t > 0, 0 ≤ F R t) ∧ MonotoneOn (F R) (Ioi 0) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hs := hs_pos R hR
    have hb : 0 < bScale s R := div_pos (pow_pos (zero_lt_one.trans_le hR) _) hs
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      have h := ((hP _ (div_pos ht hs)).comp t ((hasDerivAt_id' t).div_const (s R)))
      have hscaled := (h.sub_const (P 0)).const_mul (R ^ 3)
      rw [show R ^ 3 * (m (t / s R) * (1 / s R)) = F R t by dsimp [F, bScale]; ring] at hscaled
      exact hscaled
    · intro t ht
      exact mul_nonneg hb.le
        (hm0.trans (hm_mono le_rfl (div_pos ht hs).le (div_pos ht hs).le))
    · intro x hx y hy hxy
      exact mul_le_mul_of_nonneg_left (hm_mono (div_pos hx hs).le (div_pos hy hs).le
        (div_le_div_of_nonneg_right hxy hs.le)) hb.le
  have hq (t : ℝ) (ht : 0 < t) : HasDerivAt q (g t) t := by
    have h := (Real.hasDerivAt_rpow_const (p := 1 + pExp Δ) (Or.inl ht.ne')).const_mul
      (M / (1 + pExp Δ))
    rw [add_sub_cancel_left, ← mul_assoc, div_mul_cancel₀ _ (by positivity : 1 + pExp Δ ≠ 0)] at h
    exact h
  refine ⟨fun j => ⟨hmag j, pressure_derivatives hQ hq hpres hmag j⟩, ?_⟩
  exact sec7_3_derivatives_proof Δ hΔ0 hΔ3 s hs_pos hs_cont hs_mono hs_rv m M hM
    (fun j _ ht => (hmag j).tendsto_at ht)

end IsingMag
