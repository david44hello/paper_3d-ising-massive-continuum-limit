-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.CutoffField
public import IsingMag.Lattice.Amplitude

/-!
# Convergence of the characteristic numbers at the field `t_R / s_R`

* `norm_charNum_sub_le`: two fields that agree on a large cube give nearly the same characteristic
  number to a smear of the spins near the origin.
* `exists_cutoff_error`: the constant field `t / s_R` can be cut off at a large multiple of `R`.
* `tendsto_charNum`: for every Schwartz function `f` the characteristic number of `X_R(f)` at the
  field `t_R / s_R` converges as `R → ∞` and `t_R → t`, to a number `charLimit f t`.
* `exists_cutoffLimit_near`: `charLimit f t` is close to the limit at every wide cutoff.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset
open scoped SchwartzMap

namespace IsingMag

variable {β Δ : ℝ}

/-! ### Comparison of two fields -/

/-- A Lipschitz function of a linear combination of spins is dominated by the combination with the
absolute values of the coefficients. -/
theorem dominated_lipschitz (A : Finset Site) (d : Site → ℝ) {ψ : ℝ → ℝ}
    (hψ : ∀ a b, |ψ a - ψ b| ≤ |a - b|) :
    Dominated A (fun z => |d z|) fun σ => ψ (linearSum A d σ) := by
  have key : ∀ σ τ : Site → Bool, σ ≤ τ → |ψ (linearSum A d τ) - ψ (linearSum A d σ)|
      ≤ linearSum A (fun z => |d z|) τ - linearSum A (fun z => |d z|) σ := by
    intro σ τ h
    refine (hψ _ _).trans ?_
    unfold linearSum
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (spin_mono (h z)))]
  refine ⟨fun _ _ => abs_nonneg _, fun σ τ h => by simp only [dependsOn_linearSum A d h],
    fun σ τ h => ?_, fun σ τ h => ?_⟩
  · have := abs_le.mp (key σ τ h)
    simp only
    linarith [this.1]
  · have := abs_le.mp (key σ τ h)
    simp only
    linarith [this.2]

theorem abs_integral_sub_le (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    {A : Finset Site} {d : Site → ℝ} {F : (Site → Bool) → ℝ} (hF : Dominated A d F)
    (hc : Continuous F) {n : ℕ} (hA : A ⊆ cube n) {g₁ g₂ : Site → ℝ}
    (hg : ∀ y ∈ cube n, g₁ y = g₂ y) (r : ℕ) (hr : ∀ x ∈ A, openCube x r ⊆ openCube 0 n) :
    |(∫ σ, F σ ∂(fieldState β g₁ : Measure (Site → Bool)))
        - ∫ σ, F σ ∂(fieldState β g₂ : Measure (Site → Bool))|
      ≤ 6 * (∑ x ∈ A, d x) * plusMean β r := by
  have hlim := ((tendsto_boxExpect_cube hβ hplus g₁ hc).sub
    (tendsto_boxExpect_cube hβ hplus g₂ hc)).abs
  exact le_of_tendsto hlim ((eventually_ge_atTop n).mono fun m hm =>
    abs_boxExpect_sub_le hβ hF hA (cube_mono hm) (cube_mono hm) hg r hr)

theorem norm_charNum_sub_le (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    {A : Finset Site} {d : Site → ℝ} (hd : ∀ z, z ∉ A → d z = 0) {n : ℕ} (hA : A ⊆ cube n)
    {g₁ g₂ : Site → ℝ} (hg : ∀ y ∈ cube n, g₁ y = g₂ y) (r : ℕ)
    (hr : ∀ x ∈ A, openCube x r ⊆ openCube 0 n) :
    ‖charNum β g₁ d - charNum β g₂ d‖ ≤ 12 * (∑ x ∈ A, |d x|) * plusMean β r := by
  have hs : ∀ σ, spinSum d σ = linearSum A d σ := spinSum_eq_linearSum hd
  have hc := continuous_linearSum A d
  have hint : ∀ g : Site → ℝ, Integrable
      (fun σ : Site → Bool => Complex.exp (linearSum A d σ * Complex.I))
      (fieldState β g : Measure (Site → Bool)) := fun g =>
    integrable_complex_of_continuous (by fun_prop) _
  have hre : ∀ g, (charNum β g d).re
      = ∫ σ, Real.cos (linearSum A d σ) ∂(fieldState β g : Measure (Site → Bool)) := fun g => by
    have h := integral_re (hint g)
    simp only [charNum, hs]
    refine h.symm.trans (integral_congr_ae (Eventually.of_forall fun σ => ?_))
    exact Complex.exp_ofReal_mul_I_re _
  have him : ∀ g, (charNum β g d).im
      = ∫ σ, Real.sin (linearSum A d σ) ∂(fieldState β g : Measure (Site → Bool)) := fun g => by
    have h := integral_im (hint g)
    simp only [charNum, hs]
    refine h.symm.trans (integral_congr_ae (Eventually.of_forall fun σ => ?_))
    exact Complex.exp_ofReal_mul_I_im _
  have h1 := abs_integral_sub_le hβ hplus (dominated_lipschitz A d Real.abs_cos_sub_cos_le)
    (by fun_prop) hA hg r hr
  have h2 := abs_integral_sub_le hβ hplus (dominated_lipschitz A d Real.abs_sin_sub_sin_le)
    (by fun_prop) hA hg r hr
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, hre, hre, him, him]
  linarith

theorem norm_exp_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)‖ ≤ |a - b| := by
  have h1 : Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)
      = Complex.exp (b * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Two smears that are close have characteristic numbers that are close. -/
theorem norm_charNum_sub_test_le (g : Site → ℝ) {d e : Site → ℝ} (hd : Summable d)
    (he : Summable e) : ‖charNum β g d - charNum β g e‖
      ≤ ∫ σ, |spinSum (fun z => d z - e z) σ| ∂(fieldState β g : Measure (Site → Bool)) := by
  have hcd := continuous_spinSum hd
  have hce := continuous_spinSum he
  have hcs := continuous_spinSum (hd.sub he)
  unfold charNum
  rw [← integral_sub (integrable_complex_of_continuous (by fun_prop) _)
    (integrable_complex_of_continuous (by fun_prop) _)]
  refine norm_integral_le_of_norm_le (integrable_of_continuous (by fun_prop) _)
    (Eventually.of_forall fun σ => ?_)
  rw [spinSum_sub hd he]
  exact norm_exp_mul_I_sub_le _ _

/-! ### Removal of the cutoff -/

/-- A Schwartz function is small compared with the decay far from the origin. -/
theorem exists_tail_le (f : 𝓢(Space, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ x, A < ‖x‖ → |f x| ≤ ε * decay x := by
  set D := 2 ^ 5 * ((Finset.Iic (5, 0)).sup fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2) f
  have hD : ∀ x : Space, (1 + ‖x‖) ^ 5 * |f x| ≤ D := fun x => by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (5, 0)) (k := 5) (n := 0)
      le_rfl le_rfl f x
    simpa using h
  refine ⟨max 1 (D / ε), le_max_left _ _, fun x hx => ?_⟩
  have h1 : D ≤ ε * (1 + ‖x‖) := by
    have h2 : D / ε ≤ ‖x‖ := (le_max_right _ _).trans hx.le
    rw [div_le_iff₀ hε] at h2
    nlinarith
  have hpos : 0 < (1 + ‖x‖) ^ 4 := by positivity
  rw [decay_eq, ← div_eq_mul_inv, le_div_iff₀ hpos]
  have hx1 : 0 < 1 + ‖x‖ := by positivity
  have h3 : (|f x| * (1 + ‖x‖) ^ 4) * (1 + ‖x‖) ≤ ε * (1 + ‖x‖) := by
    refine le_trans (le_of_eq ?_) ((hD x).trans h1)
    ring
  exact le_of_mul_le_mul_right h3 hx1

/-- **Removal of the cutoff.**  The error is small for all cutoffs that are one on a large ball,
uniformly for `t` in a bounded interval. -/
theorem exists_cutoff_error (hβ : 0 ≤ β) (hmom : ZeroFieldMoments (stateCorr β) Δ)
    (hplusb : PlusBoundaryBound (stateCorr β) (plusMean β)) (f : 𝓢(Space, ℝ)) {T ε : ℝ}
    (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ φ : Space → ℝ, (∀ x, |φ x| ≤ 1) → (∀ x, ‖x‖ ≤ B → φ x = 1) →
      ∀ᶠ R : ℝ in atTop, ∀ t : ℝ, |t| ≤ T →
        ‖charNum β (fun _ => t / blockScale (stateCorr β) R) (smearCoef β R f)
          - charNum β (fun z => t * smearCoef β R φ z) (smearCoef β R f)‖ ≤ ε := by
  have hplus := tendsto_plusMean hβ hmom hplusb
  have hΔ : 0 < Δ := by linarith [hmom.lower]
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_abs_smear_le hβ hmom hplusb T hT
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_tsum_abs_smear_le hβ
  obtain ⟨K, hK0, hK⟩ := exists_bScale_mul_plusMean_le hβ hmom hplusb
  obtain ⟨Nf, hNf⟩ := (test_schwartz f).bound
  have hNf0 : 0 ≤ Nf := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hNf 0)) (decay_pos 0)
  set ε₁ := ε / (3 * C₁) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨A, hA1, hA⟩ := exists_tail_le f hε₁0
  -- the radius `D` of the cutoff
  have hsmall : Tendsto (fun x : ℝ => 12 * (C₂ * Nf) * (K * x ^ (-Δ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hΔ).const_mul K).const_mul (12 * (C₂ * Nf))
  obtain ⟨x, hx1, hx2⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hsmall.eventually_lt_const (show (0 : ℝ) < ε / 3 by positivity))).exists
  set D := x + 1 with hD
  have hD2 : 2 ≤ D := by linarith
  have hxD : D - 1 = x := by rw [hD]; ring
  refine ⟨2 * (A + D), by positivity, fun φ hφ1 hφB => ?_⟩
  filter_upwards [eventually_ge_atTop 1, hK D hD2] with R hR hKR t ht
  have hR0 : (0 : ℝ) < R := by linarith
  have hs := blockScale_pos hβ hR
  set s := blockScale (stateCorr β) R with hsdef
  -- the truncated test function
  let f' : Space → ℝ := fun x => if ‖x‖ ≤ A then f x else 0
  have hf'0 : ∀ x, A < ‖x‖ → f' x = 0 := fun x hx => ite_eq_right (not_le.mpr hx)
  have hf'N : ∀ x, |f' x| ≤ Nf * decay (x - 0) := fun x => by
    rw [sub_zero]
    by_cases h : ‖x‖ ≤ A
    · simp only [f', ite_eq_left h]; exact hNf x
    · simp only [f', ite_eq_right h, abs_zero]; exact mul_nonneg hNf0 (decay_pos x).le
  have hff' : ∀ x, |f x - f' x| ≤ ε₁ * decay (x - 0) := fun x => by
    rw [sub_zero]
    by_cases h : ‖x‖ ≤ A
    · simp only [f', ite_eq_left h, sub_self, abs_zero]; exact mul_nonneg hε₁0.le (decay_pos x).le
    · simp only [f', ite_eq_right h, sub_zero]; exact hA x (not_le.mp h)
  have hsm' : IsSmear β R Nf 0 (smearCoef β R f') := isSmear_smearCoef hβ hR hf'N
  have hsf : Summable (smearCoef β R f) := summable_smearCoef hR (test_schwartz f)
  have hsf' : Summable (smearCoef β R f') := hsm'.summable hR
  have hdiff : IsSmear β R ε₁ 0 fun z => smearCoef β R f z - smearCoef β R f' z := by
    have := isSmear_smearCoef hβ hR hff'
    intro z
    refine le_trans (le_of_eq ?_) (this z)
    simp only [smearCoef]
    congr 1; ring
  have hg1 : ∀ z : Site, |(fun _ : Site => t / s) z| ≤ T / s := fun z => by
    simp only [abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right ht hs.le
  have hg2 : ∀ z : Site, |t * smearCoef β R φ z| ≤ T / s := fun z => by
    rw [smearCoef, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hs), div_eq_mul_inv]
    exact mul_le_mul ht (mul_le_of_le_one_right (inv_pos.mpr hs).le (hφ1 _)) (by positivity) hT
  have e1 : ‖charNum β (fun _ => t / s) (smearCoef β R f)
      - charNum β (fun _ => t / s) (smearCoef β R f')‖ ≤ ε / 3 := by
    refine (norm_charNum_sub_test_le _ hsf hsf').trans ((hC₁ R ε₁ 0 _ _ hR hε₁0.le hg1 hdiff).trans
      (le_of_eq ?_))
    rw [hε₁]; field_simp
  have e2 : ‖charNum β (fun z => t * smearCoef β R φ z) (smearCoef β R f)
      - charNum β (fun z => t * smearCoef β R φ z) (smearCoef β R f')‖ ≤ ε / 3 := by
    refine (norm_charNum_sub_test_le _ hsf hsf').trans ((hC₁ R ε₁ 0 _ _ hR hε₁0.le hg2 hdiff).trans
      (le_of_eq ?_))
    rw [hε₁]; field_simp
  -- the truncated function sees the same field in both states
  set a := ⌈A * R⌉₊ with ha
  set r := ⌊(D - 1) * R⌋₊ with hr
  have haR : (a : ℝ) < A * R + 1 := Nat.ceil_lt_add_one (by positivity)
  have hrR : (r : ℝ) ≤ (D - 1) * R := Nat.floor_le (mul_nonneg (by linarith) hR0.le)
  have e3 : ‖charNum β (fun _ => t / s) (smearCoef β R f')
      - charNum β (fun z => t * smearCoef β R φ z) (smearCoef β R f')‖ ≤ ε / 3 := by
    have h1 := norm_charNum_sub_le hβ hplus (A := smearBox A R) (d := smearCoef β R f')
      (fun z hz => smearCoef_eq_zero hR0 hf'0 hz) (n := a + r) (cube_mono (Nat.le_add_right _ _))
      (g₁ := fun _ => t / s) (g₂ := fun z => t * smearCoef β R φ z) (fun y hy => ?_) r
      (fun z hz y hy => ?_)
    · refine h1.trans ?_
      have h2 : ∑ z ∈ smearBox A R, |smearCoef β R f' z| ≤ C₂ * Nf * bScale (blockScale
          (stateCorr β)) R :=
        (hsf'.abs.sum_le_tsum _ fun z _ => abs_nonneg _).trans (hC₂ R Nf 0 _ hR hNf0 hsm')
      have hp := plusMean_nonneg hβ r
      calc 12 * (∑ z ∈ smearBox A R, |smearCoef β R f' z|) * plusMean β r
          ≤ 12 * (C₂ * Nf * bScale (blockScale (stateCorr β)) R) * plusMean β r := by gcongr
        _ = 12 * (C₂ * Nf) * (bScale (blockScale (stateCorr β)) R * plusMean β r) := by ring
        _ ≤ 12 * (C₂ * Nf) * (K * (D - 1) ^ (-Δ)) :=
            mul_le_mul_of_nonneg_left hKR (by positivity)
        _ ≤ ε / 3 := by rw [hxD]; exact hx2.le
    · have hy1 : ‖scaled R y‖ ≤ 2 * (A + D) := by
        refine norm_le_two_mul (by positivity) fun i => ?_
        have h3 : |(y i : ℝ)| ≤ ((a + r : ℕ) : ℝ) := by exact_mod_cast mem_cube.mp hy i
        rw [abs_scaled_apply hR0] at h3
        push_cast at h3
        have h4 : R * |scaled R y i| ≤ R * (A + D) := by nlinarith
        exact le_of_mul_le_mul_left h4 hR0
      simp only [smearCoef]
      rw [hφB _ hy1, mul_one, div_eq_mul_inv]
    · refine mem_openCube.mpr fun i => ?_
      have h1 := abs_le.mp (mem_cube.mp hz i)
      have h2 := mem_openCube.mp hy i
      simp only [Pi.zero_apply]
      push_cast
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  calc ‖charNum β (fun _ => t / s) (smearCoef β R f)
        - charNum β (fun z => t * smearCoef β R φ z) (smearCoef β R f)‖
      = ‖(charNum β (fun _ => t / s) (smearCoef β R f)
            - charNum β (fun _ => t / s) (smearCoef β R f'))
          + (charNum β (fun _ => t / s) (smearCoef β R f')
            - charNum β (fun z => t * smearCoef β R φ z) (smearCoef β R f'))
          - (charNum β (fun z => t * smearCoef β R φ z) (smearCoef β R f)
            - charNum β (fun z => t * smearCoef β R φ z) (smearCoef β R f'))‖ := by
        congr 1; ring
    _ ≤ ε / 3 + ε / 3 + ε / 3 := (norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add e1 e3)) e2)
    _ = ε := by ring

/-! ### The limit -/

/-- A function that is approximated by convergent functions converges. -/
theorem exists_limit_of_near {ι E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {l : Filter ι}
    [l.NeBot] (F : ι → E)
    (h : ∀ ε > 0, ∃ (g : ι → E) (a : E), Tendsto g l (𝓝 a) ∧ ∀ᶠ i in l, ‖F i - g i‖ ≤ ε) :
    ∃ a, Tendsto F l (𝓝 a) := by
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩)
  obtain ⟨g, a, hg, hFg⟩ := h (ε / 4) (by positivity)
  have hga := (Metric.tendsto_nhds.mp hg) (ε / 4) (by positivity)
  refine ⟨F '' {i | ‖F i - g i‖ ≤ ε / 4 ∧ dist (g i) a < ε / 4},
    image_mem_map (hFg.and hga), ?_⟩
  rintro _ ⟨i, ⟨hi1, hi2⟩, rfl⟩ _ ⟨j, ⟨hj1, hj2⟩, rfl⟩
  rw [← dist_eq_norm] at hi1 hj1
  calc dist (F i) (F j) ≤ dist (F i) (g i) + dist (g i) a + (dist a (g j) + dist (g j) (F j)) :=
        (dist_triangle _ a _).trans (add_le_add (dist_triangle _ _ _) (dist_triangle _ _ _))
    _ < ε := by
        rw [dist_comm a, dist_comm (g j) (F j)]
        linarith

/-- The limit of the characteristic numbers of `X_R(f)` at the field `t / s_R`. -/
noncomputable def charLimit (β : ℝ) (f : 𝓢(Space, ℝ)) (t : ℝ) : ℂ :=
  limUnder (atTop ×ˢ 𝓝 t) fun p : ℝ × ℝ =>
    charNum β (fun _ => p.2 / blockScale (stateCorr β) p.1) (smearCoef β p.1 f)

theorem bumpSchwartz_compact {r : ℝ} (hr : 0 < r) : HasCompactSupport (bumpSchwartz r hr) :=
  (bump r hr).hasCompactSupport

theorem abs_bumpSchwartz_le {r : ℝ} (hr : 0 < r) (x : Space) : |bumpSchwartz r hr x| ≤ 1 := by
  rw [bumpSchwartz_apply, abs_of_nonneg (bump r hr).nonneg]
  exact (bump r hr).le_one

theorem bumpSchwartz_eq_one {r : ℝ} (hr : 0 < r) {x : Space} (hx : ‖x‖ ≤ r) :
    bumpSchwartz r hr x = 1 :=
  (bump r hr).one_of_mem_closedBall (by simpa [bump] using hx)

section Limit

variable (hβ : 0 ≤ β) (hmom : ZeroFieldMoments (stateCorr β) Δ)
  (hplusb : PlusBoundaryBound (stateCorr β) (plusMean β))

include hβ hmom hplusb

theorem exists_cutoff_error_nhds (f : 𝓢(Space, ℝ)) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ φ : Space → ℝ, (∀ x, |φ x| ≤ 1) → (∀ x, ‖x‖ ≤ B → φ x = 1) →
      ∀ᶠ p : ℝ × ℝ in atTop ×ˢ 𝓝 t,
        ‖charNum β (fun _ => p.2 / blockScale (stateCorr β) p.1) (smearCoef β p.1 f)
          - charNum β (fun z => p.2 * smearCoef β p.1 φ z) (smearCoef β p.1 f)‖ ≤ ε := by
  obtain ⟨B, hB0, hB⟩ := exists_cutoff_error hβ hmom hplusb f (T := |t| + 1) (by positivity) hε
  refine ⟨B, hB0, fun φ h1 h2 => ?_⟩
  have ht : ∀ᶠ p : ℝ × ℝ in atTop ×ˢ 𝓝 t, |p.2| ≤ |t| + 1 := by
    have h1 : Tendsto (fun p : ℝ × ℝ => |p.2|) (atTop ×ˢ 𝓝 t) (𝓝 |t|) := tendsto_snd.abs
    exact (h1.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  filter_upwards [tendsto_fst.eventually (hB φ h1 h2), ht] with p hp hpt
  exact hp p.2 hpt

/-- **Convergence of the characteristic numbers.** -/
theorem tendsto_charNum (f : 𝓢(Space, ℝ)) (t : ℝ) :
    Tendsto (fun p : ℝ × ℝ => charNum β (fun _ => p.2 / blockScale (stateCorr β) p.1)
      (smearCoef β p.1 f)) (atTop ×ˢ 𝓝 t) (𝓝 (charLimit β f t)) := by
  refine tendsto_nhds_limUnder (exists_limit_of_near _ fun ε hε => ?_)
  obtain ⟨B, hB0, hB⟩ := exists_cutoff_error_nhds hβ hmom hplusb f t hε
  exact ⟨_, _, tendsto_charNum_cutoff hβ hmom hplusb f (bumpSchwartz B hB0)
    (bumpSchwartz_compact hB0) t, hB _ (abs_bumpSchwartz_le hB0)
      fun x hx => bumpSchwartz_eq_one hB0 hx⟩

/-- The limit is close to the limit at every wide cutoff. -/
theorem exists_cutoffLimit_near (f : 𝓢(Space, ℝ)) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ φ : 𝓢(Space, ℝ), HasCompactSupport φ → (∀ x, |φ x| ≤ 1) →
      (∀ x, ‖x‖ ≤ B → φ x = 1) → ‖charLimit β f t - cutoffLimit β f φ t‖ ≤ ε := by
  obtain ⟨B, hB0, hB⟩ := exists_cutoff_error_nhds hβ hmom hplusb f t hε
  refine ⟨B, hB0, fun φ hφ h1 h2 => ?_⟩
  exact le_of_tendsto ((tendsto_charNum hβ hmom hplusb f t).sub
    (tendsto_charNum_cutoff hβ hmom hplusb f φ hφ t)).norm (hB φ h1 h2)

end Limit

end IsingMag
