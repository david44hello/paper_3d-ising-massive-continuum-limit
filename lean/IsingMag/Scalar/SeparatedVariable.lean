-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Scalar.Zoom

/-!
# Separated bonds and the variable of a bond

* `BondVariable`: the bounded function `V` of the critical field that approximates the prediction of a bond.
* `BondRule.tendsto_separated`: the mean of a polynomial and separated bonds, in units of `D(r)`, converges to the mean
  of the polynomial and the local fields `a ^ θ V` of the critical field about the points.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace

namespace IsingMag

variable {Δ E b c C : ℝ} {φ : CTest} {Dn : ℝ → ℝ} {I : Type} [DecidableEq I]

/-! ### Two elementary facts -/

/-- A family with approximations that converge converges. -/
theorem tendsto_of_approx {ι : Type*} {l : Filter ι} {f : ι → ℝ} {L : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (g : ι → ℝ) (L' : ℝ), Tendsto g l (𝓝 L') ∧ (∀ᶠ i in l, |f i - g i| ≤ ε) ∧ |L - L'| ≤ ε) :
    Tendsto f l (𝓝 L) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨g, L', h1, h2, h3⟩ := h (ε / 4) (by positivity)
  filter_upwards [h2, Metric.tendsto_nhds.mp h1 (ε / 4) (by positivity)] with i h4 h5
  rw [Real.dist_eq] at h5 ⊢
  have h6 : f i - L = (f i - g i) + (g i - L') + (L' - L) := by ring
  rw [h6]
  have h7 : |L' - L| ≤ ε / 4 := by rwa [abs_sub_comm]
  linarith [abs_add_le (f i - g i + (g i - L')) (L' - L), abs_add_le (f i - g i) (g i - L')]

theorem clip_of_abs_le {M x : ℝ} (h : |x| ≤ M) : clip M x = x := by
  rw [clip, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

theorem abs_clip_diff_le (M x y : ℝ) : |clip M x - clip M y| ≤ |x - y| := by
  have h1 := abs_max_sub_max_le_abs (min M x) (min M y) (-M)
  have h2 := abs_min_sub_min_le_max M x M y
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h2
  rw [clip, clip, max_comm (-M), max_comm (-M)]
  exact h1.trans h2

theorem abs_prod_diff_le {α : Type*} (s : Finset α) {f g : α → ℝ} {M : ℝ} (hM : 1 ≤ M)
    (hf : ∀ i, |f i| ≤ M) (hg : ∀ i, |g i| ≤ M) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ M ^ s.card * ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have h1 : f i * ∏ j ∈ s, f j - g i * ∏ j ∈ s, g j
        = (f i - g i) * ∏ j ∈ s, f j + g i * (∏ j ∈ s, f j - ∏ j ∈ s, g j) := by ring
    have h2 : |∏ j ∈ s, f j| ≤ M ^ s.card := by
      rw [Finset.abs_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hf j
    have h3 : 0 ≤ M := zero_le_one.trans hM
    have h4 : (0 : ℝ) ≤ ∑ j ∈ s, |f j - g j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h5 : M ^ s.card ≤ M ^ (s.card + 1) := pow_le_pow_right₀ hM (Nat.le_succ _)
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, mul_add]
    refine add_le_add ?_ ?_
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (h2.trans h5) (abs_nonneg _)
    · calc |g i| * |∏ j ∈ s, f j - ∏ j ∈ s, g j| ≤ M * (M ^ s.card * ∑ j ∈ s, |f j - g j|) :=
            mul_le_mul (hg i) ih (abs_nonneg _) h3
        _ = M ^ (s.card + 1) * ∑ j ∈ s, |f j - g j| := by rw [pow_succ]; ring

/-! ### Means -/

theorem cNorm_abs (F : (Site → Bool) → ℝ) : cNorm (fun σ => |F σ|) = cNorm F := by
  refine (sq_eq_sq₀ (couplingNorm_nonneg _ _) (couplingNorm_nonneg _ _)).mp ?_
  rw [couplingNorm_sq, couplingNorm_sq]
  simp only [sq_abs]

theorem critMean_abs_mul_le {F G : (Site → Bool) → ℝ} (hF : IsLocal F) (hG : IsLocal G) :
    critMean (fun σ => |F σ| * |G σ|) ≤ cNorm F * cNorm G := by
  have h1 := abs_couplingMean_mul_le (coupling criticalCoupling) hF.abs hG.abs
  rw [show couplingNorm (coupling criticalCoupling) (fun σ => |F σ|) = cNorm F from cNorm_abs F,
    show couplingNorm (coupling criticalCoupling) (fun σ => |G σ|) = cNorm G from cNorm_abs G] at h1
  exact (le_abs_self _).trans h1

theorem isLocal_sum_family {α : Type*} (s : Finset α) {F : α → (Site → Bool) → ℝ} (h : ∀ i, IsLocal (F i)) :
    IsLocal fun σ => ∑ i ∈ s, F i σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLocal_const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add' ih

theorem isLocal_clipProd {r : ℝ} (hr : 0 < r) (s : Finset I) (W : I → TestPoly) (M : ℝ) :
    IsLocal fun σ => ∏ j ∈ s, clip M (polyAt r 0 (W j) σ) :=
  isLocal_prod_family s fun j => (isLocal_polyAt hr 0 (W j)).comp_real (clip M)

theorem abs_clipProd_le {M : ℝ} (hM : 0 ≤ M) (s : Finset I) (u : I → ℝ) : |∏ j ∈ s, clip M (u j)| ≤ M ^ s.card := by
  rw [Finset.abs_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => abs_clip_le hM _

/-- The mean of a polynomial and cut polynomials converges. -/
theorem tendsto_critMean_clip (hin : CriticalInputs Δ) (Q : TestPoly) (s : Finset I) (W : I → TestPoly) {M : ℝ}
    (hM : 0 ≤ M) : Tendsto (fun r => critMean fun σ => polyAt r 0 Q σ * ∏ j ∈ s, clip M (polyAt r 0 (W j) σ)) atTop
      (𝓝 (∫ ω, polyField Q ω * ∏ j ∈ s, clip M (polyField (W j) ω) ∂criticalFieldLaw)) := by
  have hcrit := criticalLimit_critical hin (tendsto_id (α := ℝ) (x := atTop))
  set B := limitMean (Q * Q) with hB
  have hB2 : B = ∫ ω, polyField Q ω ^ 2 ∂criticalFieldLaw := by
    simp only [hB, limitMean, polyField_mul, sq]
  have hB0 : 0 ≤ B := by rw [hB2]; exact integral_nonneg fun _ => sq_nonneg _
  have hQ2 : Integrable (fun ω => polyField Q ω ^ 2) criticalFieldLaw := (memLp_polyField hin Q).integrable_sq
  have hcontW : Continuous fun ω => ∏ j ∈ s, clip M (polyField (W j) ω) :=
    continuous_finset_prod _ fun j _ => (continuous_clip M).comp (continuous_polyField (W j))
  have hMn : 0 ≤ M ^ s.card := pow_nonneg hM _
  refine tendsto_of_approx fun ε hε => ?_
  set L := (B + 1) * (M ^ s.card + 1) / ε with hL
  have hL0 : 0 < L := by positivity
  have hsmall : M ^ s.card * ((B + 1) / L) ≤ ε := by
    rw [hL, div_div_eq_mul_div, mul_div_mul_left _ _ (show B + 1 ≠ 0 by positivity), mul_div_assoc',
      div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨fun r => critMean fun σ => clip L (polyAt r 0 Q σ) * ∏ j ∈ s, clip M (polyAt r 0 (W j) σ),
    ∫ ω, clip L (polyField Q ω) * ∏ j ∈ s, clip M (polyField (W j) ω) ∂criticalFieldLaw, ?_, ?_, ?_⟩
  · have h1 := tendsto_critMean_continuous hin (G := fun ω => clip L (polyField Q ω) * ∏ j ∈ s, clip M (polyField (W j) ω))
      (((continuous_clip L).comp (continuous_polyField Q)).mul hcontW) (K := L * M ^ s.card) fun ω => by
        rw [abs_mul]
        exact mul_le_mul (abs_clip_le hL0.le _) (abs_clipProd_le hM s _) (abs_nonneg _) hL0.le
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    simp only [polyField_blockField hr]
  · filter_upwards [eventually_gt_atTop 0, (hcrit.tendsto_polyAt hin (Q * Q)).eventually_le_const
      (show limitMean (Q * Q) < B + 1 by linarith)] with r hr h2
    simp only [id_eq, polyAt_mul] at h2
    have hl := isLocal_polyAt hr 0 Q
    have hc := isLocal_clipProd hr s W M
    rw [critMean, critMean, ← couplingMean_sub _ (hl.mul' hc) ((hl.comp_real (clip L)).mul' hc)]
    refine (abs_couplingMean_le _ _).trans ?_
    refine le_trans (couplingMean_mono _ (g := fun σ => M ^ s.card / L * (polyAt r 0 Q σ * polyAt r 0 Q σ))
      (isLocal_minus (hl.mul' hc) ((hl.comp_real (clip L)).mul' hc)).abs ((hl.mul' hl).const_mul' _) fun σ => ?_) ?_
    · rw [← sub_mul, abs_mul]
      refine (mul_le_mul (abs_sub_clip_le hL0 _) (abs_clipProd_le hM s _) (abs_nonneg _) (by positivity)).trans
        (le_of_eq ?_)
      ring
    · rw [couplingMean_const_mul]
      refine le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) (le_trans (le_of_eq ?_) hsmall)
      ring
  · have hi1 : Integrable (fun ω => polyField Q ω * ∏ j ∈ s, clip M (polyField (W j) ω)) criticalFieldLaw :=
      (integrable_polyField hin Q).mul_bdd hcontW.aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_clipProd_le hM s _)
    have hi2 : Integrable (fun ω => clip L (polyField Q ω) * ∏ j ∈ s, clip M (polyField (W j) ω)) criticalFieldLaw :=
      Integrable.of_bound (((continuous_clip L).comp (continuous_polyField Q)).mul hcontW).aestronglyMeasurable
        (L * M ^ s.card) (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (abs_clip_le hL0.le _) (abs_clipProd_le hM s _) (abs_nonneg _) hL0.le)
    rw [← integral_sub hi1 hi2]
    refine abs_integral_le_integral_abs.trans ?_
    refine le_trans (integral_mono (hi1.sub hi2).abs (hQ2.const_mul (M ^ s.card / L)) fun ω => ?_) ?_
    · simp only [Pi.sub_apply]
      rw [← sub_mul, abs_mul]
      refine (mul_le_mul (abs_sub_clip_le hL0 _) (abs_clipProd_le hM s _) (abs_nonneg _) (by positivity)).trans
        (le_of_eq ?_)
      ring
    · rw [integral_const_mul, ← hB2]
      refine le_trans (mul_le_mul_of_nonneg_left (show B ≤ B + 1 by linarith) (by positivity))
        (le_trans (le_of_eq ?_) hsmall)
      ring

/-! ### The variable of the bond -/

/-- The bounded function `V` of the critical field that is the limit of the prediction of a bond from the rim. -/
structure BondVariable (Dn : ℝ → ℝ) (V : TemperedField → ℝ) (M : ℝ) : Prop where
  measurable : Measurable V
  one_le : 1 ≤ M
  bound : ∀ ω, |V ω| ≤ M
  rim : ∀ᶠ r in atTop, ∀ e : Site × Fin 3, ∀ σ, |rimBond r e σ| ≤ M * Dn r
  approx : ∀ κ : ℝ, 0 < κ → ∃ W : TestPoly, W ∈ MvPolynomial.supported ℝ outTests ∧
    √(∫ ω, (V ω - polyField W ω) ^ 2 ∂criticalFieldLaw) ≤ κ ∧
    ∀ᶠ r in atTop, ∀ i : Fin 3, cNorm (fun σ => rimBond r (0, i) σ - Dn r * polyAt r 0 W σ) ≤ κ * Dn r

theorem BondRule.exists_bondVariable (h : BondRule b φ Dn c C) (hin : ThermalInputs Δ E) :
    ∃ (V : TemperedField → ℝ) (M : ℝ), BondVariable Dn V M := by
  obtain ⟨V, M, h1, -, h3, h4, h5⟩ := h.exists_variable hin
  refine ⟨V, max 1 M, h1, le_max_left _ _, fun ω => (h3 ω).trans (le_max_right _ _), ?_, h5⟩
  filter_upwards [h4, h.pos] with r h6 h7 e σ
  exact (h6 e σ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h7.le)

theorem Vanishing.eventually_cNorm_le {F : ℝ → (Site → Bool) → ℝ}
    (h : Vanishing atTop (fun _ : ℝ => coupling criticalCoupling) F) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ r in atTop, cNorm (F r) ≤ κ := by
  filter_upwards [(h.lim 2 one_le_two).eventually_le_const (show (0 : ℝ) < κ ^ 2 by positivity)] with r h1
  rw [← couplingNorm_sq_eq] at h1
  exact le_of_sq_le_sq h1 hκ.le

theorem eventually_separated {y : I → Space} {s : Finset I} {a : ℝ} (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * a < ‖y i - y j‖)
    {e : ℝ → I → Site × Fin 3} (he : BondsTend s y e) : ∀ᶠ r in atTop, SeparatedBonds (a * r) s (e r) := by
  classical
  refine (s.eventually_all.mpr fun i hi => s.eventually_all.mpr fun j hj => ?_ :
    ∀ᶠ r in atTop, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * (a * r) + 1 ≤ ‖scaled 1 ((e r i).1 - (e r j).1)‖)
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ h => absurd hij h
  · have h1 : Tendsto (fun r : ℝ => ‖scaled r (e r i).1 - scaled r (e r j).1‖ - r⁻¹) atTop (𝓝 (‖y i - y j‖ - 0)) :=
      ((he i hi).sub (he j hj)).norm.sub tendsto_inv_atTop_zero
    rw [sub_zero] at h1
    filter_upwards [h1.eventually_const_lt (hsep i hi j hj hij), eventually_gt_atTop 0] with r h2 h3 _
    rw [norm_scaled_one_sub h3]
    have h4 : r * (2 * a) < r * (‖scaled r (e r i).1 - scaled r (e r j).1‖ - r⁻¹) := mul_lt_mul_of_pos_left h2 h3
    rw [mul_sub, mul_inv_cancel₀ h3.ne'] at h4
    linarith

theorem eventually_dependsOn_off {y : I → Space} {s : Finset I} {a η : ℝ} (haη : a < η)
    {Q : TestPoly} (hQ : Q ∈ MvPolynomial.supported ℝ (awayTests y s η))
    {e : ℝ → I → Site × Fin 3} (he : BondsTend s y e) :
    ∀ᶠ r in atTop, DependsOn (polyAt r 0 Q) (offBalls (a * r) s (e r)) := by
  filter_upwards [he.eventually_close (sub_pos.mpr haη), eventually_gt_atTop 0] with r h1 h2
  have h0 : awayTests y s η ⊆ {f : CTest | ∀ x, x ∉ {x | ∀ j ∈ s, η < ‖x - y j‖} → f.1 x = 0} := by
    intro f hf x hx
    simp only [mem_setOf_eq, not_forall, not_lt] at hx
    obtain ⟨j, hj, hx⟩ := hx
    exact hf j hj x hx
  refine dependsOn_weaken (dependsOn_polyAt_region (MvPolynomial.supported_mono h0 hQ)) fun w hw j hj => ?_
  · have h3 : η < ‖scaled r w - y j‖ := hw j hj
    have h4 := h1 j hj
    rw [norm_scaled_one_sub h2, mul_comm a r]
    refine mul_le_mul_of_nonneg_left ?_ h2.le
    have h5 := norm_sub_le_norm_sub_add_norm_sub (scaled r w) (scaled r (e r j).1) (y j)
    linarith

/-- Bounded factors may be replaced by cut ones that are close in square mean, on the lattice. -/
theorem critMean_prod_sub_clip_le (s : Finset I) {M NQ κ : ℝ} (hM : 1 ≤ M) {F : (Site → Bool) → ℝ} (hF : IsLocal F)
    {u P : I → (Site → Bool) → ℝ} (hu : ∀ j, IsLocal (u j)) (hP : ∀ j, IsLocal (P j)) (hub : ∀ j σ, |u j σ| ≤ M)
    (hN : cNorm F ≤ NQ) (hd : ∀ j ∈ s, cNorm (fun σ => u j σ - P j σ) ≤ κ) :
    |critMean (fun σ => F σ * ∏ j ∈ s, u j σ) - critMean fun σ => F σ * ∏ j ∈ s, clip M (P j σ)|
      ≤ M ^ s.card * (s.card * (NQ * κ)) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hNQ0 : 0 ≤ NQ := (couplingNorm_nonneg _ _).trans hN
  have hup := isLocal_prod_family s hu
  have hcp : IsLocal fun σ => ∏ j ∈ s, clip M (P j σ) := isLocal_prod_family s fun j => (hP j).comp_real (clip M)
  have hdl : ∀ j, IsLocal fun σ => u j σ - P j σ := fun j => isLocal_minus (hu j) (hP j)
  have hsl : IsLocal fun σ => ∑ j ∈ s, |F σ| * |u j σ - P j σ| := isLocal_sum_family s fun j => hF.abs.mul' (hdl j).abs
  rw [critMean, critMean, ← couplingMean_sub _ (hF.mul' hup) (hF.mul' hcp)]
  refine (abs_couplingMean_le _ _).trans ?_
  refine le_trans (couplingMean_mono _ (g := fun σ => M ^ s.card * ∑ j ∈ s, |F σ| * |u j σ - P j σ|)
    (isLocal_minus (hF.mul' hup) (hF.mul' hcp)).abs (hsl.const_mul' _) fun σ => ?_) ?_
  · rw [← mul_sub, abs_mul, ← Finset.mul_sum, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_prod_diff_le s hM (fun j => hub j σ) fun j => abs_clip_le hM0 _).trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (pow_nonneg hM0 _)
    have h7 := abs_clip_diff_le M (u j σ) (P j σ)
    rwa [clip_of_abs_le (hub j σ)] at h7
  · rw [couplingMean_const_mul, couplingMean_sum _ s _ fun j _ => hF.abs.mul' (hdl j).abs]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM0 _)
    refine (Finset.sum_le_card_nsmul s _ _ fun j hj => (critMean_abs_mul_le hF (hdl j)).trans
      (mul_le_mul hN (hd j hj) (couplingNorm_nonneg _ _) hNQ0)).trans ?_
    rw [nsmul_eq_mul]

/-- Bounded factors may be replaced by cut ones that are close in square mean. -/
theorem integral_prod_sub_clip_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (s : Finset I) {M B κ : ℝ} (hM : 1 ≤ M) (hκ : 0 < κ) (hB1 : 1 ≤ B) {F : Ω → ℝ} (hF : MemLp F 2 μ)
    {u P : I → Ω → ℝ} (hu : ∀ j, Measurable (u j)) (hP : ∀ j, Measurable (P j)) (hP2 : ∀ j, MemLp (P j) 2 μ)
    (hub : ∀ j ω, |u j ω| ≤ M) (hB : ∫ ω, F ω ^ 2 ∂μ ≤ B) (hd : ∀ j, ∫ ω, (u j ω - P j ω) ^ 2 ∂μ ≤ κ ^ 2) :
    |∫ ω, F ω * ∏ j ∈ s, u j ω ∂μ - ∫ ω, F ω * ∏ j ∈ s, clip M (P j ω) ∂μ|
      ≤ M ^ s.card * (s.card * (B * (2 * κ))) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hMn : 0 ≤ M ^ s.card := pow_nonneg hM0 _
  have hdm : ∀ j, Integrable (fun ω => (u j ω - P j ω) ^ 2) μ := fun j =>
    ((MemLp.of_bound (hu j).aestronglyMeasurable M (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hub j ω)).sub (hP2 j)).integrable_sq
  have hF2 : Integrable (fun ω => F ω ^ 2) μ := hF.integrable_sq
  have hbu : ∀ ω, ‖∏ j ∈ s, u j ω‖ ≤ M ^ s.card := fun ω => by
    rw [Real.norm_eq_abs, Finset.abs_prod, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hub j ω
  have hi1 := (hF.integrable one_le_two).mul_bdd (Finset.measurable_fun_prod s fun j _ => hu j).aestronglyMeasurable
    (Eventually.of_forall hbu)
  have hi2 := (hF.integrable one_le_two).mul_bdd (c := M ^ s.card)
    (Finset.measurable_fun_prod s fun j _ => (continuous_clip M).measurable.comp (hP j)).aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_clipProd_le hM0 s _)
  simp only [Function.comp_apply] at hi2
  rw [← integral_sub hi1 hi2]
  refine abs_integral_le_integral_abs.trans ?_
  have hterm : ∀ j, Integrable (fun ω => κ * F ω ^ 2 + κ⁻¹ * (u j ω - P j ω) ^ 2) μ :=
    fun j => (hF2.const_mul κ).add ((hdm j).const_mul κ⁻¹)
  refine le_trans (integral_mono (hi1.sub hi2).abs
    ((integrable_finset_sum s fun j _ => hterm j).const_mul (M ^ s.card)) fun ω => ?_) ?_
  · simp only [Pi.sub_apply]
    rw [← mul_sub, abs_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (abs_prod_diff_le s hM (fun j => hub j ω)
      fun j => abs_clip_le hM0 _) (abs_nonneg _)) ?_
    rw [mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hMn
    have h7 := abs_clip_diff_le M (u j ω) (P j ω)
    rw [clip_of_abs_le (hub j ω)] at h7
    refine (mul_le_mul_of_nonneg_left h7 (abs_nonneg _)).trans ?_
    rw [← sq_abs (F ω), ← sq_abs (u j ω - P j ω)]
    generalize |F ω| = v, |u j ω - P j ω| = w
    have h8 : 0 ≤ κ⁻¹ * (κ * v - w) ^ 2 := by positivity
    have h9 : κ⁻¹ * (κ * v - w) ^ 2 = κ * v ^ 2 + κ⁻¹ * w ^ 2 - 2 * (v * w) := by
      field_simp
      ring
    have h10 : 0 ≤ κ⁻¹ * (κ * v + w) ^ 2 := by positivity
    have h11 : κ⁻¹ * (κ * v + w) ^ 2 = κ * v ^ 2 + κ⁻¹ * w ^ 2 + 2 * (v * w) := by
      field_simp
      ring
    nlinarith
  · rw [integral_const_mul, integral_finset_sum _ fun j _ => hterm j]
    refine mul_le_mul_of_nonneg_left ?_ hMn
    refine (Finset.sum_le_card_nsmul s _ (B * (2 * κ)) fun j _ => ?_).trans (by rw [nsmul_eq_mul])
    rw [integral_add (hF2.const_mul κ) ((hdm j).const_mul κ⁻¹), integral_const_mul, integral_const_mul]
    have h8 := mul_le_mul_of_nonneg_left hB hκ.le
    have h9 := mul_le_mul_of_nonneg_left (hd j) (inv_pos.mpr hκ).le
    rw [sq κ, inv_mul_cancel_left₀ hκ.ne'] at h9
    nlinarith

/-- The mean of a polynomial and normalized predictions of separated bonds. -/
theorem BondRule.tendsto_rims (h : BondRule b φ Dn c C) (hin : ThermalInputs Δ E) {V : TemperedField → ℝ} {M : ℝ}
    (hV : BondVariable Dn V M) {y : I → Space} (s : Finset I) {a : ℝ} (ha : 0 < a) (Q : TestPoly)
    {e : ℝ → I → Site × Fin 3} (he : BondsTend s y e) :
    Tendsto (fun r => critMean fun σ => polyAt r 0 Q σ * ∏ j ∈ s, (Dn (a * r))⁻¹ * rimBond (a * r) (e r j) σ)
      atTop (𝓝 (∫ ω, polyField Q ω * ∏ j ∈ s, V (zoomField Δ a (y j) ω) ∂criticalFieldLaw)) := by
  have hcri := hin.critical
  have hM1 := hV.one_le
  have hcrit := criticalLimit_critical hcri (tendsto_id (α := ℝ) (x := atTop))
  have hta : Tendsto (fun r : ℝ => a * r) atTop atTop := tendsto_id.const_mul_atTop ha
  refine tendsto_of_approx fun ε hε => ?_
  set NQ := |limitMean (Q * Q)| + 2 with hNQ
  have hNQ0 : 0 < NQ := by positivity
  set κ := ε / (2 * (M ^ s.card * (s.card + 1) * NQ)) with hκ
  have hMn : 0 < M ^ s.card := pow_pos (by linarith) _
  have hκ0 : 0 < κ := by positivity
  have hκε : M ^ s.card * (s.card * (NQ * (2 * κ))) ≤ ε := by
    have h1 : M ^ s.card * ((s.card + 1) * (NQ * (2 * κ))) = ε := by
      rw [hκ]
      field_simp
    rw [← h1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hMn.le
  obtain ⟨W, hWs, hW1, hW2⟩ := hV.approx κ hκ0
  set Wm : I → TestPoly := fun j => MvPolynomial.rename (moveTest Δ a (y j)) W with hWm
  refine ⟨_, _, tendsto_critMean_clip hcri Q s Wm (zero_le_one.trans hM1), ?_, ?_⟩
  · have hnear : ∀ j ∈ s, ∀ᶠ r in atTop,
        cNorm (fun σ => polyAt (a * r) (e r j).1 W σ - polyAt r 0 (Wm j) σ) ≤ κ := fun j hj => by
      refine Vanishing.eventually_cNorm_le (hcrit.toScaledFamily.near_polyAt_move hcri ha (ρ := fun r => a * r)
        (x := fun r => (e r j).1) ?_ (he j hj) W) hκ0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with r hr
      rw [id_eq, mul_div_assoc, div_self hr.ne', mul_one]
    filter_upwards [s.eventually_all.mpr hnear, hta.eventually hW2, hta.eventually hV.rim, hta.eventually h.pos,
      eventually_gt_atTop 0, hcrit.eventually_norm_le hcri Q] with r h1 h2 h3 h4 h5 h6
    have har : 0 < a * r := mul_pos ha h5
    have hlu : ∀ j, IsLocal fun σ => (Dn (a * r))⁻¹ * rimBond (a * r) (e r j) σ :=
      fun j => (isLocal_rimBond _ _).const_mul' _
    refine (critMean_prod_sub_clip_le s hM1 (isLocal_polyAt h5 0 Q) hlu (fun j => isLocal_polyAt h5 0 (Wm j))
      (fun j σ => ?_) h6 (κ := 2 * κ) fun j hj => ?_).trans hκε
    · rw [abs_mul, abs_of_pos (inv_pos.mpr h4), inv_mul_le_iff₀ h4, mul_comm (Dn (a * r)) M]
      exact h3 _ σ
    · have h7 : cNorm (fun σ => (Dn (a * r))⁻¹ * rimBond (a * r) (e r j) σ - polyAt (a * r) (e r j).1 W σ) ≤ κ := by
        have h8 : (fun σ => (Dn (a * r))⁻¹ * rimBond (a * r) (e r j) σ - polyAt (a * r) (e r j).1 W σ)
            = fun σ => (Dn (a * r))⁻¹ * (rimBond (a * r) ((e r j).1, (e r j).2) σ
              - Dn (a * r) * polyAt (a * r) (e r j).1 W σ) := by
          funext σ
          rw [mul_sub, inv_mul_cancel_left₀ h4.ne']
        rw [h8, cNorm_const_mul, abs_of_pos (inv_pos.mpr h4), cNorm_rimBond_shift har, inv_mul_le_iff₀ h4,
          mul_comm (Dn (a * r)) κ]
        exact h2 _
      have h9 := cNorm_minus_le (hlu j) (isLocal_polyAt har (e r j).1 W) (isLocal_polyAt h5 0 (Wm j))
      linarith [h1 j hj]
  · refine (integral_prod_sub_clip_le s hM1 hκ0 (B := NQ) ?_ (memLp_polyField hcri Q)
      (fun j => hV.measurable.comp (continuous_zoomField Δ a (y j)).measurable)
      (fun j => (continuous_polyField (Wm j)).measurable) (fun j => memLp_polyField hcri (Wm j))
      (fun j ω => hV.bound _) ?_ fun j => ?_).trans hκε
    · linarith [abs_nonneg (limitMean (Q * Q))]
    · have h1 : ∫ ω, polyField Q ω ^ 2 ∂criticalFieldLaw = limitMean (Q * Q) := by
        simp only [limitMean, polyField_mul, sq]
      rw [h1, hNQ]
      linarith [le_abs_self (limitMean (Q * Q))]
    · have h2 : ∫ ω, (V (zoomField Δ a (y j) ω) - polyField (Wm j) ω) ^ 2 ∂criticalFieldLaw
          = ∫ ω, (V ω - polyField W ω) ^ 2 ∂criticalFieldLaw := by
        conv_rhs => rw [← map_zoomField hcri ha (y j)]
        rw [integral_map (f := fun ω => (V ω - polyField W ω) ^ 2) (continuous_zoomField Δ a (y j)).measurable.aemeasurable
          ((hV.measurable.sub (continuous_polyField W).measurable).pow_const 2).aestronglyMeasurable]
        simp only [polyField_zoomField ha, hWm]
      refine le_trans (le_of_eq h2) ?_
      exact (Real.sqrt_le_left hκ0.le).mp hW1

/-- **The mean of a polynomial and separated bonds.** -/
theorem BondRule.tendsto_separated (h : BondRule b φ Dn c C) (hin : ThermalInputs Δ E) {V : TemperedField → ℝ} {M : ℝ}
    (hV : BondVariable Dn V M) {θ : ℝ}
    (hθ : ∀ a, 0 < a → Tendsto (fun p : ℝ × ℝ => Dn (p.1 * p.2) / Dn p.2) (ratioFilter a) (𝓝 (a ^ θ)))
    {y : I → Space} {s : Finset I} {a η : ℝ} (ha : 0 < a) (haη : a < η)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * a < ‖y i - y j‖) {Q : TestPoly}
    (hQ : Q ∈ MvPolynomial.supported ℝ (awayTests y s η)) {e : ℝ → I → Site × Fin 3} (he : BondsTend s y e) :
    Tendsto (fun r => bondMean Dn r Q s (e r)) atTop
      (𝓝 (∫ ω, polyField Q ω * ∏ j ∈ s, a ^ θ * V (zoomField Δ a (y j) ω) ∂criticalFieldLaw)) := by
  have hta : Tendsto (fun r : ℝ => a * r) atTop atTop := tendsto_id.const_mul_atTop ha
  have hline : Tendsto (fun r : ℝ => Dn (a * r) / Dn r) atTop (𝓝 (a ^ θ)) :=
    (hθ _ ha).comp (tendsto_const_nhds.prodMk tendsto_id : Tendsto (fun r : ℝ => (a, r)) atTop (ratioFilter a))
  have hfin := (hline.pow s.card).mul (h.tendsto_rims hin hV s ha Q he)
  have hval : (a ^ θ) ^ s.card * ∫ ω, polyField Q ω * ∏ j ∈ s, V (zoomField Δ a (y j) ω) ∂criticalFieldLaw
      = ∫ ω, polyField Q ω * ∏ j ∈ s, a ^ θ * V (zoomField Δ a (y j) ω) ∂criticalFieldLaw := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Finset.prod_mul_distrib, Finset.prod_const]
    ring
  rw [hval] at hfin
  refine hfin.congr' ?_
  filter_upwards [eventually_separated hsep he, eventually_dependsOn_off haη hQ he, hta.eventually_ge_atTop 4,
    hta.eventually h.pos, eventually_gt_atTop 0] with r h1 h2 h3 h4 h6
  rw [bondMean, critMean_mul_bonds h3 s h1 (isLocal_polyAt h6 0 Q) h2]
  simp only [Finset.prod_mul_distrib, Finset.prod_const]
  have h7 : (fun σ => polyAt r 0 Q σ * ((Dn (a * r))⁻¹ ^ s.card * ∏ j ∈ s, rimBond (a * r) (e r j) σ))
      = fun σ => (Dn (a * r))⁻¹ ^ s.card * (polyAt r 0 Q σ * ∏ j ∈ s, rimBond (a * r) (e r j) σ) := by
    funext σ
    ring
  rw [h7, critMean, couplingMean_const_mul, ← mul_assoc, ← mul_pow, div_mul_eq_mul_div, mul_inv_cancel₀ h4.ne',
    one_div, inv_pow, inv_mul_eq_div]

end IsingMag
