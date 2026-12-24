-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.OverlapMoments
public import IsingMag.Radial.OverlapL2

/-!
# Mollified overlaps of two copies of the field

`mollOverlap n φ` is the integral of `φ(x)` times the product of the two independent copies, both
smeared with the bump of radius `1 / (n + 1)` about `x`.  It is square integrable, and the means of
products of mollified overlaps with a square integrable function are integrals over the positions
(`integral_prod_mollOverlap`).
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ENNReal

namespace IsingMag

variable {Δ : ℝ}

/-! ### Translates of a test -/

theorem iteratedFDeriv_translate (f : 𝓢(Space, ℝ)) (n : ℕ) (a x : Space) :
    iteratedFDeriv ℝ n (f.compSubConstCLM ℝ a) x = iteratedFDeriv ℝ n f (x - a) := by
  have h : ⇑(f.compSubConstCLM ℝ a) = fun x => f (x - a) := rfl
  rw [h, iteratedFDeriv_comp_sub]

/-- The translates of a compactly supported test depend continuously on the translation. -/
theorem continuous_translate {f : 𝓢(Space, ℝ)} (hf : HasCompactSupport f) :
    Continuous fun a : Space => f.compSubConstCLM ℝ a := by
  rw [continuous_iff_continuousAt]
  intro a₀
  refine ((schwartz_withSeminorms ℝ Space ℝ).tendsto_nhds _ _).mpr ?_
  rintro ⟨k, n⟩ ε hε
  set D := iteratedFDeriv ℝ n f with hD
  have hDcont : Continuous D := (f.smooth n).continuous_iteratedFDeriv le_rfl
  have hDsupp : HasCompactSupport D := hf.iteratedFDeriv n
  obtain ⟨ρ, hρ⟩ := hDsupp.isCompact.isBounded.exists_norm_le
  have hzero : ∀ y : Space, ρ < ‖y‖ → D y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => absurd (hρ y h) (not_le.mpr hy)
  have hunif := hDsupp.uniformContinuous_of_continuous hDcont
  set M : ℝ := (|ρ| + ‖a₀‖ + 1) ^ k with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp hunif (ε / (2 * M)) (by positivity)
  filter_upwards [Metric.ball_mem_nhds a₀ (lt_min hδ one_pos)] with a ha
  rw [Metric.mem_ball, dist_eq_norm, lt_min_iff] at ha
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n _ (M := ε / 2) (by positivity)
    fun x => ?_) (by linarith)
  have hsub : iteratedFDeriv ℝ n (f.compSubConstCLM ℝ a - f.compSubConstCLM ℝ a₀) x
      = D (x - a) - D (x - a₀) := by
    have h1 : ⇑(f.compSubConstCLM ℝ a - f.compSubConstCLM ℝ a₀)
        = ⇑(f.compSubConstCLM ℝ a) - ⇑(f.compSubConstCLM ℝ a₀) := rfl
    rw [h1, iteratedFDeriv_sub_apply ((SchwartzMap.smooth _ n).contDiffAt)
      ((SchwartzMap.smooth _ n).contDiffAt), iteratedFDeriv_translate, iteratedFDeriv_translate]
  rw [hsub]
  by_cases hx : ‖x‖ ≤ |ρ| + ‖a₀‖ + 1
  · have hd : dist (x - a) (x - a₀) < δ := by
      rw [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
      exact ha.1
    have h1 := (hclose hd).le
    rw [dist_eq_norm] at h1
    calc ‖x‖ ^ k * ‖D (x - a) - D (x - a₀)‖ ≤ M * (ε / (2 * M)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx k) h1 (norm_nonneg _) hM0.le
      _ = ε / 2 := by field_simp
  · rw [not_le] at hx
    have hfar : ∀ v : Space, ‖v‖ ≤ ‖a₀‖ + 1 → D (x - v) = 0 := fun v hv => by
      refine hzero _ ?_
      have h1 := norm_sub_norm_le x v
      linarith [le_abs_self ρ]
    have ha' : ‖a‖ ≤ ‖a₀‖ + 1 := by
      have := norm_sub_norm_le a a₀
      linarith [ha.2]
    rw [hfar a ha', hfar a₀ (by linarith), sub_zero, norm_zero, mul_zero]
    positivity

theorem hasCompactSupport_mollBase (n : ℕ) : HasCompactSupport (mollBase n) :=
  (mollBump n).hasCompactSupport_normed (μ := volume)

theorem measurable_moll_eval (n : ℕ) (i : Fin 2) :
    Measurable fun p : Space × (Fin 2 → TemperedField) => p.2 i (moll n p.1) := by
  refine measurable_uncurry_of_continuous_of_measurable
    (u := fun (x : Space) (ω : Fin 2 → TemperedField) => ω i (moll n x)) (fun ω => ?_) fun x => ?_
  · exact (ω i).continuous.comp (continuous_translate (hasCompactSupport_mollBase n))
  · exact (continuous_field_apply _).measurable.comp (measurable_pi_apply i)

/-! ### Moments of single smears -/

/-- A smeared spin has all moments. -/
theorem radial_memLp_smear (hin : CriticalInputs Δ) (f : 𝓢(Space, ℝ)) {q : ℝ≥0∞} (hq : q ≠ ∞) :
    MemLp (fun T : TemperedField => T f) q criticalFieldLaw := by
  set N : ℕ := 2 * (⌈q.toReal⌉₊ + 1) with hN
  have hqN : q ≤ (N : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hq, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ((Nat.le_ceil _).trans ?_)
    exact_mod_cast (by omega : ⌈q.toReal⌉₊ ≤ N)
  have h1 := (moment_convergence hin 0 N fun _ => f).1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hmeas : AEStronglyMeasurable (fun T : TemperedField => T f) criticalFieldLaw :=
    (continuous_field_apply f).measurable.aestronglyMeasurable
  refine MemLp.mono_exponent ((integrable_norm_rpow_iff hmeas hN0
    (ENNReal.natCast_ne_top N)).mp ?_) hqN
  refine h1.congr (Eventually.of_forall fun T => ?_)
  change T f ^ N = ‖T f‖ ^ (N : ℝ≥0∞).toReal
  rw [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs, hN, pow_mul, pow_mul, sq_abs]

/-- The law of a smear with a bump does not depend on its centre. -/
theorem integral_moll_translate (hin : CriticalInputs Δ) {G : ℝ → ℝ} (hG : Continuous G) (n : ℕ)
    (x : Space) : ∫ T : TemperedField, G (T (moll n x)) ∂criticalFieldLaw
      = ∫ T : TemperedField, G (T (moll n 0)) ∂criticalFieldLaw := by
  let g : Space ≃ᵃⁱ[ℝ] Space := AffineIsometryEquiv.constVAdd ℝ Space (-x)
  have h1 : moll n x = pullTest g (moll n 0) := by
    ext y
    change mollBase n (y - x) = mollBase n (-x + y - 0)
    rw [sub_zero, neg_add_eq_sub]
  rw [h1]
  exact integral_map_field (continuous_pullField g) (euclidean_invariance hin 0 g)
    (G := fun T => G (T (moll n 0))) (hG.comp (continuous_field_apply _))

/-! ### Products of functions of the two copies -/

theorem integrable_two_copies {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {A B : X → ℝ} (hA : Integrable A μ) (hB : Integrable B μ) :
    Integrable (fun ω : Fin 2 → X => A (ω 0) * B (ω 1)) (Measure.pi fun _ => μ) := by
  have h := Integrable.fintype_prod (𝕜 := ℝ) (μ := fun _ : Fin 2 => μ)
    (f := (![A, B] : Fin 2 → X → ℝ)) (fun i => by fin_cases i <;> assumption)
  refine h.congr (Eventually.of_forall fun ω => ?_)
  change ∏ i, _ = _
  rw [Fin.prod_univ_two]
  rfl

/-- The product of the two copies, both smeared with the bump about `x`. -/
noncomputable def bumpProduct (n : ℕ) (x : Space) (ω : Fin 2 → TemperedField) : ℝ :=
  ω 0 (moll n x) * ω 1 (moll n x)

theorem measurable_bumpProduct_uncurry (n : ℕ) :
    Measurable fun p : Space × (Fin 2 → TemperedField) => bumpProduct n p.1 p.2 :=
  (measurable_moll_eval n 0).mul (measurable_moll_eval n 1)

theorem measurable_bumpProduct (n : ℕ) (x : Space) : Measurable (bumpProduct n x) :=
  (measurable_bumpProduct_uncurry n).comp measurable_prodMk_left

theorem prod_le_one_add_sum {κ : Type*} (s : Finset κ) {a : κ → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∏ i ∈ s, a i ≤ 1 + ∑ i ∈ s, a i ^ s.card := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · obtain ⟨j, hj, hmax⟩ := s.exists_max_image a hs
    have h1 : ∏ i ∈ s, a i ≤ a j ^ s.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun i _ => ha i) hmax
    have h2 := Finset.single_le_sum (f := fun i => a i ^ s.card)
      (fun i _ => pow_nonneg (ha i) _) hj
    linarith

/-- Products of smeared products have second moments that are bounded uniformly in the centres. -/
theorem exists_prod_bump_sq_le (hin : CriticalInputs Δ) {m : ℕ} (n : Fin m → ℕ) :
    ∃ K : ℝ, ∀ X : Fin m → Space,
      MemLp (fun ω => ∏ j, bumpProduct (n j) (X j) ω) 2 (copiesLaw (Fin 2)) ∧
        ∫ ω, (∏ j, bumpProduct (n j) (X j) ω) ^ 2 ∂copiesLaw (Fin 2) ≤ K := by
  let M : ℕ → ℝ := fun k => ∫ T : TemperedField, T (moll k 0) ^ (2 * m) ∂criticalFieldLaw
  refine ⟨1 + ∑ j, M (n j) * M (n j), fun X => ?_⟩
  have hpow : ∀ f : 𝓢(Space, ℝ), Integrable (fun T : TemperedField => T f ^ (2 * m))
      criticalFieldLaw := fun f => by
    have h1 := (moment_convergence hin 0 (2 * m) fun _ => f).1
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hterm : ∀ j, Integrable (fun ω => bumpProduct (n j) (X j) ω ^ (2 * m)) (copiesLaw (Fin 2)) ∧
      ∫ ω, bumpProduct (n j) (X j) ω ^ (2 * m) ∂copiesLaw (Fin 2) = M (n j) * M (n j) := fun j => by
    simp only [bumpProduct, mul_pow]
    refine ⟨integrable_two_copies (hpow _) (hpow _), ?_⟩
    rw [copiesLaw, integral_two_copies criticalFieldLaw (fun T => T (moll (n j) (X j)) ^ (2 * m))
      fun T => T (moll (n j) (X j)) ^ (2 * m),
      integral_moll_translate hin (G := fun r => r ^ (2 * m)) (by fun_prop)]
  have hbound : ∀ ω, (∏ j, bumpProduct (n j) (X j) ω) ^ 2
      ≤ 1 + ∑ j, bumpProduct (n j) (X j) ω ^ (2 * m) := fun ω => by
    rw [← Finset.prod_pow]
    have h1 := prod_le_one_add_sum Finset.univ (a := fun j => bumpProduct (n j) (X j) ω ^ 2)
      fun j => sq_nonneg _
    simpa only [← pow_mul, Finset.card_univ, Fintype.card_fin] using h1
  have hint : Integrable (fun ω => 1 + ∑ j, bumpProduct (n j) (X j) ω ^ (2 * m))
      (copiesLaw (Fin 2)) :=
    (integrable_const 1).add (integrable_finsetSum _ fun j _ => (hterm j).1)
  have hmeas : Measurable fun ω => ∏ j, bumpProduct (n j) (X j) ω :=
    Finset.measurable_fun_prod _ fun j _ => measurable_bumpProduct (n j) (X j)
  have hsq : Integrable (fun ω => (∏ j, bumpProduct (n j) (X j) ω) ^ 2) (copiesLaw (Fin 2)) :=
    hint.mono' (hmeas.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hbound ω)
  refine ⟨(memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr hsq, ?_⟩
  refine (integral_mono hsq hint hbound).trans (le_of_eq ?_)
  rw [integral_add (integrable_const 1) (integrable_finsetSum _ fun j _ => (hterm j).1),
    integral_finsetSum _ fun j _ => (hterm j).1]
  simp only [(hterm _).2, integral_const, probReal_univ, one_smul]

/-! ### Mollified overlaps -/

/-- The integral of `φ` times the product of the two copies smeared with bumps. -/
noncomputable def mollOverlap (n : ℕ) (φ : Space → ℝ) (ω : Fin 2 → TemperedField) : ℝ :=
  ∫ x, φ x * bumpProduct n x ω

/-- The means of products of mollified overlaps with a square integrable function are integrals over
the positions. -/
theorem integral_prod_mollOverlap (hin : CriticalInputs Δ) {m : ℕ} (n : Fin m → ℕ)
    {φ : Fin m → Space → ℝ} (hφ : ∀ j, Continuous (φ j)) (hs : ∀ j, HasCompactSupport (φ j))
    {g : (Fin 2 → TemperedField) → ℝ} (hg : MemLp g 2 (copiesLaw (Fin 2))) :
    Integrable (fun ω => (∏ j, mollOverlap (n j) (φ j) ω) * g ω) (copiesLaw (Fin 2)) ∧
    ∫ ω, (∏ j, mollOverlap (n j) (φ j) ω) * g ω ∂copiesLaw (Fin 2)
      = ∫ X : Fin m → Space, (∏ j, φ j (X j))
        * ∫ ω, (∏ j, bumpProduct (n j) (X j) ω) * g ω ∂copiesLaw (Fin 2) := by
  obtain ⟨K, hK⟩ := exists_prod_bump_sq_le hin n
  set π := copiesLaw (Fin 2) with hπ
  let F : (Fin m → Space) × (Fin 2 → TemperedField) → ℝ := fun p =>
    (∏ j, φ j (p.1 j)) * ((∏ j, bumpProduct (n j) (p.1 j) p.2) * g p.2)
  have hφmeas : Measurable fun X : Fin m → Space => ∏ j, φ j (X j) :=
    Finset.measurable_fun_prod _ fun j _ => (hφ j).measurable.comp (measurable_pi_apply j)
  have hbmeas : Measurable fun p : (Fin m → Space) × (Fin 2 → TemperedField) =>
      ∏ j, bumpProduct (n j) (p.1 j) p.2 :=
    Finset.measurable_fun_prod _ fun j _ => by
      have h1 : Measurable fun p : (Fin m → Space) × (Fin 2 → TemperedField) => (p.1 j, p.2) :=
        ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
      exact (measurable_bumpProduct_uncurry (n j)).comp h1
  have hFmeas : AEStronglyMeasurable F (volume.prod π) :=
    (hφmeas.comp measurable_fst).aestronglyMeasurable.mul
      (hbmeas.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd)
  have hpg : ∀ X : Fin m → Space,
      Integrable (fun ω => (∏ j, bumpProduct (n j) (X j) ω) * g ω) π := fun X =>
    (hK X).1.integrable_mul hg
  have hF : Integrable F (volume.prod π) := by
    rw [integrable_prod_iff hFmeas]
    refine ⟨Eventually.of_forall fun X => (hpg X).const_mul (∏ j, φ j (X j)), ?_⟩
    have hφint : Integrable fun X : Fin m → Space => ∏ j, φ j (X j) :=
      Integrable.fintype_prod (𝕜 := ℝ) (f := φ) (μ := fun _ => (volume : Measure Space))
        fun j => (hφ j).integrable_of_hasCompactSupport (hs j)
    refine (hφint.norm.mul_const (K + ∫ ω, g ω ^ 2 ∂π)).mono'
      hFmeas.norm.integral_prod_right' (Eventually.of_forall fun X => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
    have h1 : ∫ ω, ‖F (X, ω)‖ ∂π = ‖∏ j, φ j (X j)‖
        * ∫ ω, ‖(∏ j, bumpProduct (n j) (X j) ω) * g ω‖ ∂π := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun ω => norm_mul _ _)
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (integral_mono (hpg X).norm ((hK X).1.integrable_sq.add hg.integrable_sq)
      fun ω => ?_).trans ?_
    · change ‖(∏ j, bumpProduct (n j) (X j) ω) * g ω‖
        ≤ (∏ j, bumpProduct (n j) (X j) ω) ^ 2 + g ω ^ 2
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg ((∏ j, bumpProduct (n j) (X j) ω) - g ω),
        sq_nonneg ((∏ j, bumpProduct (n j) (X j) ω) + g ω),
        sq_nonneg (∏ j, bumpProduct (n j) (X j) ω), sq_nonneg (g ω)]
    · change ∫ ω, ((∏ j, bumpProduct (n j) (X j) ω) ^ 2 + g ω ^ 2) ∂π ≤ _
      rw [integral_add (hK X).1.integrable_sq hg.integrable_sq]
      exact add_le_add (hK X).2 le_rfl
  have hinner : ∀ ω, ∫ X, F (X, ω) = (∏ j, mollOverlap (n j) (φ j) ω) * g ω := fun ω => by
    have h1 : ∀ X : Fin m → Space, F (X, ω)
        = (∏ j, φ j (X j) * bumpProduct (n j) (X j) ω) * g ω := fun X => by
      change (∏ j, φ j (X j)) * ((∏ j, bumpProduct (n j) (X j) ω) * g ω) = _
      rw [Finset.prod_mul_distrib, mul_assoc]
    simp only [h1]
    rw [integral_mul_const]
    congr 1
    exact integral_fintype_prod_volume_eq_prod (𝕜 := ℝ)
      fun j (x : Space) => φ j x * bumpProduct (n j) x ω
  constructor
  · refine hF.integral_prod_right.congr (Eventually.of_forall fun ω => ?_)
    exact hinner ω
  · have h2 := integral_integral_swap (f := fun X ω => F (X, ω)) hF
    simp only [hinner] at h2
    rw [← h2]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    change ∫ ω, (∏ j, φ j (X j)) * ((∏ j, bumpProduct (n j) (X j) ω) * g ω) ∂π
      = (∏ j, φ j (X j)) * ∫ ω, (∏ j, bumpProduct (n j) (X j) ω) * g ω ∂π
    exact integral_const_mul _ _

theorem measurable_mollOverlap (n : ℕ) {φ : Space → ℝ} (hφ : Continuous φ) :
    Measurable (mollOverlap n φ) := by
  have h1 : Measurable fun p : Space × (Fin 2 → TemperedField) => φ p.1 * bumpProduct n p.1 p.2 :=
    (hφ.measurable.comp measurable_fst).mul (measurable_bumpProduct_uncurry n)
  exact h1.stronglyMeasurable.integral_prod_left'.measurable

theorem memLp_mollOverlap (hin : CriticalInputs Δ) (n : ℕ) {φ : Space → ℝ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) : MemLp (mollOverlap n φ) 2 (copiesLaw (Fin 2)) := by
  rw [memLp_two_iff_integrable_sq (measurable_mollOverlap n hφ).aestronglyMeasurable]
  have h := (integral_prod_mollOverlap hin (fun _ : Fin 2 => n) (φ := fun _ => φ) (fun _ => hφ)
    (fun _ => hs) (memLp_const (1 : ℝ))).1
  refine h.congr (Eventually.of_forall fun ω => ?_)
  simp [sq]

/-- The mean of one mollified overlap times a square integrable function. -/
theorem integral_mollOverlap_mul (hin : CriticalInputs Δ) (n : ℕ) {φ : Space → ℝ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) {g : (Fin 2 → TemperedField) → ℝ}
    (hg : MemLp g 2 (copiesLaw (Fin 2))) :
    ∫ ω, mollOverlap n φ ω * g ω ∂copiesLaw (Fin 2)
      = ∫ x, φ x * ∫ ω, bumpProduct n x ω * g ω ∂copiesLaw (Fin 2) := by
  have h := (integral_prod_mollOverlap hin (fun _ : Fin 1 => n) (φ := fun _ => φ) (fun _ => hφ)
    (fun _ => hs) hg).2
  simp only [Fin.prod_univ_one] at h
  rw [h]
  exact (volume_preserving_funUnique (Fin 1) Space).integral_comp'
    (g := fun x => φ x * ∫ ω, bumpProduct n x ω * g ω ∂copiesLaw (Fin 2))

end IsingMag
