-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.FilterTransport

/-!
# Mixing for limits in mean of polynomials of a shell

A limit in mean of polynomials of a shell, multiplied with a polynomial outside a larger ball and one
inside a smaller ball, has an absolute mean that is at most a constant times the product of the three
absolute means.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace

namespace IsingMag

namespace OverlapFilter

variable {Δ : ℝ} {n : ℕ}

/-- Three regions: outside, a shell, and inside. -/
theorem three_mixing (hmix : FieldMixing) (n : ℕ) {a' a b b' : ℝ} (ha' : 0 < a') (haa : a' < a)
    (hab : a ≤ b) (hbb : b < b') : ∃ K : ℝ, 0 < K ∧ ∀ A p B : FieldPoly (Fin n),
      InRegion (outerRegion b') A → InRegion (closedShell a b) p → InRegion (innerRegion a') B →
        absMean (A * p * B) ≤ K * (absMean A * absMean B) * absMean p := by
  have hb : 0 < b := ha'.trans (haa.trans_le hab)
  obtain ⟨C₁, hC₁, h₁⟩ := hmix n (b' / b) ((one_lt_div hb).mpr hbb)
  obtain ⟨C₂, hC₂, h₂⟩ := hmix n (a / a') ((one_lt_div ha').mpr haa)
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun A p B hA hp hB => ?_⟩
  have h3 := h₂ a' B p ha' hB (by
    rw [div_mul_cancel₀ _ ha'.ne']
    exact region_mono (fun x hx => hx.1) hp)
  have h4 := h₁ b (B * p) A hb (region_mul (region_mono (fun x hx => (show ‖x‖ ≤ a' from hx).trans
    (haa.le.trans hab)) hB) (region_mono (fun x hx => hx.2) hp)) (by
    rw [div_mul_cancel₀ _ hb.ne']; exact hA)
  have h0 (q : FieldPoly (Fin n)) : 0 ≤ absMean q := integral_nonneg fun ω => abs_nonneg _
  calc absMean (A * p * B) = absMean (B * p * A) := by congr 1; ring
    _ ≤ C₁ * absMean (B * p) * absMean A := h4
    _ ≤ C₁ * (C₂ * absMean B * absMean p) * absMean A := by
        gcongr
        exact h0 A
    _ = _ := by ring

/-! ### Limits in mean -/

theorem error_integrable (hint : PolyIntegrable) {q : (Fin n → TemperedField) → ℝ}
    (hq : Integrable q (copiesLaw (Fin n))) (p : FieldPoly (Fin n)) :
    Integrable (fun ω => |q ω - fieldEval p ω|) (copiesLaw (Fin n)) :=
  (hq.sub (poly_integrable' hint p)).abs

theorem abs_integrable {q : (Fin n → TemperedField) → ℝ} (hq : Integrable q (copiesLaw (Fin n))) :
    Integrable (fun ω => |q ω|) (copiesLaw (Fin n)) := hq.abs

theorem closure_poly (hint : PolyIntegrable) {U : Set Space} {p : FieldPoly (Fin n)}
    (hp : InRegion U p) : InMeanClosure n U (fieldEval p) :=
  ⟨poly_integrable' hint p, fun ε hε => ⟨p, hp, by simpa using hε⟩⟩

theorem closure_mono {U V : Set Space} (hUV : U ⊆ V) {q : (Fin n → TemperedField) → ℝ}
    (hq : InMeanClosure n U q) : InMeanClosure n V q :=
  ⟨hq.1, fun ε hε => (hq.2 ε hε).imp fun _ hp => ⟨region_mono hUV hp.1, hp.2⟩⟩

theorem closure_sub (hint : PolyIntegrable) {U : Set Space} {q q' : (Fin n → TemperedField) → ℝ}
    (hq : InMeanClosure n U q) (hq' : InMeanClosure n U q') :
    InMeanClosure n U fun ω => q ω - q' ω := by
  refine ⟨hq.1.sub hq'.1, fun ε hε => ?_⟩
  obtain ⟨p, hp, h⟩ := hq.2 (ε / 2) (half_pos hε)
  obtain ⟨p', hp', h'⟩ := hq'.2 (ε / 2) (half_pos hε)
  refine ⟨p - p', region_sub hp hp', ?_⟩
  have h1 : ∫ ω, |q ω - q' ω - fieldEval (p - p') ω| ∂copiesLaw (Fin n)
      ≤ ∫ ω, (|q ω - fieldEval p ω| + |q' ω - fieldEval p' ω|) ∂copiesLaw (Fin n) := by
    refine integral_mono ((hq.1.sub hq'.1).sub (poly_integrable' hint _)).abs
      ((error_integrable hint hq.1 p).add (error_integrable hint hq'.1 p'))
      fun ω => ?_
    change |q ω - q' ω - fieldEval (p - p') ω| ≤ |q ω - fieldEval p ω| + |q' ω - fieldEval p' ω|
    rw [eval_sub, show q ω - q' ω - (fieldEval p ω - fieldEval p' ω)
      = (q ω - fieldEval p ω) - (q' ω - fieldEval p' ω) by ring]
    exact abs_sub _ _
  rw [integral_add (error_integrable hint hq.1 p) (error_integrable hint hq'.1 p')] at h1
  linarith

/-- A sequence of polynomials that converges in mean. -/
theorem closure_seq {U : Set Space} {q : (Fin n → TemperedField) → ℝ} (hq : InMeanClosure n U q) :
    ∃ p : ℕ → FieldPoly (Fin n), (∀ k, InRegion U (p k)) ∧
      (∀ k, ∫ ω, |q ω - fieldEval (p k) ω| ∂copiesLaw (Fin n) < 1 / ((k : ℝ) + 1)) ∧
      Tendsto (fun k => ∫ ω, |q ω - fieldEval (p k) ω| ∂copiesLaw (Fin n)) atTop (𝓝 0) := by
  choose p hp h using fun k : ℕ => hq.2 (1 / ((k : ℝ) + 1)) (by positivity)
  exact ⟨p, hp, h, squeeze_zero (fun k => integral_nonneg fun ω => abs_nonneg _) (fun k => (h k).le)
    tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- Mixing for a limit in mean of polynomials of a shell. -/
theorem closure_mixing (hint : PolyIntegrable) {a b : ℝ} {K : ℝ} (hK : 0 < K)
    {A B : FieldPoly (Fin n)}
    (hmix : ∀ p : FieldPoly (Fin n), InRegion (closedShell a b) p →
      absMean (A * p * B) ≤ K * (absMean A * absMean B) * absMean p)
    {q : (Fin n → TemperedField) → ℝ} (hq : InMeanClosure n (closedShell a b) q) :
    Integrable (fun ω => fieldEval A ω * q ω * fieldEval B ω) (copiesLaw (Fin n)) ∧
      ∫ ω, |fieldEval A ω * q ω * fieldEval B ω| ∂copiesLaw (Fin n)
        ≤ K * (absMean A * absMean B) * ∫ ω, |q ω| ∂copiesLaw (Fin n) := by
  set μ := copiesLaw (Fin n) with hμ
  obtain ⟨p, hpU, hp, hp0⟩ := closure_seq hq
  have hpi (k : ℕ) : Integrable (fieldEval (p k)) μ := poly_integrable' hint (p k)
  obtain ⟨ns, hns, hae⟩ := exists_subseq_ae (fun k => hq.1.sub (hpi k)) hp0
  set D := K * (absMean A * absMean B) with hD
  have h0 (r : FieldPoly (Fin n)) : 0 ≤ absMean r := integral_nonneg fun ω => abs_nonneg _
  have hD0 : 0 ≤ D := mul_nonneg hK.le (mul_nonneg (h0 A) (h0 B))
  have hmeas : AEStronglyMeasurable (fun ω => fieldEval A ω * q ω * fieldEval B ω) μ :=
    ((hint n A).1.aestronglyMeasurable.mul hq.1.aestronglyMeasurable).mul
      (hint n B).1.aestronglyMeasurable
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => fieldEval (A * p (ns k) * B) ω) atTop
      (𝓝 (fieldEval A ω * q ω * fieldEval B ω)) := by
    filter_upwards [hae] with ω hω
    simp only [eval_mul]
    have h1 : Tendsto (fun k => fieldEval (p (ns k)) ω) atTop (𝓝 (q ω)) := by
      have h2 := hω.const_sub (q ω)
      simpa using h2
    exact (h1.const_mul _).mul_const _
  have hnorm (r : FieldPoly (Fin n)) : eLpNorm (fieldEval r) 1 μ = ENNReal.ofReal (absMean r) := by
    rw [eLpNorm_one_eq_lintegral_enorm (poly_integrable' hint r).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (poly_integrable' hint r)]
    rfl
  have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 1)
    (fun k => (hint n (A * p (ns k) * B)).1.aestronglyMeasurable) _ hmeas hlim
  have hpk (k : ℕ) : absMean (p k) ≤ ∫ ω, |q ω| ∂μ + ∫ ω, |q ω - fieldEval (p k) ω| ∂μ := by
    rw [← integral_add (abs_integrable hq.1) (error_integrable hint hq.1 (p k))]
    refine integral_mono (hpi k).abs
      ((abs_integrable hq.1).add (error_integrable hint hq.1 (p k))) fun ω => ?_
    have h1 := abs_sub (q ω) (q ω - fieldEval (p k) ω)
    rwa [sub_sub_cancel] at h1
  have hbound : eLpNorm (fun ω => fieldEval A ω * q ω * fieldEval B ω) 1 μ
      ≤ ENNReal.ofReal (D * ∫ ω, |q ω| ∂μ) := by
    refine hfatou.trans ?_
    have h1 : Tendsto (fun k => ENNReal.ofReal
        (D * (∫ ω, |q ω| ∂μ + ∫ ω, |q ω - fieldEval (p (ns k)) ω| ∂μ))) atTop
        (𝓝 (ENNReal.ofReal (D * ∫ ω, |q ω| ∂μ))) := by
      refine ENNReal.tendsto_ofReal ?_
      have h2 := ((hp0.comp hns.tendsto_atTop).const_add (∫ ω, |q ω| ∂μ)).const_mul D
      simpa using h2
    rw [← h1.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
    rw [hnorm]
    refine ENNReal.ofReal_le_ofReal ((hmix _ (hpU _)).trans ?_)
    exact mul_le_mul_of_nonneg_left (hpk (ns k)) hD0
  have hInt : Integrable (fun ω => fieldEval A ω * q ω * fieldEval B ω) μ :=
    memLp_one_iff_integrable.mp (hbound.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hInt, ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm hmeas, ← ofReal_integral_norm_eq_lintegral_enorm hInt] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hD0 (integral_nonneg fun ω => abs_nonneg _))).mp
    hbound

end OverlapFilter

end IsingMag
