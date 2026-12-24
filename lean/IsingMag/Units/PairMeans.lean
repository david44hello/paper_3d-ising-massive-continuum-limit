-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.OverlapCold
public import IsingMag.Units.ReturnBound

/-!
# Means over two independent copies

Shifts of both copies, the exchange of the copies, and the bound of the mean of `A(σ) G(σ, τ)` by the bound of
`A` against functions of one copy.  Polynomials of two copies about a site.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E β : ℝ}

theorem pairLaw_eq (β : ℝ) :
    pairLaw β = Measure.pi fun _ => (couplingState (coupling β) : Measure (Site → Bool)) := by
  rw [couplingState_coupling]
  rfl

/-- Continuous functions of two configurations are integrable. -/
theorem integrable_pairLaw {F : (Fin 2 → Site → Bool) → ℝ} (hF : Continuous F) : Integrable F (pairLaw β) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact Integrable.of_bound hF.measurable.aestronglyMeasurable M (Eventually.of_forall fun σ => hM σ (mem_univ σ))

/-- Two configurations as one. -/
def twoConf (σ τ : Site → Bool) : Fin 2 → Site → Bool := ![σ, τ]

theorem continuous_twoConf : Continuous fun p : (Site → Bool) × (Site → Bool) => twoConf p.1 p.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

theorem twoConf_eta (σ : Fin 2 → Site → Bool) : twoConf (σ 0) (σ 1) = σ := by
  funext i
  fin_cases i <;> rfl

theorem integral_pairLaw {F : (Fin 2 → Site → Bool) → ℝ} (hF : Continuous F) :
    ∫ σ, F σ ∂pairLaw β = couplingMean (coupling β) fun σ => couplingMean (coupling β) fun τ => F (twoConf σ τ) := by
  have hc := hF.comp continuous_twoConf
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have h1 := integral_pi_two (couplingState (coupling β) : Measure (Site → Bool))
    (H := fun σ τ => F (twoConf σ τ)) (Integrable.of_bound hc.measurable.aestronglyMeasurable M
      (Eventually.of_forall fun p => hM p (mem_univ p)))
  simp only [twoConf_eta] at h1
  rw [pairLaw_eq]
  exact h1

/-- The exchange of the two copies. -/
def exchangeConf (σ : Fin 2 → Site → Bool) : Fin 2 → Site → Bool := twoConf (σ 1) (σ 0)

theorem continuous_exchangeConf : Continuous exchangeConf := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_apply 1
  · exact continuous_apply 0

theorem integral_exchange {F : (Fin 2 → Site → Bool) → ℝ} (hF : Continuous F) :
    ∫ σ, F (exchangeConf σ) ∂pairLaw β = ∫ σ, F σ ∂pairLaw β := by
  rw [integral_pairLaw (F := fun σ => F (exchangeConf σ)) (hF.comp continuous_exchangeConf), integral_pairLaw hF]
  have hc := hF.comp continuous_twoConf
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact integral_integral_swap (f := fun σ τ => F (twoConf τ σ)) (Integrable.of_bound
    (hc.comp continuous_swap).measurable.aestronglyMeasurable M (Eventually.of_forall fun p => hM (p.2, p.1) (mem_univ _)))

/-- The shift of a configuration by a site. -/
def shiftConf (x : Site) (σ : Site → Bool) : Site → Bool := fun y => σ (y - x)

theorem continuous_shiftConf (x : Site) : Continuous (shiftConf x) := continuous_pi fun y => continuous_apply (y - x)

theorem map_shiftConf (h0 : 0 ≤ β) (x : Site) : (fieldState β 0 : ProbabilityMeasure (Site → Bool)).map
    (shiftConf x) = fieldState β 0 := by
  refine law_ext_of_local fun F hF => ?_
  rw [ProbabilityMeasure.toMeasure_map, integral_map (continuous_shiftConf x).measurable.aemeasurable
    hF.continuous.measurable.aestronglyMeasurable]
  have h1 := couplingMean_shift h0 x hF
  rw [couplingMean, couplingMean, couplingState_coupling] at h1
  exact h1.symm

/-- The shift of both copies. -/
def shiftBoth (x : Site) (σ : Fin 2 → Site → Bool) : Fin 2 → Site → Bool := fun i => shiftConf x (σ i)

theorem continuous_shiftBoth (x : Site) : Continuous (shiftBoth x) :=
  continuous_pi fun i => (continuous_shiftConf x).comp (continuous_apply i)

theorem integral_shiftBoth (h0 : 0 ≤ β) (x : Site) {F : (Fin 2 → Site → Bool) → ℝ} (hF : Continuous F) :
    ∫ σ, F (shiftBoth x σ) ∂pairLaw β = ∫ σ, F σ ∂pairLaw β := by
  have hm : (fieldState β 0 : Measure (Site → Bool)).map (shiftConf x) = (fieldState β 0 : Measure (Site → Bool)) := by
    have h1 := congrArg (fun μ : ProbabilityMeasure (Site → Bool) => (μ : Measure (Site → Bool))) (map_shiftConf h0 x)
    simpa only [ProbabilityMeasure.toMeasure_map] using h1
  have h2 : (pairLaw β).map (shiftBoth x) = pairLaw β := by
    have h3 : MeasurePreserving (shiftConf x) (fieldState β 0 : Measure (Site → Bool))
        (fieldState β 0 : Measure (Site → Bool)) := ⟨(continuous_shiftConf x).measurable, hm⟩
    exact (measurePreserving_pi (fun _ : Fin 2 => (fieldState β 0 : Measure (Site → Bool)))
      (fun _ : Fin 2 => (fieldState β 0 : Measure (Site → Bool))) fun _ => h3).map_eq
  conv_rhs => rw [← h2]
  exact (integral_map (continuous_shiftBoth x).measurable.aemeasurable hF.measurable.aestronglyMeasurable).symm

/-- The mean of `A(σ) G(σ, τ)`, if `A` is bounded by `M` times the norm against the sections of `G`. -/
theorem abs_pair_mean_le {A : (Site → Bool) → ℝ} (hA : Continuous A) {G : (Fin 2 → Site → Bool) → ℝ}
    (hG : Continuous G) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 < N)
    (hAG : ∀ τ, |couplingMean (coupling β) fun σ => A σ * G (twoConf σ τ)|
      ≤ M * couplingNorm (coupling β) fun σ => G (twoConf σ τ))
    (hGN : ∫ σ, G σ ^ 2 ∂pairLaw β ≤ N ^ 2) : |∫ σ, A (σ 0) * G σ ∂pairLaw β| ≤ M * N := by
  have hF : Continuous fun σ : Fin 2 → Site → Bool => A (σ 0) * G σ := (hA.comp (continuous_apply 0)).mul hG
  have hsec : ∀ F : (Fin 2 → Site → Bool) → ℝ, Continuous F →
      Integrable (fun τ => couplingMean (coupling β) fun σ => F (twoConf σ τ))
        (couplingState (coupling β) : Measure (Site → Bool)) := fun F hF => by
    have hc : Continuous fun p : (Site → Bool) × (Site → Bool) => F (twoConf p.2 p.1) :=
      hF.comp (continuous_twoConf.comp continuous_swap)
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact (Integrable.of_bound (μ := (couplingState (coupling β) : Measure (Site → Bool)).prod
      (couplingState (coupling β) : Measure (Site → Bool))) hc.measurable.aestronglyMeasurable B
        (Eventually.of_forall fun p => hB p (mem_univ p))).integral_prod_left
  have h1 : ∀ F : (Fin 2 → Site → Bool) → ℝ, Continuous F → ∫ σ, F σ ∂pairLaw β
      = couplingMean (coupling β) fun τ => couplingMean (coupling β) fun σ => F (twoConf σ τ) := fun F hF => by
    rw [← integral_exchange hF, integral_pairLaw (F := fun σ => F (exchangeConf σ)) (hF.comp continuous_exchangeConf)]
    rfl
  rw [h1 _ hF]
  rw [h1 (fun σ => G σ ^ 2) (hG.pow 2)] at hGN
  have h2 : ∀ τ, |couplingMean (coupling β) fun σ => A σ * G (twoConf σ τ)|
      ≤ M / (2 * N) * (couplingMean (coupling β) fun σ => G (twoConf σ τ) ^ 2) + M * N / 2 := fun τ => by
    refine (hAG τ).trans ?_
    have h3 := couplingNorm_sq (coupling β) fun σ => G (twoConf σ τ)
    rw [← h3]
    set n := couplingNorm (coupling β) fun σ => G (twoConf σ τ)
    have h4 : n ≤ n ^ 2 / (2 * N) + N / 2 := by
      rw [div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (n - N)]
    calc M * n ≤ M * (n ^ 2 / (2 * N) + N / 2) := mul_le_mul_of_nonneg_left h4 hM
      _ = _ := by ring
  have h5 := hsec (fun σ => G σ ^ 2) (hG.pow 2)
  have h6 := hsec _ hF
  calc |couplingMean (coupling β) fun τ => couplingMean (coupling β) fun σ => A σ * G (twoConf σ τ)|
      ≤ ∫ τ, |couplingMean (coupling β) fun σ => A σ * G (twoConf σ τ)| ∂(couplingState (coupling β) : Measure (Site → Bool)) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ τ, (M / (2 * N) * (couplingMean (coupling β) fun σ => G (twoConf σ τ) ^ 2) + M * N / 2)
          ∂(couplingState (coupling β) : Measure (Site → Bool)) :=
        integral_mono h6.abs ((h5.const_mul _).add (integrable_const _)) h2
    _ = M / (2 * N) * (couplingMean (coupling β) fun τ => couplingMean (coupling β) fun σ => G (twoConf σ τ) ^ 2)
          + M * N / 2 := by
        rw [integral_add (h5.const_mul _) (integrable_const _), integral_const_mul, integral_const, probReal_univ,
          one_smul]
        rfl
    _ ≤ M / (2 * N) * N ^ 2 + M * N / 2 := by gcongr
    _ = M * N := by field_simp; ring

/-! ### Polynomials of two copies on the lattice -/

/-- A polynomial of two copies, about the origin at the radius `r`. -/
noncomputable def pairAt (r : ℝ) (Z : FieldPoly (Fin 2)) (σ : Fin 2 → Site → Bool) : ℝ :=
  MvPolynomial.eval (fun y : Fin 2 × OffTest => smearAt r 0 y.2.1 (σ y.1)) Z

theorem fieldEval_blockPair {r : ℝ} (hr : 1 ≤ r) (Z : FieldPoly (Fin 2)) (σ : Fin 2 → Site → Bool) :
    fieldEval Z (blockPair r σ) = pairAt r Z σ := by
  rw [fieldEval, pairAt]
  congr 1
  congr 1
  funext y
  exact blockField_smearAt hr (σ y.1) y.2.1

theorem continuous_pairAt {r : ℝ} (hr : 0 < r) (Z : FieldPoly (Fin 2)) : Continuous (pairAt r Z) := by
  refine (MvPolynomial.continuous_eval Z).comp (continuous_pi fun y => ?_)
  exact (smearAt_eq_sum hr 0 (OffTest.toC y.2)).continuous.comp (continuous_apply y.1)

theorem pairAt_mul (r : ℝ) (Z W : FieldPoly (Fin 2)) (σ : Fin 2 → Site → Bool) :
    pairAt r (Z * W) σ = pairAt r Z σ * pairAt r W σ := map_mul _ Z W

theorem pairAt_sub (r : ℝ) (Z W : FieldPoly (Fin 2)) (σ : Fin 2 → Site → Bool) :
    pairAt r (Z - W) σ = pairAt r Z σ - pairAt r W σ := map_sub _ Z W

/-- A polynomial of one copy as a polynomial of the copy `i`. -/
noncomputable def ofCopy (i : Fin 2) : FieldPoly (Fin 1) →ₐ[ℝ] FieldPoly (Fin 2) :=
  MvPolynomial.rename fun x => (i, x.2)

theorem pairAt_ofCopy (r : ℝ) (i : Fin 2) (p : FieldPoly (Fin 1)) (σ : Fin 2 → Site → Bool) :
    pairAt r (ofCopy i p) σ = polyAt r 0 (toTest p) (σ i) := by
  rw [pairAt, ofCopy, MvPolynomial.eval_rename, polyAt, toTest, MvPolynomial.eval_rename]
  rfl

/-- The section of a polynomial of two copies is a local function that depends on the region of the tests. -/
theorem pairAt_section {r : ℝ} (hr : 0 < r) {U : Set Space} {Z : FieldPoly (Fin 2)} (hZ : InRegion U Z)
    (τ : Site → Bool) : IsLocal (fun σ => pairAt r Z (twoConf σ τ)) ∧
      DependsOn (fun σ => pairAt r Z (twoConf σ τ)) {y | scaled r y ∈ U} := by
  classical
  constructor
  · clear hZ
    induction Z using MvPolynomial.induction_on with
    | C a => simpa only [pairAt, MvPolynomial.eval_C] using isLocal_const a
    | add p q hp hq =>
      simp only [pairAt, map_add] at hp hq ⊢
      exact hp.add' hq
    | mul_X p y hp =>
      simp only [pairAt, map_mul, MvPolynomial.eval_X] at hp ⊢
      refine hp.mul' ?_
      obtain ⟨i, f⟩ := y
      fin_cases i
      · exact smearAt_eq_sum hr 0 (OffTest.toC f)
      · change IsLocal fun _ : Site → Bool => smearAt r 0 f.1 τ
        exact isLocal_const _
  · intro σ σ' h
    refine MvPolynomial.eval₂Hom_congr' rfl (fun y hy _ => ?_) rfl
    have h1 := MvPolynomial.mem_supported.mp hZ hy
    obtain ⟨i, f⟩ := y
    fin_cases i
    · change smearAt r 0 f.1 σ = smearAt r 0 f.1 σ'
      simp only [smearAt, sub_zero]
      congr 1
      refine tsum_congr fun z => ?_
      by_cases hz : scaled r z ∈ U
      · rw [h z hz]
      · rw [image_eq_zero_of_notMem_tsupport fun h2 => hz (h1 h2), zero_mul, zero_mul]
    · rfl

end IsingMag
