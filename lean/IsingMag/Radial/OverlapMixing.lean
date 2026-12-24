-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.OverlapFilter

/-!
# Products of overlaps in disjoint balls

Limits in mean square of polynomials in disjoint balls can be multiplied: by the mixing bound the second
moment of the product is at most a constant times the product of the second moments
(`mixing_sq`), and products of convergent sequences converge in mean square (`tendsto_prod_sq`).
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ENNReal

namespace IsingMag

variable {Δ : ℝ}

/-- `q` is a limit in mean square of polynomials with tests supported in `U`. -/
def IsSqLimit (U : Set Space) (q : (Fin 2 → TemperedField) → ℝ) : Prop :=
  MemLp q 2 (copiesLaw (Fin 2)) ∧ ∀ ε : ℝ, 0 < ε → ∃ p : FieldPoly (Fin 2), InRegion U p ∧
    ∫ ω, (q ω - fieldEval p ω) ^ 2 ∂copiesLaw (Fin 2) < ε

theorem IsSqLimit.sub (hin : CriticalInputs Δ) {U : Set Space} {q q' : (Fin 2 → TemperedField) → ℝ}
    (hq : IsSqLimit U q) (hq' : IsSqLimit U q') : IsSqLimit U fun ω => q ω - q' ω := by
  refine ⟨hq.1.sub hq'.1, fun ε hε => ?_⟩
  obtain ⟨p, hp, h1⟩ := hq.2 (ε / 4) (by positivity)
  obtain ⟨p', hp', h2⟩ := hq'.2 (ε / 4) (by positivity)
  refine ⟨p - p', Subalgebra.sub_mem _ hp hp', ?_⟩
  have e1 : MemLp (fun ω => q ω - fieldEval p ω) 2 (copiesLaw (Fin 2)) :=
    hq.1.sub (memLp_fieldEval hin p)
  have e2 : MemLp (fun ω => -(q' ω - fieldEval p' ω)) 2 (copiesLaw (Fin 2)) :=
    (hq'.1.sub (memLp_fieldEval hin p')).neg
  have h3 := integral_add_sq_le e1 e2
  have h4 : ∀ ω, (q ω - fieldEval p ω + -(q' ω - fieldEval p' ω)) ^ 2
      = (q ω - q' ω - fieldEval (p - p') ω) ^ 2 := fun ω => by rw [fieldEval_sub]; ring
  simp only [h4, neg_sq] at h3
  linarith

theorem IsSqLimit.mono {U U' : Set Space} (h : U ⊆ U') {q : (Fin 2 → TemperedField) → ℝ}
    (hq : IsSqLimit U q) : IsSqLimit U' q :=
  ⟨hq.1, fun ε hε => let ⟨p, hp, h1⟩ := hq.2 ε hε; ⟨p, hp.mono h, h1⟩⟩

theorem IsSqLimit.exists_seq {U : Set Space} {q : (Fin 2 → TemperedField) → ℝ} (hq : IsSqLimit U q) :
    ∃ p : ℕ → FieldPoly (Fin 2), (∀ n, InRegion U (p n)) ∧
      Tendsto (fun n => ∫ ω, (fieldEval (p n) ω - q ω) ^ 2 ∂copiesLaw (Fin 2)) atTop (𝓝 0) := by
  choose p hp h using fun n : ℕ => hq.2 (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨p, hp, squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) (fun n => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat⟩
  refine le_trans (le_of_eq ?_) (h n).le
  exact integral_congr_ae (Eventually.of_forall fun ω => sub_sq_comm _ _)

/-! ### Second moments of products -/

/-- The bound of the mixing statement for one family of balls. -/
def BallMixing {m : ℕ} (x : Fin m → Space) (r C : ℝ) : Prop :=
  ∀ F : Fin m → FieldPoly (Fin 2), (∀ j, InRegion (Metric.closedBall (x j) r) (F j)) →
    absMean (∏ j, F j) ≤ C * ∏ j, absMean (F j)

theorem poly_prod_sq_le {m : ℕ} {x : Fin m → Space} {r C : ℝ} (hmix : BallMixing x r C)
    (p : Fin m → FieldPoly (Fin 2)) (hp : ∀ j, InRegion (Metric.closedBall (x j) r) (p j)) :
    ∫ ω, (∏ j, fieldEval (p j) ω) ^ 2 ∂copiesLaw (Fin 2)
      ≤ C * ∏ j, ∫ ω, fieldEval (p j) ω * fieldEval (p j) ω ∂copiesLaw (Fin 2) := by
  have h := hmix (fun j => p j * p j) fun j => Subalgebra.mul_mem _ (hp j) (hp j)
  have h1 : ∀ j, absMean (p j * p j)
      = ∫ ω, fieldEval (p j) ω * fieldEval (p j) ω ∂copiesLaw (Fin 2) := fun j => by
    rw [absMean]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change |fieldEval (p j * p j) ω| = _
    rw [fieldEval_mul, abs_mul_self]
  have h2 : absMean (∏ j, p j * p j)
      = ∫ ω, (∏ j, fieldEval (p j) ω) ^ 2 ∂copiesLaw (Fin 2) := by
    rw [absMean]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change |fieldEval (∏ j, p j * p j) ω| = _
    rw [fieldEval_prod]
    simp only [fieldEval_mul, Finset.prod_mul_distrib, abs_mul_self]
    rw [sq]
  simpa only [h1, h2] using h

/-- Second moments of products of limits in disjoint balls. -/
theorem mixing_sq (hin : CriticalInputs Δ) {m : ℕ} {x : Fin m → Space} {r C : ℝ}
    (hmix : BallMixing x r C) {q : Fin m → (Fin 2 → TemperedField) → ℝ}
    (hq : ∀ j, IsSqLimit (Metric.closedBall (x j) r) (q j)) :
    MemLp (fun ω => ∏ j, q j ω) 2 (copiesLaw (Fin 2)) ∧
      ∫ ω, (∏ j, q j ω) ^ 2 ∂copiesLaw (Fin 2)
        ≤ C * ∏ j, ∫ ω, q j ω * q j ω ∂copiesLaw (Fin 2) := by
  choose p hp hlim using fun j => (hq j).exists_seq
  have hpL : ∀ j n, MemLp (fieldEval (p j n)) 2 (copiesLaw (Fin 2)) := fun j n =>
    memLp_fieldEval hin (p j n)
  obtain ⟨ns, hns, hae⟩ := exists_subseq_ae hpL (fun j => (hq j).1) hlim
  set B : ℝ := C * ∏ j, ∫ ω, q j ω * q j ω ∂copiesLaw (Fin 2) with hB
  have hmom : Tendsto (fun k => C * ∏ j, ∫ ω, fieldEval (p j (ns k)) ω * fieldEval (p j (ns k)) ω
      ∂copiesLaw (Fin 2)) atTop (𝓝 B) :=
    (tendsto_finsetProd Finset.univ fun j _ => (tendsto_integral_mul (hpL j) (hpL j) (hq j).1 (hq j).1
      (hlim j) (hlim j)).comp hns.tendsto_atTop).const_mul C
  have hmeas : AEStronglyMeasurable (fun ω => ∏ j, q j ω) (copiesLaw (Fin 2)) :=
    Finset.aestronglyMeasurable_fun_prod _ fun j _ => (hq j).1.aestronglyMeasurable
  have hpm : ∀ k, Measurable fun ω => ∏ j, fieldEval (p j (ns k)) ω := fun k =>
    Finset.measurable_fun_prod _ fun j _ => (poly_integrable hin 2 _).1
  have hpint : ∀ k, Integrable (fun ω => (∏ j, fieldEval (p j (ns k)) ω) ^ 2) (copiesLaw (Fin 2)) :=
    fun k => by
      have h1 := (memLp_fieldEval hin (∏ j, p j (ns k))).integrable_sq
      simpa only [fieldEval_prod] using h1
  have hfatou : ∫⁻ ω, ENNReal.ofReal ((∏ j, q j ω) ^ 2) ∂copiesLaw (Fin 2) ≤ ENNReal.ofReal B := by
    have h1 : ∫⁻ ω, ENNReal.ofReal ((∏ j, q j ω) ^ 2) ∂copiesLaw (Fin 2)
        = ∫⁻ ω, liminf (fun k => ENNReal.ofReal ((∏ j, fieldEval (p j (ns k)) ω) ^ 2)) atTop
          ∂copiesLaw (Fin 2) := by
      refine lintegral_congr_ae (hae.mono fun ω hω => ?_)
      exact ((ENNReal.tendsto_ofReal
        ((tendsto_finsetProd Finset.univ fun j _ => hω j).pow 2)).liminf_eq).symm
    rw [h1]
    refine (lintegral_liminf_le fun k => ((hpm k).pow_const 2).ennreal_ofReal).trans ?_
    refine le_trans (liminf_le_liminf (Eventually.of_forall fun k => ?_))
      (ENNReal.tendsto_ofReal hmom).liminf_eq.le
    rw [← ofReal_integral_eq_lintegral_ofReal (hpint k) (Eventually.of_forall fun ω => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (poly_prod_sq_le hmix _ fun j => hp j (ns k))
  have hB0 : 0 ≤ B := ge_of_tendsto' hmom fun k =>
    (integral_nonneg fun ω => sq_nonneg _).trans (poly_prod_sq_le hmix _ fun j => hp j (ns k))
  have hsq : Integrable (fun ω => (∏ j, q j ω) ^ 2) (copiesLaw (Fin 2)) := by
    refine ⟨hmeas.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg _)]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hmeas).mpr hsq, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun ω => sq_nonneg _)] at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff hB0).mp hfatou

/-- Products of sequences that converge in mean square in disjoint balls converge in mean square. -/
theorem tendsto_prod_sq (hin : CriticalInputs Δ) {m : ℕ} {x : Fin m → Space} {r C : ℝ}
    (hmix : BallMixing x r C) {q : Fin m → (Fin 2 → TemperedField) → ℝ}
    (hq : ∀ j, IsSqLimit (Metric.closedBall (x j) r) (q j))
    {F : Fin m → ℕ → (Fin 2 → TemperedField) → ℝ}
    (hF : ∀ j n, IsSqLimit (Metric.closedBall (x j) r) (F j n))
    (hlim : ∀ j, Tendsto (fun n => ∫ ω, (F j n ω - q j ω) ^ 2 ∂copiesLaw (Fin 2)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, (∏ j, F j n ω - ∏ j, q j ω) ^ 2 ∂copiesLaw (Fin 2)) atTop (𝓝 0) := by
  classical
  -- the factors of the expansion
  let h : Finset (Fin m) → ℕ → Fin m → (Fin 2 → TemperedField) → ℝ := fun s n j ω =>
    if j ∈ s then F j n ω - q j ω else q j ω
  have hh : ∀ s n j, IsSqLimit (Metric.closedBall (x j) r) (h s n j) := fun s n j => by
    by_cases hj : j ∈ s
    · simp only [h, hj, ite_true]
      exact (hF j n).sub hin (hq j)
    · simp only [h, hj, ite_false]
      exact hq j
  have hexp : ∀ n ω, ∏ j, F j n ω - ∏ j, q j ω
      = ∑ s ∈ Finset.univ.powerset.erase ∅, ∏ j, h s n j ω := fun n ω => by
    have h1 : ∏ j, F j n ω = ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset, ∏ j, h s n j ω := by
      have h2 : ∀ j, F j n ω = (F j n ω - q j ω) + q j ω := fun j => by ring
      rw [Finset.prod_congr rfl fun j _ => h2 j, Finset.prod_add]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.prod_sdiff (Finset.subset_univ s), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun j hj => ?_
        simp only [h, (Finset.mem_sdiff.mp hj).2, ite_false]
      · refine Finset.prod_congr rfl fun j hj => ?_
        simp only [h, hj, ite_true]
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
    simp [h]
  have hterm : ∀ s ∈ (Finset.univ : Finset (Fin m)).powerset.erase ∅,
      Tendsto (fun n => ∫ ω, (∏ j, h s n j ω) ^ 2 ∂copiesLaw (Fin 2)) atTop (𝓝 0) := fun s hs => by
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hs)
    have h1 : Tendsto (fun n => C * ∏ j, ∫ ω, h s n j ω * h s n j ω ∂copiesLaw (Fin 2)) atTop
        (𝓝 (C * ∏ j, if j ∈ s then 0 else ∫ ω, q j ω * q j ω ∂copiesLaw (Fin 2))) := by
      refine (tendsto_finsetProd Finset.univ fun j _ => ?_).const_mul C
      by_cases hj : j ∈ s
      · simp only [h, hj, ite_true]
        simpa only [sq] using hlim j
      · simp only [h, hj, ite_false]
        exact tendsto_const_nhds
    have hz : (∏ j, if j ∈ s then 0 else ∫ ω, q j ω * q j ω ∂copiesLaw (Fin 2)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, ite_true])
    rw [hz, mul_zero] at h1
    exact squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _)
      (fun n => (mixing_sq hin hmix (hh s n)).2) h1
  have hsum := (tendsto_finsetSum _ hterm).const_mul
    ((((Finset.univ : Finset (Fin m)).powerset.erase ∅).card : ℕ) : ℝ)
  rw [Finset.sum_const_zero, mul_zero] at hsum
  refine squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) (fun n => ?_) hsum
  have hint : ∀ s, Integrable (fun ω => (∏ j, h s n j ω) ^ 2) (copiesLaw (Fin 2)) := fun s =>
    (mixing_sq hin hmix (hh s n)).1.integrable_sq
  rw [← integral_finsetSum _ fun s _ => hint s, ← integral_const_mul]
  have hL : MemLp (fun ω => ∏ j, F j n ω - ∏ j, q j ω) 2 (copiesLaw (Fin 2)) :=
    (mixing_sq hin hmix fun j => hF j n).1.sub (mixing_sq hin hmix hq).1
  refine integral_mono hL.integrable_sq ((integrable_finsetSum _ fun s _ => hint s).const_mul _)
    fun ω => ?_
  change (∏ j, F j n ω - ∏ j, q j ω) ^ 2 ≤ _
  rw [hexp]
  exact sq_sum_le_card_mul_sum_sq

end IsingMag
