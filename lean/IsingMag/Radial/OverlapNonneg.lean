-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.OverlapSquare
public import IsingMag.Radial.OverlapState
public import IsingMag.Radial.OverlapTame

/-!
# Positivity of the overlap field

The positivity of two lattice copies passes to the limit: a nonnegative bounded continuous function of
overlaps between two differences of products of nonnegative smears has a nonnegative mean
(`overlap_nonneg`).
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ENNReal

namespace IsingMag

variable {Δ : ℝ}

theorem memLp_pairState {F : (Fin 2 → Site → Bool) → ℝ} (hF : Continuous F) :
    MemLp F 2 pairState :=
  (memLp_two_iff_integrable_sq hF.measurable.aestronglyMeasurable).mpr
    (integrable_pairState (hF.pow 2))

/-- The difference of a product of smeared spins in the two copies. -/
noncomputable def copyDiff {k : ℕ} (f : Fin k → OffTest) : FieldPoly (Fin 2) :=
  ∏ i, MvPolynomial.X (0, f i) - ∏ i, MvPolynomial.X (1, f i)

theorem fieldEval_copyDiff {k : ℕ} (f : Fin k → OffTest) (ω : Fin 2 → TemperedField) :
    fieldEval (copyDiff f) ω = ∏ i, ω 0 (f i).1 - ∏ i, ω 1 (f i).1 := by
  simp [copyDiff]

section Positivity

variable (hin : CriticalInputs Δ) {c : ℝ} (hc : IsPairConstant Δ c) {m k l : ℕ} {φ : Fin m → OffTest}
  {q : Fin m → (Fin 2 → TemperedField) → ℝ} (hq : ∀ j, IsOverlapLimit (φ j) (q j))
  (f : Fin k → OffTest) (g : Fin l → OffTest) (hf : ∀ i x, 0 ≤ (f i).1 x) (hg : ∀ i x, 0 ≤ (g i).1 x)

include hin hc hq hf hg

/-- The estimate behind the positivity: the mean is at least minus twice the error of an approximation
of the overlaps by sums of products. -/
theorem overlap_nonneg_error {C η D κ : ℝ} (hκ : 0 < κ) {Θ : (Fin m → ℝ) → ℝ} (hΘ : IsTame C Θ)
    (hΘ0 : ∀ y, 0 ≤ Θ y) (hD : ∀ y y', |Θ y - Θ y'| ≤ η + D * ∑ j, (y j - y' j) ^ 2)
    {N : Fin m → ℕ} (a : (j : Fin m) → Fin (N j) → ℝ) (u v : (j : Fin m) → Fin (N j) → OffTest) :
    -(2 * (κ * fieldMean (copyDiff f * copyDiff g * (copyDiff f * copyDiff g))
        + 2 * C / κ * (η + D * ∑ j, ∫ ω, (q j ω - fieldEval (pairPoly (a j) (u j) (v j)) ω) ^ 2
          ∂copiesLaw (Fin 2))))
      ≤ ∫ ω, fieldEval (copyDiff f * copyDiff g) ω * Θ (fun j => q j ω) ∂copiesLaw (Fin 2) := by
  set W := copyDiff f * copyDiff g with hWdef
  let p : Fin m → FieldPoly (Fin 2) := fun j => pairPoly (a j) (u j) (v j)
  set B : ℝ := κ * fieldMean (W * W) + 2 * C / κ * (η + D * ∑ j, ∫ ω, (q j ω - fieldEval (p j) ω) ^ 2
    ∂copiesLaw (Fin 2)) with hB
  -- the limit
  have h1 := abs_integral_mul_tame_sub_le hκ hΘ hD (memLp_fieldEval hin W) (fun j => (hq j).1)
    fun j => memLp_fieldEval hin (p j)
  have hWW : ∫ ω, fieldEval W ω * fieldEval W ω ∂copiesLaw (Fin 2) = fieldMean (W * W) := by
    simp only [fieldMean, fieldEval_mul]
  rw [hWW] at h1
  -- the lattice
  have h2 := tendsto_fieldEval_mul hin W p hΘ.cont hΘ.bound
  have h3 : Tendsto (fun R => -(κ * ∫ σ, fieldEval (W * W) (blockPair R σ) ∂pairState
      + 2 * C / κ * (η + D * ∑ j, ∫ σ, (radial_latticeOverlap R (φ j).1 σ
        - fieldEval (p j) (blockPair R σ)) ^ 2 ∂pairState))) atTop (𝓝 (-B)) := by
    have h4 : ∀ j, ∫ ω, (q j ω - fieldEval (p j) ω) ^ 2 ∂copiesLaw (Fin 2)
        = overlapError Δ c (φ j).1 (a j) (u j) (v j) := fun j =>
      overlap_limit_formula hin hc (hq j) (a j) (u j) (v j)
    rw [hB]
    simp only [h4]
    exact (((tendsto_fieldEval hin (W * W)).const_mul κ).add (((tendsto_finsetSum Finset.univ
      fun j _ => tendsto_overlapError hin hc (φ j) (a j) (u j) (v j)).const_mul D).const_add
        η |>.const_mul _)).neg
  have h5 : -B ≤ ∫ ω, fieldEval W ω * Θ (fun j => fieldEval (p j) ω) ∂copiesLaw (Fin 2) := by
    refine le_of_tendsto_of_tendsto h3 h2 ((eventually_ge_atTop 1).mono fun R hR => ?_)
    have h6 := abs_integral_mul_tame_sub_le hκ hΘ hD
      (memLp_pairState (continuous_fieldEval_blockPair hR W))
      (fun j => memLp_pairState (continuous_latticeOverlap R (φ j).1))
      fun j => memLp_pairState (continuous_fieldEval_blockPair hR (p j))
    have h7 : 0 ≤ ∫ σ, fieldEval W (blockPair R σ) * Θ (fun j => radial_latticeOverlap R (φ j).1 σ)
        ∂pairState := by
      refine (integral_pairState_nonneg hin hR φ f g hΘ.cont hΘ0 hf hg).trans (le_of_eq ?_)
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      change _ = fieldEval W (blockPair R σ) * Θ (fun j => radial_latticeOverlap R (φ j).1 σ)
      rw [hWdef, fieldEval_mul, fieldEval_copyDiff, fieldEval_copyDiff]
      ring
    have h8 := (abs_le.mp h6).2
    simp only [fieldEval_mul W W]
    linarith
  have h9 := (abs_le.mp h1).1
  linarith

theorem overlap_nonneg_tame {C : ℝ} {Θ : (Fin m → ℝ) → ℝ} (hΘ : IsTame C Θ) (hΘ0 : ∀ y, 0 ≤ Θ y) :
    0 ≤ ∫ ω, fieldEval (copyDiff f * copyDiff g) ω * Θ (fun j => q j ω) ∂copiesLaw (Fin 2) := by
  set E := fieldMean (copyDiff f * copyDiff g * (copyDiff f * copyDiff g)) with hE
  have hE0 : 0 ≤ E := by
    rw [hE, fieldMean]
    exact integral_nonneg fun ω => by rw [fieldEval_mul]; exact mul_self_nonneg _
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hΘ.bound 0)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set κ : ℝ := ε / (8 * (E + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  set A : ℝ := 2 * C / κ with hA
  have hA0 : 0 ≤ A := by positivity
  set η : ℝ := ε / (8 * (A + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨D, hD0, hD⟩ := hΘ.modulus η hη0
  set δ : ℝ := ε / (8 * (A * D * m + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  choose N a u v _ hN using fun j => overlap_limit_near hin (hq j) isOpen_univ (subset_univ _) hδ0
  have key := overlap_nonneg_error hin hc hq f g hf hg hκ0 hΘ hΘ0 hD a u v
  have h1 : κ * E ≤ ε / 8 := by
    rw [hκ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h2 : A * η ≤ ε / 8 := by
    rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h3 : A * (D * ∑ j, ∫ ω, (q j ω - fieldEval (pairPoly (a j) (u j) (v j)) ω) ^ 2
      ∂copiesLaw (Fin 2)) ≤ ε / 8 := by
    have h4 : ∑ j, ∫ ω, (q j ω - fieldEval (pairPoly (a j) (u j) (v j)) ω) ^ 2 ∂copiesLaw (Fin 2)
        ≤ m * δ := by
      refine (Finset.sum_le_sum fun j _ => (hN j).le).trans (le_of_eq ?_)
      simp
    calc _ ≤ A * (D * (m * δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hD0) hA0
      _ = A * D * m * δ := by ring
      _ ≤ ε / 8 := by
          rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          have : 0 ≤ A * D * m := by positivity
          nlinarith
  rw [← hE, mul_add (2 * C / κ), ← hA] at key
  linarith

/-- **Positivity of the overlap field.** -/
theorem overlap_nonneg {C : ℝ} {Θ : (Fin m → ℝ) → ℝ} (hΘ : Continuous Θ) (hΘ0 : ∀ y, 0 ≤ Θ y)
    (hC : ∀ y, Θ y ≤ C) :
    0 ≤ ∫ ω, (∏ i, ω 0 (f i).1 - ∏ i, ω 1 (f i).1) * Θ (fun j => q j ω)
      * (∏ i, ω 0 (g i).1 - ∏ i, ω 1 (g i).1) ∂copiesLaw (Fin 2) := by
  obtain ⟨Ψ, hΨ, hlim, hΨ0⟩ := exists_tame_seq hΘ (C := C)
    fun y => by rw [abs_of_nonneg (hΘ0 y)]; exact hC y
  have hW := memLp_fieldEval hin (copyDiff f * copyDiff g)
  have hqm : AEMeasurable (fun ω j => q j ω) (copiesLaw (Fin 2)) :=
    aemeasurable_pi_iff.mpr fun j => (hq j).1.aestronglyMeasurable.aemeasurable
  have h1 : Tendsto (fun n => ∫ ω, fieldEval (copyDiff f * copyDiff g) ω * Ψ n (fun j => q j ω)
      ∂copiesLaw (Fin 2)) atTop (𝓝 (∫ ω, fieldEval (copyDiff f * copyDiff g) ω
        * Θ (fun j => q j ω) ∂copiesLaw (Fin 2))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω => ‖fieldEval (copyDiff f * copyDiff g) ω‖ * C)
      (fun n => hW.aestronglyMeasurable.mul
        ((hΨ n).cont.comp_aestronglyMeasurable hqm.aestronglyMeasurable))
      ((hW.integrable one_le_two).norm.mul_const C)
      (fun n => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun ω => (hlim _).const_mul _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hΨ n).bound _) (norm_nonneg _)
  refine (ge_of_tendsto' h1 fun n =>
    overlap_nonneg_tame hin hc hq f g hf hg (hΨ n) (hΨ0 hΘ0 n)).trans (le_of_eq ?_)
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change fieldEval (copyDiff f * copyDiff g) ω * Θ (fun j => q j ω) = _
  rw [fieldEval_mul, fieldEval_copyDiff, fieldEval_copyDiff]
  ring

end Positivity

end IsingMag
