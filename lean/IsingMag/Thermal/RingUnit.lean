-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.LocalHilbert
public import IsingMag.Lattice.BlockMajorant

/-!
# The normalized polynomials of smeared spins on a ring

For an even polynomial and tests with support in the annulus `e^{-a} < |x| < e^a`, the function
`unitFunction μ (smearPoly P f s x)` is a centred even function of the spins in the ring
`ringSites a s x`, and it has norm one if the variance is positive.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {n : ℕ} {P : MvPolynomial (Fin n) ℝ} {f : Fin n → 𝓢(Space, ℝ)} {a s : ℝ}
  {μ : Measure (Site → Bool)}

theorem dependsOn_smearPoly (hs : 0 < s)
    (hsupp : ∀ i, tsupport (f i) ⊆ {x | Real.exp (-a) < ‖x‖ ∧ ‖x‖ < Real.exp a}) (x : Site) :
    DependsOn (smearPoly P f s x) (ringSet a s x) := by
  intro σ τ h
  rw [smearPoly, smearPoly]
  congr 2
  funext i
  congr 1
  refine tsum_congr fun y => ?_
  by_cases hy : scaled s (y - x) ∈ tsupport (f i)
  · have h1 := hsupp i hy
    rw [mem_setOf_eq, norm_scaled hs, lt_div_iff₀ hs, div_lt_iff₀ hs] at h1
    rw [h y ⟨by linarith [h1.1], by linarith [h1.2]⟩]
  · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]

theorem eval_neg_of_even (hP : ∀ m ∈ P.support, Even (m.sum fun _ k => k)) (v : Fin n → ℝ) :
    MvPolynomial.eval (fun i => -v i) P = MvPolynomial.eval v P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  have h1 : ∀ i ∈ m.support, (-v i) ^ m i = (-1) ^ m i * v i ^ m i := fun i _ => by
    rw [← mul_pow, neg_one_mul]
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h2 : Even (∑ i ∈ m.support, m i) := hP m hm
  rw [h2.neg_one_pow, one_mul]

theorem smearPoly_flip (hP : ∀ m ∈ P.support, Even (m.sum fun _ k => k)) (x : Site)
    (σ : Site → Bool) : (smearPoly P f s x fun y => !σ y) = smearPoly P f s x σ := by
  rw [smearPoly, smearPoly, ← eval_neg_of_even hP]
  congr 2
  funext i
  have h (b : Bool) : spin (!b) = -spin b := by cases b <;> simp [spin]
  simp only [h, mul_neg, tsum_neg, neg_neg]

theorem isCentredEven_unitFunction [IsProbabilityMeasure μ] {S : Finset Site}
    {p : (Site → Bool) → ℝ} (hp : DependsOn p (S : Set Site)) (heven : ∀ σ, (p fun y => !σ y) = p σ) :
    IsCentredEven μ (S : Set Site) (unitFunction μ p) := by
  have hint := (isLocal_of_dependsOn hp).integrable μ
  refine ⟨fun σ τ h => ?_, fun σ => ?_, ?_⟩
  · rw [unitFunction, unitFunction, hp h]
  · rw [unitFunction, unitFunction, heven]
  · simp only [unitFunction]
    rw [integral_div, integral_sub hint (integrable_const _), integral_const]
    simp

theorem stateNorm_unitFunction [IsProbabilityMeasure μ] {S : Finset Site}
    {p : (Site → Bool) → ℝ} (hp : DependsOn p (S : Set Site))
    (hv : 0 < ProbabilityTheory.variance p μ) : stateNorm μ (unitFunction μ p) = 1 := by
  have hloc := isLocal_of_dependsOn hp
  have h1 : ∫ σ, unitFunction μ p σ ^ 2 ∂μ = 1 := by
    simp only [unitFunction, div_pow, Real.sq_sqrt hv.le]
    rw [integral_div, ← ProbabilityTheory.variance_eq_integral (hloc.integrable μ).aemeasurable,
      div_self hv.ne']
  rw [stateNorm, h1, Real.sqrt_one]

end IsingMag
