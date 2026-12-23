-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.Algebra

/-!
# The parts of the proof of Theorem 2.1

The overlap field of two independent copies, the common eigenvector of all overlap filters, and the
orthogonality that contradicts a second vector.  Every statement that one part takes from another stands
here as a named proposition.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

/-- `q` is a limit in mean of polynomials whose tests are supported in `U`. -/
def InMeanClosure (n : ℕ) (U : Set Space) (q : (Fin n → TemperedField) → ℝ) : Prop :=
  Integrable q (copiesLaw (Fin n)) ∧ ∀ ε : ℝ, 0 < ε → ∃ p : FieldPoly (Fin n), InRegion U p ∧
    ∫ ω, |q ω - fieldEval p ω| ∂copiesLaw (Fin n) < ε

/-- A sum of products of one smeared spin of each of the two copies, with tests supported in `U`. -/
def IsPairSum (U : Set Space) (p : FieldPoly (Fin 2)) : Prop :=
  ∃ (N : ℕ) (c : Fin N → ℝ) (f g : Fin N → OffTest),
    (∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ U ∧ tsupport ((g i).1 : Space → ℝ) ⊆ U) ∧
      p = ∑ i, MvPolynomial.C (c i) * (MvPolynomial.X (0, f i) * MvPolynomial.X (1, g i))

/-- `s` is the density of the means of products `∏ Φ(f j) · G` with `f j` supported in the open ball
of radius `r` about `x j`. -/
def IsInsertionDensity {m : ℕ} (x : Fin m → Space) (r : ℝ) (G : FieldPoly (Fin 1))
    (s : (Fin m → Space) → ℝ) : Prop :=
  ContinuousOn s {X | ∀ j, X j ∈ Metric.closedBall (x j) r} ∧
    ∀ f : Fin m → OffTest, (∀ j, tsupport ((f j).1 : Space → ℝ) ⊆ Metric.ball (x j) r) →
      fieldMean ((∏ j, MvPolynomial.X (0, f j)) * G) = ∫ X : Fin m → Space, (∏ j, (f j).1 (X j)) * s X

/-- The overlap field `Q φ`, the integral of `φ` times the product of the two independent copies. -/
structure IsOverlapField (Δ : ℝ) (Q : OffTest → (Fin 2 → TemperedField) → ℝ) : Prop where
  memLp : ∀ φ, MemLp (Q φ) 2 (copiesLaw (Fin 2))
  /-- `Q φ` is a limit in mean square of sums of products of one smeared spin of each copy. -/
  approx : ∀ (φ : OffTest) (U : Set Space), IsOpen U → tsupport (φ.1 : Space → ℝ) ⊆ U →
    ∀ ε : ℝ, 0 < ε → ∃ p : FieldPoly (Fin 2), IsPairSum U p ∧
      ∫ ω, (Q φ ω - fieldEval p ω) ^ 2 ∂copiesLaw (Fin 2) < ε
  /-- Inversion of the tests of an approximation gives an approximation of the inverted `φ`. -/
  inverted : ∀ θ, IsInversionMap Δ θ → ∀ φ φ' : OffTest,
    (∀ x : Space, x ≠ 0 → φ'.1 x = ‖x‖ ^ (4 * Δ - 6) * φ.1 ((‖x‖ ^ 2)⁻¹ • x)) →
      ∀ p, IsPairSum univ p → ∫ ω, (Q φ' ω - fieldEval (mapTests θ p) ω) ^ 2 ∂copiesLaw (Fin 2)
        = ∫ ω, (Q φ ω - fieldEval p ω) ^ 2 ∂copiesLaw (Fin 2)
  scaled : ∀ s : ℝ, 0 < s → ∀ θ, IsScalingMap Δ s θ → ∀ φ φ' : OffTest,
    (∀ x : Space, φ'.1 x = s ^ (2 * Δ - 3) * φ.1 (s⁻¹ • x)) →
      ∀ p, IsPairSum univ p → ∫ ω, (Q φ' ω - fieldEval (mapTests θ p) ω) ^ 2 ∂copiesLaw (Fin 2)
        = ∫ ω, (Q φ ω - fieldEval p ω) ^ 2 ∂copiesLaw (Fin 2)
  rotated : ∀ (g : Space ≃ₗᵢ[ℝ] Space) (θ), IsRotationMap g θ → ∀ φ φ' : OffTest,
    (∀ x : Space, φ'.1 x = φ.1 (g x)) →
      ∀ p, IsPairSum univ p → ∫ ω, (Q φ' ω - fieldEval (mapTests θ p) ω) ^ 2 ∂copiesLaw (Fin 2)
        = ∫ ω, (Q φ ω - fieldEval p ω) ^ 2 ∂copiesLaw (Fin 2)
  /-- Exchanging the two copies in an approximation gives an approximation of the same `φ`. -/
  exchanged : ∀ φ p, IsPairSum univ p →
    ∫ ω, (Q φ ω - fieldEval (MvPolynomial.rename (fun x => (Equiv.swap 0 1 x.1, x.2)) p) ω) ^ 2
        ∂copiesLaw (Fin 2) = ∫ ω, (Q φ ω - fieldEval p ω) ^ 2 ∂copiesLaw (Fin 2)
  /-- Positivity: a nonnegative function of overlaps between two differences of products of
  nonnegative smears. -/
  nonneg : ∀ (m k l : ℕ) (φ : Fin m → OffTest) (Θ : (Fin m → ℝ) → ℝ) (f : Fin k → OffTest)
    (g : Fin l → OffTest), Continuous Θ → (∀ y, 0 ≤ Θ y) → (∃ C, ∀ y, Θ y ≤ C) →
      (∀ i x, 0 ≤ (f i).1 x) → (∀ i x, 0 ≤ (g i).1 x) →
        0 ≤ ∫ ω, (∏ i, ω 0 (f i).1 - ∏ i, ω 1 (f i).1) * Θ (fun j => Q (φ j) ω)
          * (∏ i, ω 0 (g i).1 - ∏ i, ω 1 (g i).1) ∂copiesLaw (Fin 2)
  /-- Bounded continuous functions of overlaps are limits in mean of polynomials near the supports. -/
  filter : ∀ (m : ℕ) (φ : Fin m → OffTest) (Θ : (Fin m → ℝ) → ℝ) (U : Set Space), IsOpen U →
    (∀ j, tsupport ((φ j).1 : Space → ℝ) ⊆ U) → Continuous Θ → (∃ C, ∀ y, |Θ y| ≤ C) →
      InMeanClosure 2 U fun ω => Θ fun j => Q (φ j) ω
  /-- Products of overlaps with supports in disjoint balls are limits in mean of polynomials, and
  their means with polynomials of the single copies away from the balls are integrals over the
  positions. -/
  separated : ∀ (m : ℕ) (x : Fin m → Space) (r : ℝ) (φ : Fin m → OffTest), 0 < r →
    (∀ i j, i ≠ j → Disjoint (Metric.closedBall (x i) (2 * r)) (Metric.closedBall (x j) (2 * r))) →
    (∀ j, tsupport ((φ j).1 : Space → ℝ) ⊆ Metric.ball (x j) r) →
      InMeanClosure 2 (⋃ j, Metric.ball (x j) r) (fun ω => ∏ j, Q (φ j) ω) ∧
      ∀ (G₀ G₁ : FieldPoly (Fin 1)) (s₀ s₁ : (Fin m → Space) → ℝ),
        InRegion {y | ∀ j, 2 * r ≤ dist y (x j)} G₀ → InRegion {y | ∀ j, 2 * r ≤ dist y (x j)} G₁ →
        IsInsertionDensity x r G₀ s₀ → IsInsertionDensity x r G₁ s₁ →
          ∫ ω, (∏ j, Q (φ j) ω) * (fieldEval G₀ (fun _ => ω 0) * fieldEval G₁ fun _ => ω 1)
              ∂copiesLaw (Fin 2)
            = ∫ X : Fin m → Space, (∏ j, (φ j).1 (X j)) * (s₀ X * s₁ X)

/-- Everything about the critical field and its radial space that the last steps use. -/
structure RadialSetup (Δ E : ℝ) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H) (Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H)
    (Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H))
    (Q : OffTest → (Fin 2 → TemperedField) → ℝ) : Prop where
  inputs : CriticalInputs Δ
  correlations : CriticalCorrelations Δ
  space : IsRadialSpace Δ vec
  discrete : DiscreteEnergies Δ vec
  first : FirstStates Δ vec
  generators : ConformalGenerators Δ vec
  scalar : ScalarAtFirstEnergy Δ vec
  least : IsLeast (evenEnergies Δ vec) E
  one : IsRealization Δ 1 Ψ
  one_apply : ∀ (k : ℕ) (f : Fin k → OffTest), (∀ i, BallTest (f i).1) →
    Ψ (∏ i, MvPolynomial.X (0, f i)) = vec k fun i => (f i).1
  two : IsRealization Δ 2 Ψ₂
  two_apply : ∀ p q : FieldPoly (Fin 1), Ψ₂ (MvPolynomial.rename (fun x => ((0 : Fin 2), x.2)) p
      * MvPolynomial.rename (fun x => ((1 : Fin 2), x.2)) q)
    = ((Ψ p ⊗ₜ[ℝ] Ψ q : H ⊗[ℝ] H) : UniformSpace.Completion (H ⊗[ℝ] H))
  maps : TestMaps Δ
  integrable : PolyIntegrable
  invariance : PolyInvariance Δ
  mixing : FieldMixing
  shell : ShellOperators Δ
  scaling : ScalingContraction Δ
  overlap : IsOverlapField Δ Q

section Space

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The antisymmetric vector `v ⊗ Ω - Ω ⊗ v` of two copies. -/
noncomputable def wedgeVacuum (vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H) (v : H) :
    UniformSpace.Completion (H ⊗[ℝ] H) :=
  ((v ⊗ₜ[ℝ] vacuum vec - vacuum vec ⊗ₜ[ℝ] v : H ⊗[ℝ] H) : UniformSpace.Completion (H ⊗[ℝ] H))

/-- `v` is invariant under the rotations of determinant one. -/
def IsProperRotationInvariant (vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H) (v : H) : Prop :=
  ∀ (g : Space ≃ₗᵢ[ℝ] Space), LinearMap.det (g.toLinearEquiv : Space →ₗ[ℝ] Space) = 1 →
    ∀ (k : ℕ) (f f' : Fin k → 𝓢(Space, ℝ)), (∀ i, BallTest (f i)) →
      (∀ i x, f' i x = f i (g x)) → ⟪v, vec k f'⟫_ℝ = ⟪v, vec k f⟫_ℝ

/-- The matrix elements between `v` and `w` of an even number of overlaps in disjoint balls of a shell
vanish.  The operators are those of polynomials that approximate the product of the overlaps. -/
def OverlapOrthogonal (Δ : ℝ) (vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H)
    (Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H))
    (Q : OffTest → (Fin 2 → TemperedField) → ℝ) (v w : H) : Prop :=
  ∀ (m : ℕ) (x : Fin (2 * m) → Space) (r s a b : ℝ) (φ : Fin (2 * m) → OffTest) (θ),
    0 < r → 0 < s → s < a → a ≤ b → b < 1 → IsScalingMap Δ s θ →
    (∀ i j, i ≠ j → Disjoint (Metric.closedBall (x i) (2 * r)) (Metric.closedBall (x j) (2 * r))) →
    (∀ j, Metric.closedBall (x j) r ⊆ closedShell a b) →
    (∀ j, tsupport ((φ j).1 : Space → ℝ) ⊆ Metric.ball (x j) r) →
    ∀ (p : ℕ → FieldPoly (Fin 2))
      (T : ℕ → UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)),
      (∀ k, InRegion (closedShell a b) (p k)) →
      Tendsto (fun k => ∫ ω, |∏ j, Q (φ j) ω - fieldEval (p k) ω| ∂copiesLaw (Fin 2)) atTop (𝓝 0) →
      (∀ k U, InRegion unitBall U → T k (Ψ₂ U) = Ψ₂ (p k * mapTests θ U)) →
        Tendsto (fun k => ⟪wedgeVacuum vec w, T k (wedgeVacuum vec v)⟫_ℝ) atTop (𝓝 0)

end Space

/-- The overlap field exists. -/
def OverlapFieldExists (Δ : ℝ) : Prop := ∃ Q, IsOverlapField Δ Q

/-- There is a common eigenvector of all overlap filters at the first even energy, invariant under
rotations, primary, and coupled to a pair of spins. -/
def CommonEigenvector : Prop :=
  ∀ (Δ E : ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H) (Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H)
    (Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H))
    (Q : OffTest → (Fin 2 → TemperedField) → ℝ), RadialSetup Δ E vec Ψ Ψ₂ Q →
      ∃ v : H, HasEnergy Δ vec E v ∧ IsSpinEven vec v ∧ IsProperRotationInvariant vec v ∧
        (∃ C : ℝ, C ≠ 0 ∧ HasPairCoupling Δ vec E v C) ∧
        ∀ w : H, HasEnergy Δ vec E w → IsSpinEven vec w → ⟪w, v⟫_ℝ = 0 →
          OverlapOrthogonal Δ vec Ψ₂ Q v w

/-- All even vectors of the first even energy are primary. -/
def FirstEnergyPrimary : Prop :=
  ∀ (Δ E : ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H) (Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H)
    (Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H))
    (Q : OffTest → (Fin 2 → TemperedField) → ℝ), RadialSetup Δ E vec Ψ Ψ₂ Q →
      ∀ v : H, HasEnergy Δ vec E v → IsSpinEven vec v → IsPrimary vec v

/-- A vector that is orthogonal in this sense to a rotation invariant vector with a nonzero coupling to
a pair of spins vanishes. -/
def NoSecondVector : Prop :=
  ∀ (Δ E : ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H) (Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H)
    (Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H))
    (Q : OffTest → (Fin 2 → TemperedField) → ℝ), RadialSetup Δ E vec Ψ Ψ₂ Q →
      ∀ (v w : H) (C : ℝ), HasEnergy Δ vec E v → IsSpinEven vec v →
        IsProperRotationInvariant vec v → HasPairCoupling Δ vec E v C → C ≠ 0 →
          HasEnergy Δ vec E w → IsSpinEven vec w → IsPrimary vec w → ⟪w, v⟫_ℝ = 0 →
            OverlapOrthogonal Δ vec Ψ₂ Q v w → w = 0

end IsingMag
