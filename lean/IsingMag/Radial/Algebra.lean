-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.LimitLaw
public import IsingMag.Lattice.Objects

/-!
# Polynomials in smeared spins of several independent copies of the critical field

Formal polynomials whose variables are pairs of a copy and a test function off the origin, their values,
their means, and the actions of the inversion, of scalings and of rotations on the variables.  The
statements that connect the parts of the proof of Theorem 2.1 stand here as named propositions.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace

namespace IsingMag

/-- The smooth tests with compact support off the origin. -/
abbrev OffTest := {f : 𝓢(Space, ℝ) // OffZero f}

/-- Polynomials in the smeared spins of the copies `ι` of the field. -/
abbrev FieldPoly (ι : Type) := MvPolynomial (ι × OffTest) ℝ

/-- The law of the critical field in the units of `s_R`. -/
noncomputable def criticalFieldLaw : Measure TemperedField := (magneticLimit 0 : Measure TemperedField)

instance : IsProbabilityMeasure criticalFieldLaw := by unfold criticalFieldLaw; infer_instance

/-- The law of independent copies of the critical field. -/
noncomputable def copiesLaw (ι : Type) [Fintype ι] : Measure (ι → TemperedField) :=
  Measure.pi fun _ => criticalFieldLaw

instance (ι : Type) [Fintype ι] : IsProbabilityMeasure (copiesLaw ι) := by
  unfold copiesLaw; infer_instance

/-- The value of a polynomial at given fields. -/
noncomputable def fieldEval {ι : Type} (p : FieldPoly ι) (ω : ι → TemperedField) : ℝ :=
  MvPolynomial.eval (fun x : ι × OffTest => ω x.1 x.2.1) p

/-- The mean of a polynomial. -/
noncomputable def fieldMean {ι : Type} [Fintype ι] (p : FieldPoly ι) : ℝ :=
  ∫ ω, fieldEval p ω ∂copiesLaw ι

/-- The mean of the absolute value of a polynomial. -/
noncomputable def absMean {ι : Type} [Fintype ι] (p : FieldPoly ι) : ℝ :=
  ∫ ω, |fieldEval p ω| ∂copiesLaw ι

/-- All tests of the polynomial are supported in `U`. -/
def InRegion {ι : Type} (U : Set Space) (p : FieldPoly ι) : Prop :=
  p ∈ MvPolynomial.supported ℝ {x : ι × OffTest | tsupport (x.2.1 : Space → ℝ) ⊆ U}

/-- The open unit ball. -/
def unitBall : Set Space := {x | ‖x‖ < 1}

/-- The closed shell `a ≤ |x| ≤ b`. -/
def closedShell (a b : ℝ) : Set Space := {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}

/-- A map of tests, applied to all variables. -/
noncomputable def mapTests {ι : Type} (θ : OffTest → OffTest) : FieldPoly ι →ₐ[ℝ] FieldPoly ι :=
  MvPolynomial.rename fun x => (x.1, θ x.2)

/-- `θ` inverts all tests. -/
def IsInversionMap (Δ : ℝ) (θ : OffTest → OffTest) : Prop := ∀ f, IsInverted Δ f.1 (θ f).1

/-- `θ` scales all tests by `s`. -/
def IsScalingMap (Δ s : ℝ) (θ : OffTest → OffTest) : Prop := ∀ f, IsScaled Δ s f.1 (θ f).1

/-- `θ` composes all tests with the linear isometry `g`. -/
def IsRotationMap (g : Space ≃ₗᵢ[ℝ] Space) (θ : OffTest → OffTest) : Prop :=
  ∀ f x, (θ f).1 x = f.1 (g x)

/-! ### Statements at the borders of the parts -/

/-- The maps of tests exist, the inversion is an involution. -/
def TestMaps (Δ : ℝ) : Prop :=
  (∃ θ, IsInversionMap Δ θ ∧ ∀ f, θ (θ f) = f) ∧ (∀ s, 0 < s → ∃ θ, IsScalingMap Δ s θ) ∧
    ∀ g, ∃ θ, IsRotationMap g θ

/-- Polynomials are measurable and have all moments. -/
def PolyIntegrable : Prop :=
  ∀ (n : ℕ) (p : FieldPoly (Fin n)), Measurable (fieldEval p) ∧
    ∀ q : ENNReal, q ≠ ⊤ → MemLp (fieldEval p) q (copiesLaw (Fin n))

/-- Means and absolute means are invariant under inversion, scalings and rotations of all tests. -/
def PolyInvariance (Δ : ℝ) : Prop :=
  ∀ (n : ℕ) (θ : OffTest → OffTest),
    (IsInversionMap Δ θ ∨ (∃ s, 0 < s ∧ IsScalingMap Δ s θ) ∨ ∃ g, IsRotationMap g θ) →
      ∀ p : FieldPoly (Fin n), fieldMean (mapTests θ p) = fieldMean p ∧
        absMean (mapTests θ p) = absMean p

/-- A polynomial inside a ball and one outside a larger concentric ball are independent up to a
constant that depends only on the ratio of the radii and the number of copies. -/
def FieldMixing : Prop :=
  ∀ (n : ℕ) (κ : ℝ), 1 < κ → ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (F G : FieldPoly (Fin n)), 0 < a →
    InRegion {x | ‖x‖ ≤ a} F → InRegion {x | κ * a ≤ ‖x‖} G →
      absMean (F * G) ≤ C * absMean F * absMean G

/-- The same for finitely many disjoint closed balls. -/
def SeparatedMixing : Prop :=
  ∀ (n m : ℕ) (x : Fin m → Space) (r : ℝ), 0 < r →
    (∀ i j, i ≠ j → Disjoint (Metric.closedBall (x i) r) (Metric.closedBall (x j) r)) →
      ∃ C : ℝ, 0 < C ∧ ∀ F : Fin m → FieldPoly (Fin n),
        (∀ j, InRegion (Metric.closedBall (x j) r) (F j)) →
          absMean (∏ j, F j) ≤ C * ∏ j, absMean (F j)

/-- A Hilbert space with vectors for the polynomials in the unit ball of `n` copies, whose scalar
product is the mean of the inverted first polynomial times the second one. -/
structure IsRealization (Δ : ℝ) (n : ℕ) {𝓗 : Type} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    (Ψ : FieldPoly (Fin n) →ₗ[ℝ] 𝓗) : Prop where
  inner_eq : ∀ θ, IsInversionMap Δ θ → ∀ U W : FieldPoly (Fin n), InRegion unitBall U →
    InRegion unitBall W → ⟪Ψ U, Ψ W⟫_ℝ = fieldMean (mapTests θ U * W)
  dense : (Submodule.map Ψ (Subalgebra.toSubmodule (MvPolynomial.supported ℝ
    {x : Fin n × OffTest | tsupport (x.2.1 : Space → ℝ) ⊆ unitBall}))).topologicalClosure = ⊤

/-- Multiplication by a polynomial of a shell after a scaling is a bounded operator of the realization,
with norm at most a constant times the absolute mean of the polynomial. -/
def ShellOperators (Δ : ℝ) : Prop :=
  ∀ (n : ℕ) (s a b : ℝ), 0 < s → s < a → a ≤ b → b < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ (𝓗 : Type) [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
      (Ψ : FieldPoly (Fin n) →ₗ[ℝ] 𝓗), IsRealization Δ n Ψ → ∀ θ, IsScalingMap Δ s θ →
        ∀ Z : FieldPoly (Fin n), InRegion (closedShell a b) Z →
          ∃ T : 𝓗 →L[ℝ] 𝓗, ‖T‖ ≤ C * absMean Z ∧
            ∀ U, InRegion unitBall U → T (Ψ U) = Ψ (Z * mapTests θ U)

/-- Scaling alone is a contraction of the realization. -/
def ScalingContraction (Δ : ℝ) : Prop :=
  ∀ (n : ℕ) (s : ℝ), 0 < s → s ≤ 1 →
    ∀ (𝓗 : Type) [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
      (Ψ : FieldPoly (Fin n) →ₗ[ℝ] 𝓗), IsRealization Δ n Ψ → ∀ θ, IsScalingMap Δ s θ →
        ∃ T : 𝓗 →L[ℝ] 𝓗, ‖T‖ ≤ 1 ∧ (∀ v w, ⟪T v, w⟫_ℝ = ⟪v, T w⟫_ℝ) ∧
          ∀ U, InRegion unitBall U → T (Ψ U) = Ψ (mapTests θ U)

/-- A larger region. -/
theorem InRegion.mono {ι : Type} {U U' : Set Space} (h : U ⊆ U') {p : FieldPoly ι}
    (hp : InRegion U p) : InRegion U' p :=
  MvPolynomial.supported_mono (fun _ hx => Subset.trans hx h) hp

end IsingMag
