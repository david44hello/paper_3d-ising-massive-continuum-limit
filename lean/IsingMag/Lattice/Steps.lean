-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Finite
public import IsingMag.Lattice.Riemann
public import IsingMag.Lattice.Objects

/-!
# Statements on the laws of the critical field

* `LawConvergence`, `MomentConvergence`: the laws of `X_R` and their moments converge.
* `EuclideanInvariance`, `SpinReversal`, `Dilation`: the symmetries of the limit laws.
* `dilateField b`: the action of the dilation `x ↦ b x` on distributions.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate

namespace IsingMag

/-- The laws of `X_R` converge to the limit law, also when the parameter depends on `R` and tends to
`t`. -/
def LawConvergence : Prop :=
  ∀ (t : ℝ) (s : ℝ → ℝ), Tendsto s atTop (𝓝 t) →
    Tendsto (fun R : ℝ => magneticLaw R (s R)) atTop (𝓝 (magneticLimit t))

/-- All joint moments of Schwartz tests are finite and converge, also when the parameter depends on
`R` and tends to `t`. -/
def MomentConvergence : Prop :=
  ∀ (t : ℝ) (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
    Integrable (fun ω : TemperedField => ∏ i, ω (f i)) (magneticLimit t : Measure TemperedField) ∧
    ∀ s : ℝ → ℝ, Tendsto s atTop (𝓝 t) →
      Tendsto (fun R : ℝ => ∫ ω : TemperedField, ∏ i, ω (f i) ∂(magneticLaw R (s R))) atTop
        (𝓝 (∫ ω : TemperedField, ∏ i, ω (f i) ∂(magneticLimit t)))

/-- Invariance of the limit laws under all Euclidean motions. -/
def EuclideanInvariance : Prop :=
  ∀ (t : ℝ) (g : Space ≃ᵃⁱ[ℝ] Space),
    (magneticLimit t : Measure TemperedField).map (pullField g) = magneticLimit t

/-- The distribution `f ↦ T (f (· / b))`. -/
noncomputable def dilateField (b : ℝ) (T : TemperedField) : TemperedField :=
  PointwiseConvergenceCLM.precomp ℝ (dilateTest b) T

/-- The scaling (5.4): `b ^ (-y_h) Φ_t (f (· / b))` has the law of `Φ_{b ^ y_h t}(f)`. -/
def Dilation (Δ : ℝ) : Prop :=
  ∀ t b : ℝ, 0 < b →
    (magneticLimit t : Measure TemperedField).map (fun T => b ^ (-yh Δ) • dilateField b T)
      = magneticLimit (b ^ yh Δ * t)

/-- Spin reversal sends `Φ_t` to `Φ_{-t}`. -/
def SpinReversal : Prop :=
  ∀ t : ℝ, (magneticLimit t : Measure TemperedField).map (fun T => -T) = magneticLimit (-t)

end IsingMag
