-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.Coupling

/-!
# The response of a local function to pairs of far spins, and the return to a bond

* `pairCovariance β F (a, b)`: the covariance of `F` with `σ_a σ_b` in the zero-field state at `β`.
* `pairResponse β z`: the sum over all `(a, b)` for `F = σ_0 σ_z`.  In the notation of the paper it is
  `2 χ² k(z)`.
* `responseFunctional β r F`: the sum over the pairs `(a, b)` with both sites off the cube of radius `8 r`.
* `responseNorm β r ρ`: the norm of this functional on the functions of the spins in the cube of radius `ρ`,
  for the norm of `L¹` of the state.
* `ReturnToBond δ`: if this norm does not grow by more than a given factor between the radii `ρ` and `64 ρ`,
  the response of one bond is at least a multiple of `d_ρ` times the norm at `ρ`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

/-- The covariance of `F` with the product of the spins at the two sites of `p`, in the zero-field state at
the coupling `β`. -/
noncomputable def pairCovariance (β : ℝ) (F : (Site → Bool) → ℝ) (p : Site × Site) : ℝ :=
  (couplingMean (coupling β) fun σ => F σ * bondSpin p.1 p.2 σ)
    - couplingMean (coupling β) F * couplingMean (coupling β) (bondSpin p.1 p.2)

/-- The response `∑ Cov(σ_0 σ_z, σ_a σ_b)` over all ordered pairs of sites `(a, b)`. -/
noncomputable def pairResponse (β : ℝ) (z : Site) : ℝ :=
  ∑' p : Site × Site, pairCovariance β (bondSpin 0 z) p

/-- The response of `F` to the pairs of spins at sites off the cube of radius `8 r`. -/
noncomputable def responseFunctional (β : ℝ) (r : ℕ) (F : (Site → Bool) → ℝ) : ℝ :=
  ∑' p : Site × Site, if p.1 ∈ closedCube 0 (8 * r) ∨ p.2 ∈ closedCube 0 (8 * r) then 0
    else pairCovariance β F p

/-- The supremum of the absolute response over the functions `F` of the spins in the cube of radius `ρ`
whose absolute value has mean at most one. -/
noncomputable def responseNorm (β : ℝ) (r ρ : ℕ) : ℝ :=
  sSup {y | ∃ F : (Site → Bool) → ℝ, DependsOn F (closedCube 0 ρ : Set Site) ∧
    (couplingMean (coupling β) fun σ => |F σ|) ≤ 1 ∧ y = |responseFunctional β r F|}

/-- **Return to a bond.**  For every factor `C₁` there are `M` and `c > 0` such that, for `t` small and
`β_c - t ≤ β < β_c`, at every radius `ρ ≥ M` with `M ρ ≤ r`, where `2000 r` is at most the first loss at
`β_c - t`: if the norm at radius `64 ρ` is at most `C₁` times the norm at radius `ρ`, then the response of a
bond is at least `c d_ρ` times the norm at radius `ρ`. -/
def ReturnToBond (δ : ℝ) : Prop :=
  ∀ C₁ : ℝ, ∃ (M : ℕ) (t₀ c : ℝ), 1 ≤ M ∧ 0 < t₀ ∧ 0 < c ∧
    ∀ t β : ℝ, 0 < t → t < t₀ → criticalCoupling - t ≤ β → β < criticalCoupling →
      ∀ r ρ : ℕ, M ≤ ρ → M * ρ ≤ r → 2000 * r ≤ firstLoss (criticalCoupling - t) δ →
        responseNorm β r (64 * ρ) ≤ C₁ * responseNorm β r ρ →
          c * (critNorm ρ * responseNorm β r ρ) ≤ pairResponse β (axisPoint 1)

end IsingMag
