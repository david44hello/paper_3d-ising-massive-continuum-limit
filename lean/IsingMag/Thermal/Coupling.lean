-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.Cited
public import IsingMag.Lattice.Steps
public import IsingMag.Lattice.BoxPins
public import IsingMag.Lattice.Flip

/-!
# Conditional means and the prediction of a bond

* `couplingMean J F`: the mean of `F` in the zero-field state with the couplings `J`.
* `condMean μ S F τ`: the mean of `F` under `μ` given that the spins in the finite set `S` are those of `τ`.
* `eBall x r`, `eRim x r`: Euclidean balls and their outer rims of width one.
* `predNorm J x x' r`: the `L²` norm of the prediction of the bond `{x, x'}` from the rim of radius
  `max r 4` about `x`.  `critNorm r` is this number for one critical bond, and `critWeight r = r³ critNorm r`.
* `Encloses S I`: every neighbour of a site of `I` lies in `I ∪ S`.
* `ThermalInputs`: the printed results, `ResponseBounds`: the bounds for the response of bonds, proved in
  ResponseBounds.lean.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

/-- The norm of `F` in `L²` of the zero-field state with the couplings `J`. -/
noncomputable def couplingNorm (J : Site → Site → ℝ) (F : (Site → Bool) → ℝ) : ℝ :=
  stateNorm (couplingState J : Measure (Site → Bool)) F

/-- The product of the two spins of a bond. -/
def bondSpin (x x' : Site) (σ : Site → Bool) : ℝ := spin (σ x) * spin (σ x')

/-- `F` minus its mean. -/
noncomputable def centred (J : Site → Site → ℝ) (F : (Site → Bool) → ℝ) (σ : Site → Bool) : ℝ :=
  F σ - couplingMean J F

open scoped Classical in
/-- The sites at Euclidean distance less than `r` from `x`. -/
noncomputable def eBall (x : Site) (r : ℝ) : Finset Site :=
  (closedCube x ⌈r⌉₊).filter fun y => ‖scaled 1 (y - x)‖ < r

open scoped Classical in
/-- The sites with Euclidean distance in `[r, r + 1)` from `x`. -/
noncomputable def eRim (x : Site) (r : ℝ) : Finset Site :=
  (closedCube x ⌈r + 1⌉₊).filter fun y => r ≤ ‖scaled 1 (y - x)‖ ∧ ‖scaled 1 (y - x)‖ < r + 1

theorem abs_coord_le_norm_scaled (y : Site) (i : Fin 3) : |(y i : ℝ)| ≤ ‖scaled 1 y‖ := by
  have h := PiLp.norm_apply_le (scaled 1 y) i
  simpa [scaled] using h

theorem dist_le_norm_scaled (x y : Site) : dist y x ≤ ‖scaled 1 (y - x)‖ := by
  rw [dist_pi_le_iff (norm_nonneg _)]
  intro i
  rw [Int.dist_eq]
  have h := abs_coord_le_norm_scaled (y - x) i
  rwa [Pi.sub_apply, Int.cast_sub] at h

theorem mem_eBall {x y : Site} {r : ℝ} : y ∈ eBall x r ↔ ‖scaled 1 (y - x)‖ < r := by
  rw [eBall, Finset.mem_filter, and_iff_right_iff_imp, mem_closedCube]
  exact fun h => (dist_le_norm_scaled x y).trans (h.le.trans (Nat.le_ceil r))

theorem mem_eRim {x y : Site} {r : ℝ} :
    y ∈ eRim x r ↔ r ≤ ‖scaled 1 (y - x)‖ ∧ ‖scaled 1 (y - x)‖ < r + 1 := by
  rw [eRim, Finset.mem_filter, and_iff_right_iff_imp, mem_closedCube]
  exact fun h => (dist_le_norm_scaled x y).trans (h.2.le.trans (Nat.le_ceil _))

/-- The norm of the prediction of the bond `{x, x'}` from the rim of radius `max r 4` about `x`. -/
noncomputable def predNorm (J : Site → Site → ℝ) (x x' : Site) (r : ℝ) : ℝ :=
  couplingNorm J (predict J (eRim x (max r 4)) (centred J (bondSpin x x')))

/-- The norm of the prediction of one critical bond, the number `d_r`. -/
noncomputable def critNorm (r : ℝ) : ℝ := predNorm (coupling criticalCoupling) 0 (axisPoint 1) r

/-- The scale function `W(r) = r³ d_r` of a bond. -/
noncomputable def critWeight (r : ℝ) : ℝ := r ^ 3 * critNorm r

/-- `S` separates `I` from the rest: it does not meet `I` and contains all outer neighbours of `I`. -/
structure Encloses (S I : Finset Site) : Prop where
  disjoint : Disjoint I S
  mem : ∀ x ∈ I, ∀ y, Adjacent x y → y ∈ I ∪ S

/-- The energy `∑ w(u, v) σ_u σ_v` over the unordered pairs in `Λ`. -/
noncomputable def pairEnergy (Λ : Finset Site) (w : Site → Site → ℝ) (σ : Site → Bool) : ℝ :=
  (1 / 2) * ∑ u ∈ Λ, ∑ v ∈ Λ, w u v * bondSpin u v σ

/-- The printed results that Section 3 uses, for the dimension `Δ` of the spin and the energy `E`. -/
structure ThermalInputs (Δ E : ℝ) : Prop where
  critical : CriticalInputs Δ
  odds : WeakOdds
  bond : BondLower E
  transport : SimpleTransport E

/-- `β_c - t` is close to `β_c`, and its pair function is stable at tolerance `δ₀` through `R`. -/
structure Admissible (δ₀ t₁ : ℝ) (R₁ : ℕ) (t : ℝ) (R : ℕ) : Prop where
  nonneg : 0 ≤ t
  le : t ≤ t₁
  large : R₁ ≤ R
  stable : IsStableThrough (criticalCoupling - t) δ₀ R

/-- The response of bonds, for all couplings in `[β_c - t, β_c]`, as long as `(t, R)` is admissible:
the ratios of predictions, the comparison of the bonds at one site, the bound for the correlation of an
even function near `x` with a function far from `x`, and the bound for every exterior assignment. -/
structure ResponseBounds (E δ₀ t₁ : ℝ) (R₁ : ℕ) (C : ℝ) : Prop where
  delta_pos : 0 < δ₀
  time_pos : 0 < t₁
  time_le : t₁ ≤ criticalCoupling
  one_le : 1 ≤ C
  ratio_lower : ∀ t R, Admissible δ₀ t₁ R₁ t R → ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J →
    ∀ x x', Adjacent x x' → ∀ u r : ℝ, 4 ≤ u → u ≤ r → C * r ≤ R →
      predNorm J x x' u ≤ C * (r / u) ^ (E + 1 / 100) * predNorm J x x' r
  ratio_upper : ∀ t R, Admissible δ₀ t₁ R₁ t R → ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J →
    ∀ x x', Adjacent x x' → ∀ u r : ℝ, 4 ≤ u → u ≤ r → C * r ≤ R →
      predNorm J x x' r ≤ C * (r / u) ^ (-E + 1 / 100) * predNorm J x x' u
  base : ∀ t R, Admissible δ₀ t₁ R₁ t R → ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J →
    ∀ x x', Adjacent x x' → 1 ≤ C * predNorm J x x' 4
  compare : ∀ t R, Admissible δ₀ t₁ R₁ t R → ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J →
    ∀ x x' x'', Adjacent x x' → Adjacent x x'' → ∀ r : ℝ, 4 ≤ r → C * r ≤ R →
      predNorm J x x' r ≤ C * predNorm J x x'' r
  pair : ∀ t R, Admissible δ₀ t₁ R₁ t R → ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J →
    ∀ x x', Adjacent x x' → ∀ u r : ℝ, 4 ≤ u → u ≤ r → C * r ≤ R → ∀ f g : (Site → Bool) → ℝ,
      IsCentredEven (couplingState J : Measure (Site → Bool)) {y | ‖scaled 1 (y - x)‖ ≤ u} f →
      IsLocal g → DependsOn g {y | r ≤ ‖scaled 1 (y - x)‖} →
        |couplingMean J fun σ => f σ * g σ|
          ≤ C * (predNorm J x x' r / predNorm J x x' u) * couplingNorm J f * couplingNorm J g
  exterior : ∀ t R, Admissible δ₀ t₁ R₁ t R → ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J →
    ∀ x x', Adjacent x x' → ∀ u r : ℝ, 4 ≤ u → 2 * u ≤ r → C * r ≤ R → ∀ f : (Site → Bool) → ℝ,
      IsCentredEven (couplingState J : Measure (Site → Bool)) {y | ‖scaled 1 (y - x)‖ ≤ u} f →
      ∀ S : Finset Site, (∀ y ∈ S, r ≤ ‖scaled 1 (y - x)‖) → ∀ τ,
        |predict J S f τ| ≤ C * (predNorm J x x' r / predNorm J x x' u) * couplingNorm J f
  bond_exterior : ∀ t R, Admissible δ₀ t₁ R₁ t R →
    ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J →
    ∀ x x', Adjacent x x' → ∀ r : ℝ, 8 ≤ r → C * r ≤ R →
      ∀ S : Finset Site, (∀ y ∈ S, r ≤ ‖scaled 1 (y - x)‖) → ∀ τ,
        |predict J S (centred J (bondSpin x x')) τ| ≤ C * predNorm J x x' r

end IsingMag
