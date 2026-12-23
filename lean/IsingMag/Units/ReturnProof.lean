-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.ReturnMatrix
public import IsingMag.Units.ReturnExtract
public import IsingMag.Radial.DilationLimit
public import IsingMag.Radial.Main

/-!
# The return to a bond

`return_to_bond`: the statement `ReturnToBond δ` holds for all small `δ`.  Along a sequence for which it fails the
response, as a functional on the polynomials near the origin, would be given by a vector that is orthogonal to the
vector of the bond for all operators of overlaps.  Such a vector is zero, and this contradicts the normalization.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H}

omit [CompleteSpace H] in
/-- The radial space with one and two copies and the overlaps. -/
theorem exists_radialSetup (hin : CriticalInputs Δ) (hcorr : CriticalCorrelations Δ) (hvec : IsRadialSpace Δ vec)
    (hdisc : DiscreteEnergies Δ vec) (hfirst : FirstStates Δ vec) (hgen : ConformalGenerators Δ vec)
    (hscalar : ScalarAtFirstEnergy Δ vec) (hE : IsLeast (evenEnergies Δ vec) E) :
    ∃ (Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H) (Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H))
      (Q : OffTest → (Fin 2 → TemperedField) → ℝ), RadialSetup Δ E vec Ψ Ψ₂ Q ∧ ∀ φ, IsOverlapLimit φ (Q φ) := by
  obtain ⟨Q, hQ, hQl⟩ := exists_overlap_field hin hcorr (separated_mixing hin)
  have hi := poly_integrable hin
  have hv := poly_invariance hin hcorr
  have hm := field_mixing hin
  obtain ⟨Ψ, hΨ, hΨv⟩ := exists_realization_one (test_maps Δ) hi (fun _ f => criticalMoment_eq hin f) hvec
  obtain ⟨Ψ₂, hΨ₂, hΨ₂v⟩ := exists_realization_two hi Ψ hΨ
  exact ⟨Ψ, Ψ₂, Q, ⟨hin, hcorr, hvec, hdisc, hfirst, hgen, hscalar, hE, hΨ, hΨv, hΨ₂, hΨ₂v, test_maps Δ, hi, hv, hm,
    shell_operators hi hv hm, scaling_contraction hi hv, hQ⟩, hQl⟩

/-- There is no return family. -/
theorem no_returnFamily (hin : ThermalInputs Δ E) (hcorr : CriticalCorrelations Δ) (hread : FiniteReadings)
    (hvec : IsRadialSpace Δ vec) (hdisc : DiscreteEnergies Δ vec) (hfirst : FirstStates Δ vec)
    (hgen : ConformalGenerators Δ vec) (hscalar : ScalarAtFirstEnergy Δ vec) (hE : IsLeast (evenEnergies Δ vec) E)
    {β : ℕ → ℝ} {ρ : ℕ → ℕ} {C₁ : ℝ} {g : ℕ → (Site → Bool) → ℝ} (h : ReturnFamily atTop β ρ C₁ g) : False := by
  obtain ⟨Ψ, Ψ₂, Q, hS, hQ⟩ := exists_radialSetup hin.critical hcorr hvec hdisc hfirst hgen hscalar hE
  obtain ⟨E', hE', v, hv0, hsimple, hrot, -, C, hC, hpair⟩ :=
    (first_energy_is_simple Δ hin.critical hcorr).2 H vec hvec hdisc hfirst hgen hscalar
  obtain rfl : E' = E := hE'.unique hE
  obtain ⟨hv, hve⟩ := (hsimple v).mpr ⟨1, (one_smul ℝ v).symm⟩
  have h' : ReturnFamily (hyperfilter ℕ : Filter ℕ) β ρ C₁ g := h.mono Nat.hyperfilter_le_atTop
  obtain ⟨w, hw⟩ := h'.exists_vectors hS hin hread
  have hzero : ‖(0 : Space)‖ ≤ 1 / 2 := by rw [norm_zero]; norm_num
  have h0 := hS.translated_vectors_zero hve (fun f _ k F F' hF hFF => hrot f k F F' hF hFF) hpair hC
    (h'.same_values hS hin hw)
    (fun a ha => h'.overlap_orthogonal hin hS hQ ha (hw a ha) hv hv0 hve fun u hu hue => (hsimple u).mp ⟨hu, hue⟩)
    (h'.even_zero hS (hw 0 hzero)) (h'.vacuum_zero (hw 0 hzero))
  refine h'.false_of_zero hin hS.maps hread fun U hU => ?_
  have h1 := hw 0 hzero U hU
  rwa [h0, inner_zero_left] at h1

/-- **The return to a bond.** -/
theorem return_to_bond (hin : ThermalInputs Δ E) (hcorr : CriticalCorrelations Δ) (hcit : SubcriticalInputs)
    (hread : FiniteReadings) (hvec : IsRadialSpace Δ vec) (hdisc : DiscreteEnergies Δ vec) (hfirst : FirstStates Δ vec)
    (hgen : ConformalGenerators Δ vec) (hscalar : ScalarAtFirstEnergy Δ vec) (hE : IsLeast (evenEnergies Δ vec) E) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → ReturnToBond δ := by
  obtain ⟨δ₁, hδ₁, hext⟩ := exists_returnFamily hin hcit
  refine ⟨δ₁, hδ₁, fun δ hδ hδ' => by_contra fun hnot => ?_⟩
  obtain ⟨β, ρ, C₁, g, h⟩ := hext δ hδ hδ' hnot
  exact no_returnFamily hin hcorr hread hvec hdisc hfirst hgen hscalar hE h

end IsingMag
