-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.Spaces
public import IsingMag.Lattice.Objects
public import IsingMag.Lattice.Steps
public import IsingMag.Radial.Steps

/-!
# Theorem 2.1 from its parts

A vector of the first even energy that is orthogonal to the common eigenvector of the overlap filters
vanishes, so the eigenspace is a line, and the invariant vector of the printed result spans it.
-/

@[expose] public section

open scoped InnerProductSpace SchwartzMap TensorProduct

namespace IsingMag

section Linear

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Δ E : ℝ}
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H}

theorem HasEnergy.sub_smul {v w : H} (hw : HasEnergy Δ vec E w) (hv : HasEnergy Δ vec E v) (a : ℝ) :
    HasEnergy Δ vec E (w - a • v) := fun s hs hs1 k f f' hf hff' => by
  rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    hw s hs hs1 k f f' hf hff', hv s hs hs1 k f f' hf hff']
  ring

theorem HasEnergy.smul {v : H} (hv : HasEnergy Δ vec E v) (a : ℝ) : HasEnergy Δ vec E (a • v) :=
  fun s hs hs1 k f f' hf hff' => by
    rw [real_inner_smul_left, real_inner_smul_left, hv s hs hs1 k f f' hf hff']
    ring

theorem IsSpinEven.sub_smul {v w : H} (hw : IsSpinEven vec w) (hv : IsSpinEven vec v) (a : ℝ) :
    IsSpinEven vec (w - a • v) := fun k f hk hf => by
  rw [inner_sub_left, real_inner_smul_left, hw k f hk hf, hv k f hk hf]
  ring

theorem IsSpinEven.smul {v : H} (hv : IsSpinEven vec v) (a : ℝ) : IsSpinEven vec (a • v) :=
  fun k f hk hf => by rw [real_inner_smul_left, hv k f hk hf, mul_zero]

theorem IsRotationInvariant.smul {v : H} (hv : IsRotationInvariant vec v) (a : ℝ) :
    IsRotationInvariant vec (a • v) := fun g k f f' hf hff' => by
  rw [real_inner_smul_left, real_inner_smul_left, hv g k f f' hf hff']

end Linear

/-- Theorem 2.1 from the overlap field, the common eigenvector and the absence of a second vector. -/
theorem simple_first_energy_of (hmaps : ∀ Δ, TestMaps Δ)
    (hint : ∀ Δ, CriticalInputs Δ → PolyIntegrable)
    (hmom : ∀ Δ, CriticalInputs Δ → ∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
      criticalMoment f = ∫ ω : TemperedField, ∏ i, ω (f i) ∂criticalFieldLaw)
    (hinv : ∀ Δ, CriticalInputs Δ → CriticalCorrelations Δ → PolyInvariance Δ)
    (hmix : ∀ Δ, CriticalInputs Δ → FieldMixing)
    (hshell : ∀ Δ, PolyIntegrable → PolyInvariance Δ → FieldMixing → ShellOperators Δ)
    (hscal : ∀ Δ, PolyIntegrable → PolyInvariance Δ → ScalingContraction Δ)
    (hone : ∀ Δ, TestMaps Δ → PolyIntegrable →
      (∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
        criticalMoment f = ∫ ω : TemperedField, ∏ i, ω (f i) ∂criticalFieldLaw) →
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H), IsRadialSpace Δ vec →
        ∃ Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H, IsRealization Δ 1 Ψ ∧
          ∀ (k : ℕ) (f : Fin k → OffTest), (∀ i, BallTest (f i).1) →
            Ψ (∏ i, MvPolynomial.X (0, f i)) = vec k fun i => (f i).1)
    (htwo : ∀ Δ, PolyIntegrable → ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H), IsRealization Δ 1 Ψ →
        ∃ Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H), IsRealization Δ 2 Ψ₂ ∧
          ∀ p q : FieldPoly (Fin 1), Ψ₂ (MvPolynomial.rename (fun x => ((0 : Fin 2), x.2)) p
              * MvPolynomial.rename (fun x => ((1 : Fin 2), x.2)) q)
            = ((Ψ p ⊗ₜ[ℝ] Ψ q : H ⊗[ℝ] H) : UniformSpace.Completion (H ⊗[ℝ] H)))
    (hoverlap : ∀ Δ, CriticalInputs Δ → CriticalCorrelations Δ → OverlapFieldExists Δ)
    (hcommon : CommonEigenvector) (hprim : FirstEnergyPrimary) (hno : NoSecondVector) :
    SimpleFirstEnergy := by
  intro Δ hin hcorr
  refine ⟨exists_radialSpace (hmaps Δ) hcorr, ?_⟩
  intro H _ _ _ vec hvec hdisc hfirst hgen hscalar
  obtain ⟨E, hleast, v₀, hE₀, he₀, hr₀, f, g, -, -, -, hne⟩ := id hscalar
  obtain ⟨Q, hQ⟩ := hoverlap Δ hin hcorr
  have hi := hint Δ hin
  have hv := hinv Δ hin hcorr
  have hm := hmix Δ hin
  obtain ⟨Ψ, hΨ, hΨv⟩ := hone Δ (hmaps Δ) hi (hmom Δ hin) H vec hvec
  obtain ⟨Ψ₂, hΨ₂, hΨ₂v⟩ := htwo Δ hi H Ψ hΨ
  have hset : RadialSetup Δ E vec Ψ Ψ₂ Q :=
    ⟨hin, hcorr, hvec, hdisc, hfirst, hgen, hscalar, hleast, hΨ, hΨv, hΨ₂, hΨ₂v, hmaps Δ, hi, hv, hm,
      hshell Δ hi hv hm, hscal Δ hi hv, hQ⟩
  obtain ⟨v, hE, he, hr, ⟨C, hC, hpair⟩, horth⟩ := hcommon Δ E H vec Ψ Ψ₂ Q hset
  have key : ∀ w : H, HasEnergy Δ vec E w → IsSpinEven vec w → ∃ a : ℝ, w = a • v := by
    intro w hw hwe
    refine ⟨⟪w, v⟫_ℝ / ⟪v, v⟫_ℝ, sub_eq_zero.mp ?_⟩
    have hw' := hw.sub_smul hE (⟪w, v⟫_ℝ / ⟪v, v⟫_ℝ)
    have hwe' := hwe.sub_smul he (⟪w, v⟫_ℝ / ⟪v, v⟫_ℝ)
    have h0 : ⟪w - (⟪w, v⟫_ℝ / ⟪v, v⟫_ℝ) • v, v⟫_ℝ = 0 := by
      rw [inner_sub_left, real_inner_smul_left]
      by_cases hv0 : v = 0
      · simp [hv0]
      · rw [div_mul_cancel₀ _ (inner_self_ne_zero.mpr hv0), sub_self]
    exact hno Δ E H vec Ψ Ψ₂ Q hset v _ C hE he hr hpair hC hw' hwe'
      (hprim Δ E H vec Ψ Ψ₂ Q hset _ hw' hwe') h0 (horth _ hw' hwe' h0)
  obtain ⟨a, ha⟩ := key v₀ hE₀ he₀
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha
    exact hne (by rw [ha, inner_zero_left])
  have hv₀ : v = a⁻¹ • v₀ := by rw [ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
  refine ⟨E, hleast, v, ?_, fun w => ⟨fun h => key w h.1 h.2, ?_⟩, hv₀ ▸ hr₀.smul a⁻¹,
    hprim Δ E H vec Ψ Ψ₂ Q hset v hE he, C, hC, hpair⟩
  · rintro rfl
    exact hne (by rw [ha, smul_zero, inner_zero_left])
  · rintro ⟨b, rfl⟩
    exact ⟨hE.smul b, he.smul b⟩

end IsingMag
