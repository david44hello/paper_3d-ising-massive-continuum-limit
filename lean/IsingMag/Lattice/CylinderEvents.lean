-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Objects

/-!
# From finitely many spins to an infinite exterior

Bounds for the joint probability of a fixed event with all events on finitely many sites of a set
extend to all events on the set.
-/

@[expose] public section

open MeasureTheory Set

namespace IsingMag

/-- The events that depend on finitely many sites of `U`. -/
def finiteEvents (U : Set Site) : Set (Set (Site → Bool)) :=
  {F | ∃ D : Finset Site, (D : Set Site) ⊆ U ∧ MeasurableSet[cylinderEvents (D : Set Site)] F}

theorem isSetRing_finiteEvents (U : Set Site) : IsSetRing (finiteEvents U) := by
  classical
  have hempty : (∅ : Set (Site → Bool)) ∈ finiteEvents U := by
    refine ⟨∅, by simp, ?_⟩
    exact @MeasurableSet.empty (Site → Bool)
      (cylinderEvents (X := fun _ : Site => Bool) ((∅ : Finset Site) : Set Site))
  have hpair :
      ∀ F ∈ finiteEvents U, ∀ G ∈ finiteEvents U,
        ∃ D : Finset Site, (D : Set Site) ⊆ U ∧
          MeasurableSet[cylinderEvents (D : Set Site)] F ∧
          MeasurableSet[cylinderEvents (D : Set Site)] G := by
    rintro F ⟨D, hDU, hF⟩ G ⟨D', hD'U, hG⟩
    have hD :
        (D : Set Site) ⊆ ((D ∪ D' : Finset Site) : Set Site) := by
      intro i hi
      exact Finset.mem_union.mpr (Or.inl hi)
    have hD' :
        (D' : Set Site) ⊆ ((D ∪ D' : Finset Site) : Set Site) := by
      intro i hi
      exact Finset.mem_union.mpr (Or.inr hi)
    refine ⟨D ∪ D', ?_, (cylinderEvents_mono hD) F hF,
      (cylinderEvents_mono hD') G hG⟩
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hDU hi
    · exact hD'U hi
  have hunion :
      ∀ F ∈ finiteEvents U, ∀ G ∈ finiteEvents U,
        F ∪ G ∈ finiteEvents U := by
    intro F hF G hG
    obtain ⟨D, hDU, hFD, hGD⟩ := hpair F hF G hG
    exact ⟨D, hDU, hFD.union hGD⟩
  have hdiff :
      ∀ F ∈ finiteEvents U, ∀ G ∈ finiteEvents U,
        F \ G ∈ finiteEvents U := by
    intro F hF G hG
    obtain ⟨D, hDU, hFD, hGD⟩ := hpair F hF G hG
    exact ⟨D, hDU, hFD.diff hGD⟩
  constructor <;> aesop

theorem generateFrom_finiteEvents (U : Set Site) :
    MeasurableSpace.generateFrom (finiteEvents U) = cylinderEvents U := by
  classical
  apply le_antisymm
  · have hgen :
        ∀ A ∈ finiteEvents U, MeasurableSet[cylinderEvents U] A := by
      rintro A ⟨D, hDU, hA⟩
      exact (cylinderEvents_mono hDU) A hA
    first
    | exact MeasurableSpace.generateFrom_le hgen
    | exact MeasurableSpace.generateFrom_le.mpr hgen
  · unfold cylinderEvents
    refine iSup₂_le fun i hi => ?_
    intro A hA
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨{i}, ?_, ?_⟩
    · simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using hi
    · have hle :
          (inferInstance : MeasurableSpace Bool).comap (fun σ : Site → Bool => σ i) ≤
            cylinderEvents (X := fun _ : Site => Bool)
              (({i} : Finset Site) : Set Site) := by
        unfold cylinderEvents
        exact le_iSup_of_le i
          (le_iSup_of_le
            (show i ∈ (({i} : Finset Site) : Set Site) by simp) le_rfl)
      exact hle A hA

/-- An event on `U` is approximated by events on finitely many sites of `U`. -/
theorem exists_finiteEvent_near (P : Measure (Site → Bool)) [IsProbabilityMeasure P] (U : Set Site)
    {F : Set (Site → Bool)} (hF : MeasurableSet[cylinderEvents U] F) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ∈ finiteEvents U, P.real (symmDiff F A) < ε := by
  classical
  have hle : cylinderEvents (X := fun _ : Site => Bool) U ≤
      (inferInstance : MeasurableSpace (Site → Bool)) :=
    cylinderEvents_le_pi
  let Q : @Measure (Site → Bool) (cylinderEvents U) := P.trim hle
  have hQ_univ : Q Set.univ = P Set.univ := by
    change (P.trim hle) Set.univ = P Set.univ
    exact trim_measurableSet_eq hle
      (@MeasurableSet.univ (Site → Bool) (cylinderEvents U))
  haveI : @IsFiniteMeasure (Site → Bool) (cylinderEvents U) Q := by
    constructor
    rw [hQ_univ]
    exact measure_lt_top P Set.univ
  have hcover :
      ∃ D : Set (Set (Site → Bool)),
        D.Countable ∧ D ⊆ finiteEvents U ∧ Q (⋃₀ D)ᶜ = 0 := by
    refine ⟨{(Set.univ : Set (Site → Bool))}, Set.countable_singleton _, ?_, ?_⟩
    · intro A hA
      have hAeq : A = Set.univ := Set.mem_singleton_iff.mp hA
      subst A
      refine ⟨∅, by simp, ?_⟩
      exact @MeasurableSet.univ (Site → Bool)
        (cylinderEvents (X := fun _ : Site => Bool) ((∅ : Finset Site) : Set Site))
    · simp
  obtain ⟨A, hA, hQA⟩ :=
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (mα := cylinderEvents U) (μ := Q) (ε := ENNReal.ofReal ε)
      (isSetRing_finiteEvents U) hcover
      (generateFrom_finiteEvents U).symm hF (ENNReal.ofReal_pos.mpr hε)
  have hAU : MeasurableSet[cylinderEvents U] A := by
    rcases hA with ⟨D, hDU, hAD⟩
    exact (cylinderEvents_mono hDU) A hAD
  have htrim : Q (symmDiff A F) = P (symmDiff A F) := by
    change (P.trim hle) (symmDiff A F) = P (symmDiff A F)
    exact trim_measurableSet_eq hle (hAU.symmDiff hF)
  rw [htrim] at hQA
  refine ⟨A, hA, ?_⟩
  change (P (symmDiff F A)).toReal < ε
  apply ENNReal.toReal_lt_of_lt_ofReal
  rw [symmDiff_comm F A]
  exact hQA

/-- Two-sided bounds extend from events on finitely many sites to all events on `U`. -/
theorem cylinder_bound (P : Measure (Site → Bool)) [IsProbabilityMeasure P] (U : Set Site)
    {E : Set (Site → Bool)} (hE : MeasurableSet E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ D : Finset Site, (D : Set Site) ⊆ U →
      ∀ F, MeasurableSet[cylinderEvents (D : Set Site)] F →
        a * P.real F ≤ P.real (E ∩ F) ∧ P.real (E ∩ F) ≤ b * P.real F)
    (F : Set (Site → Bool)) (hF : MeasurableSet[cylinderEvents U] F) :
    a * P.real F ≤ P.real (E ∩ F) ∧ P.real (E ∩ F) ≤ b * P.real F := by
  classical
  have happrox (δ : ℝ) (hδ : 0 < δ) :
      a * P.real F ≤ P.real (E ∩ F) + (a + 1) * δ ∧
        P.real (E ∩ F) ≤ b * P.real F + (b + 1) * δ := by
    obtain ⟨A, hA, hnear⟩ := exists_finiteEvent_near P U hF hδ
    obtain ⟨D, hDU, hAD⟩ := hA
    have hbound := h D hDU A hAD
    have htransfer {S T : Set (Site → Bool)}
        (hST : S ⊆ T ∪ symmDiff F A) :
        P.real S ≤ P.real T + δ := by
      calc
        P.real S ≤ P.real (T ∪ symmDiff F A) :=
          measureReal_mono hST
        _ ≤ P.real T + P.real (symmDiff F A) :=
          measureReal_union_le _ _
        _ ≤ P.real T + δ := add_le_add (le_refl (P.real T)) hnear.le
    have hFA : P.real F ≤ P.real A + δ := by
      apply htransfer
      intro σ hσF
      by_cases hσA : σ ∈ A
      · exact Or.inl hσA
      · exact Or.inr (Or.inl ⟨hσF, hσA⟩)
    have hAF : P.real A ≤ P.real F + δ := by
      apply htransfer
      intro σ hσA
      by_cases hσF : σ ∈ F
      · exact Or.inl hσF
      · exact Or.inr (Or.inr ⟨hσA, hσF⟩)
    have hEF_EA : P.real (E ∩ F) ≤ P.real (E ∩ A) + δ := by
      apply htransfer
      intro σ hσ
      by_cases hσA : σ ∈ A
      · exact Or.inl ⟨hσ.1, hσA⟩
      · exact Or.inr (Or.inl ⟨hσ.2, hσA⟩)
    have hEA_EF : P.real (E ∩ A) ≤ P.real (E ∩ F) + δ := by
      apply htransfer
      intro σ hσ
      by_cases hσF : σ ∈ F
      · exact Or.inl ⟨hσ.1, hσF⟩
      · exact Or.inr (Or.inr ⟨hσ.2, hσF⟩)
    constructor
    · have hmul := mul_le_mul_of_nonneg_left hFA ha
      nlinarith [hbound.1]
    · have hmul := mul_le_mul_of_nonneg_left hAF hb
      nlinarith [hbound.2]
  constructor
  · apply le_of_forall_pos_le_add
    intro η hη
    have ha1 : 0 < a + 1 := by linarith
    have hη' := (happrox (η / (a + 1)) (div_pos hη ha1)).1
    have hcancel : (a + 1) * (η / (a + 1)) = η := by
      field_simp [ne_of_gt ha1] <;> ring
    simpa only [hcancel] using hη'
  · apply le_of_forall_pos_le_add
    intro η hη
    have hb1 : 0 < b + 1 := by linarith
    have hη' := (happrox (η / (b + 1)) (div_pos hη hb1)).2
    have hcancel : (b + 1) * (η / (b + 1)) = η := by
      field_simp [ne_of_gt hb1] <;> ring
    simpa only [hcancel] using hη'

end IsingMag
