-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PairingIntegral
public import IsingMag.Lattice.BlockFubini
public import IsingMag.Lattice.PointSteps

/-!
# An integrable majorant for the scaled cumulants

* `pi_withDensity_ofReal`: a product of measures with densities has the product density.
* `lintegral_weighted_pairing_lt_top`: the pairing weight on `ℝ³` times `∏ ρ (x i)`, for one integrable
  `ρ` with values in `[0, 1]`, has a finite integral, also if the first point stands at the origin.
* `ae_injective`: almost all tuples of points are tuples of distinct points.
-/

@[expose] public section

open MeasureTheory Function Set
open scoped ENNReal

namespace IsingMag

/-! ### Product densities -/

section Density

variable {ι : Type*} [Fintype ι] {X : Type*} [MeasurableSpace X] (μ : ι → Measure X)
  [∀ i, SigmaFinite (μ i)]

theorem lintegral_prod_ofReal {φ : ι → X → ℝ} (hφ : ∀ i, Integrable (φ i) (μ i))
    (hφ0 : ∀ i x, 0 ≤ φ i x) :
    ∫⁻ x, ∏ i, ENNReal.ofReal (φ i (x i)) ∂Measure.pi μ
      = ∏ i, ∫⁻ x, ENNReal.ofReal (φ i x) ∂μ i := by
  have h1 : ∀ x : ι → X, ∏ i, ENNReal.ofReal (φ i (x i)) = ENNReal.ofReal (∏ i, φ i (x i)) :=
    fun x => (ENNReal.ofReal_prod_of_nonneg fun i _ => hφ0 i _).symm
  simp only [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hφ)
    (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hφ0 i _),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hφ0 i)]
  exact Finset.prod_congr rfl fun i _ =>
    ofReal_integral_eq_lintegral_ofReal (hφ i) (Filter.Eventually.of_forall (hφ0 i))

/-- The product of the measures with densities `φ i` has the density `∏ φ i (x i)`. -/
theorem pi_withDensity_ofReal {φ : ι → X → ℝ} (hm : ∀ i, Measurable (φ i))
    (hφ : ∀ i, Integrable (φ i) (μ i)) (hφ0 : ∀ i x, 0 ≤ φ i x) :
    Measure.pi (fun i => (μ i).withDensity fun x => ENNReal.ofReal (φ i x))
      = (Measure.pi μ).withDensity fun x => ∏ i, ENNReal.ofReal (φ i (x i)) := by
  have hfin : ∀ i, IsFiniteMeasure ((μ i).withDensity fun x => ENNReal.ofReal (φ i x)) := fun i =>
    isFiniteMeasure_withDensity_ofReal (hφ i).hasFiniteIntegral
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have h1 : ∀ x : ι → X, (univ.pi s).indicator (fun x => ∏ i, ENNReal.ofReal (φ i (x i))) x
      = ∏ i, ENNReal.ofReal ((s i).indicator (φ i) (x i)) := by
    intro x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [indicator_of_mem (hx i (mem_univ i))]
    · rw [indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by
        by_contra h
        push_neg at h
        exact hx fun i _ => h i
      refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
      rw [indicator_of_notMem hi, ENNReal.ofReal_zero]
  simp only [h1]
  rw [lintegral_prod_ofReal μ (fun i => (hφ i).indicator (hs i))
    fun i x => indicator_nonneg (fun x _ => hφ0 i x) x]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s i
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero]

end Density

/-! ### The weighted integral of the pairing weight -/

section Pairing

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem spacePairing_nonneg (x : ι → Space) : 0 ≤ spacePairing x :=
  pairingSum_nonneg (fun _ _ => zero_le_one.trans (one_le_spaceWeight _)) (fun _ => zero_le_one) _

theorem measurable_spacePairing : Measurable (spacePairing : (ι → Space) → ℝ) := by
  unfold spacePairing pairingSum pairingFactor
  refine Finset.measurable_sum _ fun π _ => Finset.measurable_prod _ fun j _ => ?_
  split_ifs
  · exact measurable_const
  · exact measurable_spaceWeight.comp ((measurable_pi_apply j).sub (measurable_pi_apply (π j)))
  · exact measurable_const

/-- The weighted integral of the pairing weight is finite if every base measure is the volume, or a
point mass at the origin for the first index. -/
theorem lintegral_weighted_pairing_lt_top (ν : ι → Measure Space) [∀ i, SigmaFinite (ν i)]
    (hν : ∀ i, ν i = volume ∨ (ν i = Measure.dirac 0 ∧ ∀ j, i ≤ j)) {ρ : Space → ℝ}
    (hρm : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∀ x, ρ x ≤ 1) (hρ : Integrable ρ) :
    ∫⁻ x : ι → Space, ENNReal.ofReal ((∏ i, ρ (x i)) * spacePairing x) ∂Measure.pi ν < ∞ := by
  set M : ℝ≥0∞ := 1 + ∫⁻ x, ENNReal.ofReal (ρ x) with hM
  have hMfin : M < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, by
    rw [← ofReal_integral_eq_lintegral_ofReal hρ (Filter.Eventually.of_forall hρ0)]
    exact ENNReal.ofReal_lt_top⟩
  set K : ℝ≥0∞ := M * (2 + ∫⁻ x in Metric.ball (0 : Space) 1,
    ENNReal.ofReal (‖x‖ ^ (-(3 / 2) : ℝ))) with hK
  have hKfin : K < ∞ := ENNReal.mul_lt_top hMfin
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofNat_lt_top, lintegral_ball_rpow_lt_top⟩)
  have hMK : M ≤ K := by
    calc M = M * 1 := (mul_one M).symm
      _ ≤ K := mul_le_mul_right (one_le_two.trans le_self_add) M
  have hint : ∀ i, Integrable ρ (ν i) := by
    intro i
    rcases hν i with h | ⟨h, -⟩
    · rw [h]; exact hρ
    · rw [h]
      exact Integrable.of_bound hρm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hρ0 x)]; exact hρ1 x)
  have hfin : ∀ i, IsFiniteMeasure ((ν i).withDensity fun x => ENNReal.ofReal (ρ x)) := fun i =>
    isFiniteMeasure_withDensity_ofReal (hint i).hasFiniteIntegral
  have hle1 : ∀ x, ENNReal.ofReal (ρ x) ≤ M := fun x =>
    (ENNReal.ofReal_le_one.mpr (hρ1 x)).trans le_self_add
  have hmass : ∀ i, ((ν i).withDensity fun x => ENNReal.ofReal (ρ x)) univ ≤ K := by
    intro i
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine le_trans ?_ hMK
    rcases hν i with h | ⟨h, -⟩
    · rw [h]; exact le_add_self
    · rw [h, lintegral_dirac' _ hρm.ennreal_ofReal]; exact hle1 0
  have h := lintegral_pairingSum_le (fun i => (ν i).withDensity fun x => ENNReal.ofReal (ρ x))
    (v := fun x y => spaceWeight (x - y)) (K := K)
    (by
      have h1 : Measurable fun p : Space × Space => spaceWeight (p.1 - p.2) :=
        measurable_spaceWeight.comp (measurable_fst.sub measurable_snd)
      exact h1)
    (fun x y => zero_le_one.trans (one_le_spaceWeight _)) hmass ?_
  · have h2 := pi_withDensity_ofReal ν (φ := fun _ => ρ) (fun _ => hρm) hint fun _ => hρ0
    rw [h2] at h
    have hprodm : Measurable fun x : ι → Space => ∏ i, ENNReal.ofReal (ρ (x i)) :=
      Finset.measurable_prod _ fun i _ => (hρm.comp (measurable_pi_apply i)).ennreal_ofReal
    have h3 := lintegral_withDensity_eq_lintegral_mul (Measure.pi ν) hprodm
      (measurable_spacePairing (ι := ι)).ennreal_ofReal
    refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_le_of_lt h
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.pow_lt_top hKfin)))
    refine Eq.trans ?_ h3.symm
    refine lintegral_congr fun x => ?_
    rw [Pi.mul_apply, ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hρ0 _),
      ENNReal.ofReal_prod_of_nonneg fun i _ => hρ0 _]
  · rintro i ⟨j, hj⟩ y
    rcases hν i with h | ⟨-, h⟩
    · rw [h]
      exact lintegral_spaceWeight_le hρm.ennreal_ofReal hle1 le_add_self y
    · exact absurd (h j) (not_le.mpr hj)

theorem measurable_cons_zero (k : ℕ) :
    Measurable fun y : Fin k → Space => (Fin.cons (0 : Space) y : Fin (k + 1) → Space) := by
  refine measurable_pi_iff.mpr fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · exact measurable_const
  · exact measurable_pi_apply i

/-- The integral with the first point at the origin. -/
theorem integrable_weighted_pairing_cons {k : ℕ} {ρ : Space → ℝ} (hρm : Measurable ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∀ x, ρ x ≤ 1) (hρ : Integrable ρ) (hzero : ρ 0 = 1) :
    Integrable fun y : Fin k → Space => (∏ i, ρ (y i))
      * spacePairing (Fin.cons (0 : Space) y : Fin (k + 1) → Space) := by
  let F : (Fin (k + 1) → Space) → ℝ := fun x => (∏ i, ρ (x i)) * spacePairing x
  have hFm : Measurable F :=
    (Finset.measurable_prod _ fun i _ => hρm.comp (measurable_pi_apply i)).mul
      measurable_spacePairing
  have hcons : ∀ y : Fin k → Space, F (Fin.cons (0 : Space) y : Fin (k + 1) → Space)
      = (∏ i, ρ (y i)) * spacePairing (Fin.cons (0 : Space) y : Fin (k + 1) → Space) := by
    intro y
    change (∏ i, ρ ((Fin.cons (0 : Space) y : Fin (k + 1) → Space) i)) * _ = _
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hzero, one_mul]
  have hEm : Measurable fun p : Space × (Fin k → Space) => ENNReal.ofReal
      (F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Space) 0).symm p)) :=
    hFm.ennreal_ofReal.comp
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Space) 0).symm.measurable
  let ν : Fin (k + 1) → Measure Space := fun i => if i = 0 then Measure.dirac 0 else volume
  have hνs : ∀ i, SigmaFinite (ν i) := fun i => by
    change SigmaFinite (if i = 0 then Measure.dirac 0 else volume)
    split_ifs <;> infer_instance
  have hlt := lintegral_weighted_pairing_lt_top ν (fun i => by
    by_cases hi : i = 0
    · exact Or.inr ⟨if_pos hi, fun j => hi ▸ Fin.zero_le j⟩
    · exact Or.inl (if_neg hi)) hρm hρ0 hρ1 hρ
  have hmp := (measurePreserving_piFinSuccAbove ν 0).symm
  rw [← hmp.lintegral_comp hFm.ennreal_ofReal] at hlt
  have hν0 : ν 0 = Measure.dirac 0 := if_pos rfl
  have hνsucc : (Measure.pi fun j : Fin k => ν (Fin.succAbove 0 j)) = volume := by
    have h1 : (fun j : Fin k => ν (Fin.succAbove 0 j)) = fun _ => volume := by
      funext j
      exact if_neg (by rw [Fin.zero_succAbove]; exact Fin.succ_ne_zero j)
    rw [volume_pi]
    congr 1
  rw [hν0, hνsucc, lintegral_prod _ hEm.aemeasurable,
    lintegral_dirac' _ hEm.lintegral_prod_right'] at hlt
  · refine ⟨(hFm.comp (measurable_cons_zero k)).aestronglyMeasurable.congr
      (Filter.Eventually.of_forall hcons), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x =>
      mul_nonneg (Finset.prod_nonneg fun i _ => hρ0 _) (spacePairing_nonneg _))]
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun y => ?_)) hlt
    rw [← hcons y]
    congr 2
    change (Fin.cons (0 : Space) y : Fin (k + 1) → Space) = Fin.insertNth 0 0 y
    rw [Fin.insertNth_zero']

end Pairing

/-! ### Tuples of distinct points -/

section Injective

variable {ι : Type*} [Fintype ι]

theorem ae_linear_ne_zero (L : (ι → Space) →ₗ[ℝ] Space) (hL : ∃ x, L x ≠ 0) :
    ∀ᵐ x : ι → Space, L x ≠ 0 := by
  have hker : LinearMap.ker L ≠ ⊤ := by
    intro h
    obtain ⟨x, hx⟩ := hL
    have h1 : x ∈ LinearMap.ker L := h ▸ Submodule.mem_top
    exact hx (LinearMap.mem_ker.mp h1)
  have h := Measure.addHaar_submodule (volume : Measure (ι → Space)) _ hker
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) h
  have h1 : L x = 0 := not_not.mp hx
  exact LinearMap.mem_ker.mpr h1

theorem ae_injective : ∀ᵐ x : ι → Space, Injective x := by
  classical
  have h : ∀ᵐ x : ι → Space, ∀ i j : ι, i ≠ j → x i ≠ x j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun x h => absurd hij h
    · let L : (ι → Space) →ₗ[ℝ] Space :=
        { toFun := fun x => x i - x j
          map_add' := fun x y => by simp only [Pi.add_apply]; abel
          map_smul' := fun r x => by simp only [Pi.smul_apply, smul_sub, RingHom.id_apply] }
      have h1 := ae_linear_ne_zero L ⟨Pi.single i (EuclideanSpace.single 0 1), by
        change (Pi.single i (EuclideanSpace.single 0 1) : ι → Space) i
          - (Pi.single i (EuclideanSpace.single 0 1) : ι → Space) j ≠ 0
        rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij), sub_zero]
        simp⟩
      filter_upwards [h1] with x hx _ hxx
      exact hx (sub_eq_zero.mpr hxx)
  filter_upwards [h] with x hx i j hxx
  by_contra hij
  exact hx i j hij hxx

theorem ae_injective_cons (k : ℕ) :
    ∀ᵐ y : Fin k → Space, Injective (Fin.cons (0 : Space) y : Fin (k + 1) → Space) := by
  have h : ∀ᵐ y : Fin k → Space, ∀ j, y j ≠ 0 := by
    refine ae_all_iff.mpr fun j => ?_
    exact ae_linear_ne_zero (LinearMap.proj j : (Fin k → Space) →ₗ[ℝ] Space)
      ⟨Pi.single j (EuclideanSpace.single 0 1), by simp⟩
  filter_upwards [h, ae_injective] with y hy hinj
  refine Fin.cons_injective_iff.mpr ⟨?_, hinj⟩
  rintro ⟨j, hj⟩
  exact hy j hj

end Injective

/-! ### The bound of the scaled cumulants -/

end IsingMag
