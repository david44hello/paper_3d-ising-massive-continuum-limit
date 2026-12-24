-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Scalar.PointKernel
public import IsingMag.Lattice.PointMajorant

/-!
# The correlation of spins and scalars

`BondRule.exists_correlation`: the kernels of the lattice cumulants have one limit function, integrable on balls, for
all directions of the bonds, and the integrals against bounded converging weights converge.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace ENNReal

namespace IsingMag

variable {Δ E b c C : ℝ} {φ : CTest} {Dn : ℝ → ℝ} {p k : ℕ}

/-- The slots in the open ball of radius `m + 1` and at mutual distances more than `1 / (m + 1)`. -/
def slotRegion (p k m : ℕ) : Set (Slots p k) :=
  {z | (∀ i, ‖z.1 i‖ < m + 1) ∧ ∀ j, ‖z.2 j‖ < m + 1} ∩ apartSlots p k (1 / ((m : ℝ) + 1))

theorem isOpen_apartSlots (η : ℝ) : IsOpen (apartSlots p k η) := by
  have h1 : apartSlots p k η = (⋂ i, ⋂ j, ⋂ _ : i ≠ j, {z | η < ‖z.1 i - z.1 j‖})
      ∩ ((⋂ i, ⋂ j, {z | η < ‖z.1 i - z.2 j‖}) ∩ ⋂ i, ⋂ j, ⋂ _ : i ≠ j, {z | η < ‖z.2 i - z.2 j‖}) := by
    ext z
    simp [apartSlots]
  rw [h1]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (by fun_prop)
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by fun_prop)
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (by fun_prop)

theorem isOpen_slotRegion (m : ℕ) : IsOpen (slotRegion p k m) := by
  refine IsOpen.inter ?_ (isOpen_apartSlots _)
  have h1 : {z : Slots p k | (∀ i, ‖z.1 i‖ < m + 1) ∧ ∀ j, ‖z.2 j‖ < m + 1}
      = (⋂ i, {z | ‖z.1 i‖ < m + 1}) ∩ ⋂ j, {z | ‖z.2 j‖ < m + 1} := by
    ext z
    simp
  rw [h1]
  exact IsOpen.inter (isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const)
    (isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const)

theorem slotRegion_subset_ball (m : ℕ) : slotRegion p k m ⊆ ballSlots p k (m + 1) :=
  fun _ hz => ⟨fun i => (hz.1.1 i).le, fun j => (hz.1.2 j).le⟩

theorem volume_slotRegion (m : ℕ) : volume (slotRegion p k m) ≠ ∞ :=
  ((measure_mono (slotRegion_subset_ball m)).trans_lt (isCompact_ballSlots _).measure_lt_top).ne

theorem apartSlots_anti {η η' : ℝ} (h : η' ≤ η) : apartSlots p k η ⊆ apartSlots p k η' :=
  fun _ hz => ⟨fun i j hij => h.trans_lt (hz.1 i j hij), fun i j => h.trans_lt (hz.2.1 i j),
    fun i j hij => h.trans_lt (hz.2.2 i j hij)⟩

theorem monotone_slotRegion : Monotone (slotRegion p k) := by
  intro m n hmn z hz
  have h1 : (m : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hmn
  refine ⟨⟨fun i => (hz.1.1 i).trans_le h1, fun j => (hz.1.2 j).trans_le h1⟩, apartSlots_anti ?_ hz.2⟩
  exact one_div_le_one_div_of_le (by positivity) h1

/-- Almost all positions are distinct. -/
theorem ae_distinct_slots : ∀ᵐ z : Slots p k, (∀ i j, i ≠ j → z.1 i ≠ z.1 j) ∧ (∀ i j, z.1 i ≠ z.2 j) ∧
    ∀ i j, i ≠ j → z.2 i ≠ z.2 j := by
  have h1 := volume_measurePreserving_sumPiEquivProdPi fun _ : Fin p ⊕ Fin k => Space
  have h2 := (h1.symm).quasiMeasurePreserving.ae (ae_injective (ι := Fin p ⊕ Fin k))
  filter_upwards [h2] with z hz
  refine ⟨fun i j hij h3 => hij (Sum.inl_injective (hz (a₁ := .inl i) (a₂ := .inl j) h3)),
    fun i j h3 => Sum.inl_ne_inr (hz (a₁ := .inl i) (a₂ := .inr j) h3),
    fun i j hij h3 => hij (Sum.inr_injective (hz (a₁ := .inr i) (a₂ := .inr j) h3))⟩

theorem ae_mem_slotRegion : ∀ᵐ z : Slots p k, ∃ m, z ∈ slotRegion p k m := by
  filter_upwards [ae_distinct_slots] with z hz
  have hinv : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hbig : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ m : ℕ in atTop, z ∈ slotRegion p k m := by
    refine Filter.Eventually.and (Filter.Eventually.and ?_ ?_) (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
    · exact eventually_all.mpr fun i => hbig.eventually_gt_atTop _
    · exact eventually_all.mpr fun j => hbig.eventually_gt_atTop _
    · refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => absurd hij h
      · filter_upwards [hinv.eventually_lt_const (norm_pos_iff.mpr (sub_ne_zero.mpr (hz.1 i j hij)))] with m hm _ using hm
    · exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
        hinv.eventually_lt_const (norm_pos_iff.mpr (sub_ne_zero.mpr (hz.2.1 i j)))
    · refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => absurd hij h
      · filter_upwards [hinv.eventually_lt_const (norm_pos_iff.mpr (sub_ne_zero.mpr (hz.2.2 i j hij)))] with m hm _ using hm
  exact h1.exists

theorem exists_tensorFun_bound (g : Fin p → CTest) {w : (Fin k → Space) → ℝ} (hw : Continuous w)
    (hwc : HasCompactSupport w) : ∃ N : ℝ, ∀ z : Slots p k, |tensorFun g w z| ≤ N := by
  obtain ⟨L, N, hN1, -, hN⟩ := exists_common_bounds g
  obtain ⟨N', hN'⟩ := hw.bounded_above_of_compact_support hwc
  refine ⟨N ^ p * N', fun z => ?_⟩
  rw [tensorFun, abs_mul]
  exact mul_le_mul (abs_testProd_le hN _) (hN' _) (abs_nonneg _) (by positivity)

/-- The product of tests at the lattice points vanishes off an open set that contains the box of the supports. -/
theorem eventually_step_outside {g : Fin p → CTest} {w : (Fin k → Space) → ℝ} {S : Set (Slots p k)} (hS : IsOpen S)
    (hbox : BoxIn g w S) : ∀ᶠ r : ℝ in atTop, ∀ z, z ∉ S → tensorFun g w (stepSlots r z) = 0 := by
  have hbc : IsCompact (slotBox (fun i => tsupport ((g i).1 : Space → ℝ)) (tsupport w)) := by
    rw [slotBox_eq]
    exact (isCompact_univ_pi fun i => (g i).2).prod hbox.supp
  obtain ⟨δ, hδ, hthick⟩ := hbc.exists_thickening_subset_open hS fun z hz => hbox.sub z.1 z.2 hz.1 hz.2
  have h1 : Tendsto (fun r : ℝ => 2 / r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [h1.eventually_lt_const hδ, eventually_gt_atTop 0] with r h2 hr z hz
  by_contra h3
  refine hz (hthick (Metric.mem_thickening_iff.mpr ⟨stepSlots r z, ⟨fun i => ?_, ?_⟩, ?_⟩))
  · refine subset_tsupport _ fun h4 => h3 ?_
    rw [tensorFun, Finset.prod_eq_zero (Finset.mem_univ i) h4, zero_mul]
  · refine subset_tsupport _ fun h4 => h3 ?_
    rw [tensorFun, h4, mul_zero]
  · rw [dist_comm]
    exact (dist_stepSlots_le hr z).trans_lt h2

theorem tendsto_fst_top {κ : Type*} : Tendsto (fun i : ℝ × κ => i.1) (atTop ×ˢ (⊤ : Filter κ)) atTop := tendsto_fst

section Rule

variable (h : BondRule b φ Dn c C) (hin : ThermalInputs Δ E) {V : TemperedField → ℝ} {M : ℝ}
  (hV : BondVariable Dn V M) {θ : ℝ}
  (hθ : ∀ a, 0 < a → Tendsto (fun p : ℝ × ℝ => Dn (p.1 * p.2) / Dn p.2) (ratioFilter a) (𝓝 (a ^ θ)))

include h hin hV hθ

/-- The kernels converge against products of tests with separated supports. -/
theorem BondRule.exists_tensor_limit {η : ℝ} (hη : 0 < η) {S : Set (Slots p k)} (hS : IsOpen S) (hSη : S ⊆ apartSlots p k η)
    {g : Fin p → CTest} {w : (Fin k → Space) → ℝ} (hbox : BoxIn g w S) : ∃ L : ℝ,
      Tendsto (fun i : ℝ × (Fin k → Fin 3) => ∫ z in S, tensorFun g w (stepSlots i.1 z) * bondKernel Dn i z)
        (atTop ×ˢ ⊤) (𝓝 L) := by
  have hout := tendsto_fst_top.eventually (eventually_step_outside hS hbox) (α := ℝ × (Fin k → Fin 3))
  have hall : ∀ᶠ i : ℝ × (Fin k → Fin 3) in atTop ×ˢ ⊤, ∫ z in S, tensorFun g w (stepSlots i.1 z) * bondKernel Dn i z
      = ∫ z, tensorFun g w (stepSlots i.1 z) * bondKernel Dn i z := hout.mono fun i hi => by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    rw [hi z hz, zero_mul]
  by_cases hne : ∀ i, (tsupport ((g i).1 : Space → ℝ)).Nonempty
  · choose x₀ hx₀ using hne
    have hη4 : 0 < η / 4 := by positivity
    have hsep : ∀ y ∈ tsupport w, SepAway (η / 4) η (testsPoly g) y := fun y hy => by
      refine ⟨fun i j hij => ?_, ?_⟩
      · have h1 := (hSη (hbox.sub x₀ y hx₀ hy)).2.2 i j hij
        simp only at h1
        linarith
      · refine Subalgebra.prod_mem _ fun i _ => MvPolynomial.X_mem_supported.mpr fun j _ x hx => ?_
        by_contra hgx
        have hmem : x ∈ tsupport ((g i).1 : Space → ℝ) := subset_tsupport _ hgx
        have h1 := (hSη (hbox.sub (Function.update x₀ i x) y (fun l => by
          by_cases hl : l = i
          · subst hl; rwa [Function.update_self]
          · rw [Function.update_of_ne hl]; exact hx₀ l) hy)).2.1 i j
        simp only [Function.update_self] at h1
        linarith
    refine ⟨_, (h.tendsto_bond_average hin hV hθ hη4 (by linarith) hbox.cont hbox.supp hsep).congr' ?_⟩
    filter_upwards [hall, tendsto_fst_top.eventually (eventually_ge_atTop 1)] with i h1 h2
    rw [h1]
    exact (integral_tensor_kernel h2 i.2 g hbox.supp).symm
  · push_neg at hne
    obtain ⟨i₀, hi₀⟩ := hne
    refine ⟨0, tendsto_const_nhds.congr fun i => ?_⟩
    refine (integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)).symm
    have h1 : (g i₀).1 ((stepSlots i.1 z).1 i₀) = 0 := image_eq_zero_of_notMem_tsupport (by rw [hi₀]; exact notMem_empty _)
    simp only [Pi.zero_apply]
    rw [tensorFun, Finset.prod_eq_zero (Finset.mem_univ i₀) h1, zero_mul, zero_mul]

/-- **The correlation of `p` spins and `k` scalars.** -/
theorem BondRule.exists_correlation (p k : ℕ) : ∃ c₀ : Slots p k → ℝ, Measurable c₀ ∧ ∀ L : ℝ,
    IntegrableOn c₀ (ballSlots p k L) ∧ ∀ (G : ℝ × (Fin k → Fin 3) → Slots p k → ℝ) (F : Slots p k → ℝ) (N : ℝ),
      (∀ i, Measurable (G i)) → Measurable F → (∀ i z, |G i z| ≤ N) → (∀ z, |F z| ≤ N) →
        (∀ᵐ z ∂volume.restrict (ballSlots p k L), Tendsto (fun i => G i z) (atTop ×ˢ ⊤) (𝓝 (F z))) →
          Tendsto (fun i => ∫ z in ballSlots p k L, G i z * bondKernel Dn i z) (atTop ×ˢ ⊤)
            (𝓝 (∫ z in ballSlots p k L, F z * c₀ z)) := by
  have hηm : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 1) := fun m => by positivity
  choose B₀ hB₀ hB using fun m : ℕ => h.exists_point_bound hin (half_pos (hηm m)) p k
  have hinv : ∀ u : ℝ, Tendsto (fun i : ℝ × (Fin k → Fin 3) => u / i.1) (atTop ×ˢ ⊤) (𝓝 0) := fun u =>
    tendsto_const_nhds.div_atTop tendsto_fst_top
  have hbound : ∀ m : ℕ, ∀ᶠ i : ℝ × (Fin k → Fin 3) in atTop ×ˢ ⊤, ∀ z ∈ slotRegion p k m, |bondKernel Dn i z| ≤ B₀ m := by
    intro m
    filter_upwards [tendsto_fst_top.eventually (hB m), tendsto_fst_top.eventually (eventually_gt_atTop 0),
      (hinv 8).eventually_le_const (hηm m)] with i h1 h2 h3 z hz
    exact h1 _ _ (farSlots_of_apart h2 h3 hz.2 i.2)
  have hfam : ∀ m : ℕ, TestFamily volume (atTop ×ˢ (⊤ : Filter (Fin k → Fin 3))) (bondKernel Dn) (slotRegion p k m)
      {F | ∃ g w, BoxIn g w (slotRegion p k m) ∧ F = tensorFun g w} := by
    intro m
    constructor
    · rintro _ ⟨g, w, hbox, rfl⟩
      exact (continuous_tensorFun g hbox.cont).measurable
    · rintro _ ⟨g, w, hbox, rfl⟩
      exact exists_tensorFun_bound g hbox.cont hbox.supp
    · rintro _ ⟨g, w, hbox, rfl⟩
      obtain ⟨N, hN⟩ := exists_tensorFun_bound g hbox.cont hbox.supp
      obtain ⟨L, hL⟩ := h.exists_tensor_limit hin hV hθ (hηm m) (isOpen_slotRegion m) inter_subset_right hbox
      refine ⟨fun i z => tensorFun g w (stepSlots i.1 z), N, L,
        fun i => (continuous_tensorFun g hbox.cont).measurable.comp (measurable_stepSlots i.1), fun i z => hN _,
        Eventually.of_forall fun z => ?_, hL⟩
      exact ((continuous_tensorFun g hbox.cont).tendsto z).comp ((tendsto_stepSlots z).comp tendsto_fst_top)
    · exact fun u hu h0 => ae_zero_of_tensor (isOpen_slotRegion m) hu fun g w hbox => h0 _ ⟨g, w, hbox, rfl⟩
  have hSm : ∀ m, MeasurableSet (slotRegion p k m) := fun m => (isOpen_slotRegion m).measurableSet
  obtain ⟨c₀, hc₀m, hc₀⟩ := exists_kernel_density hSm volume_slotRegion monotone_slotRegion (measurable_bondKernel Dn) hbound hfam
  refine ⟨c₀, hc₀m, fun L => ?_⟩
  obtain ⟨A, hA0, hA⟩ := h.exists_kernel_star hin p k L
  have hQm : MeasurableSet (ballSlots p k L) := (isCompact_ballSlots L).measurableSet
  have hQS : ∀ᵐ z ∂volume.restrict (ballSlots p k L), ∃ m, z ∈ slotRegion p k m := ae_restrict_of_ae ae_mem_slotRegion
  have hi₀ := integrableOn_density hSm monotone_slotRegion (measurable_bondKernel Dn) hc₀m hc₀ hQm hQS
    (hA.mono fun i hi => hi.1) (hA.mono fun i hi => hi.2.1)
  refine ⟨hi₀, fun G F N hG hF hGN hFN hGF => ?_⟩
  have hν : Tendsto (fun m : ℕ => A * (1 / ((m : ℝ) + 1)) ^ (1 / 10 : ℝ)) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).rpow_const (p := (1 / 10 : ℝ)) (Or.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num)] at h1
    simpa using h1.const_mul A
  refine tendsto_weighted hSm volume_slotRegion monotone_slotRegion (measurable_bondKernel Dn) hbound hc₀ hQm hQS
    (hA.mono fun i hi => hi.1) hi₀ hν ?_ hG hF hGN hFN hGF
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop L] with m hm
  filter_upwards [hA, (hinv 4).eventually_le_const (hηm m)] with i h1 h2
  refine h1.2.2 _ (hηm m) h2 _ (hQm.diff (hSm m)) diff_subset fun z hz h3 => hz.2 ⟨⟨fun i => ?_, fun j => ?_⟩, h3⟩
  · linarith [hz.1.1 i]
  · linarith [hz.1.2 j]

end Rule

end IsingMag
