-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Scalar.Correlation

/-!
# The correlation function against tests

`BondRule.correlation_pairing`: for tests `g` and almost all separated points `y` whose balls of radius `a` do not meet
the supports, the integral of the correlation against the tests is the joint cumulant of the smears and the local fields.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace ENNReal

namespace IsingMag

variable {Δ E b c C : ℝ} {φ : CTest} {Dn : ℝ → ℝ} {p k : ℕ}

/-- The function `c₀` is the limit of the kernels. -/
structure KernelLimit (Dn : ℝ → ℝ) (c₀ : Slots p k → ℝ) : Prop where
  measurable : Measurable c₀
  integrable : ∀ L : ℝ, IntegrableOn c₀ (ballSlots p k L)
  limit : ∀ (L : ℝ) (G : ℝ × (Fin k → Fin 3) → Slots p k → ℝ) (F : Slots p k → ℝ) (N : ℝ),
    (∀ i, Measurable (G i)) → Measurable F → (∀ i z, |G i z| ≤ N) → (∀ z, |F z| ≤ N) →
      (∀ᵐ z ∂volume.restrict (ballSlots p k L), Tendsto (fun i => G i z) (atTop ×ˢ ⊤) (𝓝 (F z))) →
        Tendsto (fun i => ∫ z in ballSlots p k L, G i z * bondKernel Dn i z) (atTop ×ˢ ⊤)
          (𝓝 (∫ z in ballSlots p k L, F z * c₀ z))

/-! ### The region of the points -/

/-- The points at mutual distances more than `2 a` with the balls of radius `a` off the supports of the tests. -/
def sepRegion (a : ℝ) (g : Fin p → CTest) : Set (Fin k → Space) :=
  {y | (∀ i j, i ≠ j → 2 * a < ‖y i - y j‖) ∧
    ∀ i j, Disjoint (tsupport ((g i).1 : Space → ℝ)) (Metric.closedBall (y j) a)}

theorem isOpen_sepRegion {a : ℝ} (ha : 0 < a) (g : Fin p → CTest) : IsOpen (sepRegion a g : Set (Fin k → Space)) := by
  have h1 : (sepRegion a g : Set (Fin k → Space)) = (⋂ i, ⋂ j, ⋂ _ : i ≠ j, {y | 2 * a < ‖y i - y j‖})
      ∩ ⋂ i, ⋂ j, (fun y : Fin k → Space => y j) ⁻¹' (Metric.cthickening a (tsupport ((g i).1 : Space → ℝ)))ᶜ := by
    ext y
    simp only [sepRegion, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_compl_iff]
    refine and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun j => ?_)
    rw [(show IsCompact (tsupport ((g i).1 : Space → ℝ)) from (g i).2).cthickening_eq_biUnion_closedBall ha.le,
      Set.disjoint_left]
    simp only [mem_iUnion, Metric.mem_closedBall, not_exists, exists_prop, not_and]
    exact forall_congr' fun x => imp_congr_right fun _ => by rw [dist_comm]
  rw [h1]
  refine IsOpen.inter ?_ ?_
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (by fun_prop)
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (Metric.isClosed_cthickening.isOpen_compl).preimage (continuous_apply j)

/-- On a compact part of the region the tests vanish in slightly larger balls. -/
theorem exists_margin {a : ℝ} (g : Fin p → CTest) {T : Set (Fin k → Space)} (hT : IsCompact T) (hTR : T ⊆ sepRegion a g) :
    ∃ η : ℝ, a < η ∧ ∀ y ∈ T, SepAway a η (testsPoly g) y := by
  have h1 : ∀ i j, ∃ η' : ℝ, a < η' ∧ ∀ x ∈ tsupport ((g i).1 : Space → ℝ), ∀ y ∈ T, η' ≤ ‖x - y j‖ := by
    intro i j
    have hc : IsCompact (tsupport ((g i).1 : Space → ℝ) ×ˢ T) := IsCompact.prod (g i).2 hT
    obtain ⟨η', hη', h2⟩ := hc.exists_forall_le' (f := fun q : Space × (Fin k → Space) => ‖q.1 - q.2 j‖)
      (by fun_prop) (a := a) fun q hq => by
        by_contra hcon
        refine Set.disjoint_left.mp ((hTR hq.2).2 i j) hq.1 ?_
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact not_lt.mp hcon
    exact ⟨η', hη', fun x hx y hy => h2 (x, y) ⟨hx, hy⟩⟩
  choose η' hη' h2 using h1
  have h3 : ∀ᶠ η in 𝓝[>] a, a < η ∧ ∀ i j, η < η' i j := by
    refine Filter.Eventually.and self_mem_nhdsWithin (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)
    exact nhdsWithin_le_nhds (eventually_lt_nhds (hη' i j))
  obtain ⟨η, hη, h4⟩ := h3.exists
  refine ⟨η, hη, fun y hy => ⟨(hTR hy).1, Subalgebra.prod_mem _ fun i _ => MvPolynomial.X_mem_supported.mpr
    fun j _ x hx => ?_⟩⟩
  by_contra hgx
  have h5 := h2 i j x (subset_tsupport _ hgx) y hy
  linarith [h4 i j]

/-! ### The limit cumulant as a function of the points -/

theorem exists_fieldCumulant_bound (hin : CriticalInputs Δ) {V : TemperedField → ℝ} {M : ℝ} (hVm : Measurable V)
    (hVM : ∀ ω, |V ω| ≤ M) (θ a : ℝ) (Q : TestPoly) (k : ℕ) :
    ∃ B : ℝ, ∀ y : Fin k → Space, |fieldCumulant Δ θ V a Q y| ≤ B := by
  set A : ℝ := max 1 (|a ^ θ| * M) with hA
  have hA1 : 1 ≤ A := le_max_left _ _
  have hQi := (integrable_polyField hin Q).abs
  set U : ℝ := (∫ ω, |polyField Q ω| ∂criticalFieldLaw + 1) * A ^ k with hU
  have hQ0 : 0 ≤ ∫ ω, |polyField Q ω| ∂criticalFieldLaw := integral_nonneg fun _ => abs_nonneg _
  have hAk : 1 ≤ A ^ k := one_le_pow₀ hA1
  have hU1 : 1 ≤ U := by nlinarith
  obtain ⟨B, -, hB⟩ := exists_cumulantOf_le (Finset.univ : Finset (Fin (k + 1))) hU1
  refine ⟨B, fun y => ?_⟩
  rw [fieldCumulant, jointCumulant_eq_cumulantOf]
  refine hB _ fun S => ?_
  have hint : Integrable (fun ω => (|polyField Q ω| + 1) * A ^ k) criticalFieldLaw :=
    (hQi.add (integrable_const 1)).mul_const _
  have h1 : ∫ ω, (|polyField Q ω| + 1) * A ^ k ∂criticalFieldLaw = U := by
    rw [integral_mul_const, integral_add hQi (integrable_const 1), integral_const]
    simp [hU]
  rw [← h1]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hint
    (Eventually.of_forall fun ω => ?_))
  simp only
  rw [prod_block fun i => (Fin.cons (polyField Q) fun j ω => a ^ θ * V (zoomField Δ a (y j) ω) :
    Fin (k + 1) → TemperedField → ℝ) i ω, abs_mul]
  simp only [Fin.cons_zero, Fin.cons_succ]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
  · split_ifs
    · linarith
    · rw [abs_one]
      linarith [abs_nonneg (polyField Q ω)]
  · rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (g := fun _ => A) fun j _ => ?_).trans ?_
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hVM _) (abs_nonneg _)).trans (le_max_right _ _)
    · rw [Finset.prod_const]
      exact pow_le_pow_right₀ hA1 ((Finset.card_le_univ _).trans (by rw [Fintype.card_fin]))

section Rule

variable (h : BondRule b φ Dn c C) (hin : ThermalInputs Δ E) {V : TemperedField → ℝ} {M : ℝ}
  (hV : BondVariable Dn V M) {θ : ℝ}
  (hθ : ∀ a, 0 < a → Tendsto (fun p : ℝ × ℝ => Dn (p.1 * p.2) / Dn p.2) (ratioFilter a) (𝓝 (a ^ θ)))

include h hin hV hθ

theorem BondRule.measurable_fieldCumulant {a : ℝ} (ha : 0 < a) (g : Fin p → CTest) :
    Measurable ((sepRegion a g).indicator (fieldCumulant Δ θ V a (testsPoly g)) : (Fin k → Space) → ℝ) := by
  have hRm := (isOpen_sepRegion (k := k) ha g).measurableSet
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) => (sepRegion a g).indicator fun y : Fin k → Space =>
    unitCumulant Dn n (testsPoly g) fun j => (latticeTuple (n : ℝ) y j, (0 : Fin 3))) (fun n => ?_)
    (tendsto_pi_nhds.mpr fun y => ?_)
  · exact ((Measurable.of_discrete (f := fun z : Fin k → Site => unitCumulant Dn n (testsPoly g) fun j =>
      (z j, (0 : Fin 3)))).comp (measurable_latticeTuple (n : ℝ) k)).indicator hRm
  · by_cases hy : y ∈ sepRegion a g
    · simp only [indicator_of_mem hy]
      obtain ⟨η, hη, h1⟩ := exists_margin g (isCompact_singleton (x := y)) (singleton_subset_iff.mpr hy)
      exact (h.tendsto_unitCumulant hin hV hθ ha hη (h1 y rfl) (e := fun r j => (latticeTuple r y j, 0))
        fun j _ => tendsto_latticeTuple y j).comp tendsto_natCast_atTop_atTop
    · simp only [indicator_of_notMem hy]
      exact tendsto_const_nhds

/-- **The correlation against tests.** -/
theorem BondRule.correlation_pairing {c₀ : Slots p k → ℝ} (hc₀ : KernelLimit Dn c₀) {a : ℝ} (ha : 0 < a)
    (g : Fin p → CTest) : ∀ᵐ y : Fin k → Space, y ∈ sepRegion a g →
      Integrable (fun x : Fin p → Space => (∏ i, (g i).1 (x i)) * c₀ (x, y)) ∧
        ∫ x : Fin p → Space, (∏ i, (g i).1 (x i)) * c₀ (x, y) = fieldCumulant Δ θ V a (testsPoly g) y := by
  obtain ⟨Lg, Ng, hNg, hLg, hNgb⟩ := exists_common_bounds g
  set gp : (Fin p → Space) → ℝ := fun x => ∏ i, (g i).1 (x i) with hgp
  have hgpc : Continuous gp := continuous_finset_prod _ fun i _ => (g i).1.continuous.comp (continuous_apply i)
  have hgpb : ∀ x, |gp x| ≤ Ng ^ p := fun x => abs_testProd_le hNgb x
  have hgp0 : ∀ L, Lg ≤ L → ∀ x : Fin p → Space, (¬∀ i, ‖x i‖ ≤ L) → gp x = 0 := fun L hL x hx => by
    push_neg at hx
    obtain ⟨i, hi⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hLg i _ (hL.trans_lt hi))
  -- the product with the tests, cut to a ball
  let F : ℝ → Slots p k → ℝ := fun L => (ballSlots p k L).indicator fun z => gp z.1 * c₀ z
  have hFi : ∀ L, Integrable (F L) (volume.prod volume) := fun L => by
    rw [← Measure.volume_eq_prod]
    refine (integrable_indicator_iff (isCompact_ballSlots L).measurableSet).mpr ?_
    exact (hc₀.integrable L).bdd_mul (hgpc.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hgpb _)
  have hFe : ∀ L, Lg ≤ L → ∀ y : Fin k → Space, (∀ j, ‖y j‖ ≤ L) → ∀ x, F L (x, y) = gp x * c₀ (x, y) := by
    intro L hL y hy x
    by_cases hx : ∀ i, ‖x i‖ ≤ L
    · exact indicator_of_mem (show (x, y) ∈ ballSlots p k L from ⟨hx, hy⟩) _
    · rw [hgp0 L hL x hx, zero_mul]
      exact indicator_of_notMem (fun h1 : (x, y) ∈ ballSlots p k L => hx h1.1) _
  set H : (Fin k → Space) → ℝ := fun y => ∫ x, gp x * c₀ (x, y) with hH
  have hHF : ∀ L, Lg ≤ L → ∀ y : Fin k → Space, (∀ j, ‖y j‖ ≤ L) → H y = ∫ x, F L (x, y) := fun L hL y hy =>
    integral_congr_ae (Eventually.of_forall fun x => (hFe L hL y hy x).symm)
  have hint : ∀ᵐ y : Fin k → Space, Integrable fun x => gp x * c₀ (x, y) := by
    have h1 : ∀ᵐ y : Fin k → Space, ∀ n : ℕ, Integrable fun x => F n (x, y) :=
      ae_all_iff.mpr fun n => (hFi n).prod_left_ae
    filter_upwards [h1] with y hy
    obtain ⟨n, hn⟩ := exists_nat_ge (max Lg ‖y‖)
    refine (hy n).congr (Eventually.of_forall fun x => ?_)
    exact hFe n ((le_max_left _ _).trans hn) y (fun j => (norm_le_pi_norm y j).trans ((le_max_right _ _).trans hn)) x
  have hHloc : LocallyIntegrable H := locallyIntegrable_iff.mpr fun T hT => by
    obtain ⟨L, hL⟩ := hT.isBounded.exists_norm_le
    have h1 := (hFi (max Lg L)).integral_prod_right
    refine (h1.integrableOn (s := T)).congr_fun (fun y hy => ?_) hT.measurableSet
    exact (hHF _ (le_max_left _ _) y fun j => (norm_le_pi_norm y j).trans ((hL y hy).trans (le_max_right _ _))).symm
  set R : Set (Fin k → Space) := sepRegion a g with hR
  have hRo : IsOpen R := isOpen_sepRegion ha g
  set Φ : (Fin k → Space) → ℝ := fieldCumulant Δ θ V a (testsPoly g) with hΦ
  have hΦm := h.measurable_fieldCumulant hin hV hθ (k := k) ha g
  obtain ⟨B, hB⟩ := exists_fieldCumulant_bound hin.critical hV.measurable hV.bound θ a (testsPoly g) k
  have hΦb : ∀ y, ‖R.indicator Φ y‖ ≤ B := fun y => (norm_indicator_le_norm_self _ _).trans (hB y)
  have hΦloc : LocallyIntegrable (R.indicator Φ) := locallyIntegrable_iff.mpr fun T hT =>
    Measure.integrableOn_of_bounded hT.measure_lt_top.ne hΦm.aestronglyMeasurable (Eventually.of_forall hΦb)
  have hmain := hRo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := fun y => H y - R.indicator Φ y) (μ := volume)
    ((hHloc.sub hΦloc).locallyIntegrableOn R) fun w hw hwc hwR => by
      have hwcont := hw.continuous
      obtain ⟨η, hη, hsep⟩ := exists_margin g (show IsCompact (tsupport w) from hwc) hwR
      obtain ⟨Lw, hLw⟩ := (show IsCompact (tsupport w) from hwc).isBounded.exists_norm_le
      set L : ℝ := max Lg Lw + 1 with hL
      -- the limit of the lattice averages, in two ways
      have h1 := h.tendsto_bond_average hin hV hθ ha hη hwcont hwc hsep
      obtain ⟨N, hN⟩ := exists_tensorFun_bound g hwcont hwc
      have h2 := hc₀.limit L (fun i z => tensorFun g w (stepSlots i.1 z)) (tensorFun g w) N
        (fun i => (continuous_tensorFun g hwcont).measurable.comp (measurable_stepSlots i.1))
        (continuous_tensorFun g hwcont).measurable (fun i z => hN _) hN (Eventually.of_forall fun z =>
          ((continuous_tensorFun g hwcont).tendsto z).comp ((tendsto_stepSlots z).comp tendsto_fst_top))
      have hopen : IsOpen {z : Slots p k | (∀ i, ‖z.1 i‖ < L) ∧ ∀ j, ‖z.2 j‖ < L} := by
        have h3 : {z : Slots p k | (∀ i, ‖z.1 i‖ < L) ∧ ∀ j, ‖z.2 j‖ < L}
            = (⋂ i, {z | ‖z.1 i‖ < L}) ∩ ⋂ j, {z | ‖z.2 j‖ < L} := by
          ext z
          simp
        rw [h3]
        exact IsOpen.inter (isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const)
          (isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const)
      have hbox : BoxIn g w {z : Slots p k | (∀ i, ‖z.1 i‖ < L) ∧ ∀ j, ‖z.2 j‖ < L} := by
        refine ⟨hwcont, hwc, fun x y hx hy => ⟨fun i => ?_, fun j => ?_⟩⟩
        · have h3 : tsupport ((g i).1 : Space → ℝ) ⊆ Metric.closedBall 0 Lg := by
            refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
            rw [mem_closedBall_zero_iff]
            by_contra hlt
            exact hx (hLg i x (not_le.mp hlt))
          have h4 := mem_closedBall_zero_iff.mp (h3 (hx i))
          have h5 := le_max_left Lg Lw
          simp only
          linarith
        · have h4 := (norm_le_pi_norm y j).trans (hLw y hy)
          have h5 := le_max_right Lg Lw
          simp only
          linarith
      have h3 : ∀ᶠ i : ℝ × (Fin k → Fin 3) in atTop ×ˢ ⊤,
          ∫ z in ballSlots p k L, tensorFun g w (stepSlots i.1 z) * bondKernel Dn i z
            = ∫ y : Fin k → Space, w (stepTuple i.1 y) * unitCumulant Dn i.1 (testsPoly g) fun j =>
              (latticeTuple i.1 y j, i.2 j) := by
        filter_upwards [tendsto_fst_top.eventually (eventually_step_outside hopen hbox),
          tendsto_fst_top.eventually (eventually_ge_atTop 1)] with i h4 h5
        rw [← integral_tensor_kernel h5 i.2 g hwc]
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
        rw [h4 z fun h6 => hz ⟨fun i => (h6.1 i).le, fun j => (h6.2 j).le⟩, zero_mul]
      have h4 := tendsto_nhds_unique (h2.congr' h3) h1
      -- the limit as an integral over the points of the bonds
      have hP : ∀ z : Slots p k, tensorFun g w z * c₀ z = w z.2 * F L z := fun z => by
        by_cases hz2 : ∀ j, ‖z.2 j‖ ≤ L
        · have h5 := hFe L (by rw [hL]; linarith [le_max_left Lg Lw]) z.2 hz2 z.1
          rw [show ((z.1, z.2) : Slots p k) = z from rfl] at h5
          rw [h5, tensorFun]
          ring
        · have h5 : w z.2 = 0 := image_eq_zero_of_notMem_tsupport fun hmem => hz2 fun j => by
            linarith [(norm_le_pi_norm z.2 j).trans (hLw _ hmem), le_max_right Lg Lw]
          rw [tensorFun, h5, mul_zero, zero_mul, zero_mul]
      obtain ⟨Nw, hNw⟩ := hwcont.bounded_above_of_compact_support hwc
      have hPi : Integrable (fun z : Slots p k => w z.2 * F L z) (volume.prod volume) :=
        (hFi L).bdd_mul (hwcont.comp continuous_snd).aestronglyMeasurable (Eventually.of_forall fun z => hNw _)
      have h5 : ∫ z in ballSlots p k L, tensorFun g w z * c₀ z = ∫ y, w y * H y := by
        have h6 : ∫ z in ballSlots p k L, tensorFun g w z * c₀ z = ∫ z, w z.2 * F L z ∂(volume.prod volume) := by
          rw [← Measure.volume_eq_prod]
          simp only [hP]
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
          rw [show F L z = 0 from indicator_of_notMem hz _, mul_zero]
        rw [h6, integral_prod_symm _ hPi]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        rw [integral_const_mul]
        by_cases hy : y ∈ tsupport w
        · rw [hHF L (by rw [hL]; linarith [le_max_left Lg Lw]) y fun j => by
            linarith [(norm_le_pi_norm y j).trans (hLw _ hy), le_max_right Lg Lw]]
        · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]
      rw [h5] at h4
      have h7 : ∫ y, w y * R.indicator Φ y = ∫ y, w y * Φ y := integral_congr_ae (Eventually.of_forall fun y => by
        by_cases hy : y ∈ R
        · simp only [indicator_of_mem hy]
        · simp only
          rw [image_eq_zero_of_notMem_tsupport fun h8 => hy (hwR h8), zero_mul, zero_mul])
      simp only [smul_eq_mul, mul_sub]
      rw [integral_sub, h7, h4, sub_self]
      · exact hHloc.integrable_smul_left_of_hasCompactSupport hwcont hwc
      · exact hΦloc.integrable_smul_left_of_hasCompactSupport hwcont hwc
  filter_upwards [hmain, hint] with y h1 h2 hy
  refine ⟨h2, ?_⟩
  have h3 := sub_eq_zero.mp (h1 hy)
  rwa [indicator_of_mem hy] at h3

end Rule

end IsingMag
