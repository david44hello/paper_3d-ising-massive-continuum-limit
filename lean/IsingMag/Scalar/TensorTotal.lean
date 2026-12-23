-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Scalar.WeakLimit
public import IsingMag.Radial.FilterTests

/-!
# Products of tests are total

A locally integrable function on an open set of `(ℝ³)^p × (ℝ³)^k` vanishes almost everywhere if its integrals against
all products `∏ g_i(x_i) h(y)` with support in a compact box in the open set vanish.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ENNReal

namespace IsingMag

variable {p k : ℕ}

/-- The space of `p` positions of spins and `k` positions of bonds. -/
abbrev Slots (p k : ℕ) : Type := (Fin p → Space) × (Fin k → Space)

/-- The function `∏ g_i(x_i) h(y)`. -/
noncomputable def tensorFun (g : Fin p → CTest) (h : (Fin k → Space) → ℝ) (z : Slots p k) : ℝ :=
  (∏ i, (g i).1 (z.1 i)) * h z.2

/-- `h` is continuous with compact support, and the box of the supports lies in `S`. -/
structure BoxIn (g : Fin p → CTest) (h : (Fin k → Space) → ℝ) (S : Set (Slots p k)) : Prop where
  cont : Continuous h
  supp : HasCompactSupport h
  sub : ∀ x y, (∀ i, x i ∈ tsupport ((g i).1 : Space → ℝ)) → y ∈ tsupport h → (x, y) ∈ S

theorem continuous_tensorFun (g : Fin p → CTest) {h : (Fin k → Space) → ℝ} (hh : Continuous h) :
    Continuous (tensorFun g h : Slots p k → ℝ) :=
  (continuous_finset_prod _ fun i _ => (g i).1.continuous.comp ((continuous_apply i).comp continuous_fst)).mul
    (hh.comp continuous_snd)

/-- The box with the sides `L i` and `L'`. -/
def slotBox (L : Fin p → Set Space) (L' : Set (Fin k → Space)) : Set (Slots p k) := {z | (∀ i, z.1 i ∈ L i) ∧ z.2 ∈ L'}

theorem slotBox_eq (L : Fin p → Set Space) (L' : Set (Fin k → Space)) :
    slotBox L L' = (univ.pi L) ×ˢ L' := by
  ext z
  simp [slotBox]

/-- A continuous function with compact support in an open set that is one on a compact subset. -/
theorem exists_cutoff_tuple {K U : Set (Fin k → Space)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : (Fin k → Space) → ℝ, Continuous f ∧ (∀ x ∈ K, f x = 1) ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨f, h1, h2, -, h3⟩ := exists_continuous_one_zero_of_isCompact hK (isOpen_interior (s := L)).isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hKL)
  have hts : tsupport f ⊆ L := by
    refine closure_minimal (fun x hx => ?_) hL.isClosed
    by_contra hcon
    exact hx (h2 fun h4 => hcon (interior_subset h4))
  exact ⟨f, f.continuous, fun x hx => h1 hx, hL.of_isClosed_subset isClosed_closure hts, hts.trans hLU, h3⟩

/-- Integrals over compact boxes. -/
theorem integral_slotBox_zero {S : Set (Slots p k)} (hS : IsOpen S) {u : Slots p k → ℝ} (hu : IntegrableOn u S)
    (h0 : ∀ g h, BoxIn g h S → ∫ z in S, tensorFun g h z * u z = 0) {L : Fin p → Set Space} {L' : Set (Fin k → Space)}
    (hL : ∀ i, IsCompact (L i)) (hL' : IsCompact L') (hsub : slotBox L L' ⊆ S) : ∫ z in slotBox L L', u z = 0 := by
  have hbc : IsCompact (slotBox L L') := by
    rw [slotBox_eq]
    exact (isCompact_univ_pi hL).prod hL'
  obtain ⟨δ, hδ, hthick⟩ := hbc.exists_thickening_subset_open hS hsub
  have hδn : ∀ n : ℕ, 0 < δ / (n + 1) := fun n => by positivity
  have hδ1 : ∀ n : ℕ, δ / (n + 1) ≤ δ := fun n => div_le_self hδ.le (by linarith [n.cast_nonneg (α := ℝ)])
  have hδ0 : Tendsto (fun n : ℕ => δ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  choose g hgc hgs hg1 hg01 using fun (n : ℕ) (i : Fin p) =>
    OverlapFilter.exists_cutoff (hL i) (Metric.isOpen_thickening (δ := δ / (n + 1)) (E := L i))
      (Metric.self_subset_thickening (hδn n) (L i))
  choose h hhcont hh1 hhc hhs hh01 using fun n : ℕ => exists_cutoff_tuple hL'
    (Metric.isOpen_thickening (δ := δ / (n + 1)) (E := L')) (Metric.self_subset_thickening (hδn n) L')
  let G : ℕ → Fin p → CTest := fun n i => ⟨g n i, hgc n i⟩
  have hbox : ∀ n, BoxIn (G n) (h n) S := fun n => ⟨hhcont n, hhc n, fun x y hx hy => by
    refine hthick ?_
    have h1 : ∀ i, ∃ w ∈ L i, dist (x i) w < δ := fun i => by
      obtain ⟨w, hw, hd⟩ := Metric.mem_thickening_iff.mp (hgs n i (hx i))
      exact ⟨w, hw, hd.trans_le (hδ1 n)⟩
    choose w hw hwd using h1
    obtain ⟨w', hw', hd'⟩ := Metric.mem_thickening_iff.mp (hhs n hy)
    refine Metric.mem_thickening_iff.mpr ⟨(w, w'), ⟨hw, hw'⟩, ?_⟩
    rw [Prod.dist_eq]
    exact max_lt ((dist_pi_lt_iff hδ).mpr hwd) (hd'.trans_le (hδ1 n))⟩
  have hF1 : ∀ n z, |tensorFun (G n) (h n) z| ≤ 1 := fun n z => by
    rw [tensorFun, abs_mul, Finset.abs_prod]
    refine mul_le_one₀ ?_ (abs_nonneg _) ?_
    · refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans
        (Finset.prod_const_one).le
      change |g n i (z.1 i)| ≤ 1
      rw [abs_of_nonneg (hg01 n i _).1]
      exact (hg01 n i _).2
    · rw [abs_of_nonneg (hh01 n _).1]
      exact (hh01 n _).2
  have hmain : Tendsto (fun n => ∫ z in S, tensorFun (G n) (h n) z * u z) atTop
      (𝓝 (∫ z in S, (slotBox L L').indicator u z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => |u z|)
      (fun n => (continuous_tensorFun _ (hhcont n)).aestronglyMeasurable.mul hu.aestronglyMeasurable) hu.abs
      (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hF1 n z)
    · by_cases hz : z ∈ slotBox L L'
      · rw [indicator_of_mem hz]
        refine tendsto_const_nhds.congr fun n => ?_
        have h2 : tensorFun (G n) (h n) z = 1 := by
          rw [tensorFun, hh1 n _ hz.2, mul_one]
          exact Finset.prod_eq_one fun i _ => hg1 n i _ (hz.1 i)
        rw [h2, one_mul]
      · rw [indicator_of_notMem hz]
        refine tendsto_const_nhds.congr' ?_
        have hz' : (∃ i, z.1 i ∉ L i) ∨ z.2 ∉ L' := by
          by_contra hcon
          simp only [not_or, not_exists, not_not] at hcon
          exact hz ⟨hcon.1, hcon.2⟩
        rcases hz' with ⟨i, hi⟩ | hy
        · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hL i).isClosed.isOpen_compl (z.1 i) hi
          filter_upwards [hδ0.eventually_lt_const hε] with n hn
          have h3 : (G n i).1 (z.1 i) = 0 := by
            refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
            obtain ⟨w, hw, hd⟩ := Metric.mem_thickening_iff.mp (hgs n i hmem)
            exact hball (Metric.mem_ball'.mpr (hd.trans hn)) hw
          rw [tensorFun, Finset.prod_eq_zero (Finset.mem_univ i) h3, zero_mul, zero_mul]
        · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hL'.isClosed.isOpen_compl z.2 hy
          filter_upwards [hδ0.eventually_lt_const hε] with n hn
          have h3 : h n z.2 = 0 := by
            refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
            obtain ⟨w, hw, hd⟩ := Metric.mem_thickening_iff.mp (hhs n hmem)
            exact hball (Metric.mem_ball'.mpr (hd.trans hn)) hw
          rw [tensorFun, h3, mul_zero, zero_mul]
  have h1 := tendsto_nhds_unique (hmain.congr fun n => h0 _ _ (hbox n)) tendsto_const_nhds
  rwa [setIntegral_indicator hbc.measurableSet, inter_eq_self_of_subset_right hsub] at h1

/-- The closed boxes generate the measurable sets. -/
theorem slots_generateFrom : (Prod.instMeasurableSpace : MeasurableSpace (Slots p k))
    = MeasurableSpace.generateFrom (image2 (· ×ˢ ·) (univ.pi '' univ.pi fun _ : Fin p => {s : Set Space | IsClosed s})
      {s : Set (Fin k → Space) | IsClosed s}) := by
  have hspan : ∀ {X : Type} [TopologicalSpace X], IsCountablySpanning {s : Set X | IsClosed s} := fun {X} _ =>
    ⟨fun _ => univ, fun _ => isClosed_univ, iUnion_const _⟩
  have e1 : (inferInstance : MeasurableSpace Space) = MeasurableSpace.generateFrom {s | IsClosed s} :=
    (BorelSpace.measurable_eq (α := Space)).trans borel_eq_generateFrom_isClosed
  have e2 : (inferInstance : MeasurableSpace (Fin k → Space)) = MeasurableSpace.generateFrom {s | IsClosed s} :=
    (BorelSpace.measurable_eq (α := Fin k → Space)).trans borel_eq_generateFrom_isClosed
  have e3 : (inferInstance : MeasurableSpace (Fin p → Space))
      = MeasurableSpace.generateFrom (univ.pi '' univ.pi fun _ : Fin p => {s : Set Space | IsClosed s}) := by
    rw [← generateFrom_pi_eq fun _ => hspan]
    change @MeasurableSpace.pi _ _ (fun _ => (inferInstance : MeasurableSpace Space)) = _
    rw [e1]
  rw [← generateFrom_prod_eq (IsCountablySpanning.pi fun _ => hspan) hspan, ← e2, ← e3]

/-- **Products of tests are total** on every open set. -/
theorem ae_zero_of_tensor {S : Set (Slots p k)} (hS : IsOpen S) {u : Slots p k → ℝ} (hu : IntegrableOn u S)
    (h0 : ∀ g h, BoxIn g h S → ∫ z in S, tensorFun g h z * u z = 0) : u =ᵐ[volume.restrict S] 0 := by
  have hlocal : ∀ z ∈ S, ∃ δ > 0, ∀ᵐ w, w ∈ Metric.closedBall z δ → u w = 0 := by
    intro z hz
    obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hS.mem_nhds hz)
    refine ⟨δ, hδ, ?_⟩
    set B := Metric.closedBall z δ with hB
    have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    have hv : Integrable (B.indicator u) := (integrable_indicator_iff hBm).mpr (hu.mono_set hball)
    have hbasic : ∀ (a : Fin p → Set Space) (a' : Set (Fin k → Space)), (∀ i, IsClosed (a i)) → IsClosed a' →
        ∫ w in univ.pi a ×ˢ a', B.indicator u w = 0 := by
      intro a a' ha ha'
      rw [setIntegral_indicator hBm]
      have h1 : univ.pi a ×ˢ a' ∩ B
          = slotBox (fun i => a i ∩ Metric.closedBall (z.1 i) δ) (a' ∩ Metric.closedBall z.2 δ) := by
        ext w
        simp only [hB, slotBox, mem_inter_iff, mem_prod, mem_univ_pi, Metric.mem_closedBall, Prod.dist_eq, max_le_iff,
          dist_pi_le_iff hδ.le, mem_setOf_eq, forall_and]
        tauto
      rw [h1]
      refine integral_slotBox_zero hS hu h0 (fun i => (isCompact_closedBall _ _).inter_left (ha i))
        ((isCompact_closedBall _ _).inter_left ha') ?_
      rw [← h1]
      exact inter_subset_right.trans hball
    have huniv : ∫ w, B.indicator u w = 0 := by
      have h1 := hbasic (fun _ => univ) univ (fun _ => isClosed_univ) isClosed_univ
      rwa [pi_univ, univ_prod_univ, setIntegral_univ] at h1
    have hall : ∀ A : Set (Slots p k), MeasurableSet A → ∫ w in A, B.indicator u w = 0 := fun A hA => by
      induction A, hA using MeasurableSpace.induction_on_inter (slots_generateFrom (p := p) (k := k))
        (IsPiSystem.prod (IsPiSystem.pi fun _ => isPiSystem_isClosed) isPiSystem_isClosed) with
      | empty => rw [setIntegral_empty]
      | basic A hA =>
        obtain ⟨_, ⟨a, ha, rfl⟩, a', ha', rfl⟩ := hA
        exact hbasic a a' (fun i => ha i (mem_univ i)) ha'
      | compl A hA ih => rw [setIntegral_compl hA hv, huniv, ih, sub_zero]
      | iUnion A hd hA ih => rw [integral_iUnion hA hd hv.integrableOn]; simp only [ih, tsum_zero]
    have hzero := hv.ae_eq_zero_of_forall_setIntegral_eq_zero fun A hA _ => hall A hA
    filter_upwards [hzero] with w hw hwB
    rwa [indicator_of_mem hwB, Pi.zero_apply] at hw
  rw [Filter.EventuallyEq, ae_restrict_iff' hS.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun z hz => ?_
  simp only [mem_setOf_eq, Classical.not_imp] at hz
  obtain ⟨δ, hδ, hae⟩ := hlocal z hz.1
  refine ⟨_, inter_mem_nhdsWithin _ (Metric.closedBall_mem_nhds z hδ), ?_⟩
  refine measure_mono_null (fun w hw => ?_) (ae_iff.mp hae)
  simp only [mem_inter_iff, mem_setOf_eq, Classical.not_imp] at hw ⊢
  exact ⟨hw.2, hw.1.2⟩

end IsingMag
