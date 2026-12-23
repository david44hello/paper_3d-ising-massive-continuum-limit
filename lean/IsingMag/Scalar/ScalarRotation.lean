-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Scalar.ScalarPairing

/-!
# The correlation does not change under rotations and reflections

* `BondRule.fieldCumulant_turn`: the cumulants of smears and local fields are invariant.
* `BondRule.correlation_turn`: so is the correlation function, almost everywhere.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace ENNReal

namespace IsingMag

variable {Δ E b c C : ℝ} {φ : CTest} {Dn : ℝ → ℝ} {p k : ℕ}

/-- All positions are turned by `g`. -/
noncomputable def turnSlots (g : Space ≃ₗᵢ[ℝ] Space) : Slots p k ≃ₜ Slots p k :=
  (Homeomorph.piCongrRight fun _ : Fin p => g.toHomeomorph).prodCongr (Homeomorph.piCongrRight fun _ : Fin k => g.toHomeomorph)

theorem turnSlots_apply (g : Space ≃ₗᵢ[ℝ] Space) (z : Slots p k) :
    turnSlots g z = (fun i => g (z.1 i), fun j => g (z.2 j)) := rfl

theorem measurePreserving_turnPoints (g : Space ≃ₗᵢ[ℝ] Space) (n : ℕ) :
    MeasurePreserving (fun x : Fin n → Space => fun i => g (x i)) :=
  volume_preserving_pi fun _ => g.measurePreserving

theorem measurePreserving_turnSlots (g : Space ≃ₗᵢ[ℝ] Space) : MeasurePreserving (turnSlots g : Slots p k → Slots p k) :=
  (measurePreserving_turnPoints g p).prod (measurePreserving_turnPoints g k)

theorem turnSlots_mem_ball (g : Space ≃ₗᵢ[ℝ] Space) (L : ℝ) (z : Slots p k) :
    turnSlots g z ∈ ballSlots p k L ↔ z ∈ ballSlots p k L := by
  simp only [ballSlots, turnSlots_apply, mem_setOf_eq, LinearIsometryEquiv.norm_map]

theorem turnPoly_testsPoly (g : Space ≃ₗᵢ[ℝ] Space) (f : Fin p → CTest) :
    turnPoly g (testsPoly f) = testsPoly (turnTests g f) := by
  rw [turnPoly, testsPoly, map_prod, testsPoly]
  exact Finset.prod_congr rfl fun i _ => MvPolynomial.rename_X _ _

section Rule

variable (h : BondRule b φ Dn c C) (hin : ThermalInputs Δ E) {V : TemperedField → ℝ} {M : ℝ}
  (hV : BondVariable Dn V M) {θ : ℝ}
  (hθ : ∀ a, 0 < a → Tendsto (fun p : ℝ × ℝ => Dn (p.1 * p.2) / Dn p.2) (ratioFilter a) (𝓝 (a ^ θ)))

include h hin hV hθ

theorem BondRule.fieldCumulant_turn {a η : ℝ} (ha : 0 < a) (haη : a < η) {Q : TestPoly} {y : Fin k → Space}
    (hy : SepAway a η Q y) (g : Space ≃ₗᵢ[ℝ] Space) :
    fieldCumulant Δ θ V a (turnPoly g Q) (fun j => g (y j)) = fieldCumulant Δ θ V a Q y := by
  have hblock : ∀ (g : Space ≃ₗᵢ[ℝ] Space) (B : Finset (Fin (k + 1))), blockPoly (turnPoly g Q) B = turnPoly g (blockPoly Q B) := by
    intro g B
    rw [blockPoly, blockPoly]
    split_ifs
    · rfl
    · exact (map_one _).symm
  have h1 : ∀ B : Finset (Fin (k + 1)), ∃ L : ℝ, ∀ (g : Space ≃ₗᵢ[ℝ] Space) (e : ℝ → Fin k → Site × Fin 3),
      BondsTend Finset.univ (fun j => g (y j)) e →
        Tendsto (fun r => bondMean Dn r (blockPoly (turnPoly g Q) B) (tailSet B) (e r)) atTop (𝓝 L) := by
    intro B
    obtain ⟨L, hL⟩ := h.exists_separated_limit hin y (tailSet B) a ha (fun i _ j _ hij => by linarith [hy.sep i j hij])
      (blockPoly Q B) (MvPolynomial.supported_mono (awayTests_anti (Finset.Subset.refl _) haη.le) (blockPoly_away hy.away B))
    refine ⟨L, fun g e he => ?_⟩
    rw [hblock]
    exact hL g e fun j _ => he j (Finset.mem_univ j)
  choose L hL using h1
  have key : ∀ g : Space ≃ₗᵢ[ℝ] Space, fieldCumulant Δ θ V a (turnPoly g Q) (fun j => g (y j)) = cumulantOf L Finset.univ := by
    intro g
    obtain ⟨e, he⟩ := exists_bondsTend (Finset.univ : Finset (Fin k)) fun j => g (y j)
    have h2 := h.tendsto_unitCumulant hin hV hθ ha haη (Q := turnPoly g Q) (y := fun j => g (y j))
      ⟨fun i j hij => by rw [← map_sub, g.norm_map]; exact hy.sep i j hij, turnPoly_away g hy.away⟩ he
    refine tendsto_nhds_unique h2 ?_
    refine (tendsto_cumulantOf (fun B => hL B g e he) Finset.univ).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact (unitCumulant_eq hr _ (e r)).symm
  have h3 := key (LinearIsometryEquiv.refl ℝ Space)
  have h4 : turnPoly (LinearIsometryEquiv.refl ℝ Space) Q = Q := by
    rw [turnPoly]
    have h5 : pullCTest (LinearIsometryEquiv.refl ℝ Space).symm.toAffineIsometryEquiv = id := by
      funext f
      refine Subtype.ext (SchwartzMap.ext fun x => ?_)
      rfl
    rw [h5, MvPolynomial.rename_id_apply]
  rw [h4] at h3
  rw [key g]
  exact h3.symm

/-- **The correlation is invariant** under rotations and reflections. -/
theorem BondRule.correlation_turn {c₀ : Slots p k → ℝ} (hc₀ : KernelLimit Dn c₀) (g : Space ≃ₗᵢ[ℝ] Space) :
    ∀ᵐ z : Slots p k, c₀ (turnSlots g z) = c₀ z := by
  have hmp := measurePreserving_turnSlots (p := p) (k := k) g
  have hemb : MeasurableEmbedding (turnSlots g : Slots p k → Slots p k) := (turnSlots g).measurableEmbedding
  have hball : ∀ L : ℝ, IntegrableOn (fun z => c₀ (turnSlots g z)) (ballSlots p k L) := fun L => by
    have h1 := (hmp.integrableOn_comp_preimage hemb (f := c₀) (s := ballSlots p k L)).mpr (hc₀.integrable L)
    have h2 : (turnSlots g : Slots p k → Slots p k) ⁻¹' ballSlots p k L = ballSlots p k L := by
      ext z
      exact turnSlots_mem_ball g L z
    rwa [h2] at h1
  set u : Slots p k → ℝ := fun z => c₀ (turnSlots g z) - c₀ z with hu
  have hregion : ∀ m : ℕ, u =ᵐ[volume.restrict (slotRegion p k m)] 0 := by
    intro m
    have hui : IntegrableOn u (ballSlots p k (m + 1)) := (hball _).sub (hc₀.integrable _)
    refine ae_zero_of_tensor (isOpen_slotRegion m) (hui.mono_set (slotRegion_subset_ball m)) fun f w hbox => ?_
    have hηm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    set η := 1 / ((m : ℝ) + 1) with hη
    have hoff : ∀ z : Slots p k, z ∉ slotRegion p k m → tensorFun f w z = 0 := fun z hz => by
      by_contra hne
      have h1 : ∀ i, (f i).1 (z.1 i) ≠ 0 := fun i h0 => hne (by
        rw [tensorFun, Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul])
      have h2 : w z.2 ≠ 0 := fun h0 => hne (by rw [tensorFun, h0, mul_zero])
      exact hz (hbox.sub z.1 z.2 (fun i => subset_tsupport _ (h1 i)) (subset_tsupport _ h2))
    have hall : ∫ z in slotRegion p k m, tensorFun f w z * u z = ∫ z, tensorFun f w z * u z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hoff z hz, zero_mul]
    obtain ⟨N, hN⟩ := exists_tensorFun_bound f hbox.cont hbox.supp
    have hint : Integrable (fun z : Slots p k => tensorFun f w z * u z) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      have h1 : IntegrableOn (fun z => tensorFun f w z * u z) (ballSlots p k (m + 1)) :=
        hui.bdd_mul (continuous_tensorFun f hbox.cont).aestronglyMeasurable
          (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hN z)
      refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).mp h1
      by_contra h2
      exact hz (by
        change tensorFun f w z * u z = 0
        rw [hoff z fun h3 => h2 (slotRegion_subset_ball m h3), zero_mul])
    rw [hall, Measure.volume_eq_prod, integral_prod_symm _ hint]
    by_cases hne : ∀ i, (tsupport ((f i).1 : Space → ℝ)).Nonempty
    · choose x₀ hx₀ using hne
      have hη4 : 0 < η / 4 := by positivity
      have hsep : ∀ y ∈ tsupport w, y ∈ sepRegion (η / 4) f := fun y hy => by
        refine ⟨fun i j hij => ?_, fun i j => Set.disjoint_left.mpr fun x hx hxy => ?_⟩
        · have h1 := (hbox.sub x₀ y hx₀ hy).2.2.2 i j hij
          simp only at h1
          linarith
        · have h1 := (hbox.sub (Function.update x₀ i x) y (fun l => by
            by_cases hl : l = i
            · subst hl; rwa [Function.update_self]
            · rw [Function.update_of_ne hl]; exact hx₀ l) hy).2.2.1 i j
          simp only [Function.update_self] at h1
          rw [Metric.mem_closedBall, dist_eq_norm] at hxy
          linarith
      have h1 := h.correlation_pairing hin hV hθ hc₀ hη4 f
      have h2 := (measurePreserving_turnPoints g k).quasiMeasurePreserving.ae
        (h.correlation_pairing hin hV hθ hc₀ hη4 (turnTests g f))
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h1, h2] with y hy1 hy2
      simp only [Pi.zero_apply]
      by_cases hw : w y = 0
      · refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
        simp only [Pi.zero_apply, tensorFun]
        rw [hw, mul_zero, zero_mul]
      have hyR := hsep y (subset_tsupport _ hw)
      have hturnval : ∀ (i : Fin p) (x : Space), (turnTests g f i).1 (g x) = (f i).1 x := fun i x => by
        change (f i).1 (g.symm (g x)) = (f i).1 x
        rw [g.symm_apply_apply]
      have hgyR : (fun j => g (y j)) ∈ sepRegion (η / 4) (turnTests g f) := by
        refine ⟨fun i j hij => ?_, fun i j => Set.disjoint_left.mpr fun x hx hxy => ?_⟩
        · rw [← map_sub, g.norm_map]
          exact hyR.1 i j hij
        · have h3 : g.symm x ∈ tsupport ((f i).1 : Space → ℝ) :=
            tsupport_comp_subset_preimage ((f i).1 : Space → ℝ) g.symm.continuous hx
          refine Set.disjoint_left.mp (hyR.2 i j) h3 ?_
          rw [Metric.mem_closedBall, dist_eq_norm] at hxy ⊢
          rw [← g.norm_map, map_sub, g.apply_symm_apply]
          exact hxy
      obtain ⟨hi1, hv1⟩ := hy1 hyR
      obtain ⟨hi2, hv2⟩ := hy2 hgyR
      obtain ⟨η', hη', hm⟩ := exists_margin f (isCompact_singleton (x := y)) (singleton_subset_iff.mpr hyR)
      have h4 := h.fieldCumulant_turn hin hV hθ hη4 hη' (hm y rfl) g
      rw [turnPoly_testsPoly] at h4
      have hmp1 := measurePreserving_turnPoints g p
      have hemb1 : MeasurableEmbedding fun x : Fin p → Space => fun i => g (x i) :=
        (Homeomorph.piCongrRight fun _ : Fin p => g.toHomeomorph).measurableEmbedding
      have h5 : (fun x : Fin p → Space => (∏ i, (f i).1 (x i)) * c₀ (turnSlots g (x, y)))
          = (fun x => (∏ i, (turnTests g f i).1 (x i)) * c₀ (x, fun j => g (y j))) ∘ fun x i => g (x i) := by
        funext x
        simp only [Function.comp_apply, hturnval, turnSlots_apply]
      have h6 : Integrable fun x : Fin p → Space => (∏ i, (f i).1 (x i)) * c₀ (turnSlots g (x, y)) := by
        rw [h5]
        exact (hmp1.integrable_comp_emb hemb1).mpr hi2
      have h7 : ∫ x : Fin p → Space, (∏ i, (f i).1 (x i)) * c₀ (turnSlots g (x, y))
          = fieldCumulant Δ θ V (η / 4) (testsPoly f) y := by
        rw [h5, ← h4, ← hv2]
        exact hmp1.integral_comp hemb1 fun x : Fin p → Space => (∏ i, (turnTests g f i).1 (x i)) * c₀ (x, fun j => g (y j))
      have h8 : (fun x : Fin p → Space => tensorFun f w (x, y) * u (x, y))
          = fun x => w y * ((∏ i, (f i).1 (x i)) * c₀ (turnSlots g (x, y)) - (∏ i, (f i).1 (x i)) * c₀ (x, y)) := by
        funext x
        simp only [tensorFun, hu]
        ring
      rw [h8, integral_const_mul, integral_sub h6 hi1, h7, hv1, sub_self, mul_zero]
    · push_neg at hne
      obtain ⟨i₀, hi₀⟩ := hne
      have h1 : ∀ z : Slots p k, tensorFun f w z = 0 := fun z => by
        have h2 : (f i₀).1 (z.1 i₀) = 0 := image_eq_zero_of_notMem_tsupport (by rw [hi₀]; exact notMem_empty _)
        rw [tensorFun, Finset.prod_eq_zero (Finset.mem_univ i₀) h2, zero_mul]
      simp only [h1, zero_mul, integral_zero]
  have h1 : ∀ᵐ z : Slots p k, ∀ m : ℕ, z ∈ slotRegion p k m → u z = 0 := ae_all_iff.mpr fun m => by
    have h2 := hregion m
    rwa [Filter.EventuallyEq, ae_restrict_iff' (isOpen_slotRegion m).measurableSet] at h2
  filter_upwards [h1, ae_mem_slotRegion] with z h2 ⟨m, hm⟩
  exact sub_eq_zero.mp (h2 m hm)

end Rule

end IsingMag
