-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Scalar.ScalarPairing
public import IsingMag.Scalar.SharpTilt

/-!
# The sums over the bonds of a sharp ball

For bounded functions `f_i` with support in the ball of radius `K`, continuous off closed null sets, the sum over `k`
bonds of the ball of radius `K r` of the cumulants of `∏ X_r(f_i)` and the bonds, divided by `(r³ D(r))^k`, converges
to `3^k` times the integral of `∏ f_i` against the correlation (`BondRule.tendsto_rough`).
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace ENNReal

namespace IsingMag

variable {Δ E b c C : ℝ} {φ : CTest} {Dn : ℝ → ℝ} {p k : ℕ}

/-- `f` is bounded by `N`, vanishes off the ball of radius `K` and is continuous off a closed null set. -/
structure RoughTest (K N : ℝ) (f : Space → ℝ) : Prop where
  bound : ∀ x, |f x| ≤ N
  zero : ∀ x, K < ‖x‖ → f x = 0
  cont : ∃ Z : Set Space, IsClosed Z ∧ volume Z = 0 ∧ ContinuousOn f Zᶜ

theorem smearProd_eq_box {K r : ℝ} (hr : 0 < r) {f : Fin p → Space → ℝ} (hf : ∀ i x, K < ‖x‖ → f i x = 0) (σ : Site → Bool) :
    smearProd r f σ = ∑ X ∈ tuples p (smearBox K r),
      ((criticalScale r)⁻¹ ^ p * ∏ i, f i (scaled r (X i))) * ∏ i, spin (σ (X i)) := by
  have h2 : ∀ i, (criticalScale r)⁻¹ * ∑' z : Site, f i (scaled r z) * spin (σ z)
      = (criticalScale r)⁻¹ * ∑ y ∈ smearBox K r, f i (scaled r y) * spin (σ y) := fun i => by
    rw [tsum_eq_sum (s := smearBox K r) fun y hy => ?_]
    rw [hf i, zero_mul]
    by_contra hh
    exact hy (mem_smearBox hr (not_lt.mp hh))
  rw [smearProd]
  simp only [h2]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_univ_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun X _ => by rw [Finset.prod_mul_distrib]; ring

theorem isLocal_roughProd {K r : ℝ} (hr : 0 < r) {f : Fin p → Space → ℝ} (hf : ∀ i x, K < ‖x‖ → f i x = 0) :
    IsLocal (smearProd r f) := by
  rw [show smearProd r f = _ from funext fun σ => smearProd_eq_box hr hf σ]
  exact isLocal_sum_family _ fun X => (isLocal_spinProd X).const_mul' _

/-- The cumulant of rough smears and bonds as a sum of cumulants of spins and bonds. -/
theorem edgeCumulant_rough (J : Site → Site → ℝ) {K r : ℝ} (hr : 0 < r) {f : Fin p → Space → ℝ}
    (hf : ∀ i x, K < ‖x‖ → f i x = 0) (e : Fin k → Site × Fin 3) :
    edgeCumulant J (smearProd r f) e = (criticalScale r)⁻¹ ^ p * ∑ X ∈ tuples p (smearBox K r),
      (∏ i, f i (scaled r (X i))) * bondCumulant J X e := by
  rw [edgeCumulant, show smearProd r f = _ from funext fun σ => smearProd_eq_box hr hf σ, jointCumulant_cons_sum, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun X _ => by rw [bondCumulant, bondVariable]; ring
  · intro X _ B
    exact ((isLocal_spinProd X).mul' (isLocal_prod_family B fun j => isLocal_bondSpin _ _)).integrable _

open scoped Classical in
/-- The weight of a tuple of sites, for bonds with given directions. -/
noncomputable def roughWeight (K r : ℝ) (f : Fin p → Space → ℝ) (d : Fin k → Fin 3) (X : Fin p → Site) (Z : Fin k → Site) : ℝ :=
  (∏ i, f i (scaled r (X i))) * if ∀ j, (Z j, d j) ∈ ballEdges K r then 1 else 0

/-- The weight at the lattice points next to `z`. -/
noncomputable def roughStep (K : ℝ) (f : Fin p → Space → ℝ) (i : ℝ × (Fin k → Fin 3)) (z : Slots p k) : ℝ :=
  roughWeight K i.1 f i.2 (latticeTuple i.1 z.1) (latticeTuple i.1 z.2)

theorem measurable_roughStep (K : ℝ) (f : Fin p → Space → ℝ) (i : ℝ × (Fin k → Fin 3)) :
    Measurable (roughStep K f i : Slots p k → ℝ) := by
  generalize hg : (fun q : (Fin p → Site) × (Fin k → Site) => roughWeight K i.1 f i.2 q.1 q.2) = g
  have h1 : Measurable g := Measurable.of_discrete
  have h2 : (roughStep K f i : Slots p k → ℝ) = g ∘ fun z => (latticeTuple i.1 z.1, latticeTuple i.1 z.2) := by
    funext z
    rw [← hg, Function.comp_apply, roughStep]
  rw [h2]
  exact h1.comp (measurable_latticePair i.1)

theorem abs_roughWeight_le {K N r : ℝ} {f : Fin p → Space → ℝ} (hf : ∀ i, RoughTest K N (f i)) (hN : 0 ≤ N)
    (d : Fin k → Fin 3) (X : Fin p → Site) (Z : Fin k → Site) : |roughWeight K r f d X Z| ≤ N ^ p := by
  classical
  have h1 : |∏ i, f i (scaled r (X i))| ≤ N ^ p := by
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (g := fun _ => N) fun i _ => (hf i).bound _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [roughWeight, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans h1
  split_ifs
  · rw [abs_one]
  · rw [abs_zero]
    exact zero_le_one

theorem roughWeight_zero {K r : ℝ} (hr : 0 < r) {f : Fin p → Space → ℝ} (hf : ∀ i x, K < ‖x‖ → f i x = 0) (d : Fin k → Fin 3)
    {X : Fin p → Site} {Z : Fin k → Site} (h : ¬(X ∈ tuples p (smearBox K r) ∧ Z ∈ tuples k (smearBox K r))) :
    roughWeight K r f d X Z = 0 := by
  classical
  rw [roughWeight]
  rcases not_and_or.mp h with h1 | h1
  · have h2 : ¬∀ i, X i ∈ smearBox K r := fun h3 => h1 (Fintype.mem_piFinset.mpr h3)
    push_neg at h2
    obtain ⟨i, hi⟩ := h2
    have h3 : f i (scaled r (X i)) = 0 := hf i _ (by
      by_contra hlt
      exact hi (mem_smearBox hr (not_lt.mp hlt)))
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h3, zero_mul]
  · rw [if_neg fun h2 => h1 (Fintype.mem_piFinset.mpr fun j => mem_smearBox hr (h2 j).1), mul_zero]

/-- **The sum over the bonds of the ball as integrals of the kernels.** -/
theorem ballBondSum_eq_integral {K r : ℝ} (hr : 1 ≤ r) (hD : 0 < Dn r) {f : Fin p → Space → ℝ}
    (hf : ∀ i x, K < ‖x‖ → f i x = 0) :
    ballBondSum K r (smearProd r f) k 0 / (r ^ 3 * Dn r) ^ k
      = ∑ d : Fin k → Fin 3, ∫ z in ballSlots p k (K + 2), roughStep K f (r, d) z * bondKernel Dn (r, d) z := by
  classical
  have hr0 : 0 < r := by linarith
  have hs := criticalScale_pos hr
  have hball : ballCoupling K r 0 = coupling criticalCoupling := by
    rw [ballCoupling_eq]
    funext u v
    rw [zero_mul, sub_zero]
  have h1 : ∀ d : Fin k → Fin 3, ∫ z in ballSlots p k (K + 2), roughStep K f (r, d) z * bondKernel Dn (r, d) z
      = (r ^ (3 * p))⁻¹ * (r ^ (3 * k))⁻¹ * ∑ X ∈ tuples p (smearBox K r), ∑ Z ∈ tuples k (smearBox K r),
        roughWeight K r f d X Z * pointCumulant Dn r X fun j => (Z j, d j) := by
    intro d
    rw [← (cell_pair hr0 (S₁ := tuples p (smearBox K r)) (S₂ := tuples k (smearBox K r))
      (W := fun X Z => roughWeight K r f d X Z * pointCumulant Dn r X fun j => (Z j, d j)) fun X Z h => by
        rw [roughWeight_zero hr0 hf d h, zero_mul]).2]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    by_contra hne
    refine hz ?_
    have h2 : roughStep K f (r, d) z ≠ 0 := left_ne_zero_of_mul hne
    have hback : ∀ x : Space, ‖scaled r (latticePoint r x)‖ ≤ K → ‖x‖ ≤ K + 2 := fun x hx => by
      have h3 := latticePoint_near hr0 x
      have h4 : 2 / r ≤ 2 := div_le_self (by norm_num) hr
      have h5 := norm_le_insert (scaled r (latticePoint r x)) x
      linarith
    refine ⟨fun i => hback _ ?_, fun j => hback _ ?_⟩
    · by_contra hlt
      refine h2 ?_
      change (∏ i, f i (scaled r (latticePoint r (z.1 i)))) * _ = 0
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (hf i _ (not_le.mp hlt)), zero_mul]
    · by_contra hlt
      refine h2 ?_
      change _ * (if ∀ j, (latticeTuple r z.2 j, d j) ∈ ballEdges K r then (1 : ℝ) else 0) = 0
      rw [if_neg fun h3 => hlt (h3 j).1, mul_zero]
  simp only [h1]
  have h2 : ballBondSum K r (smearProd r f) k 0 = ∑ Z ∈ tuples k (smearBox K r), ∑ d : Fin k → Fin 3,
      if ∀ j, (Z j, d j) ∈ ballEdges K r then edgeCumulant (coupling criticalCoupling) (smearProd r f) (fun j => (Z j, d j))
        else 0 := by
    rw [← sum_bond_tuples (smearBox K r) fun e => if ∀ j, e j ∈ ballEdges K r then
      edgeCumulant (coupling criticalCoupling) (smearProd r f) e else 0, ← Finset.sum_filter, ballBondSum, hball]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    rw [Finset.mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
    simp only [mem_sharpBonds hr0]
    refine ⟨fun h => ⟨fun j => Finset.mem_product.mpr ⟨mem_smearBox hr0 (h j).1, Finset.mem_univ _⟩, h⟩, fun h => h.2⟩
  rw [h2, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  by_cases hZ : ∀ j, (Z j, d j) ∈ ballEdges K r
  · rw [if_pos hZ, edgeCumulant_rough _ hr0 hf, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [roughWeight, if_pos hZ, mul_one, pointCumulant, pow_mul, pow_mul, div_pow, inv_pow, inv_pow, mul_pow]
    field_simp
  · rw [if_neg hZ, zero_div, Finset.sum_eq_zero, mul_zero]
    intro X _
    rw [roughWeight, if_neg hZ, mul_zero, zero_mul]

/-- The limit of the weights, off null sets. -/
noncomputable def roughLimit (K : ℝ) (f : Fin p → Space → ℝ) (z : Slots p k) : ℝ :=
  {q : Slots p k | ∀ j, ‖q.2 j‖ ≤ K}.indicator (fun q => ∏ i, f i (q.1 i)) z

theorem measurableSet_bondBall (K : ℝ) : MeasurableSet {q : Slots p k | ∀ j, ‖q.2 j‖ ≤ K} := by
  have h1 : {q : Slots p k | ∀ j, ‖q.2 j‖ ≤ K} = ⋂ j, {q | ‖q.2 j‖ ≤ K} := by
    ext q
    simp
  rw [h1]
  exact MeasurableSet.iInter fun j => (isClosed_le (by fun_prop) continuous_const).measurableSet

theorem ae_slot_fst {P : Space → Prop} (hP : ∀ᵐ x : Space, P x) : ∀ᵐ z : Slots p k, ∀ i, P (z.1 i) := by
  refine ae_all_iff.mpr fun i => ?_
  have h1 : MeasureTheory.QuasiMeasurePreserving (fun z : Slots p k => z.1 i) volume volume :=
    (MeasureTheory.Measure.quasiMeasurePreserving_eval (fun _ : Fin p => (volume : Measure Space)) i).comp MeasureTheory.Measure.quasiMeasurePreserving_fst
  exact h1.ae hP

theorem ae_slot_snd {P : Space → Prop} (hP : ∀ᵐ x : Space, P x) : ∀ᵐ z : Slots p k, ∀ j, P (z.2 j) := by
  refine ae_all_iff.mpr fun j => ?_
  have h1 : MeasureTheory.QuasiMeasurePreserving (fun z : Slots p k => z.2 j) volume volume :=
    (MeasureTheory.Measure.quasiMeasurePreserving_eval (fun _ : Fin k => (volume : Measure Space)) j).comp MeasureTheory.Measure.quasiMeasurePreserving_snd
  exact h1.ae hP

theorem tendsto_roughStep {K : ℝ} {f : Fin p → Space → ℝ} {z : Slots p k} (hx : ∀ i, ContinuousAt (f i) (z.1 i))
    (hy : ∀ j, ‖z.2 j‖ ≠ K) :
    Tendsto (fun i : ℝ × (Fin k → Fin 3) => roughStep K f i z) (atTop ×ˢ ⊤) (𝓝 (roughLimit K f z)) := by
  classical
  refine tendsto_prod_top fun d => ?_
  have h1 : Tendsto (fun r : ℝ => ∏ i, f i (scaled r (latticePoint r (z.1 i)))) atTop (𝓝 (∏ i, f i (z.1 i))) :=
    tendsto_finset_prod _ fun i _ => (hx i).tendsto.comp (tendsto_latticePoint (z.1 i))
  have h2 : ∀ j, Tendsto (fun r : ℝ => ‖scaled r (latticePoint r (z.2 j))‖) atTop (𝓝 ‖z.2 j‖) := fun j =>
    (tendsto_latticePoint (z.2 j)).norm
  by_cases hz : ∀ j, ‖z.2 j‖ ≤ K
  · have h3 : ∀ᶠ r : ℝ in atTop, ∀ j, (latticeTuple r z.2 j, d j) ∈ ballEdges K r := by
      refine eventually_all.mpr fun j => ?_
      have h4 : Tendsto (fun r : ℝ => ‖scaled r (latticePoint r (z.2 j))‖ + r⁻¹) atTop (𝓝 (‖z.2 j‖ + 0)) :=
        (h2 j).add tendsto_inv_atTop_zero
      rw [add_zero] at h4
      filter_upwards [h4.eventually_lt_const (lt_of_le_of_ne (hz j) (hy j)), eventually_gt_atTop 0] with r h5 h6
      have h7 : 0 < r⁻¹ := inv_pos.mpr h6
      refine ⟨?_, ?_⟩
      · change ‖scaled r (latticePoint r (z.2 j))‖ ≤ K
        linarith
      · set e : Site × Fin 3 := (latticeTuple r z.2 j, d j) with he
        have h8 := norm_scaled_one_sub h6 (bondEnd e) e.1
        rw [norm_scaled_sub_of_adjacent (adjacent_bondEnd e)] at h8
        have h9 : ‖scaled r (bondEnd e) - scaled r e.1‖ = r⁻¹ := by
          rw [eq_inv_of_mul_eq_one_right h8.symm]
        have h10 := norm_le_insert' (scaled r (bondEnd e)) (scaled r e.1)
        have h11 : ‖scaled r e.1‖ = ‖scaled r (latticePoint r (z.2 j))‖ := rfl
        change ‖scaled r (bondEnd e)‖ ≤ K
        linarith
    rw [roughLimit, indicator_of_mem (show z ∈ {q : Slots p k | ∀ j, ‖q.2 j‖ ≤ K} from hz)]
    refine h1.congr' (h3.mono fun r hr => ?_)
    change _ = (∏ i, f i (scaled r (latticePoint r (z.1 i)))) * (if ∀ j, (latticeTuple r z.2 j, d j) ∈ ballEdges K r then (1 : ℝ) else 0)
    rw [if_pos hr, mul_one]
  · rw [roughLimit, indicator_of_notMem (show z ∉ {q : Slots p k | ∀ j, ‖q.2 j‖ ≤ K} from hz)]
    push_neg at hz
    obtain ⟨j, hj⟩ := hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(h2 j).eventually_const_lt hj] with r hr
    change 0 = _ * (if ∀ j, (latticeTuple r z.2 j, d j) ∈ ballEdges K r then (1 : ℝ) else 0)
    rw [if_neg fun h3 => absurd (h3 j).1 (not_le.mpr hr), mul_zero]

/-- **The limit of the sums over the bonds of a sharp ball.** -/
theorem BondRule.tendsto_rough (h : BondRule b φ Dn c C) {c₀ : Slots p k → ℝ} (hc₀ : KernelLimit Dn c₀) {K N : ℝ} (hK : 0 < K)
    (hN : 0 ≤ N) {f : Fin p → Space → ℝ} (hf : ∀ i, RoughTest K N (f i)) :
    IntegrableOn (fun q : Slots p k => (∏ i, f i (q.1 i)) * c₀ q) {q | ∀ j, ‖q.2 j‖ ≤ K} ∧
      Tendsto (fun r => ballBondSum K r (smearProd r f) k 0 / (r ^ 3 * Dn r) ^ k) atTop
        (𝓝 (3 ^ k * ∫ q in {q : Slots p k | ∀ j, ‖q.2 j‖ ≤ K}, (∏ i, f i (q.1 i)) * c₀ q)) := by
  classical
  choose Z hZc hZ0 hZf using fun i => (hf i).cont
  set f' : Fin p → Space → ℝ := fun i => (Z i)ᶜ.indicator (f i) with hf'
  have hf'm : ∀ i, Measurable (f' i) := fun i => by
    have h1 := (hZf i).measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const (hZc i).measurableSet.compl
    rwa [show (Z i)ᶜ.piecewise (f i) (fun _ => (0 : ℝ)) = (Z i)ᶜ.indicator (f i) from piecewise_eq_indicator] at h1
  have hae : ∀ᵐ z : Slots p k, ∀ i, z.1 i ∉ Z i := by
    refine ae_all_iff.mpr fun i => ?_
    have h1 : ∀ᵐ x : Space, x ∉ Z i := measure_eq_zero_iff_ae_notMem.mp (hZ0 i)
    exact (ae_slot_fst h1).mono fun z hz => hz i
  have hsph : ∀ᵐ z : Slots p k, ∀ j, ‖z.2 j‖ ≠ K := by
    refine ae_slot_snd (P := fun x => ‖x‖ ≠ K) ?_
    have h1 := Measure.addHaar_sphere (volume : Measure Space) 0 K
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h1] with x hx h2
    exact hx (mem_sphere_zero_iff_norm.mpr h2)
  have heq : ∀ᵐ z : Slots p k, ∏ i, f' i (z.1 i) = ∏ i, f i (z.1 i) := hae.mono fun z hz =>
    Finset.prod_congr rfl fun i _ => indicator_of_mem (hz i) _
  have hT := measurableSet_bondBall (p := p) (k := k) K
  set T : Set (Slots p k) := {q | ∀ j, ‖q.2 j‖ ≤ K} with hTdef
  have hFm : Measurable (roughLimit K f' : Slots p k → ℝ) :=
    (Finset.measurable_fun_prod _ fun i _ => (hf'm i).comp ((measurable_pi_apply i).comp measurable_fst)).indicator hT
  have hprodle : ∀ g : Fin p → Space → ℝ, (∀ i x, |g i x| ≤ N) → ∀ x : Fin p → Space, |∏ i, g i (x i)| ≤ N ^ p := fun g hg x => by
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (g := fun _ => N) fun i _ => hg i _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hf'N : ∀ i x, |f' i x| ≤ N := fun i x => by
    by_cases hx : x ∈ (Z i)ᶜ
    · rw [hf']
      simp only [indicator_of_mem hx]
      exact (hf i).bound x
    · rw [hf']
      simp only [indicator_of_notMem hx, abs_zero]
      exact hN
  have hFN : ∀ z : Slots p k, |roughLimit K f' z| ≤ N ^ p := fun z => by
    rw [roughLimit]
    by_cases hz : z ∈ T
    · rw [indicator_of_mem hz]
      exact hprodle f' hf'N _
    · rw [indicator_of_notMem hz, abs_zero]
      positivity
  have hlim := hc₀.limit (K + 2) (roughStep K f) (roughLimit K f') (N ^ p) (measurable_roughStep K f) hFm
    (fun i z => abs_roughWeight_le hf hN _ _ _) hFN (ae_restrict_of_ae (by
      filter_upwards [hae, hsph] with z h1 h2
      have h3 := tendsto_roughStep (K := K) (f := f) (z := z)
        (fun i => (hZf i).continuousAt ((hZc i).isOpen_compl.mem_nhds (h1 i))) h2
      have h4 : (roughLimit K f' z : ℝ) = roughLimit K f z := by
        rw [roughLimit, roughLimit]
        by_cases hz : z ∈ T
        · rw [indicator_of_mem hz, indicator_of_mem hz]
          exact Finset.prod_congr rfl fun i _ => indicator_of_mem (h1 i) _
        · rw [indicator_of_notMem hz, indicator_of_notMem hz]
      rw [h4]
      exact h3))
  -- the integral over the ball is the integral over the region of the statement
  have hzero : ∀ z : Slots p k, z ∈ T → z ∉ ballSlots p k (K + 2) → ∏ i, f i (z.1 i) = 0 := fun z hz1 hz2 => by
    have h1 : ¬∀ i, ‖z.1 i‖ ≤ K + 2 := fun h2 => hz2 ⟨h2, fun j => (hz1 j).trans (by linarith)⟩
    push_neg at h1
    obtain ⟨i, hi⟩ := h1
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((hf i).zero _ (by linarith))
  have hball := (isCompact_ballSlots (p := p) (k := k) (K + 2)).measurableSet
  have hglob : ∀ᵐ z : Slots p k, (ballSlots p k (K + 2)).indicator (fun z => roughLimit K f' z * c₀ z) z
      = T.indicator (fun z => (∏ i, f i (z.1 i)) * c₀ z) z := by
    filter_upwards [heq] with z h1
    by_cases hz1 : z ∈ T
    · rw [indicator_of_mem hz1]
      by_cases hz2 : z ∈ ballSlots p k (K + 2)
      · rw [indicator_of_mem hz2, roughLimit, indicator_of_mem hz1, h1]
      · rw [indicator_of_notMem hz2, hzero z hz1 hz2, zero_mul]
    · rw [indicator_of_notMem hz1]
      by_cases hz2 : z ∈ ballSlots p k (K + 2)
      · rw [indicator_of_mem hz2, roughLimit, indicator_of_notMem hz1, zero_mul]
      · rw [indicator_of_notMem hz2]
  have hint : IntegrableOn (fun z => roughLimit K f' z * c₀ z) (ballSlots p k (K + 2)) :=
    (hc₀.integrable (K + 2)).bdd_mul hFm.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hFN z)
  refine ⟨(integrable_indicator_iff hT).mp (((integrable_indicator_iff hball).mpr hint).congr hglob), ?_⟩
  have hval : ∫ z in ballSlots p k (K + 2), roughLimit K f' z * c₀ z
      = ∫ q in T, (∏ i, f i (q.1 i)) * c₀ q := by
    rw [← integral_indicator hball, ← integral_indicator hT]
    exact integral_congr_ae hglob
  rw [hval] at hlim
  have hsum : Tendsto (fun r : ℝ => ∑ d : Fin k → Fin 3, ∫ z in ballSlots p k (K + 2), roughStep K f (r, d) z
      * bondKernel Dn (r, d) z) atTop (𝓝 (∑ _d : Fin k → Fin 3, ∫ q in T, (∏ i, f i (q.1 i)) * c₀ q)) :=
    tendsto_finset_sum _ fun d _ => hlim.comp (tendsto_id.prodMk tendsto_top)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat] at hsum
  refine hsum.congr' ?_
  filter_upwards [h.pos, eventually_ge_atTop 1] with r h1 h2
  exact (ballBondSum_eq_integral h2 h1 fun i => (hf i).zero).symm

end IsingMag
