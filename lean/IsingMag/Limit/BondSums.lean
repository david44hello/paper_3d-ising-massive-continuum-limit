-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PointAssembly
public import IsingMag.Limit.StarTransfer

/-!
# The sums of cumulants over all bonds of a ball converge

`bondSum`: the sum over `k` bonds, with a continuous radial weight of compact support, of the critical joint
cumulants of a product of smears and the bonds, in the units of the smears and of the bonds.  It converges as
`r → ∞`, and the limit does not change if all tests are composed with a linear isometry.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E : ℝ} {k p : ℕ} {b c C : ℝ} {φ : CTest} {D : ℝ → ℝ}

/-! ### Weights and cuts -/

/-- The weight of a bond: one for `|x| ≤ K`, zero for `|x| ≥ 2 K`. -/
noncomputable def ballWeight (K : ℝ) (x : Space) : ℝ := radialTest (K⁻¹ • x)

theorem ballWeight_nonneg (K : ℝ) (x : Space) : 0 ≤ ballWeight K x := radialTest_nonneg _

theorem ballWeight_le_one (K : ℝ) (x : Space) : ballWeight K x ≤ 1 := Real.smoothTransition.le_one _

theorem ballWeight_one {K : ℝ} (hK : 0 < K) {x : Space} (hx : ‖x‖ ≤ K) : ballWeight K x = 1 := by
  refine radialTest_eq_one ?_
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hK.le, inv_mul_le_iff₀ hK, mul_one]
  exact hx

theorem ballWeight_zero {K : ℝ} (hK : 0 < K) {x : Space} (hx : 2 * K ≤ ‖x‖) : ballWeight K x = 0 := by
  refine radialProfile_eq_zero ?_
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hK.le, le_inv_mul_iff₀ hK, mul_comm]
  exact hx

theorem ballWeight_congr (K : ℝ) {x y : Space} (h : ‖x‖ = ‖y‖) : ballWeight K x = ballWeight K y :=
  radialTest_congr (by rw [norm_smul, norm_smul, h])

theorem continuous_ballWeight (K : ℝ) : Continuous (ballWeight K) :=
  radialTest.continuous.comp (continuous_const_smul K⁻¹)

/-- The product of the weights. -/
noncomputable def weightProd (K : ℝ) (y : Fin k → Space) : ℝ := ∏ j, ballWeight K (y j)

theorem weightProd_nonneg (K : ℝ) (y : Fin k → Space) : 0 ≤ weightProd K y :=
  Finset.prod_nonneg fun _ _ => ballWeight_nonneg _ _

theorem weightProd_le_one (K : ℝ) (y : Fin k → Space) : weightProd K y ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => ballWeight_nonneg _ _) fun _ _ => ballWeight_le_one _ _

theorem continuous_weightProd (K : ℝ) : Continuous (weightProd K : (Fin k → Space) → ℝ) :=
  continuous_finset_prod _ fun j _ => (continuous_ballWeight K).comp (continuous_apply j)

/-- The cut of close pairs of bonds. -/
noncomputable def pairCut (η : ℝ) (y : Fin k → Space) : ℝ :=
  ∏ q ∈ (Finset.univ : Finset (Fin k × Fin k)).filter fun q => q.1 ≠ q.2, outer (η⁻¹ • (y q.1 - y q.2))

theorem pairCut_nonneg (η : ℝ) (y : Fin k → Space) : 0 ≤ pairCut η y := Finset.prod_nonneg fun _ _ => outer_nonneg _

theorem pairCut_le_one (η : ℝ) (y : Fin k → Space) : pairCut η y ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => outer_nonneg _) fun _ _ => outer_le_one _

theorem continuous_pairCut (η : ℝ) : Continuous (pairCut η : (Fin k → Space) → ℝ) :=
  continuous_finset_prod _ fun q _ => continuous_outer.comp
    (((continuous_apply q.1).sub (continuous_apply q.2)).const_smul η⁻¹)

theorem pairCut_zero {η : ℝ} (hη : 0 < η) {y : Fin k → Space} {i j : Fin k} (hij : i ≠ j) (h : ‖y i - y j‖ ≤ η) :
    pairCut η y = 0 := by
  refine Finset.prod_eq_zero (i := (i, j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩) (outer_zero ?_)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hη.le, inv_mul_le_iff₀ hη, mul_one]
  exact h

theorem pairCut_one {η : ℝ} (hη : 0 < η) {y : Fin k → Space} (h : ∀ i j, i ≠ j → 2 * η ≤ ‖y i - y j‖) :
    pairCut η y = 1 := by
  refine Finset.prod_eq_one fun q hq => outer_one ?_
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hη.le, le_inv_mul_iff₀ hη, mul_comm]
  exact h _ _ (Finset.mem_filter.mp hq).2

theorem weightProd_turn (K : ℝ) (y : Fin k → Space) (g : Space ≃ₗᵢ[ℝ] Space) :
    weightProd K (fun j => g (y j)) = weightProd K y :=
  Finset.prod_congr rfl fun j _ => ballWeight_congr K (g.norm_map _)

theorem pairCut_turn (η : ℝ) (y : Fin k → Space) (g : Space ≃ₗᵢ[ℝ] Space) :
    pairCut η (fun j => g (y j)) = pairCut η y :=
  Finset.prod_congr rfl fun q _ => outer_congr (by rw [norm_smul, norm_smul, ← map_sub, g.norm_map])

/-! ### The sums -/

/-- The joint cumulant of the product of the smears and the bonds. -/
noncomputable def smearCumulant (J : Site → Site → ℝ) (f : Fin p → CTest) (r : ℝ) (e : Fin k → Site × Fin 3) : ℝ :=
  jointCumulant (couplingState J : Measure (Site → Bool))
    (Fin.cons (fun σ => ∏ i, smearAt r 0 (f i).1 σ) fun j => bondSpin (e j).1 (bondEnd (e j)) :
      Fin (k + 1) → (Site → Bool) → ℝ)

/-- The weighted sum over all bonds of the ball. -/
noncomputable def bondSum (J : Site → Site → ℝ) (D : ℝ → ℝ) (K : ℝ) (f : Fin p → CTest) (k : ℕ) (r : ℝ) : ℝ :=
  (bondUnit D r)⁻¹ ^ k * ∑ e ∈ tuples k (bondBox (2 * K) r), weightProd K (bondPoints r e) * smearCumulant J f r e

/-- The part of separated positions. -/
noncomputable def farSum (D : ℝ → ℝ) (K η : ℝ) (f : Fin p → CTest) (k : ℕ) (r : ℝ) : ℝ :=
  (r ^ (3 * k))⁻¹ * ∑ e ∈ tuples k (bondBox (2 * K) r),
    weightProd K (bondPoints r e) * pairCut η (bondPoints r e) * bondK D η f r e

theorem exists_common_bounds (f : Fin p → CTest) : ∃ L N : ℝ, 1 ≤ N ∧ (∀ i x, L < ‖x‖ → (f i).1 x = 0) ∧
    ∀ i x, |(f i).1 x| ≤ N := by
  choose L N _ hN hL hb using fun i => (f i).exists_bound
  refine ⟨∑ i, |L i|, 1 + ∑ i, N i, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (hN i).le), fun i x hx => ?_,
    fun i x => ?_⟩
  · refine hL i x (lt_of_le_of_lt ?_ hx)
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |L i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  · have h1 := Finset.single_le_sum (f := N) (fun i _ => (hN i).le) (Finset.mem_univ i)
    linarith [hb i x]

theorem turnTests_bounds {f : Fin p → CTest} {L N : ℝ} (h0 : ∀ i x, L < ‖x‖ → (f i).1 x = 0) (hN : ∀ i x, |(f i).1 x| ≤ N)
    (g : Space ≃ₗᵢ[ℝ] Space) : (∀ i x, L < ‖x‖ → (turnTests g f i).1 x = 0) ∧ ∀ i x, |(turnTests g f i).1 x| ≤ N :=
  ⟨fun i x hx => h0 i (g.symm x) (by rwa [g.symm.norm_map]), fun i x => hN i (g.symm x)⟩

theorem abs_testProd_le {f : Fin p → CTest} {N : ℝ} (hN : ∀ i x, |(f i).1 x| ≤ N) (y : Fin p → Space) :
    |∏ i, (f i).1 (y i)| ≤ N ^ p := by
  rw [Finset.abs_prod]
  calc ∏ i, |(f i).1 (y i)| ≤ ∏ _i : Fin p, N := by
        gcongr with i _
        exact hN i _
    _ = N ^ p := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The weighted sums are bounded, for all couplings close to the critical one.** -/
theorem BondRule.exists_bondSum_bound (h : BondRule b φ D c C) (hin : ThermalInputs Δ E) (K : ℝ) {S : ℝ} (hS : 0 ≤ S)
    (f : Fin p → CTest) : ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ r : ℝ in atTop,
      ∀ J, IsCoupling (criticalCoupling - S / bondUnit D r) criticalCoupling J → ∀ k : ℕ,
        |bondSum J D K f k r| ≤ A ^ (k + 1) * k.factorial := by
  obtain ⟨L, N, hN1, hf0, hfN⟩ := exists_common_bounds f
  obtain ⟨A, hA, hstar⟩ := h.exists_star_transfer hin p (2 * K) L hS
  have hNp : 1 ≤ N ^ p := one_le_pow₀ hN1
  refine ⟨N ^ p * A, one_le_mul_of_one_le_of_one_le hNp hA, ?_⟩
  filter_upwards [hstar, eventually_ge_atTop 1] with r h1 hr J hJ k
  obtain ⟨hV, h2⟩ := h1
  have h3 := (h2 J hJ k).1
  have hr0 : 0 < r := by linarith
  have hs := criticalScale_pos hr
  have h4 : |∑ e ∈ tuples k (bondBox (2 * K) r), weightProd K (bondPoints r e) * smearCumulant J f r e|
      ≤ N ^ p * ((criticalScale r)⁻¹ ^ p * ∑ X ∈ tuples p (smearBox L r), ∑ e ∈ tuples k (bondBox (2 * K) r),
        |bondCumulant J X e|) := by
    rw [Finset.sum_comm (s := tuples p (smearBox L r)), Finset.mul_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    rw [abs_mul, abs_of_nonneg (weightProd_nonneg _ _), smearCumulant, jointCumulant_smears J hr0 f hf0 e, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (criticalScale r)⁻¹ ^ p)]
    refine (mul_le_of_le_one_left (by positivity) (weightProd_le_one _ _)).trans ?_
    rw [← mul_assoc, mul_comm (N ^ p), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_testProd_le hfN _) (abs_nonneg _)
  have hVk : 0 < bondUnit D r ^ k := pow_pos hV k
  rw [bondSum, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (bondUnit D r)⁻¹ ^ k), inv_pow, inv_mul_le_iff₀ hVk]
  calc _ ≤ N ^ p * (A ^ (k + 1) * k.factorial * bondUnit D r ^ k) := h4.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    _ ≤ (N ^ p) ^ (k + 1) * (A ^ (k + 1) * k.factorial * bondUnit D r ^ k) := by
        refine mul_le_mul_of_nonneg_right (le_self_pow₀ hNp (by omega)) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-! ### The near part -/

theorem closeSlots_of_near {r η : ℝ} (hr : 0 < r) {X : Fin p → Site} {e : Fin k → Site × Fin 3}
    (h : pairCut η (bondPoints r e) * ∏ i, cutFactor η (bondPoints r e) (scaled r (X i)) ≠ 1) (hη : 0 < η) :
    CloseSlots ⌈2 * η * r⌉₊ X e := by
  by_contra hc
  refine h ?_
  have hfar : ∀ a b : Fin p ⊕ Fin k, a ≠ b → ∀ y ∈ slotSites X e a, ∀ z ∈ slotSites X e b,
      2 * η ≤ ‖scaled r y - scaled r z‖ := by
    intro a b hab y hy z hz
    by_contra hlt
    refine hc ⟨a, b, hab, y, hy, z, hz, ?_⟩
    have h1 := dist_le_norm_scaled z y
    rw [norm_scaled_one_sub hr] at h1
    have h2 : r * ‖scaled r y - scaled r z‖ ≤ 2 * η * r := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (not_le.mp hlt).le hr.le
    exact h1.trans (h2.trans (Nat.le_ceil _))
  have hmem : ∀ j : Fin k, (e j).1 ∈ slotSites X e (.inr j) := fun j => Finset.mem_insert_self _ _
  have h1 : pairCut η (bondPoints r e) = 1 := pairCut_one hη fun i j hij =>
    hfar (.inr i) (.inr j) (fun h0 => hij (Sum.inr_injective h0)) _ (hmem i) _ (hmem j)
  have h2 : ∀ i, cutFactor η (bondPoints r e) (scaled r (X i)) = 1 := fun i => cutFactor_one hη fun j =>
    hfar (.inl i) (.inr j) Sum.inl_ne_inr _ (Finset.mem_singleton_self _) _ (hmem j)
  rw [h1, one_mul]
  exact Finset.prod_eq_one fun i _ => h2 i

open scoped Classical in
/-- **Close positions contribute little.** -/
theorem BondRule.exists_near_bound (h : BondRule b φ D c C) (hin : ThermalInputs Δ E) (K : ℝ)
    (f : Fin p → CTest) (k : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ η : ℝ, 0 < η → ∀ g : Space ≃ₗᵢ[ℝ] Space, ∀ᶠ r : ℝ in atTop,
      |bondSum (coupling criticalCoupling) D K (turnTests g f) k r - farSum D K η (turnTests g f) k r|
        ≤ A * η ^ (1 / 10 : ℝ) := by
  obtain ⟨L, N, hN1, hf0', hfN'⟩ := exists_common_bounds f
  obtain ⟨A, hA, hstar⟩ := h.exists_star_transfer hin p (2 * K) L le_rfl
  have hNp : 1 ≤ N ^ p := one_le_pow₀ hN1
  refine ⟨N ^ p * (A ^ (k + 1) * k.factorial), by positivity, fun η hη g => ?_⟩
  obtain ⟨hf0, hfN⟩ := turnTests_bounds hf0' hfN' g
  set f' := turnTests g f with hf'
  filter_upwards [hstar, h.pos, eventually_ge_atTop 1, eventually_ge_atTop η⁻¹] with r h1 hD hr hr'
  obtain ⟨hV, h2⟩ := h1
  have hηr : 1 ≤ η * r := by rwa [inv_le_iff_one_le_mul₀' hη] at hr'
  have h3 := (h2 _ (by
    rw [zero_div, sub_zero]
    exact isCoupling_coupling le_rfl le_rfl) k).2 η hη hηr
  have hr0 : 0 < r := by linarith
  have hs := criticalScale_pos hr
  have hVk : 0 < bondUnit D r ^ k := pow_pos hV k
  have hcut0 : ∀ (ys : Fin k → Space) (i : Fin p) (x : Space), L < ‖x‖ → (cutTest η (f' i) ys).1 x = 0 :=
    fun ys i x hx => by rw [cutTest_apply, hf0 i x hx, zero_mul]
  -- the difference as one sum
  have hterm : ∀ e : Fin k → Site × Fin 3, |smearCumulant (coupling criticalCoupling) f' r e
      - pairCut η (bondPoints r e) * (D r ^ k * bondK D η f' r e)|
      ≤ N ^ p * ((criticalScale r)⁻¹ ^ p * ∑ X ∈ tuples p (smearBox L r),
        if CloseSlots ⌈2 * η * r⌉₊ X e then |bondCumulant (coupling criticalCoupling) X e| else 0) := by
    intro e
    have e1 : D r ^ k * bondK D η f' r e = (criticalScale r)⁻¹ ^ p * ∑ X ∈ tuples p (smearBox L r),
        (∏ i, (cutTest η (f' i) (bondPoints r e)).1 (scaled r (X i))) * bondCumulant (coupling criticalCoupling) X e := by
      rw [bondK, unitCumulant, mul_div_cancel₀ _ (pow_pos hD k).ne', polyAt_cutPoly]
      exact jointCumulant_smears _ hr0 (fun i => cutTest η (f' i) (bondPoints r e)) (hcut0 _) e
    have e2 : ∀ X : Fin p → Site, (∏ i, (cutTest η (f' i) (bondPoints r e)).1 (scaled r (X i)))
        = (∏ i, (f' i).1 (scaled r (X i))) * ∏ i, cutFactor η (bondPoints r e) (scaled r (X i)) := fun X => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => cutTest_apply _ _ _ _
    have e3 : smearCumulant (coupling criticalCoupling) f' r e - pairCut η (bondPoints r e) * (D r ^ k * bondK D η f' r e)
        = (criticalScale r)⁻¹ ^ p * ∑ X ∈ tuples p (smearBox L r), (∏ i, (f' i).1 (scaled r (X i)))
          * (1 - pairCut η (bondPoints r e) * ∏ i, cutFactor η (bondPoints r e) (scaled r (X i)))
          * bondCumulant (coupling criticalCoupling) X e := by
      rw [e1, smearCumulant, jointCumulant_smears _ hr0 f' hf0 e, mul_left_comm, ← mul_sub, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun X _ => by rw [e2]; ring
    rw [e3, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (criticalScale r)⁻¹ ^ p), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
    set q := pairCut η (bondPoints r e) * ∏ i, cutFactor η (bondPoints r e) (scaled r (X i)) with hq
    have hq0 : 0 ≤ q := mul_nonneg (pairCut_nonneg _ _) (Finset.prod_nonneg fun _ _ => cutFactor_nonneg _ _ _)
    have hq1 : q ≤ 1 := mul_le_one₀ (pairCut_le_one _ _) (Finset.prod_nonneg fun _ _ => cutFactor_nonneg _ _ _)
      (Finset.prod_le_one₀ (fun _ _ => cutFactor_nonneg _ _ _) fun _ _ => cutFactor_le_one _ _ _)
    rw [abs_mul, abs_mul]
    by_cases hclose : CloseSlots ⌈2 * η * r⌉₊ X e
    · rw [if_pos hclose]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc _ ≤ N ^ p * 1 := mul_le_mul (abs_testProd_le hfN _) (by rw [abs_of_nonneg (by linarith)]; linarith)
            (abs_nonneg _) (by positivity)
        _ = N ^ p := mul_one _
    · have hq2 : q = 1 := by
        by_contra hne
        exact hclose (closeSlots_of_near hr0 hne hη)
      rw [if_neg hclose, hq2, sub_self, abs_zero, mul_zero, zero_mul, mul_zero]
  have hdiff : bondSum (coupling criticalCoupling) D K f' k r - farSum D K η f' k r
      = (bondUnit D r)⁻¹ ^ k * ∑ e ∈ tuples k (bondBox (2 * K) r), weightProd K (bondPoints r e)
        * (smearCumulant (coupling criticalCoupling) f' r e - pairCut η (bondPoints r e) * (D r ^ k * bondK D η f' r e)) := by
    have e4 : (r ^ (3 * k))⁻¹ = (bondUnit D r)⁻¹ ^ k * D r ^ k := by
      rw [bondUnit, ← mul_pow, mul_inv, mul_assoc, inv_mul_cancel₀ hD.ne', mul_one, inv_pow, pow_mul]
    rw [bondSum, farSum, e4, mul_assoc, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (bondUnit D r)⁻¹ ^ k), inv_pow, inv_mul_le_iff₀ hVk]
  calc _ ≤ ∑ e ∈ tuples k (bondBox (2 * K) r), N ^ p * ((criticalScale r)⁻¹ ^ p * ∑ X ∈ tuples p (smearBox L r),
        if CloseSlots ⌈2 * η * r⌉₊ X e then |bondCumulant (coupling criticalCoupling) X e| else 0) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
        rw [abs_mul, abs_of_nonneg (weightProd_nonneg _ _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (weightProd_le_one _ _)).trans (hterm e)
    _ = N ^ p * ((criticalScale r)⁻¹ ^ p * ∑ X ∈ tuples p (smearBox L r), ∑ e ∈ tuples k (bondBox (2 * K) r),
        if CloseSlots ⌈2 * η * r⌉₊ X e then |bondCumulant (coupling criticalCoupling) X e| else 0) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    _ ≤ N ^ p * (A ^ (k + 1) * k.factorial * bondUnit D r ^ k * η ^ (1 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

end IsingMag
