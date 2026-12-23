-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.CellIntegral
public import IsingMag.Limit.BondSums

/-!
# Convergence of the sums of cumulants

The part of separated positions is the integral of a bounded function of compact support that converges
pointwise.  Together with the bound for close positions this gives the convergence of the whole sum.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E : ℝ} {k p : ℕ} {b c C : ℝ} {φ : CTest} {D : ℝ → ℝ}

/-- The summand of the far part, summed over the directions of the bonds. -/
noncomputable def farDensity (D : ℝ → ℝ) (K η : ℝ) (f : Fin p → CTest) (r : ℝ) (z : Fin k → Site) : ℝ :=
  ∑ d : Fin k → Fin 3, weightProd K (fun j => scaled r (z j)) * pairCut η (fun j => scaled r (z j))
    * bondK D η f r fun j => (z j, d j)

theorem sum_bond_tuples (S : Finset Site) (F : (Fin k → Site × Fin 3) → ℝ) :
    ∑ e ∈ tuples k (S ×ˢ (Finset.univ : Finset (Fin 3))), F e
      = ∑ z ∈ tuples k S, ∑ d : Fin k → Fin 3, F fun j => (z j, d j) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun e _ => (fun j => (e j).1, fun j => (e j).2)) (fun x _ j => (x.1 j, x.2 j)) ?_ ?_ ?_ ?_ ?_
  · intro e he
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, Finset.mem_univ _⟩
    exact (Finset.mem_product.mp (Fintype.mem_piFinset.mp he j)).1
  · intro x hx
    refine Fintype.mem_piFinset.mpr fun j => Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
    exact Fintype.mem_piFinset.mp (Finset.mem_product.mp hx).1 j
  · intro e _
    rfl
  · intro x _
    rfl
  · intro e _
    rfl

theorem farDensity_zero {K r : ℝ} (hK : 0 < K) (η : ℝ) (f : Fin p → CTest) {z : Fin k → Site} {j : Fin k}
    (hz : 2 * K ≤ ‖scaled r (z j)‖) : farDensity D K η f r z = 0 := by
  have h1 : weightProd K (fun j => scaled r (z j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (ballWeight_zero hK hz)
  rw [farDensity]
  exact Finset.sum_eq_zero fun d _ => by rw [h1, zero_mul, zero_mul]

theorem farSum_eq_integral {K r : ℝ} (hK : 0 < K) (hr : 1 ≤ r) (η : ℝ) (f : Fin p → CTest) :
    farSum D K η f k r = ∫ y : Fin k → Space, farDensity D K η f r (latticeTuple r y) := by
  have hr0 : 0 < r := by linarith
  have hout : ∀ z ∉ tuples k (smearBox (2 * K) r), farDensity D K η f r z = 0 := by
    intro z hz
    have h1 : ¬∀ j, z j ∈ smearBox (2 * K) r := fun h => hz (Fintype.mem_piFinset.mpr h)
    push_neg at h1
    obtain ⟨j, hj⟩ := h1
    refine farDensity_zero hK η f (j := j) ?_
    by_contra hlt
    exact hj (mem_smearBox hr0 (not_le.mp hlt).le)
  have hsum : Summable (farDensity D K η f r : (Fin k → Site) → ℝ) := summable_of_ne_finset_zero hout
  rw [cell_integral k r hr _ hsum, tsum_eq_sum hout, farSum, bondBox, sum_bond_tuples, div_eq_inv_mul]
  rfl

/-- The points are at mutual distances more than `η / 2`. -/
def SepPoints (η : ℝ) (y : Fin k → Space) : Prop := ∀ i j, i ≠ j → η / 2 < ‖y i - y j‖

theorem latticePoint_near {r : ℝ} (hr : 0 < r) (x : Space) : ‖scaled r (latticePoint r x) - x‖ ≤ 2 / r :=
  norm_rounded_sub_le hr x

theorem tendsto_latticePoint (x : Space) : Tendsto (fun r : ℝ => scaled r (latticePoint r x)) atTop (𝓝 x) :=
  tendsto_rounded x

theorem tendsto_latticeTuple (y : Fin k → Space) (j : Fin k) :
    Tendsto (fun r : ℝ => scaled r (latticeTuple r y j)) atTop (𝓝 (y j)) := tendsto_latticePoint (y j)

/-- The points of the integral. -/
def farRegion (k : ℕ) (K : ℝ) : Set (Fin k → Space) := univ.pi fun _ => Metric.closedBall (0 : Space) (2 * K + 2)

/-- The density vanishes outside a fixed ball. -/
theorem farDensity_outside {K r : ℝ} (hK : 0 < K) (hr : 1 ≤ r) (η : ℝ) (f : Fin p → CTest) {y : Fin k → Space}
    (hy : y ∉ farRegion k K) : farDensity D K η f r (latticeTuple r y) = 0 := by
  have hr0 : 0 < r := by linarith
  have h2 : ¬∀ j, y j ∈ Metric.closedBall (0 : Space) (2 * K + 2) := fun h0 => hy fun j _ => h0 j
  push_neg at h2
  obtain ⟨j, hj⟩ := h2
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hj
  refine farDensity_zero hK η f (j := j) ?_
  have h3 := latticePoint_near hr0 (y j)
  have h4 : 2 / r ≤ 2 := by rw [div_le_iff₀ hr0]; linarith
  have h5 := norm_sub_norm_le (y j) (scaled r (latticePoint r (y j)))
  rw [norm_sub_rev] at h5
  change 2 * K ≤ ‖scaled r (latticePoint r (y j))‖
  linarith

/-- The density is bounded. -/
theorem farDensity_bound {K η r B₀ : ℝ} (hη : 0 < η) (hB₀ : 0 ≤ B₀) (f : Fin p → CTest)
    (hB : ∀ e : Fin k → Site × Fin 3, (∀ i j, i ≠ j → η / 2 < ‖bondPoints r e i - bondPoints r e j‖) →
      |bondK D η f r e| ≤ B₀) (z : Fin k → Site) :
    |farDensity D K η f r z| ≤ ∑ _d : Fin k → Fin 3, B₀ := by
  rw [farDensity]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  have hw0 := weightProd_nonneg K fun j => scaled r (z j)
  have hw1 := weightProd_le_one K fun j => scaled r (z j)
  have hc0 := pairCut_nonneg η fun j => scaled r (z j)
  have hc1 := pairCut_le_one η fun j => scaled r (z j)
  by_cases hsep : ∀ i j, i ≠ j → η < ‖scaled r (z i) - scaled r (z j)‖
  · rw [abs_mul, abs_of_nonneg (mul_nonneg hw0 hc0)]
    have h2 := hB (fun j => (z j, d j)) fun i j hij => lt_trans (by linarith) (hsep i j hij)
    calc _ ≤ 1 * B₀ := mul_le_mul (mul_le_one₀ hw1 hc0 hc1) h2 (abs_nonneg _) zero_le_one
      _ = B₀ := one_mul _
  · push_neg at hsep
    obtain ⟨i, j, hij, hle⟩ := hsep
    have h2 : pairCut η (fun j => scaled r (z j)) = 0 := pairCut_zero (y := fun j => scaled r (z j)) hη hij hle
    rw [h2, mul_zero, zero_mul, abs_zero]
    exact hB₀

/-- The density converges at points at distances more than `η / 2`. -/
theorem tendsto_farDensity {K η : ℝ} (f : Fin p → CTest) {y : Fin k → Space} {L : ℝ}
    (hL : ∀ d : Fin k → Fin 3, Tendsto (fun r => bondK D η f r fun j => (latticeTuple r y j, d j)) atTop (𝓝 L)) :
    Tendsto (fun r => farDensity D K η f r (latticeTuple r y)) atTop
      (𝓝 (∑ _d : Fin k → Fin 3, weightProd K y * pairCut η y * L)) := by
  have hpt : Tendsto (fun r : ℝ => fun j => scaled r (latticeTuple r y j)) atTop (𝓝 y) :=
    tendsto_pi_nhds.mpr fun j => tendsto_latticeTuple y j
  have hw : Tendsto (fun r : ℝ => weightProd K fun j => scaled r (latticeTuple r y j)) atTop (𝓝 (weightProd K y)) :=
    ((continuous_weightProd (k := k) K).tendsto y).comp hpt
  have hcut : Tendsto (fun r : ℝ => pairCut η fun j => scaled r (latticeTuple r y j)) atTop (𝓝 (pairCut η y)) :=
    ((continuous_pairCut (k := k) η).tendsto y).comp hpt
  simp only [farDensity]
  refine tendsto_finset_sum _ fun d _ => ?_
  exact (hw.mul hcut).mul (hL d)

/-- The density tends to zero if two points are close. -/
theorem tendsto_farDensity_close {K η : ℝ} (hη : 0 < η) (f : Fin p → CTest) {y : Fin k → Space} (hy : ¬SepPoints η y) :
    Tendsto (fun r => farDensity D K η f r (latticeTuple r y)) atTop (𝓝 0) := by
  rw [SepPoints] at hy
  push_neg at hy
  obtain ⟨i, j, hij, hle⟩ := hy
  have h2 : Tendsto (fun r : ℝ => ‖scaled r (latticeTuple r y i) - scaled r (latticeTuple r y j)‖) atTop
      (𝓝 ‖y i - y j‖) := ((tendsto_latticeTuple y i).sub (tendsto_latticeTuple y j)).norm
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h2.eventually_lt_const (show ‖y i - y j‖ < η by linarith)] with r hr
  rw [farDensity]
  have h3 : pairCut η (fun j => scaled r (latticeTuple r y j)) = 0 :=
    pairCut_zero (y := fun j => scaled r (latticeTuple r y j)) hη hij hr.le
  refine (Finset.sum_eq_zero fun d _ => ?_).symm
  rw [h3, mul_zero, zero_mul]

theorem integral_turn (H : (Fin k → Space) → ℝ) (g : Space ≃ₗᵢ[ℝ] Space) :
    ∫ y : Fin k → Space, H (fun j => g (y j)) = ∫ y, H y := by
  have h1 : MeasurePreserving (fun (y : Fin k → Space) (j : Fin k) => g (y j)) volume volume :=
    volume_preserving_pi fun _ => g.measurePreserving
  exact h1.integral_comp
    (MeasurableEquiv.piCongrRight fun _ : Fin k => g.toHomeomorph.toMeasurableEquiv).measurableEmbedding H

theorem SepPoints.turn {η : ℝ} {y : Fin k → Space} (hy : SepPoints η y) (g : Space ≃ₗᵢ[ℝ] Space) :
    SepPoints η fun j => g (y j) := fun i j hij => by
  rw [← map_sub, g.norm_map]
  exact hy i j hij

/-- Dominated convergence for the density. -/
theorem BondRule.tendsto_farSum (h : BondRule b φ D c C) (hin : ThermalInputs Δ E) {K η : ℝ} (hK : 0 < K) (hη : 0 < η)
    (f : Fin p → CTest) {H : (Fin k → Space) → ℝ}
    (hH : ∀ y, Tendsto (fun r => farDensity D K η f r (latticeTuple r y)) atTop (𝓝 (H y))) :
    Tendsto (fun r => farSum D K η f k r) atTop (𝓝 (∫ y, H y)) := by
  obtain ⟨B₀, hB₀, hB⟩ := h.exists_bondK_bound hin hη f k
  have hTc : IsCompact (farRegion k K) := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hint : Integrable ((farRegion k K).indicator fun _ => ∑ _d : Fin k → Fin 3, B₀)
      (volume : Measure (Fin k → Space)) :=
    (integrable_indicator_iff hTc.measurableSet).mpr (integrableOn_const hTc.measure_lt_top.ne)
  have hmain := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ))
    (F := fun r (y : Fin k → Space) => farDensity D K η f r (latticeTuple r y)) (f := H) _
    (Eventually.of_forall fun r => ((Measurable.of_discrete (f := farDensity D K η f r)).comp
      (measurable_latticeTuple r k)).aestronglyMeasurable)
    (by
      filter_upwards [hB, eventually_ge_atTop 1] with r h1 hr
      refine Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ farRegion k K
      · rw [indicator_of_mem hy, Real.norm_eq_abs]
        exact farDensity_bound hη hB₀ f h1 _
      · rw [indicator_of_notMem hy, farDensity_outside hK hr η f hy, norm_zero])
    hint (Eventually.of_forall hH)
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  exact (farSum_eq_integral hK hr η f).symm

/-- **The far part converges, to the same limit for all rotated tests.** -/
theorem BondRule.exists_farSum_limit (h : BondRule b φ D c C) (hin : ThermalInputs Δ E) {K η : ℝ} (hK : 0 < K)
    (hη : 0 < η) (f : Fin p → CTest) (k : ℕ) : ∃ I : ℝ, ∀ g : Space ≃ₗᵢ[ℝ] Space,
      Tendsto (fun r => farSum D K η (turnTests g f) k r) atTop (𝓝 I) := by
  classical
  have key : ∀ y : Fin k → Space, ∃ L : ℝ, SepPoints η y → ∀ (g : Space ≃ₗᵢ[ℝ] Space) (e : ℝ → Fin k → Site × Fin 3),
      BondsTend Finset.univ (fun j => g (y j)) e → Tendsto (fun r => bondK D η (turnTests g f) r (e r)) atTop (𝓝 L) := by
    intro y
    by_cases hy : SepPoints η y
    · obtain ⟨L, hL⟩ := h.exists_bondK_limit hin hη f hy
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h0 => absurd h0 hy⟩
  choose L hL using key
  let H : (Fin k → Space) → ℝ := fun y => if SepPoints η y then
    ∑ _d : Fin k → Fin 3, weightProd K y * pairCut η y * L y else 0
  refine ⟨∫ y, H y, fun g => ?_⟩
  rw [← integral_turn H g.symm]
  refine h.tendsto_farSum hin hK hη (turnTests g f) fun y => ?_
  by_cases hy : SepPoints η y
  · have hy' := hy.turn g.symm
    have h1 : H (fun j => g.symm (y j)) = ∑ _d : Fin k → Fin 3, weightProd K y * pairCut η y * L fun j => g.symm (y j) := by
      simp only [H, if_pos hy', weightProd_turn, pairCut_turn]
    rw [h1]
    refine tendsto_farDensity (turnTests g f) fun d => ?_
    refine hL (fun j => g.symm (y j)) hy' g (fun r j => (latticeTuple r y j, d j)) fun j _ => ?_
    simp only [g.apply_symm_apply]
    exact tendsto_latticeTuple y j
  · have hy' : ¬SepPoints η fun j => g.symm (y j) := fun h0 => hy (by
      have h1 := h0.turn g
      simpa only [g.apply_symm_apply] using h1)
    have h1 : H (fun j => g.symm (y j)) = 0 := by simp only [H, if_neg hy']
    rw [h1]
    exact tendsto_farDensity_close hη _ hy

/-- **The weighted sums of cumulants over the bonds of a ball converge**, to the same limit for all rotated tests. -/
theorem BondRule.exists_bondSum_limit (h : BondRule b φ D c C) (hin : ThermalInputs Δ E) {K : ℝ} (hK : 0 < K)
    (f : Fin p → CTest) (k : ℕ) : ∃ I : ℝ, ∀ g : Space ≃ₗᵢ[ℝ] Space,
      Tendsto (fun r => bondSum (coupling criticalCoupling) D K (turnTests g f) k r) atTop (𝓝 I) := by
  obtain ⟨A, hA, hnear⟩ := h.exists_near_bound hin K f k
  refine exists_common_limit (a := fun (g : Space ≃ₗᵢ[ℝ] Space) r =>
    bondSum (coupling criticalCoupling) D K (turnTests g f) k r) fun ε hε => ?_
  set η : ℝ := (ε / (2 * A)) ^ (10 : ℝ) with hη
  have hq : 0 < ε / (2 * A) := by positivity
  have hη0 : 0 < η := Real.rpow_pos_of_pos hq _
  have hpow : A * η ^ (1 / 10 : ℝ) = ε / 2 := by
    rw [hη, ← Real.rpow_mul hq.le, show (10 : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one]
    field_simp
  obtain ⟨I, hI⟩ := h.exists_farSum_limit hin hK hη0 f k
  refine ⟨I, fun g => ?_⟩
  filter_upwards [hnear η hη0 g, (Metric.tendsto_nhds.mp (hI g)) (ε / 2) (by positivity)] with r h1 h2
  rw [Real.dist_eq] at h2
  rw [hpow] at h1
  calc _ = |(bondSum (coupling criticalCoupling) D K (turnTests g f) k r - farSum D K η (turnTests g f) k r)
        + (farSum D K η (turnTests g f) k r - I)| := by ring_nf
    _ ≤ ε / 2 + ε / 2 := (abs_add_le _ _).trans (add_le_add h1 h2.le)
    _ = ε := by ring

end IsingMag
