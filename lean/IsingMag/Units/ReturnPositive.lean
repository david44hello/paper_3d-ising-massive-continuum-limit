-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.OverlapBracket
public import IsingMag.Units.PairResponse
public import IsingMag.Lattice.Symmetry

/-!
# Positivity of overlaps below the critical point, and the response of the six bonds at a site

* `integral_overlap_nonneg`: the positivity of two copies at a coupling `β ≤ β_c`.
* `pairResponse_adjacent`: the response of a bond does not depend on its direction.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {Δ β : ℝ}

/-- Two copies of the laws in the cubes converge to two copies of the state. -/
theorem tendsto_boxPair_of_le (hin : CriticalInputs Δ) (h0 : 0 ≤ β) (h1 : β ≤ criticalCoupling)
    {H : (Fin 2 → Site → Bool) → ℝ} (hH : Continuous H) :
    Tendsto (fun n => ∫ σ, H σ ∂(Measure.pi fun _ : Fin 2 => (boxLaw β (cube n) 0 : Measure (Site → Bool)))) atTop
      (𝓝 (∫ σ, H σ ∂pairLaw β)) := by
  have h2 : Tendsto (fun n => boxLaw β (cube n) 0) atTop (𝓝 (fieldState β 0)) :=
    tendsto_boxLaw h0 (gap_tendsto_plusMean hin h0 h1) 0 eventually_cube_subset
      fun _ => Eventually.of_forall fun _ _ _ => rfl
  have h3 := (ProbabilityMeasure.continuous_pi.tendsto
    (fun _ : Fin 2 => fieldState β 0)).comp (tendsto_pi_nhds.mpr fun _ => h2)
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h3 (BoundedContinuousFunction.mkOfCompact ⟨H, hH⟩)

/-- The brackets of two bonds with a nonnegative function of the products of the spins. -/
theorem integral_overlap_nonneg (hin : CriticalInputs Δ) (h0 : 0 ≤ β) (h1 : β ≤ criticalCoupling) (x x' a b : Site)
    {f : (Site → Bool) → ℝ} (hf : ∀ ω, 0 ≤ f ω) (hfc : Continuous f) :
    0 ≤ ∫ σ, f (spinOverlap σ) * ((bondSpin x x' (σ 0) - bondSpin x x' (σ 1)) * (bondSpin a b (σ 0) - bondSpin a b (σ 1)))
      ∂pairLaw β := by
  let H : (Site → Bool) → (Site → Bool) → ℝ := fun σ τ => f (spinOverlap (twoConf σ τ))
    * ((bondSpin x x' σ - bondSpin x x' τ) * (bondSpin a b σ - bondSpin a b τ))
  have hB : ∀ y y' : Site, Continuous (bondSpin y y') := fun y y' => (isLocal_bondSpin y y').continuous
  have hH : Continuous fun p : (Site → Bool) × (Site → Bool) => H p.1 p.2 :=
    (hfc.comp (continuous_spinOverlap.comp continuous_twoConf)).mul
      ((((hB x x').comp continuous_fst).sub ((hB x x').comp continuous_snd)).mul
        (((hB a b).comp continuous_fst).sub ((hB a b).comp continuous_snd)))
  have hpair : Continuous fun σ : Fin 2 → Site → Bool => (σ 0, σ 1) := (continuous_apply 0).prodMk (continuous_apply 1)
  have hH2 : Continuous fun σ : Fin 2 → Site → Bool => H (σ 0) (σ 1) := hH.comp hpair
  have hlim := tendsto_boxPair_of_le hin h0 h1 hH2
  simp only [H, twoConf_eta] at hlim
  refine ge_of_tendsto hlim ?_
  obtain ⟨N₁, h2⟩ := exists_cube ![x, x']
  obtain ⟨N₂, h3⟩ := exists_cube ![a, b]
  filter_upwards [eventually_ge_atTop N₁, eventually_ge_atTop N₂] with n hn1 hn2
  have hint : Integrable (fun p : (Site → Bool) × (Site → Bool) => H p.1 p.2)
      ((boxLaw β (cube n) 0 : Measure (Site → Bool)).prod (boxLaw β (cube n) 0 : Measure (Site → Bool))) :=
    integrableOn_univ.mp (hH.continuousOn.integrableOn_compact isCompact_univ)
  have h4 := integral_pi_two _ hint
  simp only [H, twoConf_eta] at h4
  rw [h4]
  simp only [← boxExpect_eq_integral]
  have h5 := boxExpect_overlap_nonneg h0 (cube n) ![x, x'] ![a, b] (h2 n hn1) (h3 n hn2) hf
  refine le_trans h5 (le_of_eq ?_)
  refine congrArg _ (funext fun σ => congrArg _ (funext fun τ => ?_))
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, bondSpin]
  rw [show spinOverlap (twoConf σ τ) = fun v => σ v == τ v from rfl]
  ring

/-! ### Symmetries of the response -/

/-- Means are invariant under the symmetries of the lattice. -/
theorem couplingMean_map (hin : CriticalInputs Δ) (h0 : 0 ≤ β) (h1 : β ≤ criticalCoupling) (φ : Site ≃ Site)
    (hφ : ∀ u v, Adjacent (φ u) (φ v) ↔ Adjacent u v) {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    (couplingMean (coupling β) fun σ => F fun x => σ (φ x)) = couplingMean (coupling β) F :=
  stateExpect_map h0 (gap_tendsto_plusMean hin h0 h1) φ.symm (fun u v => by
    rw [← hφ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]) 0 hF

theorem pairResponse_map (hin : CriticalInputs Δ) (h0 : 0 ≤ β) (h1 : β ≤ criticalCoupling) (φ : Site ≃ Site)
    (hφ : ∀ u v, Adjacent (φ u) (φ v) ↔ Adjacent u v) (h00 : φ 0 = 0) (z : Site) :
    pairResponse β (φ z) = pairResponse β z := by
  rw [pairResponse, pairResponse, ← (φ.prodCongr φ).tsum_eq]
  refine tsum_congr fun p => ?_
  have h2 : ∀ a b : Site, couplingMean (coupling β) (bondSpin (φ a) (φ b)) = couplingMean (coupling β) (bondSpin a b) :=
    fun a b => couplingMean_map hin h0 h1 φ hφ (isLocal_bondSpin a b).continuous
  have h3 := couplingMean_map hin h0 h1 φ hφ
    ((isLocal_bondSpin 0 z).mul' (isLocal_bondSpin p.1 p.2)).continuous
  change pairCovariance β (bondSpin 0 (φ z)) (φ p.1, φ p.2) = _
  rw [pairCovariance, pairCovariance]
  nth_rewrite 1 [← h00]
  nth_rewrite 2 [← h00]
  rw [h2, h2, ← h3]
  rfl

theorem pairResponse_perm (hin : CriticalInputs Δ) (h0 : 0 ≤ β) (h1 : β ≤ criticalCoupling) (e : Equiv.Perm (Fin 3))
    (z : Site) : pairResponse β (fun i => z (e i)) = pairResponse β z := by
  let φ : Site ≃ Site := Equiv.arrowCongr e.symm (Equiv.refl ℤ)
  have happ : ∀ z i, φ z i = z (e i) := fun z i => rfl
  refine pairResponse_map hin h0 h1 φ (fun u v => ?_) (funext fun i => rfl) z
  simp only [Adjacent, happ]
  rw [Equiv.sum_comp e fun i => |u i - v i|]

/-- The response of a bond is the one of the bond `{0, e₁}`. -/
theorem pairResponse_adjacent (hin : CriticalInputs Δ) (h0 : 0 ≤ β) (h1 : β ≤ criticalCoupling) {x x' : Site}
    (h : Adjacent x x') : pairResponse β (x' - x) = pairResponse β (axisPoint 1) := by
  obtain ⟨k, hk, hk'⟩ : ∃ k : Fin 3, |x k - x' k| = 1 ∧ ∀ i, i ≠ k → |x i - x' i| = 0 := by
    have h2 : |x 0 - x' 0| + |x 1 - x' 1| + |x 2 - x' 2| = 1 := by rw [← h, Fin.sum_univ_three]
    have n0 := abs_nonneg (x 0 - x' 0)
    have n1 := abs_nonneg (x 1 - x' 1)
    have n2 := abs_nonneg (x 2 - x' 2)
    generalize ha : |x 0 - x' 0| = a at *
    generalize hb : |x 1 - x' 1| = b at *
    generalize hc : |x 2 - x' 2| = c at *
    rcases (by omega : a = 1 ∧ b = 0 ∧ c = 0 ∨ a = 0 ∧ b = 1 ∧ c = 0 ∨ a = 0 ∧ b = 0 ∧ c = 1) with h3 | h3 | h3
    · exact ⟨0, by omega, fun i hi => by fin_cases i <;> simp_all⟩
    · exact ⟨1, by omega, fun i hi => by fin_cases i <;> simp_all⟩
    · exact ⟨2, by omega, fun i hi => by fin_cases i <;> simp_all⟩
  have key : ∀ z : Site, z k = 1 → (∀ i, i ≠ k → z i = 0) → pairResponse β z = pairResponse β (axisPoint 1) := by
    intro z hz hz'
    rw [← pairResponse_perm hin h0 h1 (Equiv.swap 0 k) z]
    congr 1
    funext i
    rw [axisPoint]
    by_cases hi : i = 0
    · rw [hi, Equiv.swap_apply_left, hz, Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne hi]
      refine hz' _ fun h3 => hi ?_
      rw [← Equiv.swap_apply_left (0 : Fin 3) k] at h3
      exact (Equiv.swap 0 k).injective h3
  have hzero : ∀ i, i ≠ k → x i - x' i = 0 := fun i hi => abs_eq_zero.mp (hk' i hi)
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hk with h3 | h3
  · rw [← neg_sub, unit71_response_neg h0]
    exact key _ h3 hzero
  · refine key _ (by change x' k - x k = 1; omega) fun i hi => ?_
    have := hzero i hi
    change x' i - x i = 0
    omega

end IsingMag
