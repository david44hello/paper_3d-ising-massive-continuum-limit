-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.OverlapPositive
public import IsingMag.Radial.OverlapMoments

/-!
# Positivity of the overlap in the critical state

The positivity of `gibbsMean_overlap_nonneg` in finite boxes passes to two independent copies of the
infinite critical state (`integral_pairState_spin_nonneg`), and then to products of nonnegative smears
and nonnegative bounded continuous functions of overlap sums (`integral_pairState_nonneg`).
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ : ℝ}

theorem spin_mul_spin (a b : Bool) : spin a * spin b = spin (a == b) := by
  cases a <;> cases b <;> norm_num [spin]

theorem extend_beq (Λ : Finset Site) (σ τ : Λ → Bool) :
    (fun v => extend Λ σ v == extend Λ τ v) = extend Λ fun u => σ u == τ u := by
  funext v
  by_cases hv : v ∈ Λ <;> simp [extend, hv]

/-- Two independent copies of a law as an iterated integral. -/
theorem integral_pi_two {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {H : X → X → ℝ} (hH : Integrable (fun p : X × X => H p.1 p.2) (μ.prod μ)) :
    ∫ σ : Fin 2 → X, H (σ 0) (σ 1) ∂(Measure.pi fun _ => μ) = ∫ x, ∫ y, H x y ∂μ ∂μ := by
  rw [← integral_prod _ hH]
  exact (measurePreserving_finTwoArrow μ).integral_comp' (g := fun p : X × X => H p.1 p.2)

/-- Positivity in a box. -/
theorem boxExpect_overlap_nonneg {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) {k l : ℕ} (z : Fin k → Site)
    (w : Fin l → Site) (hz : ∀ i, z i ∈ Λ) (hw : ∀ i, w i ∈ Λ) {F : (Site → Bool) → ℝ}
    (hF : ∀ ω, 0 ≤ F ω) :
    0 ≤ boxExpect β Λ 0 fun σ => boxExpect β Λ 0 fun τ =>
      (∏ i, spin (σ (z i)) - ∏ i, spin (τ (z i))) * F (fun v => σ v == τ v)
        * (∏ i, spin (σ (w i)) - ∏ i, spin (τ (w i))) := by
  classical
  have h := gibbsMean_overlap_nonneg (V := Λ) (fun u v => coupling β u v)
    (fun u v => coupling_nonneg hβ _ _) (fun ω => F (extend Λ ω)) (fun ω => hF _)
    (∑ i, Pi.single (⟨z i, hz i⟩ : Λ) 1) (∑ i, Pi.single (⟨w i, hw i⟩ : Λ) 1)
  have hprod : ∀ {n : ℕ} (x : Fin n → Site) (hx : ∀ i, x i ∈ Λ) (σ : Λ → Bool),
      spinProd (∑ i, Pi.single (⟨x i, hx i⟩ : Λ) 1) σ = ∏ i, spin (extend Λ σ (x i)) :=
    fun x hx σ => by
      rw [← prod_spin_eq_spinProd fun i => (⟨x i, hx i⟩ : Λ)]
      exact Finset.prod_congr rfl fun i _ => by rw [extend, dite_eq_left (hx i)]
  simp only [hprod z hz, hprod w hw, ← extend_beq] at h
  exact h

theorem tendsto_boxPair (hin : CriticalInputs Δ) {H : (Fin 2 → Site → Bool) → ℝ} (hH : Continuous H) :
    Tendsto (fun n => ∫ σ, H σ ∂(Measure.pi fun _ : Fin 2 =>
      (boxLaw criticalCoupling (cube n) 0 : Measure (Site → Bool)))) atTop
      (𝓝 (∫ σ, H σ ∂pairState)) := by
  have h1 : Tendsto (fun n => boxLaw criticalCoupling (cube n) 0) atTop (𝓝 (criticalState 0)) :=
    tendsto_boxLaw criticalCoupling_nonneg hin.basic.1 (fun _ => 0) eventually_cube_subset
      fun _ => Eventually.of_forall fun _ _ _ => rfl
  have h2 := (ProbabilityMeasure.continuous_pi.tendsto
    (fun _ : Fin 2 => criticalState 0)).comp (tendsto_pi_nhds.mpr fun _ => h1)
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h2
    (BoundedContinuousFunction.mkOfCompact ⟨H, hH⟩)

/-- Positivity for products of spins in two independent copies of the critical state. -/
theorem integral_pairState_spin_nonneg (hin : CriticalInputs Δ) {k l : ℕ} (z : Fin k → Site)
    (w : Fin l → Site) {F : (Site → Bool) → ℝ} (hF : ∀ ω, 0 ≤ F ω) (hFc : Continuous F) :
    0 ≤ ∫ σ, (∏ i, spin (σ 0 (z i)) - ∏ i, spin (σ 1 (z i))) * F (fun v => σ 0 v == σ 1 v)
        * (∏ i, spin (σ 0 (w i)) - ∏ i, spin (σ 1 (w i))) ∂pairState := by
  let H : (Site → Bool) → (Site → Bool) → ℝ := fun σ τ =>
    (∏ i, spin (σ (z i)) - ∏ i, spin (τ (z i))) * F (fun v => σ v == τ v)
      * (∏ i, spin (σ (w i)) - ∏ i, spin (τ (w i)))
  have hlist : ∀ {n : ℕ} (x : Fin n → Site), Continuous fun σ : Site → Bool => ∏ i, spin (σ (x i)) :=
    fun x => continuous_finsetProd _ fun i _ => continuous_spin_apply (x i)
  have hbeq : Continuous fun p : (Site → Bool) × (Site → Bool) => fun v => p.1 v == p.2 v :=
    continuous_pi fun v => by
      have h1 : Continuous fun q : Bool × Bool => (q.1 == q.2) := continuous_of_discreteTopology
      have h2 : Continuous fun p : (Site → Bool) × (Site → Bool) => (p.1 v, p.2 v) :=
        ((continuous_apply v).comp continuous_fst).prodMk ((continuous_apply v).comp continuous_snd)
      exact h1.comp h2
  have hH : Continuous fun p : (Site → Bool) × (Site → Bool) => H p.1 p.2 :=
    ((((hlist z).comp continuous_fst).sub ((hlist z).comp continuous_snd)).mul (hFc.comp hbeq)).mul
      (((hlist w).comp continuous_fst).sub ((hlist w).comp continuous_snd))
  have hpair : Continuous fun σ : Fin 2 → Site → Bool => (σ 0, σ 1) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  have hH2 : Continuous fun σ : Fin 2 → Site → Bool => H (σ 0) (σ 1) := hH.comp hpair
  refine ge_of_tendsto (tendsto_boxPair hin hH2) ?_
  obtain ⟨N₁, h1⟩ := exists_cube z
  obtain ⟨N₂, h2⟩ := exists_cube w
  filter_upwards [eventually_ge_atTop N₁, eventually_ge_atTop N₂] with n hn1 hn2
  have hint : Integrable (fun p : (Site → Bool) × (Site → Bool) => H p.1 p.2)
      ((boxLaw criticalCoupling (cube n) 0 : Measure (Site → Bool)).prod
        (boxLaw criticalCoupling (cube n) 0 : Measure (Site → Bool))) :=
    integrableOn_univ.mp (hH.continuousOn.integrableOn_compact isCompact_univ)
  rw [integral_pi_two _ hint]
  simp only [← boxExpect_eq_integral]
  exact boxExpect_overlap_nonneg criticalCoupling_nonneg (cube n) z w (h1 n hn1) (h2 n hn2) hF

/-- The product of the smears of nonnegative tests as a sum over lists of sites. -/
theorem prod_blockField_eq {R : ℝ} (hR : 1 ≤ R) {k : ℕ} (f : Fin k → OffTest) (τ : Site → Bool) :
    ∏ i, blockField (criticalScale R) R τ (f i).1
      = ∑ z ∈ Fintype.piFinset fun i => testSites (f i).1 R,
          (∏ i, (criticalScale R)⁻¹ * (f i).1 (scaled R (z i))) * ∏ i, spin (τ (z i)) := by
  simp only [fun i => blockField_eq_sum (criticalScale R) hR τ (f i).2.1 subset_rfl,
    Finset.prod_univ_sum, Finset.prod_mul_distrib]

/-- **Lattice positivity** for products of nonnegative smears and nonnegative functions of overlaps. -/
theorem integral_pairState_nonneg (hin : CriticalInputs Δ) {R : ℝ} (hR : 1 ≤ R) {m k l : ℕ}
    (φ : Fin m → OffTest) {Θ : (Fin m → ℝ) → ℝ} (f : Fin k → OffTest) (g : Fin l → OffTest)
    (hΘ : Continuous Θ) (hΘ0 : ∀ y, 0 ≤ Θ y) (hf : ∀ i x, 0 ≤ (f i).1 x) (hg : ∀ i x, 0 ≤ (g i).1 x) :
    0 ≤ ∫ σ, (∏ i, blockPair R σ 0 (f i).1 - ∏ i, blockPair R σ 1 (f i).1)
        * Θ (fun j => radial_latticeOverlap R (φ j).1 σ)
        * (∏ i, blockPair R σ 0 (g i).1 - ∏ i, blockPair R σ 1 (g i).1) ∂pairState := by
  have hs : 0 < criticalScale R := blockScale_pos criticalCoupling_nonneg hR
  let F : (Site → Bool) → ℝ := fun ω => Θ fun j => ∑ z ∈ testSites (φ j).1 R,
    R ^ 3 / criticalScale R ^ 2 * (φ j).1 (scaled R z) * spin (ω z)
  have hFc : Continuous F := hΘ.comp (continuous_pi fun j => continuous_finsetSum _ fun z _ =>
    continuous_const.mul (continuous_spin_apply z))
  have hFval : ∀ σ : Fin 2 → Site → Bool, Θ (fun j => radial_latticeOverlap R (φ j).1 σ)
      = F fun v => σ 0 v == σ 1 v := fun σ => by
    simp only [F, radial_latticeOverlap, spin_mul_spin]
  -- the coefficients
  let A : ∀ {n : ℕ}, (Fin n → OffTest) → (Fin n → Site) → ℝ := fun h z =>
    ∏ i, (criticalScale R)⁻¹ * (h i).1 (scaled R (z i))
  have hA : ∀ {n : ℕ} (h : Fin n → OffTest), (∀ i x, 0 ≤ (h i).1 x) → ∀ z, 0 ≤ A h z :=
    fun h hh z => Finset.prod_nonneg fun i _ => mul_nonneg (inv_pos.mpr hs).le (hh i _)
  have hdiff : ∀ {n : ℕ} (h : Fin n → OffTest) (σ : Fin 2 → Site → Bool),
      ∏ i, blockPair R σ 0 (h i).1 - ∏ i, blockPair R σ 1 (h i).1
        = ∑ z ∈ Fintype.piFinset fun i => testSites (h i).1 R,
            A h z * (∏ i, spin (σ 0 (z i)) - ∏ i, spin (σ 1 (z i))) := fun h σ => by
    simp only [blockPair, prod_blockField_eq hR, mul_sub, Finset.sum_sub_distrib, A]
  have hexp : ∀ σ : Fin 2 → Site → Bool,
      (∏ i, blockPair R σ 0 (f i).1 - ∏ i, blockPair R σ 1 (f i).1)
        * Θ (fun j => radial_latticeOverlap R (φ j).1 σ)
        * (∏ i, blockPair R σ 0 (g i).1 - ∏ i, blockPair R σ 1 (g i).1)
      = ∑ z ∈ Fintype.piFinset fun i => testSites (f i).1 R,
          ∑ w ∈ Fintype.piFinset fun i => testSites (g i).1 R, A f z * A g w
            * ((∏ i, spin (σ 0 (z i)) - ∏ i, spin (σ 1 (z i))) * F (fun v => σ 0 v == σ 1 v)
              * (∏ i, spin (σ 0 (w i)) - ∏ i, spin (σ 1 (w i)))) := fun σ => by
    rw [hdiff f, hdiff g, hFval, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hlist : ∀ {n : ℕ} (x : Fin n → Site) (i : Fin 2),
      Continuous fun σ : Fin 2 → Site → Bool => ∏ a, spin (σ i (x a)) :=
    fun x i => continuous_finsetProd _ fun a _ => continuous_pair_spin i (x a)
  have hFσ : Continuous fun σ : Fin 2 → Site → Bool => F fun v => σ 0 v == σ 1 v := by
    simp only [← hFval]
    exact hΘ.comp (continuous_pi fun j => continuous_latticeOverlap R _)
  have hterm : ∀ (z : Fin k → Site) (w : Fin l → Site), Continuous fun σ : Fin 2 → Site → Bool =>
      A f z * A g w * ((∏ i, spin (σ 0 (z i)) - ∏ i, spin (σ 1 (z i))) * F (fun v => σ 0 v == σ 1 v)
        * (∏ i, spin (σ 0 (w i)) - ∏ i, spin (σ 1 (w i)))) := fun z w =>
    continuous_const.mul ((((hlist z 0).sub (hlist z 1)).mul hFσ).mul ((hlist w 0).sub (hlist w 1)))
  simp only [hexp]
  rw [integral_finsetSum _ fun z _ => integrable_pairState
    (continuous_finsetSum _ fun w _ => hterm z w)]
  refine Finset.sum_nonneg fun z _ => ?_
  rw [integral_finsetSum _ fun w _ => integrable_pairState (hterm z w)]
  refine Finset.sum_nonneg fun w _ => ?_
  rw [integral_const_mul]
  exact mul_nonneg (mul_nonneg (hA f hf z) (hA g hg w))
    (integral_pairState_spin_nonneg hin z w (fun ω => hΘ0 _) hFc)

end IsingMag
