-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PointConvergence
public import IsingMag.Lattice.PointSteps
public import IsingMag.Lattice.ShiftBound
public import IsingMag.Lattice.LimitLaw

/-!
# The scaled moments converge at single points

The scaled moments of the critical model in the field `t / s_R` satisfy the two hypotheses of
`exists_limit_near`:

* `moment_shift`: near a tuple of distinct points that a plane splits, a shift of the group beyond
  the plane by `m` steps changes the scaled moment by at most a constant times `m / R`.  This is the
  bound for the reflected form with a plane inside the gap.  Its norms are moments of doubled lists,
  whose sites have distances of order `R`, so the uniform moment bound applies.
* `moment_average`: the averages against Schwartz functions are the joint moments of `X_R`, which
  converge.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ β : ℝ} {k : ℕ}

/-! ### The directions of the shifts -/

/-- The sum of the coordinates in `D`. -/
def height (D : Finset (Fin 3)) (z : Site) : ℤ := ∑ c ∈ D, z c

theorem height_sub (D : Finset (Fin 3)) (u w : Site) : height D (u - w) = height D u - height D w := by
  simp [height, Finset.sum_sub_distrib]

theorem abs_height_le {D : Finset (Fin 3)} (hD : D.card ≤ 2) (z : Site) :
    |(height D z : ℝ)| ≤ 2 * ‖z‖ := by
  have h1 : |(height D z : ℝ)| ≤ ∑ c ∈ D, |(z c : ℝ)| := by
    rw [height]
    push_cast
    exact Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ c ∈ D, |(z c : ℝ)| ≤ ∑ _c ∈ D, ‖z‖ := Finset.sum_le_sum fun c _ => by
    rw [← Int.norm_eq_abs]
    exact norm_le_pi_norm z c
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have h3 : (D.card : ℝ) ≤ 2 := by exact_mod_cast hD
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg z)))

/-- A reflection `θ` and a translation `v` that belong to the direction with the coordinates `D`. -/
structure IsDirection (β : ℝ) (D : Finset (Fin 3)) (θ : Site → Site) (v : Site) : Prop where
  shift : ∀ h, IsShiftReflection β h θ v {z | 0 ≤ height D z}
  height_reflect : ∀ z, height D (θ z) = -height D z
  norm_le : ∀ u w, ‖θ u - θ w‖ ≤ ‖u - w‖
  step : ∀ c, v c = if c ∈ D then 1 else 0

theorem IsDirection.le_norm {D : Finset (Fin 3)} {θ : Site → Site} {v : Site}
    (hθ : IsDirection β D θ v) (u w : Site) : ‖u - w‖ ≤ ‖θ u - θ w‖ := by
  have h := hθ.norm_le (θ u) (θ w)
  rwa [(hθ.shift 0).involutive u, (hθ.shift 0).involutive w] at h

theorem exists_direction (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    {D : Finset (Fin 3)} (hne : D.Nonempty) (hD : D.card ≤ 2) :
    ∃ θ v, IsDirection β D θ v := by
  have hcases : D.card = 1 ∨ D.card = 2 := by
    have := hne.card_pos
    omega
  rcases hcases with h | h
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp h
    have hheight : ∀ z, height {c} z = z c := fun z => Finset.sum_singleton _ _
    refine ⟨coordReflect c, Pi.single c 1, fun h => ?_, fun z => ?_, fun u w => ?_, fun d => ?_⟩
    · simp only [hheight]
      exact isShiftReflection_coord hβ hplus h c
    · simp [hheight, coordReflect]
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun d => ?_
      refine le_trans (le_of_eq ?_) (norm_le_pi_norm (u - w) d)
      by_cases hd : d = c
      · simp only [Pi.sub_apply, coordReflect, hd, if_true]
        rw [neg_sub_neg, norm_sub_rev]
      · simp only [Pi.sub_apply, coordReflect, hd, if_false]
    · by_cases hd : d = c
      · subst hd; simp
      · simp [hd]
  · obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp h
    have hheight : ∀ z, height {c, d} z = z c + z d := fun z => Finset.sum_pair hcd
    refine ⟨swapNegReflect c d, Pi.single c 1 + Pi.single d 1, fun h => ?_, fun z => ?_,
      fun u w => ?_, fun e => ?_⟩
    · simp only [hheight]
      exact isShiftReflection_add hβ hplus h hcd
    · simp only [hheight, swapNegReflect, if_true, hcd.symm, if_false]
      ring
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun e => ?_
      refine le_trans (le_of_eq ?_) (norm_le_pi_norm (u - w) (Equiv.swap c d e))
      have h1 := abs_swapNegReflect_sub hcd u w e
      rw [Int.norm_eq_abs, Int.norm_eq_abs, Pi.sub_apply, Pi.sub_apply]
      exact_mod_cast h1
    · by_cases h1 : e = c
      · subst h1
        simp [hcd]
      · by_cases h2 : e = d
        · subst h2
          simp [hcd]
        · simp [h1, h2]

/-! ### The moment of a doubled list -/

theorem bScale_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ bScale criticalScale R :=
  div_nonneg (by positivity) (Real.sqrt_nonneg _)

/-! ### The shift bound -/

theorem dependsOn_prod_spin (I : Finset (Fin k)) (u : Fin k → Site) {A : Set Site}
    (h : ∀ i ∈ I, u i ∈ A) : DependsOn (fun σ : Site → Bool => ∏ i ∈ I, spin (σ (u i))) A :=
  fun σ τ hστ => Finset.prod_congr rfl fun i hi => by rw [hστ (u i) (h i hi)]

/-- A finite family of positive numbers has a positive lower bound. -/
theorem exists_pos_le {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ c, 0 < c ∧ ∀ i, c ≤ f i := by
  have h : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i, c ≤ f i := eventually_all.mpr fun i =>
    eventually_nhdsWithin_of_eventually_nhds ((eventually_lt_nhds (hf i)).mono fun _ h => h.le)
  obtain ⟨c, hc, hc0⟩ := (h.and eventually_mem_nhdsWithin).exists
  exact ⟨c, hc0, hc⟩

/-! ### The averages -/

/-- The joint moments of convergent sums of spins under any law. -/
theorem integral_prod_spinSum_law (μ : Measure (Site → Bool)) [IsProbabilityMeasure μ]
    {c : Fin k → Site → ℝ} (hc : ∀ i, Summable (c i)) :
    ∫ σ, ∏ i, spinSum (c i) σ ∂μ
      = ∑' z : Fin k → Site, (∏ i, c i (z i)) * ∫ σ, ∏ i, spin (σ (z i)) ∂μ := by
  have h1 : Tendsto (fun n => ∫ σ, ∏ i, linearSum (cube n) (c i) σ ∂μ) atTop
      (𝓝 (∫ σ, ∏ i, spinSum (c i) σ ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ∏ i, ∑' z, |c i z|)
      (fun n => (continuous_finsetProd _ fun i _ =>
        continuous_linearSum _ (c i)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun σ => ?_)
      (Eventually.of_forall fun σ => tendsto_finsetProd _ fun i _ =>
        tendsto_linearSum_cube (hc i) σ)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => abs_linearSum_le _ (hc i) σ
  have hone : ∀ z : Fin k → Site, |∫ σ, ∏ i, spin (σ (z i)) ∂μ| ≤ 1 := fun z => by
    have h2 := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
      (f := fun σ : Site → Bool => ∏ i, spin (σ (z i))) (Eventually.of_forall fun σ => by
        rw [Real.norm_eq_abs, Finset.abs_prod]
        simp [abs_spin])
    simpa using h2
  have hsum : Summable fun z : Fin k → Site =>
      (∏ i, c i (z i)) * ∫ σ, ∏ i, spin (σ (z i)) ∂μ := by
    refine Summable.of_norm_bounded (summable_prod_abs hc) fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => abs_nonneg _) (hone z)
  refine tendsto_nhds_unique h1 ((hsum.hasSum.comp (tendsto_piCube k)).congr fun n => ?_)
  have h2 : ∀ σ, ∏ i, linearSum (cube n) (c i) σ
      = ∑ z ∈ Fintype.piFinset fun _ : Fin k => cube n,
          (∏ i, c i (z i)) * ∏ i, spin (σ (z i)) := fun σ => by
    simp only [linearSum, Finset.prod_univ_sum, Finset.prod_mul_distrib]
  have hint : ∀ z : Fin k → Site,
      Integrable (fun σ : Site → Bool => (∏ i, c i (z i)) * ∏ i, spin (σ (z i))) μ := fun z =>
    integrable_of_continuous (continuous_const.mul
      (continuous_finsetProd _ fun i _ => continuous_spin_apply (z i))) _
  simp only [h2]
  rw [integral_finsetSum _ fun z _ => hint z]
  exact Finset.sum_congr rfl fun z _ => (integral_const_mul _ _).symm

/-- The joint moments of `X_R` are averages of the scaled moments. -/
theorem integral_magneticLaw_prod {R : ℝ} (hR : 1 ≤ R) (t : ℝ) (f : Fin k → 𝓢(Space, ℝ)) :
    ∫ ω : TemperedField, ∏ i, ω (f i) ∂(magneticLaw R t : Measure TemperedField)
      = (∑' z : Fin k → Site, (∏ i, f i (scaled R (z i))) * scaledMoment R t z Finset.univ)
        / R ^ (3 * k) := by
  have hR0 : 0 < R := by linarith
  have hs : 0 < criticalScale R := blockScale_pos criticalCoupling_nonneg hR
  rw [integral_magneticLaw hR t (continuous_finsetProd _ fun i _ =>
    continuous_field_apply (f i)).aestronglyMeasurable]
  simp only [blockField_apply hR]
  rw [integral_prod_spinSum_law _ fun i => summable_smearCoef hR (test_schwartz (f i)),
    ← tsum_div_const]
  refine tsum_congr fun z => ?_
  have h1 : ∏ i, smearCoef criticalCoupling R (f i) (z i)
      = (criticalScale R)⁻¹ ^ k * ∏ i, f i (scaled R (z i)) := by
    simp only [smearCoef, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rfl
  have h2 : scaledMoment R t z Finset.univ = (R ^ 3 / criticalScale R) ^ k
      * ∫ σ, ∏ i, spin (σ (z i)) ∂(scaleState R t) := by
    rw [scaledMoment, Finset.card_univ, Fintype.card_fin]
    rfl
  rw [h1, h2, div_pow, inv_pow, pow_mul]
  field_simp

theorem moment_average (hin : CriticalInputs Δ) (t : ℝ) (f : Fin k → 𝓢(Space, ℝ)) :
    ∃ L : ℝ, Tendsto (fun R : ℝ => (∑' z : Fin k → Site,
      (∏ i, f i (scaled R (z i))) * scaledMoment R t z Finset.univ) / R ^ (3 * k)) atTop (𝓝 L) :=
  ⟨_, ((moment_convergence hin t k f).2 (fun _ => t) tendsto_const_nhds).congr'
    ((eventually_ge_atTop 1).mono fun _ hR => integral_magneticLaw_prod hR t f)⟩

/-! ### Convergence at single points -/

end IsingMag
