-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.LawLimit
public import IsingMag.Lattice.Symmetry

/-!
# The covariance of two smears as a sum over one lattice vector

* `covar_spinSum`: for summable coefficients `d`, `e` the covariance of `∑ d_x σ_x` and `∑ e_x σ_x`
  in a constant field is `∑_w K_h(w) ∑_x d_x e_{x + w}`.
* `latticeOverlap R f g v = R⁻³ ∑_x f(x / R) g(x / R + v)`.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped SchwartzMap

namespace IsingMag

/-- The mean of an absolutely convergent combination of bounded functions of the spins. -/
theorem integral_tsum_mul {ι : Type*} [Countable ι] (μ : Measure (Site → Bool))
    [IsProbabilityMeasure μ] {a : ι → ℝ} (ha : Summable a) {X : ι → (Site → Bool) → ℝ}
    (hX : ∀ i, Continuous (X i)) (hb : ∀ i σ, |X i σ| ≤ 1) :
    ∫ σ, ∑' i, a i * X i σ ∂μ = ∑' i, a i * ∫ σ, X i σ ∂μ := by
  have hint : ∀ i, Integrable (fun σ => a i * X i σ) μ := fun i =>
    integrable_of_continuous (continuous_const.mul (hX i)) μ
  have hle : ∀ i, ∫ σ, ‖a i * X i σ‖ ∂μ ≤ |a i| := fun i => by
    have h1 : ∫ σ, ‖a i * X i σ‖ ∂μ ≤ ∫ _σ, |a i| ∂μ := by
      refine integral_mono (hint i).norm (integrable_const _) fun σ => ?_
      change ‖a i * X i σ‖ ≤ |a i|
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hb i σ)
    rwa [integral_const, probReal_univ, one_smul] at h1
  have hsum : Summable fun i => ∫ σ, ‖a i * X i σ‖ ∂μ :=
    Summable.of_nonneg_of_le (fun i => integral_nonneg fun σ => norm_nonneg _) hle ha.abs
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  exact tsum_congr fun i => integral_const_mul _ _

section State

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

theorem stateExpect_spinSum (h : ℝ) {d : Site → ℝ} (hd : Summable d) :
    stateExpect β (constField h) (spinSum d) = (∑' x, d x) * magnetization β h := by
  have h1 := integral_tsum_mul (fieldState β (constField h) : Measure (Site → Bool)) hd
    (X := fun x σ => spin (σ x)) continuous_spin_apply fun x σ => (abs_spin _).le
  refine h1.trans ?_
  rw [← tsum_mul_right]
  exact tsum_congr fun x => congrArg (d x * ·) (stateExpect_spin hβ hplus h x)

/-- The covariance of two infinite combinations of spins, as a double sum. -/
theorem covar_spinSum_pair (h : ℝ) {d e : Site → ℝ} (hd : Summable d) (he : Summable e) :
    covar β (constField h) (spinSum d) (spinSum e)
      = ∑' p : Site × Site, d p.1 * e p.2 * pairCov β h (p.2 - p.1) := by
  have hde : Summable fun p : Site × Site => d p.1 * e p.2 :=
    summable_mul_of_summable_norm hd.norm he.norm
  have hprod : ∀ σ, spinSum d σ * spinSum e σ
      = ∑' p : Site × Site, d p.1 * e p.2 * (spin (σ p.1) * spin (σ p.2)) := fun σ => by
    rw [spinSum, spinSum, tsum_mul_tsum_of_summable_norm (summable_mul_spin hd σ).norm
      (summable_mul_spin he σ).norm]
    exact tsum_congr fun p => by ring
  have h1 : stateExpect β (constField h) (fun σ => spinSum d σ * spinSum e σ)
      = ∑' p : Site × Site, d p.1 * e p.2
        * stateExpect β (constField h) fun σ => spin (σ p.1) * spin (σ p.2) := by
    simp only [stateExpect, hprod]
    exact integral_tsum_mul (fieldState β (constField h) : Measure (Site → Bool)) hde
      (X := fun (p : Site × Site) σ => spin (σ p.1) * spin (σ p.2))
      (fun p => (continuous_spin_apply _).mul (continuous_spin_apply _))
      fun p σ => by rw [abs_mul, abs_spin, abs_spin, one_mul]
  have hbound : ∀ p : Site × Site,
      |stateExpect β (constField h) fun σ => spin (σ p.1) * spin (σ p.2)| ≤ 1 := fun p => by
    have h2 := norm_integral_le_of_norm_le_const
      (μ := (fieldState β (constField h) : Measure (Site → Bool)))
      (f := fun σ => spin (σ p.1) * spin (σ p.2)) (C := 1)
      (Eventually.of_forall fun σ => by
        rw [Real.norm_eq_abs, abs_mul, abs_spin, abs_spin, one_mul])
    rwa [probReal_univ, mul_one] at h2
  have hsum1 : Summable fun p : Site × Site => d p.1 * e p.2
      * stateExpect β (constField h) fun σ => spin (σ p.1) * spin (σ p.2) := by
    refine Summable.of_norm_bounded hde.norm fun p => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hbound p)
  rw [covar_eq β _ (continuous_spinSum hd) (continuous_spinSum he), h1,
    stateExpect_spinSum hβ hplus h hd, stateExpect_spinSum hβ hplus h he]
  have h3 : (∑' x, d x) * magnetization β h * ((∑' x, e x) * magnetization β h)
      = ∑' p : Site × Site, d p.1 * e p.2 * magnetization β h ^ 2 := by
    rw [tsum_mul_right, ← tsum_mul_tsum_of_summable_norm hd.norm he.norm]
    ring
  rw [h3, ← hsum1.tsum_sub (hde.mul_right _)]
  refine tsum_congr fun p => ?_
  rw [← covar_eq_pairCov hβ hplus h p.1 p.2, covar_eq β _ (continuous_spin_apply _)
    (continuous_spin_apply _), stateExpect_spin hβ hplus, stateExpect_spin hβ hplus]
  ring

theorem abs_pairCov_le (h : ℝ) (x : Site) : |pairCov β h x| ≤ 1 := by
  rw [abs_of_nonneg (pairCov_nonneg hβ hplus h x)]
  exact (pairCov_le hβ hplus h x).trans ((le_abs_self _).trans (abs_stateCorr_le_one hβ _))

/-- The covariance of two infinite combinations of spins, ordered by the lattice vector. -/
theorem covar_spinSum (h : ℝ) {d e : Site → ℝ} (hd : Summable d) (he : Summable e) :
    covar β (constField h) (spinSum d) (spinSum e)
      = ∑' w, pairCov β h w * ∑' x, d x * e (x + w) := by
  have hde : Summable fun p : Site × Site => d p.1 * e p.2 :=
    summable_mul_of_summable_norm hd.norm he.norm
  have hsum : Summable fun p : Site × Site => d p.1 * e p.2 * pairCov β h (p.2 - p.1) := by
    refine Summable.of_norm_bounded hde.norm fun p => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_pairCov_le hβ hplus h _)
  let φ : Site × Site ≃ Site × Site :=
    { toFun := fun q => (q.2, q.2 + q.1)
      invFun := fun p => (p.2 - p.1, p.1)
      left_inv := fun q => by simp
      right_inv := fun p => by simp }
  have hφ : ∀ q : Site × Site, d (φ q).1 * e (φ q).2 * pairCov β h ((φ q).2 - (φ q).1)
      = pairCov β h q.1 * (d q.2 * e (q.2 + q.1)) := fun q => by
    change d q.2 * e (q.2 + q.1) * pairCov β h (q.2 + q.1 - q.2) = _
    rw [add_sub_cancel_left, mul_comm]
  have hsum' : Summable fun q : Site × Site => pairCov β h q.1 * (d q.2 * e (q.2 + q.1)) :=
    (φ.summable_iff.mpr hsum).congr hφ
  rw [covar_spinSum_pair hβ hplus h hd he, ← φ.tsum_eq]
  simp only [hφ]
  rw [hsum'.tsum_prod]
  refine tsum_congr fun w => ?_
  change ∑' x, pairCov β h w * (d x * e (x + w)) = _
  exact tsum_mul_left

end State

/-! ### Smears -/

/-- The overlap `R⁻³ ∑_x f(x / R) g(x / R + v)` on the lattice of mesh `1 / R`. -/
noncomputable def latticeOverlap (R : ℝ) (f g : Space → ℝ) (v : Space) : ℝ :=
  (∑' x : Site, f (scaled R x) * g (scaled R x + v)) / R ^ 3

theorem scaled_add (R : ℝ) (x w : Site) : scaled R (x + w) = scaled R x + scaled R w := by
  ext i
  simp only [scaled, Pi.add_apply, PiLp.add_apply]
  push_cast
  ring

end IsingMag
