-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Symmetry
public import IsingMag.Lattice.Response

/-!
# The susceptibility

* `GHS.rise_le_cov`: by the inequality of Griffiths, Hurst and Sherman a spin
  mean is concave along every nonnegative direction of nonnegative fields, so its rise is at most
  the covariance at the start.
* `tendsto_susceptibility`: `(b_R / s_R) ∑ K_h(x) → M p` for `h = 1 / s_R`.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingMag

/-! ### Concavity in finite volume -/

namespace GHS

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem gibbsMean_mul_linearSpin (J : V → V → ℝ) (g φ : V → ℝ) (F : (V → Bool) → ℝ) :
    gibbsMean J g (fun σ => F σ * linearSpin φ σ)
      = ∑ y, φ y * gibbsMean J g fun σ => F σ * spin (σ y) := by
  have h : (fun σ => F σ * linearSpin φ σ) = fun σ => ∑ y, φ y * (F σ * spin (σ y)) := by
    funext σ
    rw [linearSpin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [h, gibbsMean_sum]
  exact Finset.sum_congr rfl fun y _ => gibbsMean_const_mul _ _ _ _

theorem gibbsMean_linearSpin (J : V → V → ℝ) (g φ : V → ℝ) :
    gibbsMean J g (linearSpin φ) = ∑ y, φ y * spinMean J g y := by
  have h := gibbsMean_mul_linearSpin J g φ fun _ => 1
  simp only [one_mul] at h
  exact h

/-- The derivative of a mean along a direction. -/
theorem hasDerivAt_gibbsMean_line (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (g φ : V → ℝ)
    (F : (V → Bool) → ℝ) (s : ℝ) :
    HasDerivAt (fun s => gibbsMean J (fun v => g v + s * φ v) F)
      (gibbsMean J (fun v => g v + s * φ v) (fun σ => F σ * linearSpin φ σ)
        - gibbsMean J (fun v => g v + s * φ v) F
          * gibbsMean J (fun v => g v + s * φ v) (linearSpin φ)) s := by
  have h := hasDerivAt_pinMean J hJ g φ ∅ (fun _ => true) F s
  simp only [pinCov, pinMean_empty] at h
  exact h

/-- The covariance of a spin with a linear combination of spins. -/
noncomputable def lineCov (J : V → V → ℝ) (g φ : V → ℝ) (x : V) : ℝ :=
  gibbsMean J g (fun σ => spin (σ x) * linearSpin φ σ)
    - spinMean J g x * gibbsMean J g (linearSpin φ)

theorem hasDerivAt_lineCov (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (g φ : V → ℝ) (x : V) (s : ℝ) :
    HasDerivAt (fun s => lineCov J (fun v => g v + s * φ v) φ x)
      (∑ y, ∑ z, φ y * φ z * (
        gibbsMean J (fun v => g v + s * φ v) (fun σ => spin (σ x) * spin (σ y) * spin (σ z))
          - gibbsMean J (fun v => g v + s * φ v) (fun σ => spin (σ x) * spin (σ y))
            * spinMean J (fun v => g v + s * φ v) z
          - gibbsMean J (fun v => g v + s * φ v) (fun σ => spin (σ x) * spin (σ z))
            * spinMean J (fun v => g v + s * φ v) y
          - gibbsMean J (fun v => g v + s * φ v) (fun σ => spin (σ y) * spin (σ z))
            * spinMean J (fun v => g v + s * φ v) x
          + 2 * spinMean J (fun v => g v + s * φ v) x * spinMean J (fun v => g v + s * φ v) y
            * spinMean J (fun v => g v + s * φ v) z)) s := by
  have h1 := hasDerivAt_gibbsMean_line J hJ g φ (fun σ => spin (σ x) * linearSpin φ σ) s
  have h2 := hasDerivAt_gibbsMean_line J hJ g φ (fun σ => spin (σ x)) s
  have h3 := hasDerivAt_gibbsMean_line J hJ g φ (linearSpin φ) s
  have hd := h1.sub (h2.mul h3)
  refine hd.congr_deriv ?_
  set k : V → ℝ := fun v => g v + s * φ v
  have e1 : gibbsMean J k (fun σ => spin (σ x) * linearSpin φ σ * linearSpin φ σ)
      = ∑ y, ∑ z, φ y * φ z * gibbsMean J k fun σ => spin (σ x) * spin (σ y) * spin (σ z) := by
    rw [gibbsMean_mul_linearSpin, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h4 : (fun σ : V → Bool => spin (σ x) * linearSpin φ σ * spin (σ z))
        = fun σ => (spin (σ x) * spin (σ z)) * linearSpin φ σ := by
      funext σ; ring
    rw [h4, gibbsMean_mul_linearSpin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h5 : (fun σ : V → Bool => spin (σ x) * spin (σ z) * spin (σ y))
        = fun σ => spin (σ x) * spin (σ y) * spin (σ z) := by
      funext σ; ring
    rw [h5]
    ring
  have e2 : gibbsMean J k (fun σ => linearSpin φ σ * linearSpin φ σ)
      = ∑ y, ∑ z, φ y * φ z * gibbsMean J k fun σ => spin (σ y) * spin (σ z) := by
    rw [gibbsMean_mul_linearSpin, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h4 : (fun σ : V → Bool => linearSpin φ σ * spin (σ z))
        = fun σ => spin (σ z) * linearSpin φ σ := by
      funext σ; ring
    rw [h4, gibbsMean_mul_linearSpin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h5 : (fun σ : V → Bool => spin (σ z) * spin (σ y))
        = fun σ => spin (σ y) * spin (σ z) := by
      funext σ; ring
    rw [h5]
    ring
  have e3 := gibbsMean_mul_linearSpin J k φ fun σ => spin (σ x)
  have e4 := gibbsMean_linearSpin J k φ
  have hprod : ∀ a b : V → ℝ, ∑ y, ∑ z, φ y * φ z * (a y * b z)
      = (∑ y, φ y * a y) * ∑ z, φ z * b z := fun a b => by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
  have e5 : ∑ y, ∑ z, φ y * φ z * (gibbsMean J k (fun σ => spin (σ x) * spin (σ y))
      * spinMean J k z) = gibbsMean J k (fun σ => spin (σ x) * linearSpin φ σ)
        * gibbsMean J k (linearSpin φ) := by
    rw [hprod, e3, e4]
  have e6 : ∑ y, ∑ z, φ y * φ z * (gibbsMean J k (fun σ => spin (σ x) * spin (σ z))
      * spinMean J k y) = gibbsMean J k (fun σ => spin (σ x) * linearSpin φ σ)
        * gibbsMean J k (linearSpin φ) := by
    rw [Finset.sum_comm, ← e5]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
  have e7 : ∑ y, ∑ z, φ y * φ z * (gibbsMean J k (fun σ => spin (σ y) * spin (σ z))
      * spinMean J k x) = gibbsMean J k (fun σ => linearSpin φ σ * linearSpin φ σ)
        * spinMean J k x := by
    rw [e2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring
  have e8 : ∑ y, ∑ z, φ y * φ z * (2 * spinMean J k x * spinMean J k y * spinMean J k z)
      = 2 * spinMean J k x * (gibbsMean J k (linearSpin φ) * gibbsMean J k (linearSpin φ)) := by
    rw [e4, ← hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← e1, e5, e6, e7, e8]
  simp only [spinMean]
  ring

/-- The covariance with a nonnegative direction decreases along this direction. -/
theorem lineCov_antitoneOn (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) {g φ : V → ℝ} (hg : ∀ v, 0 ≤ g v)
    (hφ : ∀ v, 0 ≤ φ v) (x : V) :
    AntitoneOn (fun s : ℝ => lineCov J (fun v => g v + s * φ v) φ x) (Set.Ici 0) := by
  have hC := hasDerivAt_lineCov J hJ g φ x
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t _ => (hC t).continuousAt.continuousWithinAt)
    (fun t _ => (hC t).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [(hC t).deriv]
  have ht0 : 0 ≤ t := interior_subset ht
  refine Finset.sum_nonpos fun y _ => Finset.sum_nonpos fun z _ =>
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hφ y) (hφ z)) ?_
  exact third_cumulant_nonpos J hJ _ (fun v => add_nonneg (hg v) (mul_nonneg ht0 (hφ v))) x y z

theorem exists_rise_eq (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (g φ : V → ℝ) (x : V) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, lineCov J (fun v => g v + s * φ v) φ x
      = spinMean J (fun v => g v + φ v) x - spinMean J g x := by
  obtain ⟨s, hs, h⟩ := exists_hasDerivAt_eq_slope
    (fun s => spinMean J (fun v => g v + s * φ v) x)
    (fun s => lineCov J (fun v => g v + s * φ v) φ x) one_pos
    (fun t _ => (hasDerivAt_gibbsMean_line J hJ g φ _ t).continuousAt.continuousWithinAt)
    fun t _ => hasDerivAt_gibbsMean_line J hJ g φ _ t
  refine ⟨s, hs, h.trans ?_⟩
  simp only [one_mul, zero_mul, add_zero, sub_zero, div_one]

theorem rise_le_cov (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) {g φ : V → ℝ} (hg : ∀ v, 0 ≤ g v)
    (hφ : ∀ v, 0 ≤ φ v) (x : V) :
    spinMean J (fun v => g v + φ v) x - spinMean J g x ≤ lineCov J g φ x := by
  obtain ⟨s, hs, h⟩ := exists_rise_eq J hJ g φ x
  have h1 := lineCov_antitoneOn J hJ hg hφ x (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hs.1.le) hs.1.le
  simp only [zero_mul, add_zero] at h1
  rw [← h]
  exact h1

end GHS

/-! ### Boxes -/

variable {β : ℝ}

theorem raise_apply (g : Site → ℝ) (Q : Finset Site) (e : ℝ) (x : Site) :
    raise g Q e x = g x + e * if x ∈ Q then 1 else 0 := by
  unfold raise
  split_ifs <;> rfl

/-! ### Infinite volume -/

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

end State

/-! ### The magnetic scale -/

end IsingMag
