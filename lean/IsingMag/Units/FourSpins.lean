-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.UnitCovariance
public import IsingMag.Lattice.Reveal
public import IsingMag.Lattice.Exponential

/-!
# Three inequalities for four spins on a finite graph

At zero field with couplings `J ≥ 0` write `⟨·⟩` for the Gibbs mean.
* `unit71_four_le`: `⟨σ_i σ_j σ_k σ_l⟩ ≤ ⟨σ_i σ_j⟩ ⟨σ_k σ_l⟩ + ⟨σ_i σ_k⟩ ⟨σ_j σ_l⟩ + ⟨σ_i σ_l⟩ ⟨σ_j σ_k⟩`.
* `unit71_square_cov_le`: for a linear combination `X` of the spins with arbitrary signs the covariance of
  `X²` with `σ_a σ_b` is at most `2 ⟨X σ_a⟩ ⟨X σ_b⟩`.  This is the second order in `ε` of the comparison of
  covariances in the fields `ε ξ` and `0`.
-/

@[expose] public section

open Filter Topology Finset

namespace IsingMag

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem unit71_four_le {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (i j k l : V) :
    gibbsMean J 0 (fun σ => spin (σ i) * spin (σ j) * (spin (σ k) * spin (σ l)))
      ≤ gibbsMean J 0 (fun σ => spin (σ i) * spin (σ j)) * gibbsMean J 0 (fun σ => spin (σ k) * spin (σ l))
        + gibbsMean J 0 (fun σ => spin (σ i) * spin (σ k)) * gibbsMean J 0 (fun σ => spin (σ j) * spin (σ l))
        + gibbsMean J 0 (fun σ => spin (σ i) * spin (σ l))
          * gibbsMean J 0 (fun σ => spin (σ j) * spin (σ k)) := by
  have h := gibbsMean_spinList_le J hJ (![i, j, k, l] : Fin 4 → V) univ (mem_univ (0 : Fin 4))
  have e0 : (univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  have e1 : ({1, 2, 3} : Finset (Fin 4)).erase 1 = {2, 3} := by decide
  have e2 : ({1, 2, 3} : Finset (Fin 4)).erase 2 = {1, 3} := by decide
  have e3 : ({1, 2, 3} : Finset (Fin 4)).erase 3 = {1, 2} := by decide
  rw [e0, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, e1, e2, e3]
    at h
  have hall : spinList (![i, j, k, l] : Fin 4 → V) univ
      = fun σ => spin (σ i) * spin (σ j) * (spin (σ k) * spin (σ l)) := by
    funext σ
    rw [spinList, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hp : ∀ a b : Fin 4, a ≠ b → spinList (![i, j, k, l] : Fin 4 → V) {a, b}
      = fun σ => spin (σ ((![i, j, k, l] : Fin 4 → V) a)) * spin (σ ((![i, j, k, l] : Fin 4 → V) b)) := by
    intro a b hab
    funext σ
    rw [spinList, Finset.prod_pair hab]
  rw [hall, hp 2 3 (by decide), hp 1 3 (by decide), hp 1 2 (by decide)] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  linarith

/-- A mean in the field `u ξ` as a ratio of means at zero field. -/
theorem unit71_gibbsMean_tilt (J : V → V → ℝ) (ξ : V → ℝ) (u : ℝ) (F : (V → Bool) → ℝ) :
    gibbsMean J (fun v => u * ξ v) F
      = gibbsMean J 0 (fun σ => F σ * Real.exp (u * linearSpin ξ σ))
        / gibbsMean J 0 fun σ => Real.exp (u * linearSpin ξ σ) := by
  have hZ := (partitionFn_pos J (0 : V → ℝ)).ne'
  have h0 : (0 : V → ℝ) = fun _ => 0 := rfl
  unfold gibbsMean
  rw [div_div_div_cancel_right₀ hZ, partitionFn]
  simp only [weight_eq_tilt J ξ u, h0]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by ring

theorem unit71_gibbsMean_flip (J : V → V → ℝ) (F : (V → Bool) → ℝ) :
    gibbsMean J 0 (fun σ => F fun v => !σ v) = gibbsMean J 0 F := by
  have h := gibbsMean_flip J 0 F
  simp only [Pi.zero_apply, neg_zero] at h
  exact h.symm

theorem unit71_linearSpin_flip (ξ : V → ℝ) (σ : V → Bool) :
    linearSpin ξ (fun v => !σ v) = -linearSpin ξ σ := by
  simp only [linearSpin, spin_not, mul_neg, Finset.sum_neg_distrib]

theorem unit71_gibbsMean_add (J : V → V → ℝ) (F G : (V → Bool) → ℝ) :
    gibbsMean J 0 (fun σ => F σ + G σ) = gibbsMean J 0 F + gibbsMean J 0 G := by
  simp only [gibbsMean, mul_add, Finset.sum_add_distrib, add_div]

theorem unit71_gibbsMean_mul (J : V → V → ℝ) (c : ℝ) (F : (V → Bool) → ℝ) :
    gibbsMean J 0 (fun σ => c * F σ) = c * gibbsMean J 0 F := by
  simp only [gibbsMean, mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc]

theorem unit71_even_exp (J : V → V → ℝ) (ξ : V → ℝ) (u : ℝ) {F : (V → Bool) → ℝ}
    (hF : ∀ σ, (F fun v => !σ v) = F σ) :
    gibbsMean J 0 (fun σ => F σ * Real.exp (u * linearSpin ξ σ))
      = gibbsMean J 0 fun σ => F σ * Real.cosh (u * linearSpin ξ σ) := by
  have h := unit71_gibbsMean_flip J fun σ => F σ * Real.exp (u * linearSpin ξ σ)
  simp only [hF, unit71_linearSpin_flip, mul_neg] at h
  have h2 : gibbsMean J 0 (fun σ => F σ * Real.cosh (u * linearSpin ξ σ))
      = (gibbsMean J 0 (fun σ => F σ * Real.exp (u * linearSpin ξ σ))
        + gibbsMean J 0 fun σ => F σ * Real.exp (-(u * linearSpin ξ σ))) / 2 := by
    rw [← unit71_gibbsMean_add, div_eq_inv_mul, ← unit71_gibbsMean_mul]
    congr 1
    funext σ
    rw [Real.cosh_eq]
    ring
  rw [h2, h]
  ring

theorem unit71_odd_exp (J : V → V → ℝ) (ξ : V → ℝ) (u : ℝ) {F : (V → Bool) → ℝ}
    (hF : ∀ σ, (F fun v => !σ v) = -F σ) :
    gibbsMean J 0 (fun σ => F σ * Real.exp (u * linearSpin ξ σ))
      = gibbsMean J 0 fun σ => F σ * Real.sinh (u * linearSpin ξ σ) := by
  have h := unit71_gibbsMean_flip J fun σ => F σ * Real.exp (u * linearSpin ξ σ)
  simp only [hF, unit71_linearSpin_flip, mul_neg] at h
  have h1 : gibbsMean J 0 (fun σ => F σ * Real.exp (-(u * linearSpin ξ σ)))
      = -gibbsMean J 0 fun σ => F σ * Real.exp (u * linearSpin ξ σ) := by
    rw [← h, ← neg_one_mul, ← unit71_gibbsMean_mul]
    congr 1
    funext σ
    ring
  have h2 : gibbsMean J 0 (fun σ => F σ * Real.sinh (u * linearSpin ξ σ))
      = (gibbsMean J 0 (fun σ => F σ * Real.exp (u * linearSpin ξ σ))
        + -1 * gibbsMean J 0 fun σ => F σ * Real.exp (-(u * linearSpin ξ σ))) / 2 := by
    rw [← unit71_gibbsMean_mul, ← unit71_gibbsMean_add, div_eq_inv_mul, ← unit71_gibbsMean_mul]
    congr 1
    funext σ
    rw [Real.sinh_eq]
    ring
  rw [h2, h1]
  ring

theorem unit71_tendsto_sinh (y : ℝ) : Tendsto (fun u : ℝ => Real.sinh (u * y) / u) (𝓝[≠] 0) (𝓝 y) := by
  have h : HasDerivAt (fun u : ℝ => Real.sinh (u * y)) (Real.cosh (0 * y) * (1 * y)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const y).sinh
  have h2 := h.tendsto_slope
  simp only [zero_mul, Real.cosh_zero, one_mul] at h2
  refine h2.congr' ?_
  filter_upwards with u
  rw [slope_def_field]
  simp

theorem unit71_tendsto_cosh (y : ℝ) :
    Tendsto (fun u : ℝ => (Real.cosh (u * y) - 1) / u ^ 2) (𝓝[≠] 0) (𝓝 (y ^ 2 / 2)) := by
  have h := ((unit71_tendsto_sinh (y / 2)).pow 2).const_mul 2
  have e : 2 * (y / 2) ^ 2 = y ^ 2 / 2 := by ring
  rw [e] at h
  refine h.congr fun u => ?_
  have h1 : Real.cosh (u * y) - 1 = 2 * Real.sinh (u * (y / 2)) ^ 2 := by
    have h2 := Real.cosh_two_mul (u * (y / 2))
    have h3 := Real.cosh_sq (u * (y / 2))
    rw [show 2 * (u * (y / 2)) = u * y by ring] at h2
    linarith
  rw [h1, div_pow]
  ring

theorem unit71_tendsto_gibbsMean (J : V → V → ℝ) {ι : Type*} {l : Filter ι} {F : ι → (V → Bool) → ℝ}
    {G : (V → Bool) → ℝ} (h : ∀ σ, Tendsto (fun i => F i σ) l (𝓝 (G σ))) :
    Tendsto (fun i => gibbsMean J 0 (F i)) l (𝓝 (gibbsMean J 0 G)) :=
  (tendsto_finset_sum _ fun σ _ => (h σ).const_mul _).div_const _

end Finite

/-- The covariance of `X²` with a pair of spins, for a linear combination `X` of the spins. -/
theorem unit71_square_cov_le {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ}
    (hJ : ∀ u v, 0 ≤ J u v) (hsymm : ∀ u v, J u v = J v u) (hdiag : ∀ v, J v v = 0) (ξ : V → ℝ) (a b : V) :
    gibbsMean J 0 (fun σ => spin (σ a) * spin (σ b) * linearSpin ξ σ ^ 2)
        - gibbsMean J 0 (fun σ => spin (σ a) * spin (σ b)) * gibbsMean J 0 (fun σ => linearSpin ξ σ ^ 2)
      ≤ 2 * (gibbsMean J 0 (fun σ => spin (σ a) * linearSpin ξ σ)
          * gibbsMean J 0 fun σ => spin (σ b) * linearSpin ξ σ) := by
  set X := linearSpin ξ with hX
  set G := gibbsMean J 0 (fun σ => spin (σ a) * spin (σ b)) with hG
  have hone : ∀ u : ℝ, gibbsMean J 0 (fun σ => Real.exp (u * X σ))
      = gibbsMean J 0 fun σ => Real.cosh (u * X σ) := fun u => by
    have h := unit71_even_exp J ξ u (F := fun _ => 1) fun _ => rfl
    simpa only [one_mul] using h
  have hpair : ∀ σ : V → Bool, spin (!σ a) * spin (!σ b) = spin (σ a) * spin (σ b) := fun σ => by
    rw [spin_not, spin_not]; ring
  -- the comparison of the covariances, multiplied out
  have hmain : ∀ u : ℝ, gibbsMean J 0 (fun σ => Real.cosh (u * X σ))
        * (gibbsMean J 0 (fun σ => spin (σ a) * spin (σ b) * (Real.cosh (u * X σ) - 1))
          - G * gibbsMean J 0 (fun σ => Real.cosh (u * X σ) - 1))
      ≤ gibbsMean J 0 (fun σ => spin (σ a) * Real.sinh (u * X σ))
          * gibbsMean J 0 fun σ => spin (σ b) * Real.sinh (u * X σ) := fun u => by
    have h := spin_cov_le J hsymm hdiag hJ (fun v => u * ξ v) a b
    simp only [spinMean, unit71_gibbsMean_tilt] at h
    rw [unit71_even_exp J ξ u (F := fun σ => spin (σ a) * spin (σ b)) hpair,
      unit71_odd_exp J ξ u (F := fun σ => spin (σ a)) (fun σ => spin_not _),
      unit71_odd_exp J ξ u (F := fun σ => spin (σ b)) (fun σ => spin_not _)] at h
    change _ / gibbsMean J 0 (fun σ => Real.exp (u * X σ))
      - _ / gibbsMean J 0 (fun σ => Real.exp (u * X σ))
        * (_ / gibbsMean J 0 (fun σ => Real.exp (u * X σ))) ≤ G at h
    rw [hone u] at h
    have hcpos : 0 < gibbsMean J 0 (fun σ => Real.cosh (u * X σ)) :=
      div_pos (Finset.sum_pos (fun σ _ => mul_pos (weight_pos _ _ σ) (Real.cosh_pos _))
        Finset.univ_nonempty) (partitionFn_pos _ _)
    have h1 : gibbsMean J 0 (fun σ => spin (σ a) * spin (σ b) * (Real.cosh (u * X σ) - 1))
        = gibbsMean J 0 (fun σ => spin (σ a) * spin (σ b) * Real.cosh (u * X σ)) - G := by
      have h2 : (fun σ : V → Bool => spin (σ a) * spin (σ b) * (Real.cosh (u * X σ) - 1))
          = fun σ => spin (σ a) * spin (σ b) * Real.cosh (u * X σ) + -1 * (spin (σ a) * spin (σ b)) := by
        funext σ; ring
      rw [h2, unit71_gibbsMean_add, unit71_gibbsMean_mul]
      ring
    have h3 : gibbsMean J 0 (fun σ => Real.cosh (u * X σ) - 1)
        = gibbsMean J 0 (fun σ => Real.cosh (u * X σ)) - 1 := by
      have h4 : gibbsMean J 0 (fun _ : V → Bool => (-1 : ℝ)) = -1 := by
        rw [gibbsMean, ← Finset.sum_mul]
        exact mul_div_cancel_left₀ _ (partitionFn_pos J (0 : V → ℝ)).ne'
      rw [show (fun σ => Real.cosh (u * X σ) - 1) = fun σ => Real.cosh (u * X σ) + -1 from
        funext fun σ => sub_eq_add_neg _ _, unit71_gibbsMean_add, h4]
      ring
    rw [h1, h3]
    set c := gibbsMean J 0 (fun σ => Real.cosh (u * X σ)) with hc
    rw [div_mul_div_comm, div_sub_div _ _ hcpos.ne' (mul_pos hcpos hcpos).ne',
      div_le_iff₀ (mul_pos hcpos (mul_pos hcpos hcpos))] at h
    refine le_of_mul_le_mul_left ?_ hcpos
    linarith
  -- divide by `u²` and let `u → 0`
  have hlimc : Tendsto (fun u : ℝ => gibbsMean J 0 (fun σ => Real.cosh (u * X σ))) (𝓝[≠] 0) (𝓝 1) := by
    have h1 : gibbsMean J 0 (fun σ : V → Bool => Real.cosh (0 * X σ)) = 1 := by
      simp only [zero_mul, Real.cosh_zero, gibbsMean, mul_one]
      exact div_self (partitionFn_pos J (0 : V → ℝ)).ne'
    rw [← h1]
    refine unit71_tendsto_gibbsMean J fun σ => ?_
    have h2 : Continuous fun u : ℝ => Real.cosh (u * X σ) :=
      Real.continuous_cosh.comp (continuous_id.mul continuous_const)
    exact (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 := unit71_tendsto_gibbsMean J (l := 𝓝[≠] (0 : ℝ))
    (F := fun u σ => spin (σ a) * spin (σ b) * ((Real.cosh (u * X σ) - 1) / u ^ 2))
    (G := fun σ => spin (σ a) * spin (σ b) * (X σ ^ 2 / 2))
    fun σ => (unit71_tendsto_cosh (X σ)).const_mul _
  have h2 := unit71_tendsto_gibbsMean J (l := 𝓝[≠] (0 : ℝ))
    (F := fun u σ => (Real.cosh (u * X σ) - 1) / u ^ 2) (G := fun σ => X σ ^ 2 / 2)
    fun σ => unit71_tendsto_cosh (X σ)
  have h3 := fun c : V => unit71_tendsto_gibbsMean J (l := 𝓝[≠] (0 : ℝ))
    (F := fun u σ => spin (σ c) * (Real.sinh (u * X σ) / u)) (G := fun σ => spin (σ c) * X σ)
    fun σ => (unit71_tendsto_sinh (X σ)).const_mul _
  have hlim := le_of_tendsto_of_tendsto (hlimc.mul (h1.sub (h2.const_mul G))) ((h3 a).mul (h3 b)) ?_
  · have e1 : gibbsMean J 0 (fun σ => spin (σ a) * spin (σ b) * (X σ ^ 2 / 2))
        = 1 / 2 * gibbsMean J 0 (fun σ => spin (σ a) * spin (σ b) * X σ ^ 2) := by
      rw [← unit71_gibbsMean_mul]; congr 1; funext σ; ring
    have e2 : gibbsMean J 0 (fun σ => X σ ^ 2 / 2) = 1 / 2 * gibbsMean J 0 (fun σ => X σ ^ 2) := by
      rw [← unit71_gibbsMean_mul]; congr 1; funext σ; ring
    rw [e1, e2] at hlim
    linarith
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := hu
    have hu2 : (0 : ℝ) < u ^ 2 := by positivity
    have h := hmain u
    have e1 : gibbsMean J 0 (fun σ => spin (σ a) * spin (σ b) * ((Real.cosh (u * X σ) - 1) / u ^ 2))
        = (u ^ 2)⁻¹ * gibbsMean J 0 (fun σ => spin (σ a) * spin (σ b) * (Real.cosh (u * X σ) - 1)) := by
      rw [← unit71_gibbsMean_mul]; congr 1; funext σ; ring
    have e2 : gibbsMean J 0 (fun σ => (Real.cosh (u * X σ) - 1) / u ^ 2)
        = (u ^ 2)⁻¹ * gibbsMean J 0 (fun σ => Real.cosh (u * X σ) - 1) := by
      rw [← unit71_gibbsMean_mul]; congr 1; funext σ; ring
    have e3 : ∀ c : V, gibbsMean J 0 (fun σ => spin (σ c) * (Real.sinh (u * X σ) / u))
        = u⁻¹ * gibbsMean J 0 (fun σ => spin (σ c) * Real.sinh (u * X σ)) := fun c => by
      rw [← unit71_gibbsMean_mul]; congr 1; funext σ; ring
    change gibbsMean J 0 (fun σ => Real.cosh (u * X σ))
        * (gibbsMean J 0 (fun σ => spin (σ a) * spin (σ b) * ((Real.cosh (u * X σ) - 1) / u ^ 2))
          - G * gibbsMean J 0 (fun σ => (Real.cosh (u * X σ) - 1) / u ^ 2))
      ≤ gibbsMean J 0 (fun σ => spin (σ a) * (Real.sinh (u * X σ) / u))
          * gibbsMean J 0 fun σ => spin (σ b) * (Real.sinh (u * X σ) / u)
    rw [e1, e2, e3, e3]
    calc _ = (u ^ 2)⁻¹ * (gibbsMean J 0 (fun σ => Real.cosh (u * X σ))
        * (gibbsMean J 0 (fun σ => spin (σ a) * spin (σ b) * (Real.cosh (u * X σ) - 1))
          - G * gibbsMean J 0 (fun σ => Real.cosh (u * X σ) - 1))) := by ring
      _ ≤ (u ^ 2)⁻¹ * _ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hu2.le)
      _ = _ := by rw [inv_pow_two_aux u]; ring
where
  inv_pow_two_aux (u : ℝ) : (u ^ 2)⁻¹ = u⁻¹ * u⁻¹ := by rw [pow_two, mul_inv]

end IsingMag
