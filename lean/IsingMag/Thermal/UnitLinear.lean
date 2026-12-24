-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PairingBound
public import IsingMag.Lattice.Exponential

/-!
# Products of linear combinations of spins

* `unit_sum_lists_split`: the sum over lists of sites of a product of two means, one with two spins of the list
  and one with the others.
* `unit_gibbsMean_pow_two_mul_le`: Wick domination for the even moments of `∑ k_v σ_v` with `k ≥ 0`.
* `unit_abs_cov_prod_le`: if the covariance of `B` with lists of spins is bounded by the pairs of the list,
  then the covariance of `B` with a product of linear combinations is bounded by the one with a square.
-/

@[expose] public section

namespace IsingMag

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The covariance at zero field. -/
noncomputable def gibbsCov (J : V → V → ℝ) (B G : (V → Bool) → ℝ) : ℝ :=
  gibbsMean J 0 (fun σ => B σ * G σ) - gibbsMean J 0 B * gibbsMean J 0 G

theorem unit_gibbsMean_eq_sum (J : V → V → ℝ) (G : (V → Bool) → ℝ) :
    gibbsMean J 0 G = ∑ σ, weight J 0 σ / partitionFn J 0 * G σ := by
  rw [gibbsMean, Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => by ring

theorem unit_gibbsCov_eq_sum (J : V → V → ℝ) (B G : (V → Bool) → ℝ) :
    gibbsCov J B G = ∑ σ, weight J 0 σ / partitionFn J 0 * (B σ - gibbsMean J 0 B) * G σ := by
  rw [gibbsCov, unit_gibbsMean_eq_sum J fun σ => B σ * G σ, unit_gibbsMean_eq_sum J G, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun σ _ => by ring

theorem unit_gibbsMean_sum_mul {α : Type*} (J : V → V → ℝ) (s : Finset α) (c : α → ℝ)
    (F : α → (V → Bool) → ℝ) :
    gibbsMean J 0 (fun σ => ∑ i ∈ s, c i * F i σ) = ∑ i ∈ s, c i * gibbsMean J 0 (F i) := by
  simp only [unit_gibbsMean_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring

theorem unit_gibbsCov_sum_mul {α : Type*} (J : V → V → ℝ) (B : (V → Bool) → ℝ) (s : Finset α) (c : α → ℝ)
    (F : α → (V → Bool) → ℝ) :
    gibbsCov J B (fun σ => ∑ i ∈ s, c i * F i σ) = ∑ i ∈ s, c i * gibbsCov J B (F i) := by
  simp only [unit_gibbsCov_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring

/-- A product of linear combinations is a sum over lists of sites. -/
theorem unit_prod_linearSpin (c : ι → V → ℝ) (σ : V → Bool) :
    ∏ j, linearSpin (c j) σ = ∑ ζ : ι → V, (∏ j, c j (ζ j)) * spinList ζ Finset.univ σ := by
  simp only [linearSpin, spinList, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- The products over all members, over two members, and over the others. -/
theorem unit_prod_two_others {a b : ι} (hab : a ≠ b) (f : ι → ℝ) :
    ∏ j, f j = f a * f b * ∏ j ∈ (Finset.univ.erase a).erase b, f j := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.mul_prod_erase (Finset.univ.erase a) f
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
  ring

/-- The sum over lists of a product of two sums over configurations, where the first one contains two
members of the list and the second one the others. -/
theorem unit_sum_lists_split (k : V → ℝ) {a b : ι} (hab : a ≠ b) (μ ν : (V → Bool) → ℝ) :
    ∑ ζ : ι → V, (∏ j, k (ζ j)) * ((∑ σ, μ σ * spinList ζ ((Finset.univ.erase a).erase b) σ)
        * ∑ ρ, ν ρ * (spin (ρ (ζ a)) * spin (ρ (ζ b))))
      = (∑ σ, μ σ * linearSpin k σ ^ (Fintype.card ι - 2)) * ∑ ρ, ν ρ * linearSpin k ρ ^ 2 := by
  have hcard : ((Finset.univ.erase a).erase b).card = Fintype.card ι - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    omega
  have hne : ∀ j ∈ (Finset.univ.erase a).erase b, ¬(j = a ∨ j = b) := fun j hj h => by
    simp only [Finset.mem_erase] at hj
    rcases h with h | h
    · exact hj.2.1 h
    · exact hj.1 h
  have key : ∀ σ ρ : V → Bool, linearSpin k σ ^ (Fintype.card ι - 2) * linearSpin k ρ ^ 2
      = ∑ ζ : ι → V, (∏ j, k (ζ j)) * (spinList ζ ((Finset.univ.erase a).erase b) σ
        * (spin (ρ (ζ a)) * spin (ρ (ζ b)))) := by
    intro σ ρ
    have h1 : ∏ j : ι, (if j = a ∨ j = b then linearSpin k ρ else linearSpin k σ)
        = linearSpin k σ ^ (Fintype.card ι - 2) * linearSpin k ρ ^ 2 := by
      rw [unit_prod_two_others hab, if_pos (Or.inl rfl), if_pos (Or.inr rfl),
        Finset.prod_congr rfl fun j hj => if_neg (hne j hj), Finset.prod_const, hcard]
      ring
    have h2 : ∀ j : ι, (if j = a ∨ j = b then linearSpin k ρ else linearSpin k σ)
        = ∑ v, k v * if j = a ∨ j = b then spin (ρ v) else spin (σ v) := by
      intro j
      split_ifs <;> rfl
    rw [← h1, Finset.prod_congr rfl fun j _ => h2 j, Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [unit_prod_two_others hab, if_pos (Or.inl rfl), if_pos (Or.inr rfl),
      Finset.prod_congr rfl fun j hj => if_neg (hne j hj), spinList]
    ring
  rw [Finset.sum_mul_sum]
  have h3 : ∀ σ ρ, μ σ * linearSpin k σ ^ (Fintype.card ι - 2) * (ν ρ * linearSpin k ρ ^ 2)
      = ∑ ζ : ι → V, (∏ j, k (ζ j)) * (μ σ * spinList ζ ((Finset.univ.erase a).erase b) σ
        * (ν ρ * (spin (ρ (ζ a)) * spin (ρ (ζ b))))) := by
    intro σ ρ
    calc _ = μ σ * ν ρ * (linearSpin k σ ^ (Fintype.card ι - 2) * linearSpin k ρ ^ 2) := by ring
      _ = _ := by
        rw [key, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ζ _ => by ring
  simp only [h3]
  rw [Finset.sum_congr rfl fun σ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by rw [Finset.mul_sum]

/-! ### Wick domination -/

theorem unit_gibbsMean_pow (J : V → V → ℝ) (k : V → ℝ) (m : ℕ) :
    gibbsMean J 0 (fun σ => linearSpin k σ ^ m)
      = ∑ ζ : Fin m → V, (∏ j, k (ζ j)) * gibbsMean J 0 (spinList ζ Finset.univ) := by
  rw [← unit_gibbsMean_sum_mul]
  congr 1
  funext σ
  rw [← unit_prod_linearSpin (fun _ => k) σ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem unit_gibbsMean_pow_nonneg {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) {k : V → ℝ}
    (hk : ∀ v, 0 ≤ k v) (m : ℕ) : 0 ≤ gibbsMean J 0 fun σ => linearSpin k σ ^ m := by
  rw [unit_gibbsMean_pow]
  exact Finset.sum_nonneg fun ζ _ => mul_nonneg (Finset.prod_nonneg fun j _ => hk _)
    (gibbsMean_spinList_nonneg J hJ 0 (fun _ => le_rfl) ζ _)

theorem unit_gibbsMean_pow_step {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) {k : V → ℝ}
    (hk : ∀ v, 0 ≤ k v) (m : ℕ) :
    gibbsMean J 0 (fun σ => linearSpin k σ ^ (m + 2))
      ≤ (m + 1) * (gibbsMean J 0 (fun σ => linearSpin k σ ^ m)
        * gibbsMean J 0 fun σ => linearSpin k σ ^ 2) := by
  rw [unit_gibbsMean_pow J k (m + 2)]
  have h1 : ∀ ζ : Fin (m + 2) → V, (∏ j, k (ζ j)) * gibbsMean J 0 (spinList ζ Finset.univ)
      ≤ ∑ b ∈ Finset.univ.erase (0 : Fin (m + 2)), (∏ j, k (ζ j))
        * (gibbsMean J 0 (spinList ζ ((Finset.univ.erase 0).erase b))
          * gibbsMean J 0 fun σ => spin (σ (ζ 0)) * spin (σ (ζ b))) := by
    intro ζ
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ => hk _)
    refine (gibbsMean_spinList_le J hJ ζ Finset.univ (Finset.mem_univ 0)).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  refine (Finset.sum_le_sum fun ζ _ => h1 ζ).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  have h2 : ∀ b ∈ Finset.univ.erase (0 : Fin (m + 2)), ∑ ζ : Fin (m + 2) → V, (∏ j, k (ζ j))
        * (gibbsMean J 0 (spinList ζ ((Finset.univ.erase 0).erase b))
          * gibbsMean J 0 fun σ => spin (σ (ζ 0)) * spin (σ (ζ b)))
      = gibbsMean J 0 (fun σ => linearSpin k σ ^ m) * gibbsMean J 0 fun σ => linearSpin k σ ^ 2 := by
    intro b hb
    have h3 := unit_sum_lists_split k (Finset.ne_of_mem_erase hb).symm
      (fun σ => weight J 0 σ / partitionFn J 0) fun σ => weight J 0 σ / partitionFn J 0
    simp only [← unit_gibbsMean_eq_sum] at h3
    rw [h3, Fintype.card_fin, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **Wick domination** for the even moments of a linear combination with nonnegative coefficients. -/
theorem unit_gibbsMean_pow_two_mul_le {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) {k : V → ℝ}
    (hk : ∀ v, 0 ≤ k v) (r : ℕ) :
    gibbsMean J 0 (fun σ => linearSpin k σ ^ (2 * r))
      ≤ (2 * r).factorial * (gibbsMean J 0 fun σ => linearSpin k σ ^ 2) ^ r := by
  have h2 := unit_gibbsMean_pow_nonneg hJ hk 2
  induction r with
  | zero => simp [gibbsMean_one]
  | succ r ih =>
    have h1 := unit_gibbsMean_pow_step hJ hk (2 * r)
    have h3 : ((2 * r : ℕ) + 1 : ℝ) * ((2 * r).factorial : ℝ) ≤ ((2 * (r + 1)).factorial : ℝ) := by
      have h4 : (2 * r + 1) * (2 * r).factorial ≤ (2 * (r + 1)).factorial := by
        have h5 : 2 * (r + 1) = (2 * r + 1) + 1 := by ring
        rw [h5, ← Nat.factorial_succ]
        exact Nat.factorial_le (Nat.le_succ _)
      exact_mod_cast h4
    calc gibbsMean J 0 (fun σ => linearSpin k σ ^ (2 * (r + 1)))
        ≤ ((2 * r : ℕ) + 1) * (gibbsMean J 0 (fun σ => linearSpin k σ ^ (2 * r))
          * gibbsMean J 0 fun σ => linearSpin k σ ^ 2) := h1
      _ ≤ ((2 * r : ℕ) + 1) * ((2 * r).factorial * (gibbsMean J 0 fun σ => linearSpin k σ ^ 2) ^ r
          * gibbsMean J 0 fun σ => linearSpin k σ ^ 2) := by gcongr
      _ = ((2 * r : ℕ) + 1 : ℝ) * ((2 * r).factorial : ℝ)
          * (gibbsMean J 0 fun σ => linearSpin k σ ^ 2) ^ (r + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (pow_nonneg h2 _)

/-! ### Covariances with products of linear combinations -/

/-- If the covariances of `B` with lists of spins are nonnegative and bounded by the pairs of the list, then
the covariance of `B` with a product of linear combinations is bounded by the one with the square of a
dominating linear combination. -/
theorem unit_abs_cov_prod_le {J : V → V → ℝ} (B : (V → Bool) → ℝ)
    (h0 : ∀ ζ : ι → V, 0 ≤ gibbsCov J B (spinList ζ Finset.univ))
    (h1 : ∀ ζ : ι → V, gibbsCov J B (spinList ζ Finset.univ)
      ≤ 2 ^ Fintype.card ι * ∑ a, ∑ b ∈ Finset.univ.erase a,
        gibbsMean J 0 (spinList ζ ((Finset.univ.erase a).erase b))
          * gibbsCov J B fun σ => spin (σ (ζ a)) * spin (σ (ζ b)))
    {c : ι → V → ℝ} {k : V → ℝ} (hck : ∀ j v, |c j v| ≤ k v)
    (hpos : 0 ≤ gibbsMean J 0 (fun σ => linearSpin k σ ^ (Fintype.card ι - 2))
      * gibbsCov J B fun σ => linearSpin k σ ^ 2) :
    |gibbsCov J B fun σ => ∏ j, linearSpin (c j) σ|
      ≤ 2 ^ Fintype.card ι * (Fintype.card ι : ℝ) ^ 2
        * (gibbsMean J 0 (fun σ => linearSpin k σ ^ (Fintype.card ι - 2))
          * gibbsCov J B fun σ => linearSpin k σ ^ 2) := by
  have hprod : ∀ ζ : ι → V, |∏ j, c j (ζ j)| ≤ ∏ j, k (ζ j) := fun ζ => by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => hck j (ζ j)
  have hprod0 : ∀ ζ : ι → V, 0 ≤ ∏ j, k (ζ j) := fun ζ => (abs_nonneg _).trans (hprod ζ)
  have e1 : (fun σ : V → Bool => ∏ j, linearSpin (c j) σ)
      = fun σ => ∑ ζ : ι → V, (∏ j, c j (ζ j)) * spinList ζ Finset.univ σ :=
    funext fun σ => unit_prod_linearSpin c σ
  rw [e1, unit_gibbsCov_sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ ζ : ι → V, |(∏ j, c j (ζ j)) * gibbsCov J B (spinList ζ Finset.univ)|
      ≤ 2 ^ Fintype.card ι * ∑ a, ∑ b ∈ Finset.univ.erase a, (∏ j, k (ζ j))
        * (gibbsMean J 0 (spinList ζ ((Finset.univ.erase a).erase b))
          * gibbsCov J B fun σ => spin (σ (ζ a)) * spin (σ (ζ b))) := by
    intro ζ
    rw [abs_mul, abs_of_nonneg (h0 ζ)]
    refine (mul_le_mul (hprod ζ) (h1 ζ) (h0 ζ) (hprod0 ζ)).trans (le_of_eq ?_)
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  refine (Finset.sum_le_sum fun ζ _ => h2 ζ).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h3 : ∀ a : ι, ∑ ζ : ι → V, ∑ b ∈ Finset.univ.erase a, (∏ j, k (ζ j))
        * (gibbsMean J 0 (spinList ζ ((Finset.univ.erase a).erase b))
          * gibbsCov J B fun σ => spin (σ (ζ a)) * spin (σ (ζ b)))
      ≤ Fintype.card ι * (gibbsMean J 0 (fun σ => linearSpin k σ ^ (Fintype.card ι - 2))
          * gibbsCov J B fun σ => linearSpin k σ ^ 2) := by
    intro a
    rw [Finset.sum_comm]
    have h4 : ∀ b ∈ Finset.univ.erase a, ∑ ζ : ι → V, (∏ j, k (ζ j))
          * (gibbsMean J 0 (spinList ζ ((Finset.univ.erase a).erase b))
            * gibbsCov J B fun σ => spin (σ (ζ a)) * spin (σ (ζ b)))
        = gibbsMean J 0 (fun σ => linearSpin k σ ^ (Fintype.card ι - 2))
          * gibbsCov J B fun σ => linearSpin k σ ^ 2 := by
      intro b hb
      have h5 := unit_sum_lists_split k (Finset.ne_of_mem_erase hb).symm
        (fun σ => weight J 0 σ / partitionFn J 0)
        fun σ => weight J 0 σ / partitionFn J 0 * (B σ - gibbsMean J 0 B)
      simp only [← unit_gibbsMean_eq_sum, ← unit_gibbsCov_eq_sum] at h5
      exact h5
    rw [Finset.sum_congr rfl h4, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hpos
    have h6 : (Finset.univ.erase a).card ≤ Fintype.card ι :=
      (Finset.card_le_card (Finset.erase_subset _ _)).trans (le_of_eq Finset.card_univ)
    exact_mod_cast h6
  calc 2 ^ Fintype.card ι * ∑ a : ι, ∑ ζ : ι → V, ∑ b ∈ Finset.univ.erase a, (∏ j, k (ζ j))
        * (gibbsMean J 0 (spinList ζ ((Finset.univ.erase a).erase b))
          * gibbsCov J B fun σ => spin (σ (ζ a)) * spin (σ (ζ b)))
      ≤ 2 ^ Fintype.card ι * ∑ _a : ι, (Fintype.card ι : ℝ)
        * (gibbsMean J 0 (fun σ => linearSpin k σ ^ (Fintype.card ι - 2))
          * gibbsCov J B fun σ => linearSpin k σ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h3 a) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end Finite

end IsingMag
