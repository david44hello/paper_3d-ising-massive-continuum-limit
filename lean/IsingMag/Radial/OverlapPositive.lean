-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Griffiths

/-!
# Positivity of the overlap of two copies

Lemma 2.2 of the paper: two independent copies of a ferromagnet at zero field, a nonnegative function of
the overlap of the two copies, and differences of products of spins.
-/

@[expose] public section

open Finset

namespace IsingMag

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem sum_beq_reindex (σ : V → Bool) (G : (V → Bool) → ℝ) :
    (∑ τ : V → Bool, G τ) =
      ∑ ω : V → Bool, G (fun v => σ v == ω v) := by
  let e : (V → Bool) ≃ (V → Bool) :=
    { toFun := fun τ v => σ v == τ v
      invFun := fun τ v => σ v == τ v
      left_inv := by
        intro τ
        funext v
        change (σ v == (σ v == τ v)) = τ v
        cases σ v <;> cases τ v <;> rfl
      right_inv := by
        intro τ
        funext v
        change (σ v == (σ v == τ v)) = τ v
        cases σ v <;> cases τ v <;> rfl }
  exact (Equiv.sum_comp e G).symm

/-- The sum over both copies of the weights, the difference of a product of spins in the two copies, a
nonnegative function of the overlap, and the difference of another product is nonnegative. -/
theorem sum_overlap_nonneg (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (F : (V → Bool) → ℝ)
    (hF : ∀ ω, 0 ≤ F ω) (a b : V → ℕ) :
    0 ≤ ∑ σ : V → Bool, ∑ τ : V → Bool, weight J (fun _ => 0) σ * weight J (fun _ => 0) τ *
      ((spinProd a σ - spinProd a τ) * F (fun v => σ v == τ v) *
        (spinProd b σ - spinProd b τ)) := by
  classical
  let G (σ τ : V → Bool) : ℝ :=
    weight J (fun _ => 0) σ * weight J (fun _ => 0) τ *
      ((spinProd a σ - spinProd a τ) * F (fun v => σ v == τ v) *
        (spinProd b σ - spinProd b τ))
  let K (ω : V → Bool) (u v : V) : ℝ :=
    J u v + J u v * (spin (ω u) * spin (ω v))
  let C (ω : V → Bool) : ℝ :=
    (1 - spinProd a ω) * F ω * (1 - spinProd b ω)
  have hK (ω : V → Bool) (u v : V) : 0 ≤ K ω u v := by
    have hs : 0 ≤ 1 + spin (ω u) * spin (ω v) := by
      cases hu : ω u <;> cases hv : ω v <;> norm_num [spin, hu, hv]
    change 0 ≤ J u v + J u v * (spin (ω u) * spin (ω v))
    simpa only [mul_add, mul_one] using mul_nonneg (hJ u v) hs
  have hC (ω : V → Bool) : 0 ≤ C ω := by
    exact mul_nonneg
      (mul_nonneg (sub_nonneg.mpr (spinProd_le_one a ω)) (hF ω))
      (sub_nonneg.mpr (spinProd_le_one b ω))
  have hterm (σ ω : V → Bool) :
      G σ (fun v => σ v == ω v) =
        C ω * (weight (K ω) (fun _ => 0) σ * spinProd (a + b) σ) := by
    have hinv : (fun v => σ v == (σ v == ω v)) = ω := by
      funext v
      change (σ v == (σ v == ω v)) = ω v
      cases σ v <;> cases ω v <;> rfl
    dsimp only [G]
    rw [hinv, weight_mul_weight_beq, spinProd_beq, spinProd_beq, spinProd_add]
    simp only [zero_mul, add_zero]
    dsimp only [K, C]
    ring
  have heq :
      (∑ σ : V → Bool, ∑ τ : V → Bool, G σ τ) =
        ∑ ω : V → Bool, C ω *
          (∑ σ : V → Bool, weight (K ω) (fun _ => 0) σ * spinProd (a + b) σ) := by
    calc
      (∑ σ : V → Bool, ∑ τ : V → Bool, G σ τ) =
          ∑ σ : V → Bool, ∑ ω : V → Bool, G σ (fun v => σ v == ω v) := by
        apply Finset.sum_congr rfl
        intro σ _
        exact sum_beq_reindex σ (G σ)
      _ = ∑ σ : V → Bool, ∑ ω : V → Bool,
          C ω * (weight (K ω) (fun _ => 0) σ * spinProd (a + b) σ) := by
        apply Finset.sum_congr rfl
        intro σ _
        apply Finset.sum_congr rfl
        intro ω _
        exact hterm σ ω
      _ = ∑ ω : V → Bool, ∑ σ : V → Bool,
          C ω * (weight (K ω) (fun _ => 0) σ * spinProd (a + b) σ) :=
        Finset.sum_comm
      _ = ∑ ω : V → Bool, C ω *
          (∑ σ : V → Bool, weight (K ω) (fun _ => 0) σ * spinProd (a + b) σ) := by
        simp only [Finset.mul_sum]
  change 0 ≤ ∑ σ : V → Bool, ∑ τ : V → Bool, G σ τ
  rw [heq]
  apply Finset.sum_nonneg
  intro ω _
  exact mul_nonneg (hC ω)
    (sum_weight_mul_spinProd_nonneg (K ω) (hK ω) (fun _ => 0)
      (fun _ => le_rfl) (a + b))

/-- The same for the means over two independent copies. -/
theorem gibbsMean_overlap_nonneg (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (F : (V → Bool) → ℝ)
    (hF : ∀ ω, 0 ≤ F ω) (a b : V → ℕ) :
    0 ≤ gibbsMean J (fun _ => 0) fun σ => gibbsMean J (fun _ => 0) fun τ =>
      (spinProd a σ - spinProd a τ) * F (fun v => σ v == τ v) * (spinProd b σ - spinProd b τ) := by
  classical
  have hZ : 0 ≤ (partitionFn J (fun _ : V => 0))⁻¹ :=
    inv_nonneg.mpr (le_of_lt (partitionFn_pos J (fun _ => 0)))
  have h := mul_nonneg
    (mul_nonneg (sum_overlap_nonneg J hJ F hF a b) hZ) hZ
  simpa only [gibbsMean, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul,
    mul_assoc] using h

end IsingMag
