-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.UnitReplica
public import IsingMag.Thermal.CouplingState
public import IsingMag.Thermal.CondMean

/-!
# Griffiths' second inequality in infinite volume

`unit_couplingMean_prod_mul`: for couplings `J ≥ 0` the mean of the product of two lists of spins is at least
the product of the means.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {b : ℝ} {J : Site → Site → ℝ}

theorem unit_freeMean_prod_mul (hJ : ∀ u v, 0 ≤ J u v) (Λ : Finset Site) {k l : ℕ} (x : Fin k → Site)
    (y : Fin l → Site) (hx : ∀ i, x i ∈ Λ) (hy : ∀ i, y i ∈ Λ) :
    (freeMean J Λ fun σ => ∏ i, spin (σ (x i))) * (freeMean J Λ fun σ => ∏ i, spin (σ (y i)))
      ≤ freeMean J Λ fun σ => (∏ i, spin (σ (x i))) * ∏ i, spin (σ (y i)) := by
  have hext : ∀ (σ : Λ → Bool) (s : Site) (hs : s ∈ Λ), extend Λ σ s = σ ⟨s, hs⟩ := fun σ s hs => by
    rw [extend, dif_pos hs]
  have h1 : (freeMean J Λ fun σ => (∏ i, spin (σ (x i))) * ∏ i, spin (σ (y i)))
      = gibbsMean (fun u v : Λ => J u v) 0 (spinProd ((∑ i, Pi.single (⟨x i, hx i⟩ : Λ) 1)
        + ∑ i, Pi.single (⟨y i, hy i⟩ : Λ) 1)) := by
    rw [freeMean]
    change gibbsMean _ 0 _ = _
    congr 1
    funext σ
    have hx' : ∏ i, spin (extend Λ σ (x i)) = spinProd (∑ i, Pi.single (⟨x i, hx i⟩ : Λ) 1) σ := by
      rw [← prod_spin_eq_spinProd (fun i => (⟨x i, hx i⟩ : Λ))]
      exact Finset.prod_congr rfl fun i _ => by rw [hext σ _ (hx i)]
    have hy' : ∏ i, spin (extend Λ σ (y i)) = spinProd (∑ i, Pi.single (⟨y i, hy i⟩ : Λ) 1) σ := by
      rw [← prod_spin_eq_spinProd (fun i => (⟨y i, hy i⟩ : Λ))]
      exact Finset.prod_congr rfl fun i _ => by rw [hext σ _ (hy i)]
    rw [spinProd_add, ← hx', ← hy']
  rw [freeMean_prod_of_mem J Λ x hx, freeMean_prod_of_mem J Λ y hy, h1]
  exact unit_gibbsMean_spinProd_mul (V := Λ) (J := fun u v : Λ => J u v) (fun u v => hJ u v) _ _

/-- **Griffiths' second inequality** for lists of sites, in the zero-field state with couplings `J ≥ 0`. -/
theorem unit_couplingMean_prod_mul (hJ : IsCoupling 0 b J) {k l : ℕ} (x : Fin k → Site)
    (y : Fin l → Site) :
    (couplingMean J fun σ => ∏ i, spin (σ (x i))) * (couplingMean J fun σ => ∏ i, spin (σ (y i)))
      ≤ couplingMean J fun σ => (∏ i, spin (σ (x i))) * ∏ i, spin (σ (y i)) := by
  have hlx := isLocal_spin_prod x
  have hly := isLocal_spin_prod y
  refine le_of_tendsto_of_tendsto ((tendsto_freeMean hJ hlx).mul (tendsto_freeMean hJ hly))
    (tendsto_freeMean hJ (hlx.mul' hly)) ?_
  obtain ⟨N, hN⟩ := exists_cube x
  obtain ⟨M, hM⟩ := exists_cube y
  filter_upwards [eventually_ge_atTop (max N M)] with n hn
  exact unit_freeMean_prod_mul hJ.nonneg (cube n) x y (hN n ((le_max_left _ _).trans hn))
    (hM n ((le_max_right _ _).trans hn))

/-- The covariance of two bonds, or of any two pairs of spins, is nonnegative. -/
theorem unit_couplingMean_pair_mul (hJ : IsCoupling 0 b J) (x x' y y' : Site) :
    couplingMean J (bondSpin x x') * couplingMean J (bondSpin y y')
      ≤ couplingMean J fun σ => bondSpin x x' σ * bondSpin y y' σ := by
  have h := unit_couplingMean_prod_mul hJ ![x, x'] ![y, y']
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact h

end IsingMag
