-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.ClusterDecay
public import IsingMag.Lattice.CumulantSplit
public import IsingMag.Lattice.TupleGap
public import IsingMag.Lattice.StateMoments
public import IsingMag.Lattice.SpinSumCovariance

/-!
# Summable bounds for the cumulants of the spins

* `abs_covar_spinBlock_le`: by positive association the same holds for the covariance of the products
  of the spins of two groups.
* `cumulant_summable`: for `h₀ > 0` the cumulants of the spins at `0, z 1, …, z j` are dominated by a
  summable function of `z`, uniformly for the fields near `h₀`.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {Δ : ℝ}

/-- The covariance of the products of the spins of two groups with mutual distances at least `D`. -/
theorem abs_covar_spinBlock_le {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    {h a A D : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hK : ∀ x : Site, pairCov β h x ≤ A * Real.exp (-(a * ‖x‖))) {n : ℕ} (y : Fin n → Site)
    (I J : Finset (Fin n)) (hfar : ∀ i ∈ I, ∀ j ∈ J, D ≤ ‖y j - y i‖) :
    |covar β (constField h) (spinBlock y I) (spinBlock y J)|
      ≤ (n : ℝ) ^ 2 * A * Real.exp (-(a * D)) := by
  have hcard : ∀ L : Finset (Fin n), ((L.image y).card : ℝ) ≤ n := fun L => by
    have h1 : (L.image y).card ≤ n := card_image_le.trans ((card_le_univ L).trans (by simp))
    exact_mod_cast h1
  have hx0 : 0 ≤ A * Real.exp (-(a * D)) := by positivity
  refine (abs_covar_le_linear hβ hplus _ (dominated_spinBlock y I) (dominated_spinBlock y J)).trans ?_
  rw [covar_linearSum_linearSum hβ hplus]
  have hterm : ∀ u ∈ I.image y, ∀ v ∈ J.image y, (1 : ℝ) * 1 * covar β (constField h)
      (fun σ => spin (σ 0)) (fun σ => spin (σ (v - u))) ≤ A * Real.exp (-(a * D)) := by
    intro u hu v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [one_mul, one_mul]
    refine (hK (y j - y i)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)
    exact neg_le_neg (mul_le_mul_of_nonneg_left (hfar i hi j hj) ha)
  calc _ ≤ ∑ _u ∈ I.image y, ∑ _v ∈ J.image y, A * Real.exp (-(a * D)) :=
        Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hterm u hu v hv
    _ = (I.image y).card * ((J.image y).card * (A * Real.exp (-(a * D)))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ n * (n * (A * Real.exp (-(a * D)))) := by
        have h1 := hcard I
        have h2 := hcard J
        gcongr
    _ = _ := by ring

/-! ### Sums over the lattice -/

/-- For `a > 0` the function `exp (-a |x|)`, with the maximum norm, is summable over the lattice. -/
theorem summable_exp_norm {a : ℝ} (ha : 0 < a) :
    Summable fun x : Site => Real.exp (-(a * ‖x‖)) := by
  let f : ℤ → ℝ := fun k => Real.exp (-(a / 3 * |(k : ℝ)|))
  have hf0 : ∀ k, 0 ≤ f k := fun k => (Real.exp_pos _).le
  have hnat : Summable fun k : ℕ => Real.exp ((k : ℝ) * -(a / 3)) :=
    Real.summable_exp_nat_mul_iff.mpr (by linarith)
  have hf : Summable f := by
    refine Summable.of_nat_of_neg (hnat.congr fun k => ?_) (hnat.congr fun k => ?_)
    · simp only [f, Int.cast_natCast, Nat.abs_cast]
      congr 1; ring
    · simp only [f, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
      congr 1; ring
  have hprod : ∀ x : Site, Real.exp (-(a * ‖x‖)) ≤ ∏ i, f (x i) := fun x => by
    rw [← Real.exp_sum, Real.exp_le_exp, Fin.sum_univ_three]
    have h1 : ∀ i, |(x i : ℝ)| ≤ ‖x‖ := fun i => by
      rw [← Int.norm_eq_abs]; exact norm_le_pi_norm x i
    have h2 := mul_le_mul_of_nonneg_left (h1 0) (show 0 ≤ a / 3 by linarith)
    have h3 := mul_le_mul_of_nonneg_left (h1 1) (show 0 ≤ a / 3 by linarith)
    have h4 := mul_le_mul_of_nonneg_left (h1 2) (show 0 ≤ a / 3 by linarith)
    linarith
  refine summable_of_sum_le (c := ∏ _i : Fin 3, ∑' k, f k) (fun x => (Real.exp_pos _).le)
    fun T => ?_
  calc ∑ x ∈ T, Real.exp (-(a * ‖x‖)) ≤ ∑ x ∈ T, ∏ i, f (x i) :=
        Finset.sum_le_sum fun x _ => hprod x
    _ ≤ ∑ x ∈ Fintype.piFinset fun i : Fin 3 => T.image fun x => x i, ∏ i, f (x i) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx => Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hx)
          fun x _ _ => Finset.prod_nonneg fun i _ => hf0 _
    _ = ∏ i : Fin 3, ∑ k ∈ T.image fun x => x i, f k := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ _i : Fin 3, ∑' k, f k := Finset.prod_le_prod₀
        (fun i _ => Finset.sum_nonneg fun k _ => hf0 k) fun i _ => hf.sum_le_tsum _ fun k _ => hf0 k

end IsingMag
