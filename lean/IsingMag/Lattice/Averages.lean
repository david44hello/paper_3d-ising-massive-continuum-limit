-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Interpolate
public import IsingMag.Lattice.Scale

/-!
# Averages of the pair function

Consequences of the printed bounds (4.20) and (7.12) for the averages `A_r` of the pair function:
comparability of neighbouring scales, the variance of block spins, and the two-sided relation
`s_R² ≍ R⁶ A_R` with the block scale (2.2).
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β : ℝ}

/-- The average `A_r` of the zero-field pair function. -/
noncomputable abbrev avg (β : ℝ) (r : ℕ) : ℝ := cubeAverage (stateCorr β) r

/-- The susceptibility `χ_r` of the cube of radius `r`. -/
noncomputable def chi (β : ℝ) (r : ℕ) : ℝ := ∑ x ∈ cube r, stateCorr β 2 ![0, x]

theorem chi_eq (β : ℝ) {r : ℕ} (hr : 1 ≤ r) : chi β r = (r : ℝ) ^ 3 * avg β r := by
  have : (0 : ℝ) < r := by exact_mod_cast hr
  rw [avg, cubeAverage, chi]
  field_simp

theorem one_le_chi (hβ : 0 ≤ β) (r : ℕ) : 1 ≤ chi β r := by
  have h := Finset.single_le_sum (f := fun x => stateCorr β 2 ![0, x])
    (fun x _ => stateCorr_nonneg hβ _) (zero_mem_cube r)
  simp only [pair_self hβ] at h
  exact h

theorem avg_pos (hβ : 0 ≤ β) {r : ℕ} (hr : 1 ≤ r) : 0 < avg β r := by
  have h0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 := one_le_chi hβ r
  rw [chi_eq β hr] at h1
  by_contra h
  push Not at h
  nlinarith [mul_nonneg (pow_pos h0 3).le (neg_nonneg.mpr h)]

theorem pair_eq_sub (hβ : 0 ≤ β) (x y : Site) :
    stateCorr β 2 ![x, y] = stateCorr β 2 ![0, y - x] := by
  rw [← pair_shift hβ x (y - x), add_sub_cancel]

/-- The constants of (7.12), in a form that is convenient for the estimates: the average decreases
at least like `r^(-1-ε)` and at most like `r^(-3/2)`. -/
structure AvgBounds (β ε K : ℝ) : Prop where
  eps_pos : 0 < ε
  eps_le : ε ≤ 1
  one_le : 1 ≤ K
  decay : ∀ r L : ℕ, 1 ≤ r → r ≤ L → avg β L ≤ K * ((r : ℝ) / L) ^ (1 + ε) * avg β r
  growth : ∀ r L : ℕ, 1 ≤ r → r ≤ L → avg β r ≤ K * ((L : ℝ) / r) ^ (3 / 2 : ℝ) * avg β L
  pair_le : ∀ x : Site, ∀ r : ℕ, 1 ≤ r → ‖x‖ = r → stateCorr β 2 ![0, x] ≤ K * avg β r
  le_pair : ∀ x : Site, ∀ r : ℕ, 1 ≤ r → ‖x‖ = r → avg β r ≤ K * stateCorr β 2 ![0, x]

theorem exists_avgBounds (hβ : 0 ≤ β) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) : ∃ ε K, AvgBounds β ε K := by
  obtain ⟨ε, ξ, c, C, hε, hξ, hc, h⟩ := hratio
  obtain ⟨c', C', hc', h'⟩ := hpair
  refine ⟨min ε 1, max 1 (max c⁻¹ (max C (max C' c'⁻¹))), lt_min hε one_pos, min_le_right _ _,
    le_max_left _ _, fun r L hr hL => ?_, fun r L hr hL => ?_, fun x r hr hx => ?_,
    fun x r hr hx => ?_⟩
  · have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hr.trans hL
    have hAL := avg_pos hβ (hr.trans hL)
    have hAr := avg_pos hβ hr
    have h1 := (h r L hr hL).1
    have hq : (1 : ℝ) ≤ (L : ℝ) / r := by rw [le_div_iff₀ hr0]; exact_mod_cast (by simpa using hL)
    have h2 : ((L : ℝ) / r) ^ (1 + min ε 1) ≤ ((L : ℝ) / r) ^ (1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hq (by have := min_le_left ε 1; linarith)
    have h3 : c * ((L : ℝ) / r) ^ (1 + min ε 1) * avg β L ≤ avg β r := by
      rw [← le_div_iff₀ hAL]
      exact (mul_le_mul_of_nonneg_left h2 hc.le).trans h1
    have h4 : ((r : ℝ) / L) ^ (1 + min ε 1) = (((L : ℝ) / r) ^ (1 + min ε 1))⁻¹ := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    have hp : 0 < ((L : ℝ) / r) ^ (1 + min ε 1) := by positivity
    calc avg β L = c⁻¹ * (((L : ℝ) / r) ^ (1 + min ε 1))⁻¹
          * (c * ((L : ℝ) / r) ^ (1 + min ε 1) * avg β L) := by field_simp
      _ ≤ c⁻¹ * (((L : ℝ) / r) ^ (1 + min ε 1))⁻¹ * avg β r :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ _ := by
          rw [h4]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hAr.le
          exact (le_max_left _ _).trans (le_max_right _ _)
  · have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have hAL := avg_pos hβ (hr.trans hL)
    have h1 := (h r L hr hL).2
    have hq : (1 : ℝ) ≤ (L : ℝ) / r := by rw [le_div_iff₀ hr0]; exact_mod_cast (by simpa using hL)
    rw [div_le_iff₀ hAL] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hAL.le)
    have h2 : ((L : ℝ) / r) ^ (3 / 2 - ξ) ≤ ((L : ℝ) / r) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq (by linarith)
    refine mul_le_mul ?_ h2 (by positivity) (le_trans zero_le_one (le_max_left _ _))
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · refine (h' x r hr hx).2.trans (mul_le_mul_of_nonneg_right ?_ (avg_pos hβ hr).le)
    exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))
  · have h1 := (h' x r hr hx).1
    have h2 : avg β r ≤ c'⁻¹ * stateCorr β 2 ![0, x] := by
      rw [← div_eq_inv_mul, le_div_iff₀ hc', mul_comm]; exact h1
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (stateCorr_nonneg hβ _))
    exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))

namespace AvgBounds

variable {ε K : ℝ} (hA : AvgBounds β ε K) (hβ : 0 ≤ β)

include hA hβ

theorem K_pos : 0 < K := lt_of_lt_of_le one_pos hA.one_le

/-- Averages at larger radii are not larger, up to the constant. -/
theorem avg_le {r L : ℕ} (hr : 1 ≤ r) (hL : r ≤ L) : avg β L ≤ K * avg β r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hr.trans hL
  refine (hA.decay r L hr hL).trans (mul_le_mul_of_nonneg_right ?_ (avg_pos hβ hr).le)
  refine mul_le_of_le_one_right (hA.K_pos hβ).le (Real.rpow_le_one (by positivity) ?_
    (by have := hA.eps_pos; linarith))
  rw [div_le_one hL0]
  exact_mod_cast hL

/-- The pair function at distance at least `r` is at most a constant times `A_r`. -/
theorem pair_far_le {r : ℕ} (hr : 1 ≤ r) {x : Site} (hx : (r : ℝ) ≤ ‖x‖) :
    stateCorr β 2 ![0, x] ≤ K ^ 2 * avg β r := by
  -- the norm of a site is a natural number
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖x‖ = n := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := Fin 3)) fun i => ‖x i‖
    refine ⟨(x i).natAbs, ?_⟩
    have h1 : ‖x‖ = ‖x i‖ := by
      rw [← hi]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by
        rw [hi]; exact norm_nonneg _)).mpr fun j => Finset.le_sup' (fun i => ‖x i‖) (mem_univ j)) ?_
      exact Finset.sup'_le _ _ fun j _ => norm_le_pi_norm x j
    rw [h1, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
  rw [hn] at hx
  have hrn : r ≤ n := by exact_mod_cast hx
  have hK := hA.K_pos hβ
  calc stateCorr β 2 ![0, x] ≤ K * avg β n := hA.pair_le x n (hr.trans hrn) hn
    _ ≤ K * (K * avg β r) := mul_le_mul_of_nonneg_left (hA.avg_le hβ hr hrn) hK.le
    _ = K ^ 2 * avg β r := by ring

end AvgBounds

/-! ### Cubes -/

theorem mem_closedCube {x z : Site} {r : ℕ} : x ∈ closedCube z r ↔ dist x z ≤ r := by
  rw [closedCube, Fintype.mem_piFinset, dist_pi_le_iff (Nat.cast_nonneg r)]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc, Int.dist_eq, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ((z i - r : ℤ) : ℝ) ≤ x i := by exact_mod_cast h1
    have h2' : (x i : ℝ) ≤ ((z i + r : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at h1' h2'
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor
    · have : ((z i - r : ℤ) : ℝ) ≤ x i := by push_cast; linarith
      exact_mod_cast this
    · have : (x i : ℝ) ≤ ((z i + r : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this

theorem mem_cube_iff_norm {x : Site} {r : ℕ} : x ∈ cube r ↔ ‖x‖ ≤ r := by
  have : cube r = closedCube 0 r := by
    ext y
    simp [cube, closedCube]
  rw [this, mem_closedCube, dist_zero_right]

theorem card_closedCube (z : Site) (r : ℕ) : (closedCube z r).card = (2 * r + 1) ^ 3 := by
  rw [closedCube, Fintype.card_piFinset]
  have : ∀ i : Fin 3, (Finset.Icc (z i - r) (z i + r)).card = 2 * r + 1 := fun i => by
    rw [Int.card_Icc]; omega
  simp [this]

theorem closedCube_subset {x z : Site} {r s : ℕ} (h : dist x z + r ≤ s) :
    closedCube x r ⊆ closedCube z s := fun y hy => by
  rw [mem_closedCube] at hy ⊢
  linarith [dist_triangle y x z]

theorem closedCube_mono (z : Site) {r s : ℕ} (h : r ≤ s) : closedCube z r ⊆ closedCube z s :=
  closedCube_subset (by rw [dist_self, zero_add]; exact_mod_cast h)

/-! ### The variance of block spins -/

theorem quadForm_const_mul (β : ℝ) (Q : Finset Site) (h : ℝ) :
    quadForm β Q (fun _ => h) = h ^ 2 * quadForm β Q fun _ => 1 := by
  simp only [quadForm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem quadForm_closedCube_le (hβ : 0 ≤ β) (z : Site) (r : ℕ) :
    quadForm β (closedCube z r) (fun _ => 1) ≤ ((2 * r + 1) ^ 3 : ℕ) * chi β (2 * r) := by
  rw [← card_closedCube z r, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x hx => ?_
  simp only [mul_one, one_mul]
  have hinj : Set.InjOn (fun y : Site => y - x) (closedCube z r) := fun a _ b _ h => by
    simpa using h
  calc ∑ y ∈ closedCube z r, stateCorr β 2 ![x, y]
      = ∑ y ∈ closedCube z r, stateCorr β 2 ![0, y - x] :=
        Finset.sum_congr rfl fun y _ => pair_eq_sub hβ x y
    _ = ∑ y ∈ (closedCube z r).image fun y => y - x, stateCorr β 2 ![0, y] :=
        (Finset.sum_image (f := fun y => stateCorr β 2 ![0, y]) hinj).symm
    _ ≤ chi β (2 * r) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_)
          fun y _ _ => stateCorr_nonneg hβ _
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
        rw [mem_cube_iff_norm, ← dist_eq_norm]
        rw [mem_closedCube] at hu hx
        have := dist_triangle_right u x z
        push_cast
        linarith

namespace AvgBounds

variable {ε K : ℝ} (hA : AvgBounds β ε K) (hβ : 0 ≤ β)

include hA hβ

/-- The variance of the sum of the spins of a cube of radius `r` at zero field is at most a constant
times `r⁶ A_r`. -/
theorem quadForm_le (z : Site) {r : ℕ} (hr : 1 ≤ r) :
    quadForm β (closedCube z r) (fun _ => 1) ≤ 216 * K * ((r : ℝ) ^ 6 * avg β r) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA0 := avg_pos hβ hr
  have hK := hA.K_pos hβ
  refine (quadForm_closedCube_le hβ z r).trans ?_
  rw [chi_eq β (by omega : 1 ≤ 2 * r)]
  have h1 : (((2 * r + 1) ^ 3 : ℕ) : ℝ) ≤ 27 * (r : ℝ) ^ 3 := by
    push_cast
    calc (2 * (r : ℝ) + 1) ^ 3 ≤ (3 * r) ^ 3 := by gcongr; linarith
      _ = 27 * (r : ℝ) ^ 3 := by ring
  have h2 := hA.avg_le hβ hr (by omega : r ≤ 2 * r)
  have h3 : 0 ≤ avg β (2 * r) := (avg_pos hβ (by omega)).le
  calc (((2 * r + 1) ^ 3 : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) ^ 3 * avg β (2 * r))
      ≤ 27 * (r : ℝ) ^ 3 * (((2 * r : ℕ) : ℝ) ^ 3 * (K * avg β r)) := by
        refine mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
          (by positivity)
    _ = 216 * K * ((r : ℝ) ^ 6 * avg β r) := by push_cast; ring

/-- The normalized block spin has bounded variance. -/
theorem quadForm_blockSpin_le (z : Site) {r : ℕ} (hr : 1 ≤ r) :
    quadForm β (closedCube z r) (fun _ => ((closedCube z r).card * √(avg β r))⁻¹) ≤ 4 * K := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA0 := avg_pos hβ hr
  have hK := hA.K_pos hβ
  have hcard : 8 * (r : ℝ) ^ 3 ≤ (closedCube z r).card := by
    rw [card_closedCube]
    push_cast
    calc 8 * (r : ℝ) ^ 3 = (2 * r) ^ 3 := by ring
      _ ≤ (2 * (r : ℝ) + 1) ^ 3 := by gcongr; linarith
  have hc0 : (0 : ℝ) < (closedCube z r).card := lt_of_lt_of_le (by positivity) hcard
  rw [quadForm_const_mul, inv_pow, mul_pow, Real.sq_sqrt hA0.le, inv_mul_le_iff₀ (by positivity)]
  refine (hA.quadForm_le hβ z hr).trans ?_
  have h1 : (8 * (r : ℝ) ^ 3) ^ 2 ≤ ((closedCube z r).card : ℝ) ^ 2 := by gcongr
  have h2 : 216 * K * ((r : ℝ) ^ 6 * avg β r) ≤ (8 * (r : ℝ) ^ 3) ^ 2 * avg β r * (4 * K) := by
    have : 0 ≤ K * ((r : ℝ) ^ 6 * avg β r) := by positivity
    nlinarith
  exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hA0.le) (by positivity))

end AvgBounds

/-! ### The block scale -/

/-- The lattice sum of the Gaussian profile. -/
theorem exists_sum_gauss_le : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
    ∑' z : Site, gauss (scaled R z) ≤ C * R ^ 3 := by
  obtain ⟨C, hC⟩ := test_gauss.bound
  have hint : 0 ≤ ∫ x, decay x := integral_nonneg fun x => (decay_pos x).le
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC 0)) (decay_pos 0)
  refine ⟨C * 81 * (∫ x, decay x) + 1, by positivity, fun R hR => ?_⟩
  have hR0 : (0 : ℝ) < R := by linarith
  rw [(hasSum_scaled test_gauss hR).tsum_eq, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h1 : ∫ x, gauss (rounded R x) ≤ ∫ x, C * 81 * decay x :=
    integral_mono (rounded_integrable test_gauss hR) (decay_integrable.const_mul _)
      fun x => (le_abs_self _).trans (abs_rounded_le hC hR x)
  rw [integral_const_mul] at h1
  linarith

namespace AvgBounds

variable {ε K : ℝ} (hA : AvgBounds β ε K) (hβ : 0 ≤ β)

include hA hβ

/-- `s_R²` is at least a constant times `R⁶ A_R`. -/
theorem exists_le_blockScale_sq : ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 1 ≤ R →
    c * (R ^ 6 * avg β ⌊R⌋₊) ≤ blockScale (stateCorr β) R ^ 2 := by
  have hK := hA.K_pos hβ
  have hA1 := avg_pos hβ (le_refl 1)
  refine ⟨min (64 * avg β 1)⁻¹ (8 * Real.exp (-4) / (4 ^ 6 * K)), by positivity, fun R hR => ?_⟩
  have hR0 : (0 : ℝ) < R := by linarith
  have hN1 : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hR)
  have hAN := avg_pos hβ hN1
  rw [blockScale_sq hβ hR]
  rcases lt_or_ge R 2 with h2 | h2
  · -- bounded radii
    have hN : ⌊R⌋₊ = 1 := by
      rw [Nat.floor_eq_iff hR0.le]
      exact ⟨by simpa using hR, by push_cast; linarith⟩
    rw [hN]
    have h64 : R ^ 6 ≤ 64 := by
      calc R ^ 6 ≤ 2 ^ 6 := by gcongr
        _ = 64 := by norm_num
    calc min (64 * avg β 1)⁻¹ (8 * Real.exp (-4) / (4 ^ 6 * K)) * (R ^ 6 * avg β 1)
        ≤ (64 * avg β 1)⁻¹ * (64 * avg β 1) := by
          refine mul_le_mul (min_le_left _ _) (mul_le_mul_of_nonneg_right h64 hA1.le)
            (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
      _ ≤ pairSum β R := one_le_pairSum hβ hR
  · set r := ⌊R / 2⌋₊ with hr
    have hr1 : 1 ≤ r := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ (by norm_num)]; linarith)
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
    have hrR : 2 * (r : ℝ) ≤ R := by
      have := Nat.floor_le (show 0 ≤ R / 2 by positivity)
      rw [← hr] at this
      linarith
    have hRr : R ≤ 4 * r := by
      have h1 := Nat.lt_floor_add_one (R / 2)
      rw [← hr] at h1
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      linarith
    have h1 := cube_sum_le hβ hr1
    have h3 : pairSum β (2 * r) ≤ pairSum β R := by
      rcases hrR.eq_or_lt with h | h
      · rw [h]
      · exact (pairSum_lt hβ (by have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
                                 linarith) h).le
    have h4 : avg β ⌊R⌋₊ ≤ K * avg β r := hA.avg_le hβ hr1 (by
      refine Nat.floor_mono ?_
      linarith)
    have hAr := avg_pos hβ hr1
    have h5 : ∑ x ∈ cube r, stateCorr β 2 ![0, x] = (r : ℝ) ^ 3 * avg β r := chi_eq β hr1
    rw [h5] at h1
    calc min (64 * avg β 1)⁻¹ (8 * Real.exp (-4) / (4 ^ 6 * K)) * (R ^ 6 * avg β ⌊R⌋₊)
        ≤ 8 * Real.exp (-4) / (4 ^ 6 * K) * ((4 * r) ^ 6 * (K * avg β r)) := by
          refine mul_le_mul (min_le_right _ _) (mul_le_mul (by gcongr) h4 hAN.le (by positivity))
            (by positivity) (by positivity)
      _ = 8 * (r : ℝ) ^ 3 * Real.exp (-4) * ((r : ℝ) ^ 3 * avg β r) := by
          field_simp
      _ ≤ pairSum β R := h1.trans h3

/-- `s_R²` is at most a constant times `R⁶ A_R`. -/
theorem exists_blockScale_sq_le : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
    blockScale (stateCorr β) R ^ 2 ≤ C * (R ^ 6 * avg β ⌊R⌋₊) := by
  obtain ⟨D, hD, hsum⟩ := exists_sum_gauss_le
  have hK := hA.K_pos hβ
  refine ⟨8 * D * (1 + K ^ 2 * (8 * D)), by positivity, fun R hR => ?_⟩
  have hR0 : (0 : ℝ) < R := by linarith
  set N := ⌊R⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hR)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNR : (N : ℝ) ≤ R := Nat.floor_le hR0.le
  have hAN := avg_pos hβ hN1
  have h2R : 1 ≤ 2 * R := by linarith
  -- the Gaussian factors
  have hfac : ∀ z y : Site, gauss (scaled R z) * gauss (scaled R (z + y))
      ≤ gauss (scaled (2 * R) z) * gauss (scaled (2 * R) y) := by
    intro z y
    rw [gauss_scaled, gauss_scaled, gauss_scaled, gauss_scaled, ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp]
    have hq : ∑ i, (z i : ℝ) ^ 2 + ∑ i, (y i : ℝ) ^ 2
        ≤ 4 * (∑ i, (z i : ℝ) ^ 2 + ∑ i, (((z + y) i : ℤ) : ℝ) ^ 2) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      push_cast [Pi.add_apply]
      nlinarith [sq_nonneg (2 * (z i : ℝ) + y i), sq_nonneg ((z i : ℝ)), sq_nonneg ((y i : ℝ)),
        sq_nonneg (3 * (z i : ℝ) + 2 * y i)]
    have h1 : -(∑ i, (z i : ℝ) ^ 2 / R ^ 2) = -(∑ i, (z i : ℝ) ^ 2) / R ^ 2 := by
      rw [← Finset.sum_div, neg_div]
    rw [neg_add_le_iff_le_add]
    have hR2 : 0 < R ^ 2 := by positivity
    rw [mul_pow]
    have h3 := div_le_div_of_nonneg_right hq (show (0 : ℝ) ≤ 2 ^ 2 * R ^ 2 by positivity)
    have h4 : 4 * (∑ i, (z i : ℝ) ^ 2 + ∑ i, (((z + y) i : ℤ) : ℝ) ^ 2) / (2 ^ 2 * R ^ 2)
        = (∑ i, (z i : ℝ) ^ 2) / R ^ 2 + (∑ i, (((z + y) i : ℤ) : ℝ) ^ 2) / R ^ 2 := by
      field_simp
      ring
    rw [h4, add_div] at h3
    linarith
  have hg2 := summable_gauss h2R
  -- the pair function against the wide Gaussian
  have hG : ∀ y : Site, gauss (scaled (2 * R) y) * stateCorr β 2 ![0, y]
      ≤ (if y ∈ cube N then stateCorr β 2 ![0, y] else 0)
        + K ^ 2 * avg β N * gauss (scaled (2 * R) y) := by
    intro y
    have hG0 := stateCorr_nonneg hβ ![0, y]
    have hg0 := gauss_pos (scaled (2 * R) y)
    by_cases hy : y ∈ cube N
    · rw [if_pos hy]
      have h1 : gauss (scaled (2 * R) y) * stateCorr β 2 ![0, y] ≤ stateCorr β 2 ![0, y] :=
        mul_le_of_le_one_left hG0 (gauss_le_one _)
      have : 0 ≤ K ^ 2 * avg β N * gauss (scaled (2 * R) y) := by positivity
      linarith
    · rw [if_neg hy, zero_add, mul_comm]
      refine mul_le_mul_of_nonneg_right (hA.pair_far_le hβ hN1 ?_) hg0.le
      rw [mem_cube_iff_norm] at hy
      linarith
  have hsumG : Summable fun y : Site => gauss (scaled (2 * R) y) * stateCorr β 2 ![0, y] :=
    Summable.of_nonneg_of_le (fun y => mul_nonneg (gauss_pos _).le (stateCorr_nonneg hβ _))
      (fun y => mul_le_of_le_one_right (gauss_pos _).le
        ((le_abs_self _).trans (abs_stateCorr_le_one hβ _))) hg2
  have hfin : Summable fun y : Site => if y ∈ cube N then stateCorr β 2 ![0, y] else 0 :=
    summable_of_ne_finset_zero (s := cube N) fun y hy => if_neg hy
  have hinner : ∑' y : Site, gauss (scaled (2 * R) y) * stateCorr β 2 ![0, y]
      ≤ (1 + K ^ 2 * (8 * D)) * (R ^ 3 * avg β N) := by
    calc ∑' y : Site, gauss (scaled (2 * R) y) * stateCorr β 2 ![0, y]
        ≤ ∑' y : Site, ((if y ∈ cube N then stateCorr β 2 ![0, y] else 0)
            + K ^ 2 * avg β N * gauss (scaled (2 * R) y)) :=
          hsumG.tsum_le_tsum hG (hfin.add (hg2.mul_left _))
      _ = chi β N + K ^ 2 * avg β N * ∑' y : Site, gauss (scaled (2 * R) y) := by
          rw [hfin.tsum_add (hg2.mul_left _), tsum_mul_left,
            tsum_eq_sum (s := cube N) fun y hy => if_neg hy]
          congr 1
          exact Finset.sum_congr rfl fun y hy => if_pos hy
      _ ≤ R ^ 3 * avg β N + K ^ 2 * avg β N * (D * (2 * R) ^ 3) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hsum _ h2R) (by positivity))
          rw [chi_eq β hN1]
          gcongr
      _ = (1 + K ^ 2 * (8 * D)) * (R ^ 3 * avg β N) := by ring
  rw [blockScale_sq hβ hR]
  -- change variables to the difference
  have hshift : pairSum β R = ∑' p : Site × Site,
      gauss (scaled R p.1) * gauss (scaled R (p.1 + p.2)) * stateCorr β 2 ![0, p.2] := by
    let e : Site × Site ≃ Site × Site :=
      { toFun := fun p => (p.1, p.1 + p.2)
        invFun := fun p => (p.1, p.2 - p.1)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    rw [pairSum, ← e.tsum_eq]
    refine tsum_congr fun p => ?_
    change gauss (scaled R p.1) * gauss (scaled R (p.1 + p.2)) * stateCorr β 2 ![p.1, p.1 + p.2] = _
    rw [pair_shift hβ]
  have hprod : Summable fun p : Site × Site =>
      gauss (scaled (2 * R) p.1) * (gauss (scaled (2 * R) p.2) * stateCorr β 2 ![0, p.2]) :=
    hg2.mul_of_nonneg hsumG (fun _ => (gauss_pos _).le)
      fun y => mul_nonneg (gauss_pos _).le (stateCorr_nonneg hβ _)
  have hterm : ∀ p : Site × Site,
      gauss (scaled R p.1) * gauss (scaled R (p.1 + p.2)) * stateCorr β 2 ![0, p.2]
        ≤ gauss (scaled (2 * R) p.1) * (gauss (scaled (2 * R) p.2) * stateCorr β 2 ![0, p.2]) := by
    intro p
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hfac p.1 p.2) (stateCorr_nonneg hβ _)
  rw [hshift]
  calc ∑' p : Site × Site,
        gauss (scaled R p.1) * gauss (scaled R (p.1 + p.2)) * stateCorr β 2 ![0, p.2]
      ≤ ∑' p : Site × Site,
        gauss (scaled (2 * R) p.1) * (gauss (scaled (2 * R) p.2) * stateCorr β 2 ![0, p.2]) :=
        (Summable.of_nonneg_of_le (fun p => mul_nonneg (mul_nonneg (gauss_pos _).le
          (gauss_pos _).le) (stateCorr_nonneg hβ _)) hterm hprod).tsum_le_tsum hterm hprod
    _ = (∑' z : Site, gauss (scaled (2 * R) z))
        * ∑' y : Site, gauss (scaled (2 * R) y) * stateCorr β 2 ![0, y] :=
        (hg2.tsum_mul_tsum hsumG hprod).symm
    _ ≤ D * (2 * R) ^ 3 * ((1 + K ^ 2 * (8 * D)) * (R ^ 3 * avg β N)) :=
        mul_le_mul (hsum _ h2R) hinner (tsum_nonneg fun y => mul_nonneg (gauss_pos _).le
          (stateCorr_nonneg hβ _)) (by positivity)
    _ = 8 * D * (1 + K ^ 2 * (8 * D)) * (R ^ 6 * avg β N) := by ring

end AvgBounds

end IsingMag
