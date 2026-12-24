-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.OddsBounds

/-!
# The partition of the lattice into cubes, and a sum of two inverse squares

* `gridSite r k`: the centre `(2 r + 1) k` of the cube with number `k`, and `gridKey r v` the number of the
  cube that contains `v`.
* `blockDist r x k`: the maximum of one and the distance of `x` to the centre of the cube `k` in units of `r`.
-/

@[expose] public section

open Filter Topology Set

namespace IsingMag

/-- The centre of the cube with number `k`. -/
def gridSite (r : ℕ) (k : Site) : Site := fun i => (2 * (r : ℤ) + 1) * k i

/-- The number of the cube that contains `v`. -/
def gridKey (r : ℕ) (v : Site) : Site := fun i => (v i + r) / (2 * (r : ℤ) + 1)

theorem unit71_gridKey_eq (r : ℕ) (v k : Site) : gridKey r v = k ↔ v ∈ closedCube (gridSite r k) r := by
  have hpos : (0 : ℤ) < 2 * (r : ℤ) + 1 := by positivity
  rw [closedCube, Fintype.mem_piFinset, funext_iff]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc, gridKey, gridSite, Int.ediv_eq_iff_of_pos hpos]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- The distance of `x` to the centre of a cube in units of `r`, at least one. -/
noncomputable def blockDist (r : ℕ) (x k : Site) : ℝ := max 1 (‖gridSite r k - x‖ / r)

theorem unit71_one_le_blockDist (r : ℕ) (x k : Site) : 1 ≤ blockDist r x k := le_max_left _ _

theorem unit71_gridSite_sub (r : ℕ) (k k' : Site) : ‖gridSite r k - gridSite r k'‖ = (2 * r + 1) * ‖k - k'‖ := by
  have h : gridSite r k - gridSite r k' = (2 * (r : ℤ) + 1) • (k - k') := by
    funext i
    simp only [gridSite, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, norm_smul]
  congr 1
  rw [Int.norm_eq_abs]
  push_cast
  rw [abs_of_nonneg (by positivity)]

theorem unit71_norm_site (x : Site) : x = 0 ∨ 1 ≤ ‖x‖ := by
  by_cases h : x = 0
  · exact Or.inl h
  · right
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine le_trans ?_ (norm_le_pi_norm x i)
    rw [Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hi

/-- The cubes are numbered such that their distance to `x` grows at least like the distance of the numbers. -/
theorem unit71_le_blockDist {r : ℕ} (hr : 1 ≤ r) (x k : Site) :
    max 1 ‖k - gridKey r x‖ ≤ blockDist r x k := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  refine max_le (le_max_left _ _) ?_
  rcases unit71_norm_site (k - gridKey r x) with h | h
  · rw [h, norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  · refine le_max_of_le_right ?_
    rw [le_div_iff₀ hr0]
    have h1 : dist x (gridSite r (gridKey r x)) ≤ r := mem_closedCube.mp ((unit71_gridKey_eq r x _).mp rfl)
    have h2 := norm_sub_le_norm_sub_add_norm_sub (gridSite r k) x (gridSite r (gridKey r x))
    rw [unit71_gridSite_sub, ← dist_eq_norm x] at h2
    nlinarith

theorem unit71_dist_le_blockDist {r : ℕ} (hr : 1 ≤ r) (x y k : Site) :
    ‖x - y‖ / r ≤ blockDist r x k + blockDist r y k := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 := norm_sub_le_norm_sub_add_norm_sub x (gridSite r k) y
  rw [norm_sub_rev x (gridSite r k)] at h1
  calc ‖x - y‖ / r ≤ (‖gridSite r k - x‖ + ‖gridSite r k - y‖) / r := by gcongr
    _ = ‖gridSite r k - x‖ / r + ‖gridSite r k - y‖ / r := add_div _ _ _
    _ ≤ _ := add_le_add (le_max_right _ _) (le_max_right _ _)

/-- The weight of a site in the sums over the cubes. -/
noncomputable def gridWeight (k : Site) : ℝ := (max 1 ‖k‖) ^ (-(7 / 2 : ℝ))

theorem unit71_gridWeight_pos (k : Site) : 0 < gridWeight k :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _

theorem unit71_summable_gridWeight : Summable gridWeight := by
  let L := Submodule.span ℤ (range (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
  have hmem (z : Site) : scaled 1 z ∈ L := by
    refine (Module.Basis.mem_span_iff_repr_mem ℤ _ _).mpr fun i => ⟨z i, by simp [scaled]⟩
  have hinj : Function.Injective fun z : Site => (⟨scaled 1 z, hmem z⟩ : L) := fun u v h => by
    funext i
    simpa [scaled] using congrArg (fun x : L => (x : Space) i) h
  have h := ZLattice.summable_norm_rpow L (-(7 / 2 : ℝ)) (by rw [ZLattice.rank ℝ L]; norm_num)
  refine ((h.comp_injective hinj).mul_left ((2 : ℝ) ^ (7 / 2 : ℝ))).of_norm_bounded_eventually ?_
  filter_upwards [(Set.finite_singleton (0 : Site)).compl_mem_cofinite] with z hz
  have hpos : 0 < ‖scaled 1 z‖ := norm_pos_iff.mpr fun h0 =>
    hz (hinj (Subtype.ext (h0.trans (by ext; simp [scaled]))))
  rw [Real.norm_of_nonneg (unit71_gridWeight_pos z).le]
  have h1 : ‖scaled 1 z‖ ≤ 2 * max 1 ‖z‖ :=
    (norm_scaled_le_two_mul z).trans (by gcongr; exact le_max_right _ _)
  have hm : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h2 : (2 * max 1 ‖z‖) ^ (-(7 / 2 : ℝ)) ≤ ‖scaled 1 z‖ ^ (-(7 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hpos h1 (by norm_num)
  have h3 : gridWeight z = (2 : ℝ) ^ (7 / 2 : ℝ) * (2 * max 1 ‖z‖) ^ (-(7 / 2 : ℝ)) := by
    rw [gridWeight, Real.mul_rpow (by norm_num) hm.le, ← mul_assoc, ← Real.rpow_add (by norm_num)]
    norm_num
  rw [h3]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The total weight of the sites. -/
noncomputable def gridTotal : ℝ := ∑' k, gridWeight k

theorem unit71_one_le_gridTotal : 1 ≤ gridTotal := by
  have h := unit71_summable_gridWeight.le_tsum 0 fun k _ => (unit71_gridWeight_pos k).le
  have h0 : gridWeight 0 = 1 := by simp [gridWeight]
  rwa [h0] at h

theorem unit71_grid_product {p q V : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hV : 0 < V) (h : V ≤ p + q) :
    (p ^ 2)⁻¹ * (q ^ 2)⁻¹ ≤ 2 * (√V)⁻¹ * (p ^ (-(7 / 2 : ℝ)) + q ^ (-(7 / 2 : ℝ))) := by
  have key : ∀ {p q : ℝ}, 1 ≤ p → p ≤ q → V ≤ p + q →
      (p ^ 2)⁻¹ * (q ^ 2)⁻¹ ≤ 2 * (√V)⁻¹ * p ^ (-(7 / 2 : ℝ)) := by
    intro p q hp hpq h
    have hp0 : 0 < p := by linarith
    have hq0 : 0 < q := by linarith
    have h1 : √V ≤ 2 * √q := by
      rw [show (2 : ℝ) * √q = √(4 * q) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsV : 0 < √V := Real.sqrt_pos.mpr hV
    have hsq : 0 < √q := Real.sqrt_pos.mpr hq0
    have h2 : (√q)⁻¹ ≤ 2 * (√V)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hsV, inv_mul_le_iff₀ hsq]
      linarith
    have h3 : (q ^ 2)⁻¹ = (√q)⁻¹ * q ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hq0.le, ← Real.rpow_add hq0, ← Real.rpow_natCast,
        ← Real.rpow_neg hq0.le]
      norm_num
    have h4 : p ^ (-(7 / 2 : ℝ)) = (p ^ 2)⁻¹ * p ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hp0.le, ← Real.rpow_add hp0]
      norm_num
    have h5 : q ^ (-(3 / 2 : ℝ)) ≤ p ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hp0 hpq (by norm_num)
    rw [h3, h4]
    calc (p ^ 2)⁻¹ * ((√q)⁻¹ * q ^ (-(3 / 2 : ℝ)))
        ≤ (p ^ 2)⁻¹ * ((2 * (√V)⁻¹) * p ^ (-(3 / 2 : ℝ))) := by gcongr
      _ = _ := by ring
  have hc : 0 ≤ 2 * (√V)⁻¹ := by positivity
  rcases le_total p q with hpq | hpq
  · refine (key hp hpq h).trans (mul_le_mul_of_nonneg_left ?_ hc)
    exact le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) _)
  · rw [mul_comm (p ^ 2)⁻¹]
    refine (key hq hpq (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ hc)
    exact le_add_of_nonneg_left (Real.rpow_nonneg (by linarith) _)

theorem unit71_blockDist_rpow_le {r : ℕ} (hr : 1 ≤ r) (x k : Site) :
    blockDist r x k ^ (-(7 / 2 : ℝ)) ≤ gridWeight (k - gridKey r x) :=
  Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le one_pos (le_max_left _ _)) (unit71_le_blockDist hr x k)
    (by norm_num)

/-- The sum over the cubes of the product of two inverse squares. -/
theorem unit71_grid_sum {r : ℕ} (hr : 1 ≤ r) {x y : Site} (hxy : x ≠ y) :
    Summable (fun k => (blockDist r x k ^ 2)⁻¹ * (blockDist r y k ^ 2)⁻¹) ∧
      ∑' k, (blockDist r x k ^ 2)⁻¹ * (blockDist r y k ^ 2)⁻¹ ≤ 4 * gridTotal * (√(‖x - y‖ / r))⁻¹ := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  set V := ‖x - y‖ / r with hV
  have hV0 : 0 < V := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) hr0
  have hshift : ∀ z : Site, Summable fun k => gridWeight (k - z) := fun z =>
    unit71_summable_gridWeight.comp_injective (sub_left_injective (b := z))
  have htot : ∀ z : Site, ∑' k, gridWeight (k - z) = gridTotal := fun z =>
    (Equiv.subRight z).tsum_eq gridWeight
  have hle : ∀ k, (blockDist r x k ^ 2)⁻¹ * (blockDist r y k ^ 2)⁻¹
      ≤ 2 * (√V)⁻¹ * (gridWeight (k - gridKey r x) + gridWeight (k - gridKey r y)) := fun k =>
    (unit71_grid_product (unit71_one_le_blockDist r x k) (unit71_one_le_blockDist r y k) hV0
      (unit71_dist_le_blockDist hr x y k)).trans (mul_le_mul_of_nonneg_left
        (add_le_add (unit71_blockDist_rpow_le hr x k) (unit71_blockDist_rpow_le hr y k)) (by positivity))
  have hbig := ((hshift (gridKey r x)).add (hshift (gridKey r y))).mul_left (2 * (√V)⁻¹)
  have hsum : Summable (fun k => (blockDist r x k ^ 2)⁻¹ * (blockDist r y k ^ 2)⁻¹) :=
    .of_nonneg_of_le (fun k => by positivity) hle hbig
  refine ⟨hsum, (hsum.tsum_le_tsum hle hbig).trans (le_of_eq ?_)⟩
  rw [tsum_mul_left, (hshift _).tsum_add (hshift _), htot, htot]
  ring

end IsingMag
