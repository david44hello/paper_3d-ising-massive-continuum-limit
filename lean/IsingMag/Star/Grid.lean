-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Averages
public import IsingMag.Lattice.Exterior

/-!
# Shifted dyadic grids on `ℤ³`

For a shift `ω : Site` the grid of the scale `n` has the planes `x j ∈ ω j + 2 ^ n ℤ`.

* `gridWall ω n`: the sites on the planes.  `gridCell ω n k`: the open cell with the index `k`.
* `cellIndex ω n x`: the index of the cell of a site.
* `gridDesc l k`: the indices of the cells `l` scales below that lie in the cell `k`.
* `gridDist n t`: the distance of the integer `t` to the multiples of `2 ^ n`, and `wallDist ω n x`:
  the distance of a site to the walls in the maximum norm.
-/

@[expose] public section

open Finset

namespace IsingMag

/-- The distance of `t` to the nearest multiple of `2 ^ n`. -/
def gridDist (n : ℕ) (t : ℤ) : ℕ := min (t % 2 ^ n).toNat (2 ^ n - t % 2 ^ n).toNat

/-- The distance of the site `x` to the walls of the grid of the scale `n`. -/
def wallDist (ω : Site) (n : ℕ) (x : Site) : ℕ :=
  Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ fun j : Fin 3 => gridDist n (x j - ω j)

/-- The walls of the grid of the scale `n`. -/
def gridWall (ω : Site) (n : ℕ) : Set Site := {x | ∃ j, (2 ^ n : ℤ) ∣ x j - ω j}

/-- The index of the cell of `x`. -/
def cellIndex (ω : Site) (n : ℕ) (x : Site) : Site := fun j => (x j - ω j) / 2 ^ n

/-- The open cell with the index `k`. -/
def gridCell (ω : Site) (n : ℕ) (k : Site) : Finset Site :=
  Fintype.piFinset fun j => Finset.Ioo (ω j + 2 ^ n * k j) (ω j + 2 ^ n * (k j + 1))

/-- The cell with its walls. -/
def gridClosure (ω : Site) (n : ℕ) (k : Site) : Finset Site :=
  Fintype.piFinset fun j => Finset.Icc (ω j + 2 ^ n * k j) (ω j + 2 ^ n * (k j + 1))

/-- The indices of the cells `l` scales below the cell `k`. -/
def gridDesc (l : ℕ) (k : Site) : Finset Site :=
  Fintype.piFinset fun j => Finset.Ico (2 ^ l * k j) (2 ^ l * (k j + 1))

private theorem grid_division_eq (p t : ℤ) :
    p * (t / p) + t % p = t := by
  first
  | simpa only [mul_comm, add_comm] using (Int.emod_add_mul_ediv t p)
  | simpa only [mul_comm, add_comm] using (Int.mul_ediv_add_emod t p)
  | simpa only [mul_comm, add_comm] using (Int.ediv_add_emod t p)

private theorem grid_mul_ediv_bounds (p t : ℤ) (hp : 0 < p) :
    p * (t / p) ≤ t ∧ t < p * (t / p + 1) := by
  have hr0 := Int.emod_nonneg t (ne_of_gt hp)
  have hr1 := Int.emod_lt_of_pos t hp
  have he := grid_division_eq p t
  constructor <;> nlinarith

private theorem grid_ediv_between_iff (p t a b : ℤ) (hp : 0 < p) :
    (a ≤ t / p ∧ t / p < b) ↔ (p * a ≤ t ∧ t < p * b) := by
  have hb := grid_mul_ediv_bounds p t hp
  constructor
  · rintro ⟨ha, hc⟩
    constructor
    · exact (mul_le_mul_of_nonneg_left ha hp.le).trans hb.1
    · have hc' : t / p + 1 ≤ b := by omega
      exact hb.2.trans_le (mul_le_mul_of_nonneg_left hc' hp.le)
  · rintro ⟨ha, hc⟩
    constructor
    · by_contra hh
      have hh' : t / p + 1 ≤ a := by omega
      have hm := mul_le_mul_of_nonneg_left hh' hp.le
      nlinarith [hb.2]
    · by_contra hh
      have hh' : b ≤ t / p := by omega
      have hm := mul_le_mul_of_nonneg_left hh' hp.le
      nlinarith [hb.1]

private theorem grid_coord_iff (p t k : ℤ) (hp : 0 < p) :
    (p * k < t ∧ t < p * (k + 1)) ↔ (¬ p ∣ t ∧ t / p = k) := by
  constructor
  · rintro ⟨hl, hu⟩
    have hb := (grid_ediv_between_iff p t k (k + 1) hp).mpr ⟨hl.le, hu⟩
    have hq : t / p = k := by omega
    refine ⟨?_, hq⟩
    intro hd
    have hr : t % p = 0 := Int.emod_eq_zero_of_dvd hd
    have he := grid_division_eq p t
    rw [hr, hq] at he
    nlinarith
  · rintro ⟨hd, hq⟩
    have hb := grid_mul_ediv_bounds p t hp
    rw [hq] at hb
    have hne : t ≠ p * k := by
      intro he
      exact hd ⟨k, he⟩
    exact ⟨lt_of_le_of_ne hb.1 (Ne.symm hne), hb.2⟩

private theorem grid_ediv_scaled_bounds (p q t : ℤ) (hp : 0 < p) (hq : 0 < q) :
    q * (t / (p * q)) ≤ t / p ∧ t / p < q * (t / (p * q) + 1) := by
  have hb := grid_mul_ediv_bounds (p * q) t (mul_pos hp hq)
  apply (grid_ediv_between_iff p t
    (q * (t / (p * q))) (q * (t / (p * q) + 1)) hp).mpr
  constructor <;> nlinarith [hb.1, hb.2]

private theorem grid_pow_split {i n : ℕ} (h : i ≤ n) :
    (2 : ℤ) ^ n = (2 : ℤ) ^ i * (2 : ℤ) ^ (n - i) := by
  rw [← pow_add, Nat.add_sub_of_le h]

private theorem grid_card_dyadic_box (l : ℕ) (a : Site) :
    (Fintype.piFinset fun j => Finset.Ico (a j) (a j + (2 : ℤ) ^ l)).card = 8 ^ l := by
  rw [Fintype.card_piFinset]
  have hf (j : Fin 3) :
      (Finset.Ico (a j) (a j + (2 : ℤ) ^ l)).card = 2 ^ l := by
    rw [Int.card_Ico]
    have hs : a j + (2 : ℤ) ^ l - a j = (2 : ℤ) ^ l := by ring
    rw [hs]
    have hc : (2 : ℤ) ^ l = ((2 ^ l : ℕ) : ℤ) := by norm_cast
    exact congrArg Int.toNat hc
  calc
    (∏ j : Fin 3, (Finset.Ico (a j) (a j + (2 : ℤ) ^ l)).card) =
        (2 ^ l) ^ 3 := by
          simp only [hf, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (2 ^ 3 : ℕ) ^ l := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm l 3]
    _ = 8 ^ l := by norm_num

/-! ### The distance to the multiples of a power of two -/

private theorem gridDist_cast (n : ℕ) (t : ℤ) :
    (gridDist n t : ℤ) = min (t % (2 : ℤ) ^ n) ((2 : ℤ) ^ n - t % (2 : ℤ) ^ n) := by
  have hp : 0 < (2 : ℤ) ^ n := by positivity
  have hr0 := Int.emod_nonneg t (ne_of_gt hp)
  have hr1 := Int.emod_lt_of_pos t hp
  rw [gridDist, Nat.cast_min, Int.toNat_of_nonneg hr0,
    Int.toNat_of_nonneg (by omega)]

theorem gridDist_le (n : ℕ) (t m : ℤ) : (gridDist n t : ℤ) ≤ |t - 2 ^ n * m| := by
  rw [gridDist_cast]
  let p : ℤ := 2 ^ n
  change min (t % p) (p - t % p) ≤ |t - p * m|
  have hp : 0 < p := by dsimp [p]; positivity
  have hr0 := Int.emod_nonneg t (ne_of_gt hp)
  have hr1 := Int.emod_lt_of_pos t hp
  have he := grid_division_eq p t
  by_cases hm : m ≤ t / p
  · have hmul : 0 ≤ p * (t / p - m) :=
      mul_nonneg hp.le (sub_nonneg.mpr hm)
    calc
      min (t % p) (p - t % p) ≤ t % p := min_le_left _ _
      _ ≤ t - p * m := by nlinarith
      _ ≤ |t - p * m| := le_abs_self _
  · have hm' : t / p + 1 ≤ m := by omega
    have hmul : 0 ≤ p * (m - (t / p + 1)) :=
      mul_nonneg hp.le (sub_nonneg.mpr hm')
    have hneg : t - p * m ≤ 0 := by nlinarith
    calc
      min (t % p) (p - t % p) ≤ p - t % p := min_le_right _ _
      _ ≤ |t - p * m| := by
        rw [abs_of_nonpos hneg]
        nlinarith

theorem exists_gridDist_eq (n : ℕ) (t : ℤ) : ∃ m : ℤ, (gridDist n t : ℤ) = |t - 2 ^ n * m| := by
  rw [gridDist_cast]
  let p : ℤ := 2 ^ n
  change ∃ m : ℤ, min (t % p) (p - t % p) = |t - p * m|
  have hp : 0 < p := by dsimp [p]; positivity
  have hr0 := Int.emod_nonneg t (ne_of_gt hp)
  have hr1 := Int.emod_lt_of_pos t hp
  have he := grid_division_eq p t
  by_cases hr : t % p ≤ p - t % p
  · refine ⟨t / p, ?_⟩
    have ht : t - p * (t / p) = t % p := by nlinarith
    rw [min_eq_left hr, ht, abs_of_nonneg hr0]
  · refine ⟨t / p + 1, ?_⟩
    have hr' : p - t % p ≤ t % p := by omega
    have ht : t - p * (t / p + 1) = t % p - p := by nlinarith
    rw [min_eq_right hr', ht, abs_of_nonpos (by omega)]
    omega

theorem two_mul_gridDist_le (n : ℕ) (t : ℤ) : 2 * gridDist n t ≤ 2 ^ n := by
  have hz : 2 * (gridDist n t : ℤ) ≤ (2 : ℤ) ^ n := by
    rw [gridDist_cast]
    have h₁ := min_le_left (t % (2 : ℤ) ^ n)
      ((2 : ℤ) ^ n - t % (2 : ℤ) ^ n)
    have h₂ := min_le_right (t % (2 : ℤ) ^ n)
      ((2 : ℤ) ^ n - t % (2 : ℤ) ^ n)
    omega
  exact_mod_cast hz

theorem gridDist_eq_zero_iff (n : ℕ) (t : ℤ) : gridDist n t = 0 ↔ (2 ^ n : ℤ) ∣ t := by
  have hp : 0 < (2 : ℤ) ^ n := by positivity
  have hr0 := Int.emod_nonneg t (ne_of_gt hp)
  have hr1 := Int.emod_lt_of_pos t hp
  have hcast : gridDist n t = 0 ↔ (gridDist n t : ℤ) = 0 := by omega
  rw [hcast, gridDist_cast, Int.dvd_iff_emod_eq_zero]
  omega

theorem gridDist_sub_le (n : ℕ) (t t' : ℤ) :
    (gridDist n t : ℤ) ≤ gridDist n t' + |t - t'| := by
  obtain ⟨m, hm⟩ := exists_gridDist_eq n t'
  calc
    (gridDist n t : ℤ) ≤ |t - 2 ^ n * m| := gridDist_le n t m
    _ = |(t' - 2 ^ n * m) + (t - t')| := by
      congr 1
      ring
    _ ≤ |t' - 2 ^ n * m| + |t - t'| := abs_add_le _ _
    _ = (gridDist n t' : ℤ) + |t - t'| := by rw [← hm]

theorem wallDist_le (ω : Site) (n : ℕ) (x : Site) (j : Fin 3) :
    wallDist ω n x ≤ gridDist n (x j - ω j) := by
  unfold wallDist
  exact Finset.inf'_le _ (Finset.mem_univ j)

theorem exists_wallDist_eq (ω : Site) (n : ℕ) (x : Site) :
    ∃ j, wallDist ω n x = gridDist n (x j - ω j) := by
  unfold wallDist
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (Fin 3))) ⟨0, Finset.mem_univ _⟩
    (fun j : Fin 3 => gridDist n (x j - ω j))
  exact ⟨j, by omega⟩

theorem wallDist_eq_zero_iff (ω : Site) (n : ℕ) (x : Site) :
    wallDist ω n x = 0 ↔ x ∈ gridWall ω n := by
  constructor
  · intro hw
    obtain ⟨j, hj⟩ := exists_wallDist_eq ω n x
    refine ⟨j, (gridDist_eq_zero_iff n (x j - ω j)).mp ?_⟩
    omega
  · rintro ⟨j, hj⟩
    have hz := (gridDist_eq_zero_iff n (x j - ω j)).mpr hj
    have hle := wallDist_le ω n x j
    omega

theorem two_mul_wallDist_le (ω : Site) (n : ℕ) (x : Site) : 2 * wallDist ω n x ≤ 2 ^ n := by
  exact (Nat.mul_le_mul_left 2 (wallDist_le ω n x 0)).trans
    (two_mul_gridDist_le n (x 0 - ω 0))

/-! ### Walls and cells -/

theorem gridWall_zero (ω : Site) : gridWall ω 0 = Set.univ := by
  ext x
  simp [gridWall]

theorem gridWall_antitone (ω : Site) {i n : ℕ} (h : i ≤ n) : gridWall ω n ⊆ gridWall ω i := by
  intro x hx
  obtain ⟨j, hj⟩ := hx
  have hd : (2 ^ i : ℤ) ∣ 2 ^ n := pow_dvd_pow (2 : ℤ) h
  exact ⟨j, hd.trans hj⟩

theorem mem_gridCell {ω : Site} {n : ℕ} {k x : Site} :
    x ∈ gridCell ω n k ↔ ∀ j, ω j + 2 ^ n * k j < x j ∧ x j < ω j + 2 ^ n * (k j + 1) := by
  simp [gridCell]

theorem mem_gridClosure {ω : Site} {n : ℕ} {k x : Site} :
    x ∈ gridClosure ω n k ↔ ∀ j, ω j + 2 ^ n * k j ≤ x j ∧ x j ≤ ω j + 2 ^ n * (k j + 1) := by
  simp [gridClosure]

theorem mem_gridDesc {l : ℕ} {k k' : Site} :
    k' ∈ gridDesc l k ↔ ∀ j, 2 ^ l * k j ≤ k' j ∧ k' j < 2 ^ l * (k j + 1) := by
  simp [gridDesc]

theorem mem_gridCell_iff {ω : Site} {n : ℕ} {k x : Site} :
    x ∈ gridCell ω n k ↔ x ∉ gridWall ω n ∧ cellIndex ω n x = k := by
  rw [mem_gridCell]
  have hp : 0 < (2 : ℤ) ^ n := by positivity
  constructor
  · intro hx
    have hc (j : Fin 3) :
        ¬ (2 : ℤ) ^ n ∣ x j - ω j ∧
          (x j - ω j) / (2 : ℤ) ^ n = k j := by
      apply (grid_coord_iff ((2 : ℤ) ^ n) (x j - ω j) (k j) hp).mp
      constructor <;> linarith [(hx j).1, (hx j).2]
    constructor
    · rintro ⟨j, hj⟩
      exact (hc j).1 hj
    · funext j
      exact (hc j).2
  · rintro ⟨hw, hk⟩ j
    have hd : ¬ (2 : ℤ) ^ n ∣ x j - ω j := by
      intro hj
      exact hw ⟨j, hj⟩
    have hq : (x j - ω j) / (2 : ℤ) ^ n = k j := congrFun hk j
    have hc := (grid_coord_iff ((2 : ℤ) ^ n) (x j - ω j) (k j) hp).mpr ⟨hd, hq⟩
    constructor <;> linarith [hc.1, hc.2]

theorem mem_gridClosure_cellIndex (ω : Site) (n : ℕ) (x : Site) :
    x ∈ gridClosure ω n (cellIndex ω n x) := by
  apply mem_gridClosure.mpr
  intro j
  have hb := grid_mul_ediv_bounds ((2 : ℤ) ^ n) (x j - ω j) (by positivity)
  change
    ω j + (2 : ℤ) ^ n * ((x j - ω j) / (2 : ℤ) ^ n) ≤ x j ∧
      x j ≤ ω j + (2 : ℤ) ^ n * ((x j - ω j) / (2 : ℤ) ^ n + 1)
  constructor <;> nlinarith [hb.1, hb.2]

theorem gridCell_subset_gridClosure (ω : Site) (n : ℕ) (k : Site) :
    gridCell ω n k ⊆ gridClosure ω n k := by
  intro x hx
  apply mem_gridClosure.mpr
  intro j
  exact ⟨(mem_gridCell.mp hx j).1.le, (mem_gridCell.mp hx j).2.le⟩

theorem card_gridCell_le (ω : Site) (n : ℕ) (k : Site) : (gridCell ω n k).card ≤ 8 ^ n := by
  let a : Site := fun j => ω j + (2 : ℤ) ^ n * k j
  have hsub :
      gridCell ω n k ⊆
        Fintype.piFinset fun j => Finset.Ico (a j) (a j + (2 : ℤ) ^ n) := by
    intro x hx
    have hj := mem_gridCell.mp hx
    simp only [Fintype.mem_piFinset, Finset.mem_Ico]
    intro j
    dsimp only [a]
    constructor
    · exact (hj j).1.le
    · nlinarith [(hj j).2]
  exact (Finset.card_le_card hsub).trans (grid_card_dyadic_box n a).le

theorem gridCell_zero (ω k : Site) : gridCell ω 0 k = ∅ := by
  ext x
  constructor
  · intro hx
    have hw := (mem_gridCell_iff.mp hx).1
    rw [gridWall_zero] at hw
    exact False.elim (hw (Set.mem_univ x))
  · intro hx
    simp at hx

theorem gridCell_disjoint (ω : Site) (n : ℕ) {k k' : Site} (h : k ≠ k') :
    Disjoint (gridCell ω n k) (gridCell ω n k') := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  exact h ((mem_gridCell_iff.mp hx).2.symm.trans (mem_gridCell_iff.mp hx').2)

private theorem grid_adjacent_coord_le {x y : Site} (hxy : Adjacent x y) (j : Fin 3) :
    |x j - y j| ≤ 1 := by
  calc
    |x j - y j| ≤ ∑ i : Fin 3, |x i - y i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (x i - y i)) (Finset.mem_univ j)
    _ = 1 := hxy

private theorem grid_adjacent_closure {ω : Site} {n : ℕ} {k x y : Site}
    (hx : x ∈ gridCell ω n k) (hxy : Adjacent x y) :
    y ∈ gridClosure ω n k := by
  apply mem_gridClosure.mpr
  intro j
  have hxj := mem_gridCell.mp hx j
  have hdist := grid_adjacent_coord_le hxy j
  have habs := abs_le.mp hdist
  constructor <;> omega

/-- A neighbour of a site of a cell lies in the cell or on the walls. -/
theorem mem_gridCell_or_gridWall_of_adjacent {ω : Site} {n : ℕ} {k x y : Site}
    (hx : x ∈ gridCell ω n k) (hxy : Adjacent x y) : y ∈ gridCell ω n k ∨ y ∈ gridWall ω n := by
  by_cases hy : y ∈ gridCell ω n k
  · exact Or.inl hy
  · apply Or.inr
    have hnot :
        ¬ ∀ j, ω j + 2 ^ n * k j < y j ∧
          y j < ω j + 2 ^ n * (k j + 1) := by
      intro hh
      exact hy (mem_gridCell.mpr hh)
    obtain ⟨j, hj⟩ := not_forall.mp hnot
    have hcj := mem_gridClosure.mp (grid_adjacent_closure hx hxy) j
    have he :
        y j = ω j + 2 ^ n * k j ∨
          y j = ω j + 2 ^ n * (k j + 1) := by
      omega
    rcases he with he | he
    · exact ⟨j, k j, by linarith⟩
    · exact ⟨j, k j + 1, by linarith⟩

theorem mem_gridClosure_of_adjacent {ω : Site} {n : ℕ} {k x y : Site}
    (hx : x ∈ gridCell ω n k) (hxy : Adjacent x y) : y ∈ gridClosure ω n k := by
  exact grid_adjacent_closure hx hxy

/-! ### Cells of different scales -/

theorem card_gridDesc (l : ℕ) (k : Site) : (gridDesc l k).card = 8 ^ l := by
  simpa only [gridDesc, mul_add, mul_one] using
    grid_card_dyadic_box l (fun j => (2 : ℤ) ^ l * k j)

theorem gridDesc_zero (k : Site) : gridDesc 0 k = {k} := by
  ext k'
  simp only [mem_gridDesc, pow_zero, one_mul, Finset.mem_singleton]
  constructor
  · intro hk
    funext j
    have hj := hk j
    omega
  · intro hk
    subst k'
    intro j
    omega

theorem gridDesc_disjoint (l : ℕ) {k k' : Site} (h : k ≠ k') :
    Disjoint (gridDesc l k) (gridDesc l k') := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  apply h
  funext j
  have hp : 0 < (2 : ℤ) ^ l := by positivity
  have h₁ := (grid_ediv_between_iff ((2 : ℤ) ^ l) (x j)
    (k j) (k j + 1) hp).mpr (mem_gridDesc.mp hx j)
  have h₂ := (grid_ediv_between_iff ((2 : ℤ) ^ l) (x j)
    (k' j) (k' j + 1) hp).mpr (mem_gridDesc.mp hx' j)
  omega

theorem gridDesc_add (a b : ℕ) (k : Site) : gridDesc (a + b) k = (gridDesc a k).biUnion (gridDesc b) := by
  classical
  ext x
  simp only [Finset.mem_biUnion]
  constructor
  · intro hx
    let k' : Site := fun j => x j / (2 : ℤ) ^ b
    refine ⟨k', mem_gridDesc.mpr ?_, mem_gridDesc.mpr ?_⟩
    · intro j
      apply (grid_ediv_between_iff ((2 : ℤ) ^ b) (x j)
        ((2 : ℤ) ^ a * k j) ((2 : ℤ) ^ a * (k j + 1)) (by positivity)).mpr
      have hxj := mem_gridDesc.mp hx j
      rw [pow_add] at hxj
      constructor <;> nlinarith [hxj.1, hxj.2]
    · intro j
      exact grid_mul_ediv_bounds ((2 : ℤ) ^ b) (x j) (by positivity)
  · rintro ⟨k', hk', hx⟩
    apply mem_gridDesc.mpr
    intro j
    have hkj := mem_gridDesc.mp hk' j
    have hxj := mem_gridDesc.mp hx j
    have hp : 0 ≤ (2 : ℤ) ^ b := by positivity
    have hu : k' j + 1 ≤ (2 : ℤ) ^ a * (k j + 1) := by omega
    have h₁ := mul_le_mul_of_nonneg_left hkj.1 hp
    have h₂ := mul_le_mul_of_nonneg_left hu hp
    rw [pow_add]
    constructor <;> nlinarith [hxj.1, hxj.2]

private theorem grid_desc_scale_bounds {i n : ℕ} (h : i ≤ n) {k k' : Site}
    (hk : k' ∈ gridDesc (n - i) k) (j : Fin 3) :
    (2 : ℤ) ^ n * k j ≤ (2 : ℤ) ^ i * k' j ∧
      (2 : ℤ) ^ i * (k' j + 1) ≤ (2 : ℤ) ^ n * (k j + 1) := by
  have hj := mem_gridDesc.mp hk j
  have hp : 0 ≤ (2 : ℤ) ^ i := by positivity
  have hu : k' j + 1 ≤ (2 : ℤ) ^ (n - i) * (k j + 1) := by omega
  have h₁ := mul_le_mul_of_nonneg_left hj.1 hp
  have h₂ := mul_le_mul_of_nonneg_left hu hp
  rw [grid_pow_split h]
  constructor <;> nlinarith

theorem gridCell_subset_of_mem_gridDesc (ω : Site) {i n : ℕ} (h : i ≤ n) {k k' : Site}
    (hk : k' ∈ gridDesc (n - i) k) : gridCell ω i k' ⊆ gridCell ω n k := by
  intro x hx
  apply mem_gridCell.mpr
  intro j
  have hxj := mem_gridCell.mp hx j
  have hb := grid_desc_scale_bounds h hk j
  constructor <;> linarith [hxj.1, hxj.2, hb.1, hb.2]

theorem gridClosure_subset_of_mem_gridDesc (ω : Site) {i n : ℕ} (h : i ≤ n) {k k' : Site}
    (hk : k' ∈ gridDesc (n - i) k) : gridClosure ω i k' ⊆ gridClosure ω n k := by
  intro x hx
  apply mem_gridClosure.mpr
  intro j
  have hxj := mem_gridClosure.mp hx j
  have hb := grid_desc_scale_bounds h hk j
  constructor <;> linarith [hxj.1, hxj.2, hb.1, hb.2]

private theorem grid_cellIndex_mem_desc (ω : Site) {i n : ℕ} (h : i ≤ n) (x : Site) :
    cellIndex ω i x ∈ gridDesc (n - i) (cellIndex ω n x) := by
  apply mem_gridDesc.mpr
  intro j
  dsimp only [cellIndex]
  rw [grid_pow_split h]
  exact grid_ediv_scaled_bounds ((2 : ℤ) ^ i) ((2 : ℤ) ^ (n - i))
    (x j - ω j) (by positivity) (by positivity)

theorem gridCell_disjoint_of_notMem_gridDesc (ω : Site) {i n : ℕ} (h : i ≤ n) {k k' : Site}
    (hk : k' ∉ gridDesc (n - i) k) : Disjoint (gridCell ω i k') (gridCell ω n k) := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  have hi := (mem_gridCell_iff.mp hx).2
  have hn := (mem_gridCell_iff.mp hx').2
  have hd := grid_cellIndex_mem_desc ω h x
  rw [hi, hn] at hd
  exact hk hd

theorem cellIndex_mem_gridDesc (ω : Site) {i n : ℕ} (h : i ≤ n) (x : Site) :
    cellIndex ω i x ∈ gridDesc (n - i) (cellIndex ω n x) := by
  exact grid_cellIndex_mem_desc ω h x

end IsingMag
