-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Star.Grid

/-!
# Cubes in the cells of a shifted grid

The cube around a site with the radius `wallDist` lies in its cell.  The closure of a cell of the
scale `i ≥ 1` is the cube of radius `2 ^ (i - 1)` around its centre.
-/

@[expose] public section

open Finset

namespace IsingMag

/-- The centre of a cell of a scale `i ≥ 1`. -/
def cellCentre (ω : Site) (i : ℕ) (k : Site) : Site := fun j => ω j + 2 ^ i * k j + 2 ^ (i - 1)

private theorem gridCubes_two_pow_double (i : ℕ) (hi : 1 ≤ i) :
    (2 : ℤ) ^ i = 2 * 2 ^ (i - 1) := by
  calc
    (2 : ℤ) ^ i = (2 : ℤ) ^ ((i - 1) + 1) := by
      congr 1 <;> omega
    _ = 2 * 2 ^ (i - 1) := by
      rw [pow_succ]
      ring

private theorem gridCubes_wallDist_coordinate_bounds
    {ω : Site} {n : ℕ} {k x : Site} (hx : x ∈ gridCell ω n k) (j : Fin 3) :
    (wallDist ω n x : ℤ) ≤ x j - (ω j + 2 ^ n * k j) ∧
      (wallDist ω n x : ℤ) ≤ (ω j + 2 ^ n * (k j + 1)) - x j := by
  obtain ⟨hxlo, hxhi⟩ := mem_gridCell.mp hx j
  have hwall :
      (wallDist ω n x : ℤ) ≤ (gridDist n (x j - ω j) : ℤ) := by
    exact_mod_cast (wallDist_le ω n x j)
  have hlo := gridDist_le n (x j - ω j) (k j)
  have hhi := gridDist_le n (x j - ω j) (k j + 1)
  have hlo' : 0 ≤ x j - ω j - (2 : ℤ) ^ n * k j := by
    omega
  have hhi' : x j - ω j - (2 : ℤ) ^ n * (k j + 1) ≤ 0 := by
    omega
  rw [abs_of_nonneg hlo'] at hlo
  rw [abs_of_nonpos hhi'] at hhi
  constructor <;> omega

private theorem gridCubes_half_le_abs_odd_multiple (h a : ℤ) (hh : 0 ≤ h) :
    h ≤ |h * (2 * a + 1)| := by
  by_cases ha : 0 ≤ a
  · have hprod : 0 ≤ h * a := mul_nonneg hh ha
    calc
      h ≤ h * (2 * a + 1) := by
        nlinarith only [hprod]
      _ ≤ |h * (2 * a + 1)| := le_abs_self _
  · have ha' : a + 1 ≤ 0 := by
      omega
    have hprod : h * (a + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hh ha'
    calc
      h ≤ -(h * (2 * a + 1)) := by
        nlinarith only [hprod]
      _ ≤ |h * (2 * a + 1)| := neg_le_abs _

theorem openCube_wallDist_subset {ω : Site} {n : ℕ} {k x : Site} (hx : x ∈ gridCell ω n k) :
    openCube x (wallDist ω n x) ⊆ gridCell ω n k := by
  intro y hy
  apply mem_gridCell.mpr
  intro j
  have hyj := mem_openCube.mp hy j
  have hd := gridCubes_wallDist_coordinate_bounds hx j
  constructor <;> omega

theorem closedCube_wallDist_subset {ω : Site} {n : ℕ} {k x : Site} (hx : x ∈ gridCell ω n k) :
    closedCube x (wallDist ω n x) ⊆ gridClosure ω n k := by
  intro y hy
  have hy' : ∀ j : Fin 3,
      x j - (wallDist ω n x : ℤ) ≤ y j ∧
        y j ≤ x j + (wallDist ω n x : ℤ) := by
    simpa only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] using hy
  apply mem_gridClosure.mpr
  intro j
  have hyj := hy' j
  have hd := gridCubes_wallDist_coordinate_bounds hx j
  constructor <;> omega

theorem wallDist_le_half {ω : Site} {n : ℕ} (hn : 1 ≤ n) (x : Site) :
    wallDist ω n x ≤ 2 ^ (n - 1) := by
  have h := two_mul_wallDist_le ω n x
  have hp : (2 : ℕ) ^ n = 2 * 2 ^ (n - 1) := by
    exact_mod_cast (gridCubes_two_pow_double n hn)
  rw [hp] at h
  omega

theorem closedCube_cellCentre (ω : Site) {i : ℕ} (hi : 1 ≤ i) (k : Site) :
    closedCube (cellCentre ω i k) (2 ^ (i - 1)) = gridClosure ω i k := by
  have hlo (j : Fin 3) :
      cellCentre ω i k j - ((2 ^ (i - 1) : ℕ) : ℤ) =
        ω j + 2 ^ i * k j := by
    simp [cellCentre]
  have hhi (j : Fin 3) :
      cellCentre ω i k j + ((2 ^ (i - 1) : ℕ) : ℤ) =
        ω j + 2 ^ i * (k j + 1) := by
    simp only [cellCentre, Nat.cast_pow, Nat.cast_ofNat,
      gridCubes_two_pow_double i hi]
    ring
  ext y
  simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc,
    mem_gridClosure, hlo, hhi]

theorem cellCentre_mem (ω : Site) {i : ℕ} (hi : 1 ≤ i) (k : Site) :
    cellCentre ω i k ∈ gridCell ω i k := by
  apply mem_gridCell.mpr
  intro j
  have hp := gridCubes_two_pow_double i hi
  have hh : (0 : ℤ) < 2 ^ (i - 1) := by
    positivity
  dsimp only [cellCentre]
  constructor <;> nlinarith

theorem le_wallDist_cellCentre (ω : Site) {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (k : Site) :
    2 ^ (i - 1) ≤ wallDist ω n (cellCentre ω i k) := by
  obtain ⟨j, hj⟩ := exists_wallDist_eq ω n (cellCentre ω i k)
  obtain ⟨m, hm⟩ := exists_gridDist_eq n (cellCentre ω i k j - ω j)
  have hpow : (2 : ℤ) ^ n = (2 : ℤ) ^ i * 2 ^ (n - i) := by
    calc
      (2 : ℤ) ^ n = (2 : ℤ) ^ (i + (n - i)) := by
        congr 1 <;> omega
      _ = _ := by
        rw [pow_add]
  have hdiff :
      cellCentre ω i k j - ω j - 2 ^ n * m =
        (2 : ℤ) ^ (i - 1) * (2 * (k j - 2 ^ (n - i) * m) + 1) := by
    simp only [cellCentre, hpow, gridCubes_two_pow_double i hi]
    ring
  have hbound :
      (2 : ℤ) ^ (i - 1) ≤ (wallDist ω n (cellCentre ω i k) : ℤ) := by
    rw [hj, hm, hdiff]
    exact gridCubes_half_le_abs_odd_multiple _ _ (by positivity)
  exact_mod_cast hbound

/-- The distance to the walls of a larger scale changes in a cell at most by a factor of two against
the centre. -/
theorem wallDist_le_two_mul_cellCentre (ω : Site) {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) {k y : Site}
    (hy : y ∈ gridClosure ω i k) : wallDist ω n y ≤ 2 * wallDist ω n (cellCentre ω i k) := by
  have hycube : y ∈ closedCube (cellCentre ω i k) (2 ^ (i - 1)) := by
    rw [closedCube_cellCentre ω hi k]
    exact hy
  have hycoord : ∀ j : Fin 3,
      cellCentre ω i k j - (2 : ℤ) ^ (i - 1) ≤ y j ∧
        y j ≤ cellCentre ω i k j + (2 : ℤ) ^ (i - 1) := by
    simpa only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc,
      Nat.cast_pow, Nat.cast_ofNat] using hycube
  obtain ⟨j, hj⟩ := exists_wallDist_eq ω n (cellCentre ω i k)
  have hdiff : |y j - cellCentre ω i k j| ≤ (2 : ℤ) ^ (i - 1) := by
    have hyj := hycoord j
    apply abs_le.mpr
    constructor <;> omega
  have hwall :
      (wallDist ω n y : ℤ) ≤ (gridDist n (y j - ω j) : ℤ) := by
    exact_mod_cast (wallDist_le ω n y j)
  have hgrid :=
    gridDist_sub_le n (y j - ω j) (cellCentre ω i k j - ω j)
  have hsub :
      (y j - ω j) - (cellCentre ω i k j - ω j) =
        y j - cellCentre ω i k j := by
    ring
  rw [hsub] at hgrid
  have hhalf :
      (2 : ℤ) ^ (i - 1) ≤ (wallDist ω n (cellCentre ω i k) : ℤ) := by
    exact_mod_cast (le_wallDist_cellCentre ω hi hin k)
  have hcentre :
      (wallDist ω n (cellCentre ω i k) : ℤ) =
        (gridDist n (cellCentre ω i k j - ω j) : ℤ) := by
    exact_mod_cast hj
  have hfinal :
      (wallDist ω n y : ℤ) ≤ 2 * (wallDist ω n (cellCentre ω i k) : ℤ) := by
    omega
  exact_mod_cast hfinal

end IsingMag
