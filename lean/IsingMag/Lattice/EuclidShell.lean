-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Patches

/-!
# Euclidean shells and their patches

Balls and shells in the Euclidean norm on the lattice, and the partition of any finite set of sites
by the cells of a grid.
-/

@[expose] public section

open Finset

namespace IsingMag

/-- The Euclidean norm of a site. -/
noncomputable def siteNorm (z : Site) : ℝ := ‖scaled 1 z‖

theorem siteNorm_nonneg (z : Site) : 0 ≤ siteNorm z := norm_nonneg _

theorem siteNorm_eq (z : Site) : siteNorm z = Real.sqrt (∑ i, (z i : ℝ) ^ 2) := by
  have hs : ‖scaled 1 z‖ ^ 2 = ∑ i, (z i : ℝ) ^ 2 := by
    simpa using (norm_scaled_sq (1 : ℝ) z)
  rw [siteNorm, ← hs, Real.sqrt_sq (norm_nonneg _)]

theorem siteNorm_zero : siteNorm 0 = 0 := by
  simp [siteNorm_eq]

theorem siteNorm_neg (z : Site) : siteNorm (-z) = siteNorm z := by
  simp [siteNorm_eq]

theorem siteNorm_add_le (y z : Site) : siteNorm (y + z) ≤ siteNorm y + siteNorm z := by
  have hadd : scaled 1 (y + z) = scaled 1 y + scaled 1 z := by
    ext i
    simp [scaled]
  unfold siteNorm
  rw [hadd]
  exact norm_add_le _ _

theorem norm_le_siteNorm (z : Site) : ‖z‖ ≤ siteNorm z := by
  apply (pi_norm_le_iff_of_nonneg (siteNorm_nonneg z)).2
  intro i
  have hi : (z i : ℝ) ^ 2 ≤ ∑ j, (z j : ℝ) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (z j : ℝ)) (Finset.mem_univ i)
  have hroot := Real.sqrt_le_sqrt hi
  simpa [siteNorm_eq, Int.norm_eq_abs, Real.sqrt_sq_eq_abs] using hroot

theorem siteNorm_le_two_mul (z : Site) : siteNorm z ≤ 2 * ‖z‖ := by
  have hcoord (i : Fin 3) : (z i : ℝ) ^ 2 ≤ ‖z‖ ^ 2 := by
    have hi : |(z i : ℝ)| ≤ ‖z‖ := by
      simpa [Int.norm_eq_abs] using (norm_le_pi_norm z i)
    simpa only [sq_abs] using
      (pow_le_pow_left₀ (abs_nonneg (z i : ℝ)) hi 2)
  have hsum : (∑ i, (z i : ℝ) ^ 2) ≤ 3 * ‖z‖ ^ 2 := by
    calc
      (∑ i, (z i : ℝ) ^ 2) ≤ ∑ _i : Fin 3, ‖z‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hcoord i
      _ = 3 * ‖z‖ ^ 2 := by
        simp only [Fin.sum_univ_three]
        ring
  have hsum' : (∑ i, (z i : ℝ) ^ 2) ≤ (2 * ‖z‖) ^ 2 := by
    nlinarith [sq_nonneg ‖z‖]
  calc
    siteNorm z = Real.sqrt (∑ i, (z i : ℝ) ^ 2) := siteNorm_eq z
    _ ≤ Real.sqrt ((2 * ‖z‖) ^ 2) := Real.sqrt_le_sqrt hsum'
    _ = 2 * ‖z‖ := Real.sqrt_sq (by positivity)

theorem siteNorm_adjacent {u w : Site} (h : Adjacent u w) : siteNorm (w - u) = 1 := by
  have hs : ∑ i, |w i - u i| = (1 : ℤ) := (adjacent_comm u w).mp h
  have hcoord (i : Fin 3) :
      (((w i - u i : ℤ) : ℝ) ^ 2) = ((|w i - u i| : ℤ) : ℝ) := by
    have hbnd : |w i - u i| ≤ (1 : ℤ) := by
      calc
        |w i - u i| ≤ ∑ j, |w j - u j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (w j - u j))
            (Finset.mem_univ i)
        _ = 1 := hs
    have hb := abs_le.mp hbnd
    have hc : w i - u i = -1 ∨ w i - u i = 0 ∨ w i - u i = 1 := by
      omega
    rcases hc with hc | hc | hc <;> rw [hc] <;> norm_num
  have heq : (∑ i : Fin 3, (((w - u) i : ℤ) : ℝ) ^ 2) = 1 := by
    calc
      (∑ i : Fin 3, (((w - u) i : ℤ) : ℝ) ^ 2) =
          ∑ i : Fin 3, ((|w i - u i| : ℤ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hcoord i
      _ = 1 := by
        exact_mod_cast hs
  rw [siteNorm_eq, heq]
  norm_num

theorem siteNorm_axisPoint_nat (j : ℕ) : siteNorm (Pi.single 0 (j : ℤ)) = j := by
  rw [siteNorm_eq]
  simp [Fin.sum_univ_three, Pi.single_apply, Real.sqrt_sq_eq_abs]

/-- The Euclidean ball of radius `s` about `x`. -/
noncomputable def euclidBall (x : Site) (s : ℝ) : Finset Site :=
  (closedCube x ⌈s⌉₊).filter fun y => siteNorm (y - x) < s

theorem mem_euclidBall {x y : Site} {s : ℝ} : y ∈ euclidBall x s ↔ siteNorm (y - x) < s := by
  classical
  constructor
  · intro hy
    exact (Finset.mem_filter.mp hy).2
  · intro hy
    apply Finset.mem_filter.mpr
    refine ⟨mem_closedCube.mpr ?_, hy⟩
    rw [dist_eq_norm]
    exact (norm_le_siteNorm (y - x)).trans (hy.le.trans (Nat.le_ceil s))

/-- The Euclidean shell of thickness one. -/
noncomputable def euclidShell (x : Site) (s : ℝ) : Finset Site :=
  (euclidBall x (s + 1)).filter fun y => s ≤ siteNorm (y - x)

theorem mem_euclidShell {x y : Site} {s : ℝ} :
    y ∈ euclidShell x s ↔ s ≤ siteNorm (y - x) ∧ siteNorm (y - x) < s + 1 := by
  classical
  simp only [euclidShell, Finset.mem_filter, mem_euclidBall]
  exact and_comm

/-- A neighbour of a site of the ball lies in the ball or in the shell. -/
theorem euclidShell_separates {x u w : Site} {s : ℝ} (hu : siteNorm (u - x) < s) (h : Adjacent u w) :
    siteNorm (w - x) < s ∨ w ∈ euclidShell x s := by
  by_cases hw : siteNorm (w - x) < s
  · exact Or.inl hw
  · right
    apply mem_euclidShell.mpr
    refine ⟨le_of_not_gt hw, ?_⟩
    have hid : w - x = (u - x) + (w - u) := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    have htri := siteNorm_add_le (u - x) (w - u)
    rw [← hid, siteNorm_adjacent h] at htri
    linarith

/-! ### The cells of a finite set -/

/-- The cells that meet `S`. -/
def setKeys (d : ℕ) (S : Finset Site) : Finset Site := S.image (cellKey 0 d)

/-- The part of `S` in the cell `k`. -/
def setPatch (d : ℕ) (S : Finset Site) (k : Site) : Finset Site := S.filter fun y => cellKey 0 d y = k

open scoped Classical in
/-- A site of the patch. -/
noncomputable def setCentre (d : ℕ) (S : Finset Site) (k : Site) : Site :=
  if h : (setPatch d S k).Nonempty then h.choose else 0

private theorem euclid_setCentre_mem_setPatch {d : ℕ} {S : Finset Site} {k : Site}
    (hk : k ∈ setKeys d S) : setCentre d S k ∈ setPatch d S k := by
  classical
  have hn : (setPatch d S k).Nonempty := by
    obtain ⟨y, hy, hyk⟩ := Finset.mem_image.mp hk
    exact ⟨y, Finset.mem_filter.mpr ⟨hy, hyk⟩⟩
  rw [setCentre, dif_pos hn]
  exact hn.choose_spec

theorem setCentre_mem {d : ℕ} {S : Finset Site} {k : Site} (hk : k ∈ setKeys d S) :
    setCentre d S k ∈ S := by
  exact (Finset.mem_filter.mp (euclid_setCentre_mem_setPatch hk)).1

theorem setPatch_subset (d : ℕ) (S : Finset Site) (k : Site) : setPatch d S k ⊆ S := by
  intro y hy
  exact (Finset.mem_filter.mp hy).1

theorem exists_mem_setPatch (d : ℕ) {S : Finset Site} {y : Site} (hy : y ∈ S) :
    ∃ k ∈ setKeys d S, y ∈ setPatch d S k := by
  refine ⟨cellKey 0 d y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, ?_⟩
  exact Finset.mem_filter.mpr ⟨hy, rfl⟩

private theorem euclid_abs_sub_le_of_ediv_eq {a b m : ℤ} (hm : 0 < m)
    (h : a / m = b / m) : |a - b| ≤ m := by
  have ha_lo : a / m * m ≤ a := Int.ediv_mul_le _ (by omega)
  have ha_hi : a < (a / m + 1) * m := Int.lt_ediv_add_one_mul_self _ hm
  have hb_lo : b / m * m ≤ b := Int.ediv_mul_le _ (by omega)
  have hb_hi : b < (b / m + 1) * m := Int.lt_ediv_add_one_mul_self _ hm
  rw [h] at ha_lo ha_hi
  apply abs_le.mpr
  constructor <;> nlinarith

theorem setPatch_subset_closedCube {d : ℕ} (hd : 1 ≤ d) {S : Finset Site} {k : Site}
    (hk : k ∈ setKeys d S) : setPatch d S k ⊆ closedCube (setCentre d S k) d := by
  classical
  intro y hy
  have hykey : cellKey 0 d y = k := (Finset.mem_filter.mp hy).2
  have hckey : cellKey 0 d (setCentre d S k) = k :=
    (Finset.mem_filter.mp (euclid_setCentre_mem_setPatch hk)).2
  have hd' : 0 < (d : ℤ) := by
    exact_mod_cast (show 0 < d by omega)
  simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hi : y i / (d : ℤ) = setCentre d S k i / (d : ℤ) := by
    simpa [cellKey] using congrFun (hykey.trans hckey.symm) i
  have hab : |y i - setCentre d S k i| ≤ (d : ℤ) :=
    euclid_abs_sub_le_of_ediv_eq hd' hi
  rcases abs_le.mp hab with ⟨hlo, hhi⟩
  constructor <;> omega

private theorem euclid_ediv_mono {a b m : ℤ} (hm : 0 < m) (hab : a ≤ b) :
    a / m ≤ b / m := by
  have ha : a / m * m ≤ a := Int.ediv_mul_le _ (by omega)
  have hb : b < (b / m + 1) * m := Int.lt_ediv_add_one_mul_self _ hm
  by_contra h
  have hq : b / m + 1 ≤ a / m := by omega
  have hmul := mul_le_mul_of_nonneg_right hq hm.le
  omega

private theorem euclid_card_quotient_interval_le (a : ℤ) {d r : ℕ}
    (hd : 1 ≤ d) (hr : d ≤ r) :
    ((Finset.Icc ((a - (r : ℤ)) / (d : ℤ))
      ((a + (r : ℤ)) / (d : ℤ))).card : ℝ) ≤ 4 * (r : ℝ) / (d : ℝ) := by
  let l : ℤ := (a - (r : ℤ)) / (d : ℤ)
  let u : ℤ := (a + (r : ℤ)) / (d : ℤ)
  have hdZ : 0 < (d : ℤ) := by omega
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hdZ
  have hdr : (d : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlu : l ≤ u :=
    euclid_ediv_mono hdZ (by omega)
  have hcardZ : ((Finset.Icc l u).card : ℤ) = u + 1 - l := by
    rw [Int.card_Icc]
    omega
  have hcardR : ((Finset.Icc l u).card : ℝ) = (u : ℝ) + 1 - (l : ℝ) := by
    exact_mod_cast hcardZ
  have huZ : u * (d : ℤ) ≤ a + (r : ℤ) :=
    Int.ediv_mul_le _ (by omega)
  have hlZ : a - (r : ℤ) < (l + 1) * (d : ℤ) :=
    Int.lt_ediv_add_one_mul_self _ hdZ
  have huR : (u : ℝ) * (d : ℝ) ≤ (a : ℝ) + (r : ℝ) := by
    exact_mod_cast huZ
  have hlR : (a : ℝ) - (r : ℝ) < ((l : ℝ) + 1) * (d : ℝ) := by
    exact_mod_cast hlZ
  change ((Finset.Icc l u).card : ℝ) ≤ 4 * (r : ℝ) / (d : ℝ)
  rw [hcardR]
  apply (le_div_iff₀ hdR).mpr
  nlinarith

private def euclid_keyBox (a : Site) (d r : ℕ) : Finset Site :=
  Fintype.piFinset fun i =>
    Finset.Icc ((a i - (r : ℤ)) / (d : ℤ)) ((a i + (r : ℤ)) / (d : ℤ))

private theorem euclid_card_keyBox_le (a : Site) {d r : ℕ}
    (hd : 1 ≤ d) (hr : d ≤ r) :
    ((euclid_keyBox a d r).card : ℝ) ≤ (4 * (r : ℝ) / (d : ℝ)) ^ 3 := by
  unfold euclid_keyBox
  rw [Fintype.card_piFinset]
  push_cast
  calc
    (∏ i : Fin 3,
        ((Finset.Icc ((a i - (r : ℤ)) / (d : ℤ))
          ((a i + (r : ℤ)) / (d : ℤ))).card : ℝ))
        ≤ ∏ _i : Fin 3, (4 * (r : ℝ) / (d : ℝ)) := by
          apply Finset.prod_le_prod₀
          · intro i hi
            positivity
          · intro i hi
            exact euclid_card_quotient_interval_le (a i) hd hr
    _ = (4 * (r : ℝ) / (d : ℝ)) ^ 3 := by simp [div_pow]

/-- The number of cells that meet a set of sites in a cube of radius `M`. -/
theorem card_setKeys_le {d M : ℕ} (hd : 1 ≤ d) (hdM : d ≤ M) {x : Site} {S : Finset Site}
    (hS : S ⊆ closedCube x M) : ((setKeys d S).card : ℝ) ≤ (5 * M / d) ^ 3 := by
  have hdZ : 0 < (d : ℤ) := by omega
  have hsub : setKeys d S ⊆ euclid_keyBox x d M := by
    intro k hk
    obtain ⟨y, hy, hyk⟩ := Finset.mem_image.mp hk
    have hcoords : ∀ i, x i - (M : ℤ) ≤ y i ∧ y i ≤ x i + (M : ℤ) := by
      simpa only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] using hS hy
    rw [← hyk]
    simp only [euclid_keyBox, Fintype.mem_piFinset, Finset.mem_Icc,
      cellKey, Pi.zero_apply, sub_zero]
    intro i
    exact ⟨euclid_ediv_mono hdZ (hcoords i).1,
      euclid_ediv_mono hdZ (hcoords i).2⟩
  have hbase : 4 * (M : ℝ) / (d : ℝ) ≤ 5 * (M : ℝ) / (d : ℝ) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
    nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ (M : ℝ))]
  calc
    ((setKeys d S).card : ℝ) ≤ ((euclid_keyBox x d M).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub)
    _ ≤ (4 * (M : ℝ) / (d : ℝ)) ^ 3 :=
      euclid_card_keyBox_le x hd hdM
    _ ≤ (5 * M / d) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hbase 3

end IsingMag
