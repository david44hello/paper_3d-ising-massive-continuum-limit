-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Averages

/-!
# Patches of a cubic shell

The shell of radius `v` about a site is cut by a grid of cells of side `d`.  Every patch lies in a
cube of radius `d` about one of its sites.  Two counts are needed: the number of patches of a shell,
and the number of patches of all shells whose centre is near a given site.
-/

@[expose] public section

open Finset

namespace IsingMag

/-- The sites at maximum distance exactly `v` from `x`. -/
def shell (x : Site) (v : ℕ) : Finset Site :=
  (closedCube x v).filter fun y => ∃ i, |y i - x i| = (v : ℤ)

/-- The cell of a site in the grid of side `d` with corner `x`. -/
def cellKey (x : Site) (d : ℕ) (y : Site) : Site := fun i => (y i - x i) / (d : ℤ)

/-- The cells that meet the shell. -/
def shellKeys (x : Site) (d v : ℕ) : Finset Site := (shell x v).image (cellKey x d)

/-- The part of the shell in the cell `k`. -/
def patch (x : Site) (d v : ℕ) (k : Site) : Finset Site := (shell x v).filter fun y => cellKey x d y = k

open scoped Classical in
/-- A site of the patch. -/
noncomputable def patchCentre (x : Site) (d v : ℕ) (k : Site) : Site :=
  if h : (patch x d v k).Nonempty then h.choose else x

private theorem patches_mem_closedCube_iff {x y : Site} {r : ℕ} :
    y ∈ closedCube x r ↔ ∀ i, |y i - x i| ≤ (r : ℤ) := by
  simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · intro h i
    rcases h i with ⟨hl, hu⟩
    exact abs_le.mpr ⟨by omega, by omega⟩
  · intro h i
    rcases abs_le.mp (h i) with ⟨hl, hu⟩
    exact ⟨by omega, by omega⟩

theorem mem_shell {x y : Site} {v : ℕ} : y ∈ shell x v ↔ dist y x = v := by
  classical
  constructor
  · intro hy
    rcases Finset.mem_filter.mp hy with ⟨hyC, i, hi⟩
    have hcoord : dist (y i) (x i) = (v : ℝ) := by
      simpa [Int.dist_eq, Int.cast_abs, Int.cast_sub] using
        congrArg (fun z : ℤ => (z : ℝ)) hi
    apply le_antisymm (mem_closedCube.mp hyC)
    calc
      (v : ℝ) = dist (y i) (x i) := hcoord.symm
      _ ≤ dist y x := dist_le_pi_dist _ _ _
  · intro h
    have hyC : y ∈ closedCube x v := mem_closedCube.mpr h.le
    refine Finset.mem_filter.mpr ⟨hyC, ?_⟩
    by_cases hv : v = 0
    · have hyx : y = x := dist_eq_zero.mp (by simpa [hv] using h)
      subst y
      exact ⟨0, by simp [hv]⟩
    · by_contra hnone
      have hsmall : ∀ i, |y i - x i| ≤ ((v - 1 : ℕ) : ℤ) := by
        intro i
        have hi := (patches_mem_closedCube_iff.mp hyC) i
        have hne : |y i - x i| ≠ (v : ℤ) := by
          intro he
          exact hnone ⟨i, he⟩
        omega
      have hdist : dist y x ≤ ((v - 1 : ℕ) : ℝ) :=
        mem_closedCube.mp (patches_mem_closedCube_iff.mpr hsmall)
      have hvlt : ((v - 1 : ℕ) : ℝ) < (v : ℝ) := by
        exact_mod_cast (show v - 1 < v by omega)
      linarith

theorem patchCentre_mem {x : Site} {d v : ℕ} {k : Site} (hk : k ∈ shellKeys x d v) :
    patchCentre x d v k ∈ patch x d v k := by
  classical
  rcases Finset.mem_image.mp hk with ⟨y, hy, hyk⟩
  have hp : (patch x d v k).Nonempty :=
    ⟨y, Finset.mem_filter.mpr ⟨hy, hyk⟩⟩
  simpa only [patchCentre, dif_pos hp] using hp.choose_spec

theorem dist_patchCentre {x : Site} {d v : ℕ} {k : Site} (hk : k ∈ shellKeys x d v) :
    dist (patchCentre x d v k) x = v := by
  exact mem_shell.mp (Finset.mem_filter.mp (patchCentre_mem hk)).1

theorem patch_subset_shell (x : Site) (d v : ℕ) (k : Site) : patch x d v k ⊆ shell x v := by
  intro y hy
  exact (Finset.mem_filter.mp hy).1

theorem exists_mem_patch {x : Site} (d : ℕ) {v : ℕ} {y : Site} (hy : y ∈ shell x v) :
    ∃ k ∈ shellKeys x d v, y ∈ patch x d v k := by
  refine ⟨cellKey x d y, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
  · exact Finset.mem_filter.mpr ⟨hy, rfl⟩

private theorem patches_abs_sub_le_of_ediv_eq {a b m : ℤ} (hm : 0 < m)
    (h : a / m = b / m) : |a - b| ≤ m := by
  have ha_lo : a / m * m ≤ a := Int.ediv_mul_le _ (by omega)
  have ha_hi : a < (a / m + 1) * m := Int.lt_ediv_add_one_mul_self _ hm
  have hb_lo : b / m * m ≤ b := Int.ediv_mul_le _ (by omega)
  have hb_hi : b < (b / m + 1) * m := Int.lt_ediv_add_one_mul_self _ hm
  rw [h] at ha_lo ha_hi
  apply abs_le.mpr
  constructor <;> nlinarith

theorem patch_subset_closedCube {x : Site} {d v : ℕ} (hd : 1 ≤ d) {k : Site}
    (hk : k ∈ shellKeys x d v) : patch x d v k ⊆ closedCube (patchCentre x d v k) d := by
  intro y hy
  have hykey : cellKey x d y = k := (Finset.mem_filter.mp hy).2
  have hckey : cellKey x d (patchCentre x d v k) = k :=
    (Finset.mem_filter.mp (patchCentre_mem hk)).2
  apply patches_mem_closedCube_iff.mpr
  intro i
  have hq :
      (y i - x i) / (d : ℤ) =
        (patchCentre x d v k i - x i) / (d : ℤ) :=
    congrFun (hykey.trans hckey.symm) i
  have hd' : 0 < (d : ℤ) := by omega
  have hbound := patches_abs_sub_le_of_ediv_eq hd' hq
  have hcancel :
      (y i - x i) - (patchCentre x d v k i - x i) =
        y i - patchCentre x d v k i := by
    ring
  rwa [hcancel] at hbound

/-- A neighbour of an inner site is an inner site or lies on the shell. -/
theorem shell_separates {x u w : Site} {v : ℕ} (hu : dist u x < v) (h : Adjacent u w) :
    dist w x < v ∨ w ∈ shell x v := by
  have huC : u ∈ closedCube x v := mem_closedCube.mpr hu.le
  have hinner : ∀ i, |u i - x i| < (v : ℤ) := by
    intro i
    have hle := (patches_mem_closedCube_iff.mp huC) i
    have hne : |u i - x i| ≠ (v : ℤ) := by
      intro he
      have hus : u ∈ shell x v :=
        Finset.mem_filter.mpr ⟨huC, ⟨i, he⟩⟩
      have heq := mem_shell.mp hus
      linarith
    omega
  have hstep : ∀ i, |u i - w i| ≤ (1 : ℤ) := by
    intro i
    calc
      |u i - w i| ≤ ∑ j, |u j - w j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (u j - w j))
          (Finset.mem_univ i)
      _ = 1 := h
  have hwcoords : ∀ i, |w i - x i| ≤ (v : ℤ) := by
    intro i
    have htri := abs_add_le (w i - u i) (u i - x i)
    have hcancel : (w i - u i) + (u i - x i) = w i - x i := by
      ring
    rw [hcancel, abs_sub_comm (w i) (u i)] at htri
    have hstepi := hstep i
    have hinneri := hinner i
    omega
  have hw : dist w x ≤ (v : ℝ) :=
    mem_closedCube.mp (patches_mem_closedCube_iff.mpr hwcoords)
  rcases lt_or_eq_of_le hw with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr (mem_shell.mpr heq)

private theorem patches_ediv_mono {a b m : ℤ} (hm : 0 < m) (hab : a ≤ b) :
    a / m ≤ b / m := by
  have ha : a / m * m ≤ a := Int.ediv_mul_le _ (by omega)
  have hb : b < (b / m + 1) * m := Int.lt_ediv_add_one_mul_self _ hm
  by_contra h
  have hq : b / m + 1 ≤ a / m := by omega
  have hmul := mul_le_mul_of_nonneg_right hq hm.le
  omega

private theorem patches_card_quotient_interval_le (a : ℤ) {d r : ℕ}
    (hd : 1 ≤ d) (hr : d ≤ r) :
    ((Finset.Icc ((a - (r : ℤ)) / (d : ℤ))
      ((a + (r : ℤ)) / (d : ℤ))).card : ℝ) ≤ 4 * (r : ℝ) / (d : ℝ) := by
  let l : ℤ := (a - (r : ℤ)) / (d : ℤ)
  let u : ℤ := (a + (r : ℤ)) / (d : ℤ)
  have hdZ : 0 < (d : ℤ) := by omega
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hdZ
  have hdr : (d : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlu : l ≤ u :=
    patches_ediv_mono hdZ (by omega)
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

private def patches_keyBox (a : Site) (d r : ℕ) : Finset Site :=
  Fintype.piFinset fun i =>
    Finset.Icc ((a i - (r : ℤ)) / (d : ℤ)) ((a i + (r : ℤ)) / (d : ℤ))

private theorem patches_card_keyBox_le (a : Site) {d r : ℕ}
    (hd : 1 ≤ d) (hr : d ≤ r) :
    ((patches_keyBox a d r).card : ℝ) ≤ (4 * (r : ℝ) / (d : ℝ)) ^ 3 := by
  unfold patches_keyBox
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
            exact patches_card_quotient_interval_le (a i) hd hr
    _ = (4 * (r : ℝ) / (d : ℝ)) ^ 3 := by simp [div_pow]

private theorem patches_card_keys_near_le (s : Finset Site) (x z : Site) {d r : ℕ}
    (hd : 1 ≤ d) (hr : d ≤ r)
    (hs : ∀ k ∈ s, ∃ c : Site, cellKey x d c = k ∧ dist c z ≤ (r : ℝ)) :
    (s.card : ℝ) ≤ (4 * (r : ℝ) / (d : ℝ)) ^ 3 := by
  have hdZ : 0 < (d : ℤ) := by omega
  have hsub : s ⊆ patches_keyBox (z - x) d r := by
    intro k hk
    obtain ⟨c, hck, hc⟩ := hs k hk
    have hcoords := patches_mem_closedCube_iff.mp (mem_closedCube.mpr hc)
    rw [← hck]
    change cellKey x d c ∈ Fintype.piFinset
      (fun i : Fin 3 =>
        Finset.Icc (((z - x) i - (r : ℤ)) / (d : ℤ))
          (((z - x) i + (r : ℤ)) / (d : ℤ)))
    rw [Fintype.mem_piFinset]
    intro i
    apply Finset.mem_Icc.mpr
    change
      (z i - x i - (r : ℤ)) / (d : ℤ) ≤ (c i - x i) / (d : ℤ) ∧
        (c i - x i) / (d : ℤ) ≤ (z i - x i + (r : ℤ)) / (d : ℤ)
    rcases abs_le.mp (hcoords i) with ⟨hlo, hhi⟩
    constructor
    · exact patches_ediv_mono hdZ (by omega)
    · exact patches_ediv_mono hdZ (by omega)
  calc
    (s.card : ℝ) ≤ ((patches_keyBox (z - x) d r).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub)
    _ ≤ (4 * (r : ℝ) / (d : ℝ)) ^ 3 :=
      patches_card_keyBox_le (z - x) hd hr

/-- The number of patches of one shell. -/
theorem card_shellKeys_le {x : Site} {d v : ℕ} (hd : 1 ≤ d) (hdv : d ≤ v) :
    ((shellKeys x d v).card : ℝ) ≤ (4 * v / d) ^ 3 := by
  apply patches_card_keys_near_le (shellKeys x d v) x x hd hdv
  intro k hk
  rcases Finset.mem_image.mp hk with ⟨c, hc, hck⟩
  exact ⟨c, hck, (mem_shell.mp hc).le⟩

end IsingMag
