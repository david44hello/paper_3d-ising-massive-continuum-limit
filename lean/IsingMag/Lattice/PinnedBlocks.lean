-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.BlockSteps
public import IsingMag.Lattice.SmearCovariance

/-!
# Ranges between two blocks

Tools for the step from block covariances to constant assignments of blocks (Section 6.2).

* `stateRange_cube_le_general`: (3.7) for a cube of radius `n L` and cells of side `L`.
* `stateRange_eq_covar`: the range as a sum of two covariances.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β ε K : ℝ}

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (hA : AvgBounds β ε K)

include hβ hplus

/-- (3.7) for a cube of radius `n L`. -/
theorem stateRange_cube_le_general {c : ℝ} (hc : 0 ≤ c) (hfar : FarOdds β c) (g : Site → ℝ)
    (x : Site) {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) {F : (Site → Bool) → ℝ} (hF : IsLocal F)
    (hmono : Monotone F)
    (hdep : DependsOn F ((closedCube x (4 * (n * L)) : Finset Site) : Set Site)ᶜ) {Y : ℝ}
    (hY : ∀ z, dist z x = ((3 * (n * L) : ℕ) : ℝ) → stateRange β g (closedCube z L) F ≤ Y)
    (hY0 : 0 ≤ Y) :
    stateRange β g (closedCube x (n * L)) F
      ≤ (12 * n) ^ 3 * (2 * (Real.exp c * (Real.exp c - 1))) * Y := by
  have hnL : 1 ≤ n * L := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hnL0 : (0 : ℝ) < ((n * L : ℕ) : ℝ) := by exact_mod_cast hnL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hodds : ∀ S ⊆ shell x (3 * (n * L)), OddsBound β (closedCube x (n * L)) S c := fun S hS =>
    hfar x (n * L) _ S hnL Subset.rfl fun y hy => by
      rw [mem_shell.mp (hS hy), Nat.cast_mul 3 (n * L)]; norm_num
  have hexp : 0 ≤ Real.exp c * (Real.exp c - 1) :=
    mul_nonneg (Real.exp_pos c).le (by linarith [Real.add_one_le_exp c])
  refine (stateRange_le_reveal hβ hplus g (B := closedCube x (n * L)) (S := shell x (3 * (n * L)))
    (I := {u : Site | dist u x < ((3 * (n * L) : ℕ) : ℝ)})
    (fun y hy => by
      have := mem_closedCube.mp hy
      show dist y x < ((3 * (n * L) : ℕ) : ℝ)
      rw [Nat.cast_mul 3 (n * L), Nat.cast_ofNat]
      linarith)
    (fun y hy => inside_not_mem_shell hy) (fun u hu w huw => shell_separates hu huw)
    (shellKeys x L (3 * (n * L))) (patch x L (3 * (n * L)))
    (fun k _ => patch_subset_shell x L _ k)
    (fun y hy => exists_mem_patch L hy) (b := fun _ => c) (c := c) (fun _ _ => hc)
    (fun k _ => hodds _ (patch_subset_shell x L _ k)) (hodds _ Subset.rfl)
    hF.continuous hmono (dependsOn_mono_set (fun y hy => ?_) hdep)).trans ?_
  · intro hy'
    refine hy (mem_coe.mpr (mem_closedCube.mpr ?_))
    have : dist y x < ((3 * (n * L) : ℕ) : ℝ) := hy'
    rw [Nat.cast_mul 3 (n * L), Nat.cast_ofNat] at this
    rw [Nat.cast_mul 4 (n * L), Nat.cast_ofNat]
    linarith
  · have hterm : ∀ k ∈ shellKeys x L (3 * (n * L)),
        2 * (Real.exp c * (Real.exp c - 1)) * stateRange β g (patch x L (3 * (n * L)) k) F
          ≤ 2 * (Real.exp c * (Real.exp c - 1)) * Y := fun k hk =>
      mul_le_mul_of_nonneg_left ((stateRange_mono hβ hplus g (patch_subset_closedCube hL hk)
        hF.continuous hmono).trans (hY _ (dist_patchCentre hk))) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard := card_shellKeys_le (x := x) (d := L) (v := 3 * (n * L)) hL
      ((Nat.le_mul_of_pos_left L (by omega)).trans (Nat.le_mul_of_pos_left _ (by norm_num)))
    have h12 : (4 * ((3 * (n * L) : ℕ) : ℝ) / L) ^ 3 = (12 * n) ^ 3 := by
      push_cast
      congr 1
      field_simp
      ring
    rw [h12] at hcard
    rw [mul_assoc ((12 * (n : ℝ)) ^ 3)]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem continuous_agreeOn (V : Finset Site) (e : Bool) :
    Continuous (agreeOn (V : Set Site) fun _ => e) := by
  have : (agreeOn (V : Set Site) fun _ => e)
      = fun σ => (if e then 1 else -1) * signedAgree V e σ := by
    funext σ; cases e <;> simp [signedAgree]
  rw [this]
  exact continuous_const.mul (isLocal_of_dependsOn (dependsOn_signedAgree V e)).continuous

theorem stateExpect_agreeOn_pos' (g : Site → ℝ) (V : Finset Site) (e : Bool) :
    0 < stateExpect β g (agreeOn V fun _ => e) :=
  stateExpect_agreeOn_pos (β := β) hβ hplus g
    (l := atTop) (Λ := fun n : ℕ => cube n) (G := fun _ => g)
    (fun m => eventually_cube_subset m) (fun _ => Eventually.of_forall fun _ _ _ => rfl) V e

theorem stateRange_eq_expect (g : Site → ℝ) (V : Finset Site) (F : (Site → Bool) → ℝ) :
    stateRange β g V F
      = stateExpect β g (fun σ => agreeOn V (fun _ => true) σ * F σ)
          / stateExpect β g (agreeOn V fun _ => true)
        - stateExpect β g (fun σ => agreeOn V (fun _ => false) σ * F σ)
          / stateExpect β g (agreeOn V fun _ => false) := by
  rw [stateRange, pinnedRange, setIntegral_agree, setIntegral_agree]; rfl

theorem covar_signedAgree (g : Site → ℝ) (V : Finset Site) (e : Bool) {F : (Site → Bool) → ℝ}
    (hF : Continuous F) :
    covar β g (signedAgree V e) F = (if e then 1 else -1)
      * (stateExpect β g (fun σ => agreeOn V (fun _ => e) σ * F σ)
        - stateExpect β g (agreeOn V fun _ => e) * stateExpect β g F) := by
  have hs : Continuous (signedAgree V e) :=
    (isLocal_of_dependsOn (dependsOn_signedAgree V e)).continuous
  rw [covar_eq β g hs hF]
  have e1 : stateExpect β g (fun σ => signedAgree V e σ * F σ)
      = (if e then 1 else -1) * stateExpect β g (fun σ => agreeOn V (fun _ => e) σ * F σ) := by
    rw [stateExpect, stateExpect, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun σ => by simp only [signedAgree]; ring)
  have e2 : stateExpect β g (signedAgree V e)
      = (if e then 1 else -1) * stateExpect β g (agreeOn V fun _ => e) := by
    rw [stateExpect, stateExpect, ← integral_const_mul]
    rfl
  rw [e1, e2]
  ring

/-- The range as a sum of two covariances. -/
theorem stateRange_eq_covar (g : Site → ℝ) (V : Finset Site) {F : (Site → Bool) → ℝ}
    (hF : Continuous F) :
    stateRange β g V F
      = covar β g (signedAgree V true) F / stateExpect β g (agreeOn V fun _ => true)
        + covar β g (signedAgree V false) F / stateExpect β g (agreeOn V fun _ => false) := by
  have hT := (stateExpect_agreeOn_pos' hβ hplus g V true).ne'
  have hFp := (stateExpect_agreeOn_pos' hβ hplus g V false).ne'
  rw [stateRange_eq_expect hβ hplus, covar_signedAgree hβ hplus g V true hF,
    covar_signedAgree hβ hplus g V false hF]
  simp only [if_true, Bool.false_eq_true, if_false]
  field_simp
  ring

/-- The covariance of a constant assignment with an increasing function. -/
theorem covar_signedAgree_le (g : Site → ℝ) (V : Finset Site) (e : Bool) {F : (Site → Bool) → ℝ}
    (hF : Continuous F) (hmono : Monotone F) :
    covar β g (signedAgree V e) F
      ≤ stateRange β g V F * stateExpect β g (agreeOn V fun _ => e) := by
  refine (le_abs_self _).trans ?_
  have h1 : |(if e then (1 : ℝ) else -1)| = 1 := by cases e <;> simp
  rw [covar_signedAgree hβ hplus g V e hF, abs_mul, h1, one_mul]
  exact abs_mean_agree_sub_le hβ hplus g V e hF hmono

/-- The variance of a nonnegative combination of spins is at most its zero-field value. -/
theorem covar_linearSum_self_le (g : Site → ℝ) (Q : Finset Site) {d : Site → ℝ}
    (hd : ∀ x ∈ Q, 0 ≤ d x) : covar β g (linearSum Q d) (linearSum Q d) ≤ quadForm β Q d :=
  le_of_tendsto' (tendsto_boxCov_cube hβ hplus g
    (isLocal_of_dependsOn (dependsOn_linearSum Q d)).continuous
    (isLocal_of_dependsOn (dependsOn_linearSum Q d)).continuous) fun n =>
      boxCov_linearSum_le hβ (cube n) g Q hd

include hA

end State

end IsingMag
