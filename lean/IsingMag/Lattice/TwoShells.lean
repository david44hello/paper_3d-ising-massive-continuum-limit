-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.BlockSteps
public import IsingMag.Lattice.RevealExchange

/-!
# Propagation over two shells (Section 6.3)

`F` is an increasing function of finitely many spins far from the centre `w`.

* `stateRange_le_inner`: on the inner shell the roles are exchanged, and the decay (6.3) of the
  normalized indicators bounds the range of `F` on a block by its range on a ball.
* `stateRange_le_outer`: on the outer shell the odds are bounded, and the range of `F` on the ball is
  at most a constant times its ranges on blocks with centres on that shell.
* `rate_below`: the two bounds give a contraction, and its iteration gives exponential decay of the
  pair covariance at every rate below the rate `m` of (6.3).
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

/-! ### Geometry -/

theorem dist_le_siteNorm (y w : Site) : dist y w ≤ siteNorm (y - w) := by
  rw [dist_eq_norm]; exact norm_le_siteNorm _

theorem siteNorm_le_dist (y w : Site) : siteNorm (y - w) ≤ 2 * dist y w := by
  rw [dist_eq_norm]; exact siteNorm_le_two_mul _

theorem siteNorm_triangle (x y z : Site) : siteNorm (x - z) ≤ siteNorm (x - y) + siteNorm (y - z) := by
  have h := siteNorm_add_le (x - y) (y - z)
  rwa [sub_add_sub_cancel] at h

/-- The number of patches of side `a` on a shell of radius `s`, when `a` and `s` have the orders
`lam R` and `r R`. -/
theorem card_shellPatches_le {a : ℕ} {w : Site} {lam r R s : ℝ} (hlam : 0 < lam) (hr : 0 < r)
    (ha1 : 1 ≤ a) (ha : lam * R / 2 ≤ a) (has : (a : ℝ) ≤ s) (hs : s + 2 ≤ 4 * (r * R)) :
    ((setKeys a (euclidShell w s)).card : ℝ) ≤ (40 * r / lam) ^ 3 := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  have hs1 : 0 ≤ s + 1 := by linarith
  set M : ℕ := ⌈s + 1⌉₊ with hM
  have hM1 : s + 1 ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) < s + 1 + 1 := Nat.ceil_lt_add_one hs1
  have haM : a ≤ M := by
    have : (a : ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hsub : euclidShell w s ⊆ closedCube w M := fun y hy => by
    have h1 := (mem_euclidShell.mp hy).2
    exact mem_closedCube.mpr ((dist_le_siteNorm y w).trans (by linarith))
  refine (card_setKeys_le ha1 haM hsub).trans ?_
  have h2 : 5 * (M : ℝ) / a ≤ 40 * r / lam := by
    rw [div_le_div_iff₀ ha0 hlam]
    calc 5 * (M : ℝ) * lam ≤ 5 * (4 * (r * R)) * lam := by
          refine mul_le_mul_of_nonneg_right ?_ hlam.le
          linarith
      _ = 40 * r * (lam * R / 2) := by ring
      _ ≤ 40 * r * a := mul_le_mul_of_nonneg_left ha (by positivity)
  exact pow_le_pow_left₀ (by positivity) h2 3

/-! ### The two shells -/

section State

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- **The inner shell**, with the roles exchanged. -/
theorem stateRange_le_inner (h : ℝ) {w : Site} {a : ℕ} {s N δ : ℝ} (ha : 1 ≤ a)
    (has : 2 * (a : ℝ) < s) (hδ : 0 ≤ δ)
    (hdecay : ∀ z : Site, s ≤ siteNorm z → ∀ e : Bool,
      stateRange β (constField h) (closedCube z a) (signedAgree (closedCube 0 a) e)
        ≤ δ * stateExpect β (constField h) (agreeOn (closedCube 0 a : Finset Site) fun _ => e))
    (hN : ((setKeys a (euclidShell w s)).card : ℝ) ≤ N) {F : (Site → Bool) → ℝ} (hF : Continuous F)
    (hmono : Monotone F) (hdep : DependsOn F {x : Site | s ≤ siteNorm (x - w)}) :
    stateRange β (constField h) (closedCube w a) F
      ≤ N * (2 * δ) * stateRange β (constField h) (euclidBall w (s + 1)) F := by
  have hE := stateRange_nonneg hβ hplus (constField h) (euclidBall w (s + 1)) hF hmono
  have hreveal := stateRange_le_exchange hβ hplus (constField h) (B := closedCube w a)
    (S := euclidShell w s) (E := euclidBall w (s + 1)) (I := {u : Site | siteNorm (u - w) < s})
    (fun y hy => by
      have h1 := mem_closedCube.mp (mem_coe.mp hy)
      have h2 := siteNorm_le_dist y w
      show siteNorm (y - w) < s
      linarith)
    (fun y hy => mem_euclidBall.mpr (mem_euclidShell.mp hy).2)
    (fun u hu v huv => euclidShell_separates hu huv)
    (setKeys a (euclidShell w s)) (setPatch a (euclidShell w s))
    (fun k _ => setPatch_subset a _ k) (fun y hy => exists_mem_setPatch a hy) hF hmono
    (dependsOn_mono_set (fun y hy hy' => by
      have h1 : s ≤ siteNorm (y - w) := hy
      have h2 : siteNorm (y - w) < s := hy'
      linarith) hdep)
  have hone : ∀ k ∈ setKeys a (euclidShell w s), ∀ e : Bool,
      stateRange β (constField h) (setPatch a (euclidShell w s) k) (signedAgree (closedCube w a) e)
        / stateExpect β (constField h) (agreeOn (closedCube w a : Finset Site) fun _ => e) ≤ δ := by
    intro k hk e
    rw [div_le_iff₀ (stateExpect_const_pos hβ hplus _ _ e)]
    refine (stateRange_mono hβ hplus _ (setPatch_subset_closedCube ha hk)
      (continuous_signedAgree _ e) (signedAgree_mono _ e)).trans ?_
    obtain ⟨h1, h2⟩ := stateRange_signedAgree_translate hβ hplus h w
      (setCentre a (euclidShell w s) k) a e
    rw [h1, h2]
    exact hdecay _ (mem_euclidShell.mp (setCentre_mem hk)).1 e
  refine hreveal.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hE
  refine (Finset.sum_le_sum fun k hk => add_le_add (hone k hk true) (hone k hk false)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← two_mul]
  exact mul_le_mul_of_nonneg_right hN (by positivity)

/-- **The outer shell**, with bounded odds. -/
theorem stateRange_le_outer (g : Site → ℝ) {w : Site} {a : ℕ} {s s' N c Y : ℝ} (ha : 1 ≤ a)
    (hs : s ≤ s') (hc : 0 ≤ c) (hodds : OddsBound β (euclidBall w s) (euclidShell w s') c)
    (hN : ((setKeys a (euclidShell w s')).card : ℝ) ≤ N) {F : (Site → Bool) → ℝ}
    (hF : Continuous F) (hmono : Monotone F) (hdep : DependsOn F {x : Site | s' ≤ siteNorm (x - w)})
    (hY0 : 0 ≤ Y) (hY : ∀ z ∈ euclidShell w s', stateRange β g (closedCube z a) F ≤ Y) :
    stateRange β g (euclidBall w s) F
      ≤ N * (2 * (Real.exp c * (Real.exp c - 1))) * Y := by
  have hexp : 0 ≤ Real.exp c * (Real.exp c - 1) :=
    mul_nonneg (Real.exp_pos c).le (by linarith [Real.add_one_le_exp c])
  have hreveal := stateRange_le_reveal hβ hplus g (B := euclidBall w s) (S := euclidShell w s')
    (I := {u : Site | siteNorm (u - w) < s'})
    (fun y hy => lt_of_lt_of_le (mem_euclidBall.mp (mem_coe.mp hy)) hs)
    (fun y hy hy' => by
      have h1 := (mem_euclidShell.mp hy).1
      have h2 : siteNorm (y - w) < s' := hy'
      linarith)
    (fun u hu v huv => euclidShell_separates hu huv)
    (setKeys a (euclidShell w s')) (setPatch a (euclidShell w s'))
    (fun k _ => setPatch_subset a _ k) (fun y hy => exists_mem_setPatch a hy)
    (b := fun _ => c) (c := c) (fun _ _ => hc)
    (fun k _ Λ D g' τ hD => hodds Λ D g' τ (hD.trans (setPatch_subset a _ k))) hodds hF hmono
    (dependsOn_mono_set (fun y hy hy' => by
      have h1 : s' ≤ siteNorm (y - w) := hy
      have h2 : siteNorm (y - w) < s' := hy'
      linarith) hdep)
  refine hreveal.trans ?_
  refine (Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    ((stateRange_mono hβ hplus g (setPatch_subset_closedCube ha hk) hF hmono).trans
      (hY _ (setCentre_mem hk))) (by positivity)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc N]
  exact mul_le_mul_of_nonneg_right hN (by positivity)

/-- The pair covariance against the range of the far spin on a block at the origin. -/
theorem abs_pairCov_le_range (h : ℝ) (x : Site) (a : ℕ) :
    |pairCov β h x| ≤ stateRange β (constField h) (closedCube 0 a) fun σ => spin (σ x) := by
  have hc0 := continuous_spin_apply (0 : Site)
  have hcx := continuous_spin_apply x
  have hD := stateRange_nonneg hβ hplus (constField h) (closedCube 0 a) hcx (spin_monotone x)
  have hsymm : pairCov β h x
      = covar β (constField h) (fun σ => spin (σ x)) fun σ => spin (σ 0) := by
    rw [pairCov, covar_eq β _ hc0 hcx, covar_eq β _ hcx hc0, mul_comm]
    congr 2
    funext σ
    ring
  have hvar : covar β (constField h) (fun σ => spin (σ 0)) (fun σ => spin (σ 0)) ≤ 1 := by
    rw [covar_eq β _ hc0 hc0]
    have h1 : (fun σ : Site → Bool => spin (σ 0) * spin (σ 0)) = fun _ => 1 := by
      funext σ
      cases σ 0 <;> norm_num [spin]
    have h2 : stateExpect β (constField h) (fun _ => (1 : ℝ)) = 1 := by simp [stateExpect]
    rw [h1, h2]
    nlinarith [mul_self_nonneg (stateExpect β (constField h) fun σ => spin (σ 0))]
  have hcov := abs_covar_le_range_mul hβ hplus (constField h) (closedCube 0 a) hcx (spin_monotone x)
    (Z := fun σ => spin (σ 0)) (dependsOn_mono_set (fun y hy => by
      rw [Set.mem_singleton_iff.mp hy]
      exact mem_coe.mpr (mem_closedCube.mpr (by rw [dist_self]; exact Nat.cast_nonneg a)))
      (dependsOn_spin 0))
  rw [hsymm]
  refine hcov.trans ?_
  have hsqrt : √(covar β (constField h) (fun σ => spin (σ 0)) fun σ => spin (σ 0)) ≤ 1 :=
    Real.sqrt_le_one.mpr hvar
  exact (mul_le_mul_of_nonneg_left hsqrt hD).trans (mul_one _).le

end State

/-! ### Iteration -/

/-- A quantity `f w ≤ 2` that contracts by the factor `q` in steps of length `D`, as long as the
distance from `x` is at least `ℓ`. -/
theorem iterate_contraction {f : Site → ℝ} {x : Site} {q ℓ D : ℝ} (hq : 0 ≤ q) (hD : 0 ≤ D)
    (hf : ∀ w, f w ≤ 2)
    (hstep : ∀ w, ℓ ≤ siteNorm (x - w) → ∀ Y, 0 ≤ Y → (∀ z, siteNorm (z - w) ≤ D → f z ≤ Y) →
      f w ≤ q * Y) (k : ℕ) :
    ∀ w, ℓ + k * D ≤ siteNorm (x - w) → f w ≤ q ^ k * 2 := by
  induction k with
  | zero => intro w _; simpa using hf w
  | succ k ih =>
    intro w hw
    push_cast at hw
    have hkD : 0 ≤ (k : ℝ) * D := mul_nonneg (Nat.cast_nonneg k) hD
    have h1 := hstep w (by nlinarith) (q ^ k * 2) (by positivity) fun z hz => ih z (by
      have h2 := siteNorm_triangle x z w
      nlinarith)
    exact h1.trans (le_of_eq (by rw [pow_succ]; ring))

/-- For large `r` the polynomial number of patches loses against the exponential decay. -/
theorem exists_large_radius {A κ : ℝ} (hκ : 0 < κ) (r₀ : ℝ) :
    ∃ r : ℝ, r₀ < r ∧ A * r ^ 6 * Real.exp (-(κ * r)) ≤ 1 := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 6 κ hκ).const_mul A
  rw [mul_zero] at h
  obtain ⟨r, h1, h2⟩ := ((h.eventually_lt_const one_pos).and (eventually_gt_atTop r₀)).exists
  refine ⟨r, h2, le_trans (le_of_eq ?_) h1.le⟩
  have h3 : r ^ (6 : ℝ) = r ^ 6 := by norm_cast
  rw [h3, neg_mul, mul_assoc]

end IsingMag
