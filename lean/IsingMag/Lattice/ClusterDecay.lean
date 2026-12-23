-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PointSteps
public import IsingMag.Lattice.PairingCompare
public import IsingMag.Lattice.PairBounds
public import IsingMag.Lattice.MirrorDecay

/-!
# Exponential decay of the correlation of two groups of spins

Two groups of sites are separated by a gap of length `D ≥ R` in one coordinate.  Then, for all `R ≥ R₀`,
the scaled moment of all spins differs from the product of the scaled moments of the groups by at most
`C exp (-c D / R)` times the pairing weights of the groups.

* `covar_spinBlock_sq_le`: reflection in the middle of the gap and the inequality of Cauchy and Schwarz
  bound the covariance by the reflected moments of each group, with the factor `exp (-2 m μ)`.
* `cluster_decay`: the result.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {ι : Type} [Fintype ι] [LinearOrder ι]

/-! ### Products of spins -/

/-- The product of the spins at the sites `y a`, `a ∈ I`. -/
noncomputable def spinBlock (y : ι → Site) (I : Finset ι) (σ : Site → Bool) : ℝ :=
  ∏ a ∈ I, spin (σ (y a))

omit [Fintype ι] [LinearOrder ι] in
theorem continuous_spinBlock (y : ι → Site) (I : Finset ι) : Continuous (spinBlock y I) :=
  continuous_finset_prod _ fun a _ => continuous_spin_apply (y a)

omit [Fintype ι] [LinearOrder ι] in
theorem abs_spinBlock (y : ι → Site) (I : Finset ι) (σ : Site → Bool) : |spinBlock y I σ| = 1 := by
  rw [spinBlock, Finset.abs_prod]
  exact Finset.prod_eq_one fun a _ => abs_spin _

omit [Fintype ι] [LinearOrder ι] in
theorem dominated_spinBlock (y : ι → Site) (I : Finset ι) :
    Dominated (I.image y) (fun _ => 1) (spinBlock y I) := by
  refine dominated_of_bounded (fun σ τ h => ?_) fun σ => (abs_spinBlock y I σ).le
  exact Finset.prod_congr rfl fun a ha => by
    rw [h (y a) (Finset.mem_coe.mpr (Finset.mem_image_of_mem y ha))]

omit [Fintype ι] [LinearOrder ι] in
theorem onRight_spinBlock {y : ι → Site} {I : Finset ι} (hy : ∀ a ∈ I, 0 < y a 0) :
    OnRight (spinBlock y I) := fun σ τ h =>
  Finset.prod_congr rfl fun a ha => by rw [h (y a) (hy a ha)]

theorem norm_mirror (x : Site) : ‖mirror x‖ = ‖x‖ := by
  have h : ∀ x : Site, ‖mirror x‖ ≤ ‖x‖ := fun x => by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => ?_
    simp only [mirror]
    split_ifs
    · rw [norm_neg]; exact norm_le_pi_norm x i
    · exact norm_le_pi_norm x i
  refine le_antisymm (h x) ?_
  have h1 := h (mirror x)
  rwa [mirror_mirror] at h1

theorem mirror_sub (x y : Site) : mirror x - mirror y = mirror (x - y) := by
  funext i
  simp only [mirror, Pi.sub_apply]
  split_ifs
  · ring
  · rfl

/-! ### Reflection in the middle of a gap -/

section State

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

theorem stateExpect_const (β : ℝ) (g : Site → ℝ) (c : ℝ) : stateExpect β g (fun _ => c) = c := by
  simp [stateExpect]

/-- The mean of a product with one centred factor is a covariance. -/
theorem stateExpect_centred_mul (β : ℝ) (g : Site → ℝ) {X Y : (Site → Bool) → ℝ} (hX : Continuous X)
    (hY : Continuous Y) (a : ℝ) :
    stateExpect β g (fun σ => (X σ - a) * (Y σ - stateExpect β g Y)) = covar β g X Y := by
  set m := stateExpect β g Y with hm
  have h1 : (fun σ => (X σ - a) * (Y σ - m))
      = fun σ => (X σ * Y σ - m * X σ) - (a * Y σ - a * m) := by
    funext σ; ring
  have hmul : ∀ (c : ℝ) (F : (Site → Bool) → ℝ), stateExpect β g (fun σ => c * F σ)
      = c * stateExpect β g F := fun c F => integral_const_mul _ _
  have c1 : Continuous fun σ => X σ * Y σ := hX.mul hY
  have c2 : Continuous fun σ => m * X σ := continuous_const.mul hX
  have c3 : Continuous fun σ => a * Y σ := continuous_const.mul hY
  have c4 : Continuous fun _ : Site → Bool => a * m := continuous_const
  have c12 : Continuous fun σ => X σ * Y σ - m * X σ := c1.sub c2
  have c34 : Continuous fun σ => a * Y σ - a * m := c3.sub c4
  rw [h1, stateExpect_sub β g c12 c34, stateExpect_sub β g c1 c2,
    stateExpect_sub β g c3 c4, hmul, hmul, stateExpect_const, covar_eq β g hX hY, ← hm]
  ring

include hβ hplus

theorem stateExpect_spinBlock_nonneg {h : ℝ} (hh : 0 ≤ h) (y : ι → Site) (I : Finset ι) :
    0 ≤ stateExpect β (constField h) (spinBlock y I) :=
  listMoment_nonneg hβ hplus (fun _ => hh) y I

/-- The reflected form of a group that has been moved away from the plane by `m` steps. -/
theorem centred_form_le {h μ : ℝ} (hh : 0 ≤ h) (hμ : 0 < μ)
    (hlim : Tendsto (fun j : ℕ => -Real.log (pairCov β h (axisPoint j)) / j) atTop (𝓝 μ))
    {y : ι → Site} {I : Finset ι} (hy : ∀ a ∈ I, 0 < y a 0) (m : ℕ) :
    mirrorForm β h (fun σ => spinBlock y I σ - stateExpect β (constField h) (spinBlock y I)) (m + m)
      ≤ Real.exp (-(2 * m * μ)) * stateExpect β (constField h)
          fun σ => spinBlock (fun a => mirror (y a)) I σ * spinBlock y I σ := by
  have hc := continuous_spinBlock y I
  have hA : ∀ z ∈ I.image y, 0 < z 0 := fun z hz => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact hy a ha
  have h1 := (mirror_covar_decay hβ hplus hμ hlim (dominated_spinBlock y I) hA m).2
  rw [covar_mirror_eq hβ hplus h hc, two_mul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have hc' : Continuous (spinBlock (fun a => mirror (y a)) I) := continuous_spinBlock _ I
  change covar β (constField h) (spinBlock (fun a => mirror (y a)) I) (spinBlock y I) ≤ _
  rw [covar_eq β _ hc' hc]
  exact sub_le_self _ (mul_nonneg (stateExpect_spinBlock_nonneg hβ hplus hh _ I)
    (stateExpect_spinBlock_nonneg hβ hplus hh y I))

/-- **The covariance of two groups on both sides of a plane.**  The first group is the mirror image of
the sites `y₁ a + m e₁`, the second group consists of the sites `y₂ a + m e₁`. -/
theorem covar_spinBlock_sq_le {h μ : ℝ} (hh : 0 ≤ h) (hμ : 0 < μ)
    (hlim : Tendsto (fun j : ℕ => -Real.log (pairCov β h (axisPoint j)) / j) atTop (𝓝 μ))
    {y₁ y₂ : ι → Site} {I J : Finset ι} (hy₁ : ∀ a ∈ I, 0 < y₁ a 0) (hy₂ : ∀ a ∈ J, 0 < y₂ a 0)
    (m : ℕ) :
    covar β (constField h) (spinBlock (fun a => mirror (y₁ a + axisPoint m)) I)
        (spinBlock (fun a => y₂ a + axisPoint m) J) ^ 2
      ≤ (Real.exp (-(2 * m * μ)) * stateExpect β (constField h)
            fun σ => spinBlock (fun a => mirror (y₁ a)) I σ * spinBlock y₁ I σ)
        * (Real.exp (-(2 * m * μ)) * stateExpect β (constField h)
            fun σ => spinBlock (fun a => mirror (y₂ a)) J σ * spinBlock y₂ J σ) := by
  -- the centred functions
  let K : (ι → Site) → Finset ι → (Site → Bool) → ℝ := fun y L σ =>
    spinBlock y L σ - stateExpect β (constField h) (spinBlock y L)
  have hKc : ∀ y L, Continuous (K y L) := fun y L =>
    (continuous_spinBlock y L).sub continuous_const
  have hKr : ∀ y L, (∀ a ∈ L, 0 < y a 0) → OnRight (K y L) := fun y L hy σ τ hστ => by
    simp only [K, onRight_spinBlock hy σ τ hστ]
  have hr₁ := (hKr y₁ I hy₁).timeStep m
  have hr₂ := (hKr y₂ J hy₂).timeStep m
  have hc₁ : Continuous fun σ => K y₁ I (timeStep m σ) := (hKc y₁ I).comp (continuous_timeStep m)
  have hc₂ : Continuous fun σ => K y₂ J (timeStep m σ) := (hKc y₂ J).comp (continuous_timeStep m)
  have key := stateExpect_mirror_sq_le hβ hplus h hr₁ hc₁ hr₂ hc₂
  rw [mirrorForm_add hβ hplus h (hKc y₁ I) m m, mirrorForm_add hβ hplus h (hKc y₂ J) m m] at key
  have hmean : stateExpect β (constField h) (spinBlock y₂ J)
      = stateExpect β (constField h) (spinBlock (fun a => y₂ a + axisPoint m) J) :=
    (stateExpect_timeStep hβ hplus h (continuous_spinBlock y₂ J) m).symm
  have hleft : stateExpect β (constField h)
      (fun σ => K y₁ I (timeStep m fun z => σ (mirror z)) * K y₂ J (timeStep m σ))
      = covar β (constField h) (spinBlock (fun a => mirror (y₁ a + axisPoint m)) I)
        (spinBlock (fun a => y₂ a + axisPoint m) J) := by
    rw [← stateExpect_centred_mul β _ (continuous_spinBlock _ I) (continuous_spinBlock _ J)
      (stateExpect β (constField h) (spinBlock y₁ I)), ← hmean]
    rfl
  rw [hleft] at key
  refine key.trans (mul_le_mul (centred_form_le hβ hplus hh hμ hlim hy₁ m)
    (centred_form_le hβ hplus hh hμ hlim hy₂ m) ?_ ?_)
  · rw [← two_mul]
    exact mirrorForm_nonneg hβ hplus h (hKr y₂ J hy₂) (hKc y₂ J) m
  · refine mul_nonneg (Real.exp_pos _).le ?_
    exact stateExpect_mirror_nonneg hβ hplus h (onRight_spinBlock hy₁) (continuous_spinBlock y₁ I)

/-- Translations keep the covariance of two groups. -/
theorem covar_spinBlock_translate (h : ℝ) (z : ι → Site) (I J : Finset ι) (p : Site) :
    covar β (constField h) (spinBlock z I) (spinBlock z J)
      = covar β (constField h) (spinBlock (fun a => z a - p) I)
          (spinBlock (fun a => z a - p) J) := by
  have hI := continuous_spinBlock z I
  have hJ := continuous_spinBlock z J
  have hIJ : Continuous fun σ => spinBlock z I σ * spinBlock z J σ := hI.mul hJ
  rw [covar_eq β _ hI hJ, covar_eq β _ (continuous_spinBlock _ I) (continuous_spinBlock _ J),
    stateExpect_translate hβ hplus h p hI, stateExpect_translate hβ hplus h p hJ,
    stateExpect_translate hβ hplus h p hIJ]
  rfl

/-- The exchange of two coordinates keeps the means of products of spins. -/
theorem stateExpect_spinBlock_swap (h : ℝ) (z : ι → Site) (I : Finset ι) (i : Fin 3) :
    stateExpect β (constField h) (spinBlock (fun a k => z a (Equiv.swap 0 i k)) I)
      = stateExpect β (constField h) (spinBlock z I) := by
  let φ : Site ≃ Site := Equiv.arrowCongr (Equiv.swap 0 i) (Equiv.refl ℤ)
  have happ : ∀ x k, φ x k = x (Equiv.swap 0 i k) := fun x k => rfl
  have hφ : ∀ u v, Adjacent (φ u) (φ v) ↔ Adjacent u v := fun u v => by
    simp only [Adjacent, happ]
    rw [Equiv.sum_comp (Equiv.swap 0 i) fun k => |u k - v k|]
  exact stateExpect_map hβ hplus φ hφ (constField h) (continuous_spinBlock z I)

end State

/-! ### Weights -/

theorem norm_comp_perm (e : Equiv.Perm (Fin 3)) (x : Site) : ‖fun k => x (e k)‖ = ‖x‖ := by
  have h : ∀ (e : Equiv.Perm (Fin 3)) (x : Site), ‖fun k => x (e k)‖ ≤ ‖x‖ := fun e x =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun k => norm_le_pi_norm x (e k)
  refine le_antisymm (h e x) ?_
  have h1 := h e.symm fun k => x (e k)
  simpa only [Equiv.apply_symm_apply] using h1

theorem pairWeight_congr {R : ℝ} {x y : Site} (h : ‖x‖ = ‖y‖) : pairWeight R x = pairWeight R y := by
  rw [pairWeight, pairWeight, h]

theorem pairingWeight_congr {R : ℝ} {y z : ι → Site} (h : ∀ a b, ‖y a - y b‖ = ‖z a - z b‖)
    (I : Finset ι) : pairingWeight R y I = pairingWeight R z I := by
  have h1 : (fun a b => pairWeight R (y a - y b)) = fun a b => pairWeight R (z a - z b) := by
    funext a b; exact pairWeight_congr (h a b)
  rw [pairingWeight, pairingWeight, h1]

theorem pairingWeight_nonneg {R : ℝ} (hR : 0 ≤ R) (z : ι → Site) (I : Finset ι) :
    0 ≤ pairingWeight R z I :=
  pairingSum_nonneg (fun _ _ => zero_le_one.trans (one_le_pairWeight hR _)) (fun _ => zero_le_one) I

/-- The weight of a pair at distance at least `R / 4`. -/
theorem pairWeight_le_of_far {R : ℝ} (hR : 0 < R) {x : Site} (hx : R / 4 ≤ ‖x‖) :
    pairWeight R x ≤ 17 := by
  have h1 : (1 / 4 : ℝ) ≤ (‖x‖ + 1) / R := by
    rw [le_div_iff₀ hR]; linarith
  have h2 : ((‖x‖ + 1) / R) ^ (-(3 / 2) : ℝ) ≤ (1 / 4 : ℝ) ^ (-(3 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) h1 (by norm_num)
  have h3 : (1 / 4 : ℝ) ^ (-(3 / 2) : ℝ) ≤ (1 / 4 : ℝ) ^ (-(2 : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  have h4 : (1 / 4 : ℝ) ^ (-(2 : ℕ) : ℝ) = 16 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
  rw [pairWeight]
  linarith

/-! ### The reflected moment of a group -/

/-! ### The decay -/

end IsingMag
