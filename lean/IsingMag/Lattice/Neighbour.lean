-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Symmetry

/-!
# Comparison of the pair covariance at neighbouring sites

Given all other spins, the mean of the spin at `x` is `tanh` of its local field.  This is a positive
multiple of the spin at a neighbour `u` plus an increasing function of the other spins.  Increasing
functions are positively correlated, so for `y ≠ x` the covariance of `σ_y` and `σ_x` is at least a
positive constant times the covariance of `σ_y` and `σ_u`.  The constant depends only on the coupling
and on a bound for the field.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The mean of one spin given all others is `tanh` of the local field. -/
theorem pinMean_site (J : V → V → ℝ) (hJ : ∀ u v, J u v = J v u) (hJ0 : ∀ u, J u u = 0)
    (g : V → ℝ) (x : V) (η : V → Bool) :
    pinMean (weight J g) {v | ¬ v = x} η (fun σ => spin (σ x))
      = Real.tanh (g x + ∑ v, J x v * spin (η v)) := by
  -- a general predicate keeps one instance on the subtype
  suffices key : ∀ (p : V → Prop) [DecidablePred p], (∀ v, p v ↔ v = x) →
      pinMean (weight J g) {v | ¬ p v} η (fun σ => spin (σ x))
        = Real.tanh (g x + ∑ v, J x v * spin (η v)) from key (fun v => v = x) fun _ => Iff.rfl
  intro p _ hp
  rw [pinMean_eq_gibbsMean J hJ g p η]
  set a : ℝ := g x + ∑ v, J x v * spin (η v) with ha
  let o : {v // p v} := ⟨x, (hp x).mpr rfl⟩
  have hval : ∀ u : {v // p v}, (u : V) = x := fun u => (hp u).mp u.2
  have ho : ∀ u : {v // p v}, u = o := fun u => Subtype.ext (hval u)
  let _ : Unique {v // p v} := ⟨⟨o⟩, ho⟩
  have hfield : ∀ u : {v // p v}, inducedField p J g (fun v => η v) u = a := by
    intro u
    have hzero : ∑ v : {v // p v}, J x v * spin (η v) = 0 :=
      Finset.sum_eq_zero fun v _ => by rw [hval v, hJ0, zero_mul]
    have hsplit := Fintype.sum_subtype_add_sum_subtype p fun v => J x v * spin (η v)
    rw [hzero, zero_add] at hsplit
    rw [ho u, ha, ← hsplit]
    rfl
  have hint : ∀ ξ : {v // p v} → Bool, weight (fun u v : {v // p v} => J u v)
      (inducedField p J g fun v => η v) ξ = Real.exp (a * spin (ξ o)) := by
    intro ξ
    have h1 : ∀ u v : {v // p v}, J u v = 0 := fun u v => by rw [hval u, hval v, hJ0]
    rw [weight, interaction]
    simp only [h1, hfield, zero_mul, Finset.sum_const_zero, mul_zero, zero_add]
    rw [Finset.sum_eq_single o (fun u _ hu => absurd (ho u) hu) fun h => absurd (mem_univ o) h]
  have hglue : ∀ ξ : {v // p v} → Bool, glue p ξ η x = ξ o := fun ξ => dite_eq_left ((hp x).mpr rfl)
  have hsum : ∀ f : Bool → ℝ, ∑ ξ : {v // p v} → Bool, f (ξ o) = f true + f false := by
    intro f
    rw [← Fintype.sum_bool f, ← Equiv.sum_comp (Equiv.funUnique {v // p v} Bool)]
    rfl
  have e1 : spin true = 1 := by norm_num [spin]
  have e2 : spin false = -1 := by norm_num [spin]
  unfold gibbsMean partitionFn
  simp only [hint, hglue]
  rw [hsum fun b => Real.exp (a * spin b) * spin b, hsum fun b => Real.exp (a * spin b),
    e1, e2, Real.tanh_eq]
  simp only [mul_one, mul_neg]
  ring_nf

/-- Differences of `tanh` on a bounded interval. -/
theorem le_tanh_sub {a b d M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (hd : 0 ≤ d) (h : a + d ≤ b) :
    Real.sinh d / Real.cosh M ^ 2 ≤ Real.tanh b - Real.tanh a := by
  have hca := Real.cosh_pos a
  have hcb := Real.cosh_pos b
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  have h1 : Real.tanh b - Real.tanh a = Real.sinh (b - a) / (Real.cosh a * Real.cosh b) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_sub,
      div_sub_div _ _ hcb.ne' hca.ne', mul_comm (Real.cosh b) (Real.cosh a)]
  have h2 : Real.cosh a ≤ Real.cosh M := Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg hM])
  have h3 : Real.cosh b ≤ Real.cosh M := Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg hM])
  have h4 : Real.sinh d ≤ Real.sinh (b - a) := Real.sinh_le_sinh.mpr (by linarith)
  have h5 : 0 ≤ Real.sinh d := Real.sinh_nonneg_iff.mpr hd
  rw [h1, sq]
  exact div_le_div₀ (h5.trans h4) h4 (mul_pos hca hcb)
    (mul_le_mul h2 h3 hcb.le (Real.cosh_pos M).le)

/-- The constant in the comparison of neighbours. -/
noncomputable def neighbourConst (β M : ℝ) : ℝ := Real.sinh (2 * β) / (2 * Real.cosh M ^ 2)

theorem neighbourConst_pos {β : ℝ} (hβ : 0 < β) (M : ℝ) : 0 < neighbourConst β M :=
  div_pos (Real.sinh_pos_iff.mpr (by linarith)) (by have := Real.cosh_pos M; positivity)

/-- The mean of the spin at `x` given all other spins, minus a multiple of a spin on which it
depends, is increasing. -/
theorem monotone_site_sub (J : V → V → ℝ) (hJ : ∀ u v, J u v = J v u) (hJ0 : ∀ u, J u u = 0)
    (hJ1 : ∀ u v, 0 ≤ J u v) (g : V → ℝ) (x u : V) {β M : ℝ} (hβ : 0 ≤ β) (hu : J x u = β)
    (hM : |g x| + ∑ v, J x v ≤ M) :
    Monotone fun η : V → Bool => pinMean (weight J g) {v | ¬ v = x} η (fun σ => spin (σ x))
      - neighbourConst β M * spin (η u) := by
  intro η τ hητ
  change pinMean (weight J g) {v | ¬ v = x} η (fun σ => spin (σ x)) - neighbourConst β M * spin (η u)
    ≤ pinMean (weight J g) {v | ¬ v = x} τ (fun σ => spin (σ x)) - neighbourConst β M * spin (τ u)
  by_cases heq : η u = τ u
  · rw [heq]
    exact sub_le_sub_right (pinMean_mono_pins (isSpinWeight_weight J hJ1 g) (fun v _ => hητ v)
      fun _ _ h => spin_mono (h x)) _
  · -- the spin at `u` is raised
    obtain ⟨h1, h2⟩ : η u = false ∧ τ u = true := by
      have h := hητ u
      revert h heq
      cases η u <;> cases τ u <;> simp
    have hbound : ∀ ζ : V → Bool, |g x + ∑ v, J x v * spin (ζ v)| ≤ M := fun ζ => by
      refine (abs_add_le _ _).trans (le_trans (add_le_add_right ?_ _) hM)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      rw [abs_mul, abs_spin, mul_one, abs_of_nonneg (hJ1 x v)]
    have hstep : g x + ∑ v, J x v * spin (η v) + 2 * β ≤ g x + ∑ v, J x v * spin (τ v) := by
      have h3 : 2 * β ≤ ∑ v, (J x v * spin (τ v) - J x v * spin (η v)) := by
        have h4 := Finset.single_le_sum
          (f := fun v => J x v * spin (τ v) - J x v * spin (η v))
          (fun v _ => sub_nonneg.mpr (mul_le_mul_of_nonneg_left (spin_mono (hητ v)) (hJ1 x v)))
          (mem_univ u)
        refine le_trans (le_of_eq ?_) h4
        simp only [h1, h2, hu, spin]
        norm_num
        ring
      rw [Finset.sum_sub_distrib] at h3
      linarith
    have key := le_tanh_sub (hbound η) (hbound τ) (by linarith : 0 ≤ 2 * β) hstep
    rw [pinMean_site J hJ hJ0, pinMean_site J hJ hJ0, h1, h2]
    have h5 : 2 * neighbourConst β M = Real.sinh (2 * β) / Real.cosh M ^ 2 := by
      have := Real.cosh_pos M
      rw [neighbourConst]
      field_simp
    have e1 : spin true = 1 := by norm_num [spin]
    have e2 : spin false = -1 := by norm_num [spin]
    rw [e1, e2]
    linarith

/-- The covariance of an increasing function of the other spins with the spin at `x` is at least a
multiple of its covariance with the spin at a neighbour of `x`. -/
theorem neighbour_pinCov_le (J : V → V → ℝ) (hJ : ∀ u v, J u v = J v u) (hJ0 : ∀ u, J u u = 0)
    (hJ1 : ∀ u v, 0 ≤ J u v) (g : V → ℝ) (x u : V) {β M : ℝ} (hβ : 0 ≤ β) (hu : J x u = β)
    (hM : |g x| + ∑ v, J x v ≤ M) (η : V → Bool) {F : (V → Bool) → ℝ} (hF : Monotone F)
    (hdep : ∀ σ τ : V → Bool, (∀ v ∈ {v | ¬ v = x}, σ v = τ v) → F σ = F τ) :
    neighbourConst β M * pinCov (weight J g) ∅ η F (fun σ => spin (σ u))
      ≤ pinCov (weight J g) ∅ η F fun σ => spin (σ x) := by
  have hw := isSpinWeight_weight J hJ1 g
  set c := neighbourConst β M
  set T : (V → Bool) → ℝ := fun σ => pinMean (weight J g) {v | ¬ v = x} σ fun σ => spin (σ x)
    with hT
  have h1 : pinCov (weight J g) ∅ η F (fun σ => spin (σ x)) = pinCov (weight J g) ∅ η F T := by
    unfold pinCov
    rw [pinMean_mul_tower hw (Set.empty_subset _) η hdep, hT,
      pinMean_tower hw (Set.empty_subset _)]
  have h2 := pinCov_nonneg hw ∅ η hF (monotone_site_sub J hJ hJ0 hJ1 g x u hβ hu hM)
  have h3 : pinCov (weight J g) ∅ η F (fun σ => T σ - c * spin (σ u))
      = pinCov (weight J g) ∅ η F T - c * pinCov (weight J g) ∅ η F fun σ => spin (σ u) := by
    unfold pinCov
    have h4 : (fun σ => F σ * (T σ - c * spin (σ u)))
        = fun σ => F σ * T σ - c * (F σ * spin (σ u)) := by funext σ; ring
    rw [h4, pinMean_sub, pinMean_sub, pinMean_const_mul, pinMean_const_mul]
    ring
  rw [h3] at h2
  rw [h1]
  linarith

end Finite

section Lattice

theorem adjacent_axisPoint (j : ℕ) : Adjacent (axisPoint (j + 1)) (axisPoint j) := by
  simp [Adjacent, axisPoint, Fin.sum_univ_three]

theorem axisPoint_ne_zero (j : ℕ) : axisPoint (j + 1) ≠ 0 := fun h => by
  have h0 := congrFun h 0
  simp only [axisPoint, Pi.single_eq_same, Pi.zero_apply] at h0
  omega

theorem sum_coupling_le {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) (x : Site) :
    ∑ v : Λ, coupling β x v ≤ 6 * β := by
  rw [Finset.sum_coe_sort Λ fun v => coupling β x v]
  have h1 : ∑ v ∈ Λ, coupling β x v = ∑ v ∈ Λ.filter (Adjacent x), β := by
    rw [Finset.sum_filter]
    rfl
  rw [h1, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hβ
  have h2 : Λ.filter (Adjacent x) ⊆ neighbours x := fun v hv =>
    mem_neighbours.mpr (mem_filter.mp hv).2
  have h3 := (Finset.card_le_card h2).trans_eq (card_neighbours x)
  exact_mod_cast h3

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- **Comparison of neighbours.**  For neighbours `x`, `u` and a site `y ≠ x` the covariance of
`σ_y` and `σ_x` is at least a constant times the covariance of `σ_y` and `σ_u`. -/
theorem neighbour_covar_le {h H : ℝ} (hh : |h| ≤ H) {x u y : Site} (hxu : Adjacent x u)
    (hy : y ≠ x) :
    neighbourConst β (H + 6 * β)
        * covar β (constField h) (fun σ => spin (σ y)) (fun σ => spin (σ u))
      ≤ covar β (constField h) (fun σ => spin (σ y)) fun σ => spin (σ x) := by
  refine le_of_tendsto_of_tendsto ((tendsto_boxCov_cube hβ hplus (constField h)
    (continuous_spin_apply y) (continuous_spin_apply u)).const_mul _)
    (tendsto_boxCov_cube hβ hplus (constField h) (continuous_spin_apply y)
      (continuous_spin_apply x)) ?_
  obtain ⟨N, hN⟩ := exists_cube_superset {x, u, y}
  filter_upwards [eventually_ge_atTop N] with n hn
  have hxn : x ∈ cube n := hN n hn (by simp)
  have hun : u ∈ cube n := hN n hn (by simp)
  have hyn : y ∈ cube n := hN n hn (by simp)
  rw [boxCov_eq_pinCov β (cube n) _ fun _ => true, boxCov_eq_pinCov β (cube n) _ fun _ => true]
  simp only [extend, hxn, hun, hyn, dite_true]
  refine neighbour_pinCov_le (fun u v : cube n => coupling β u v) (fun u v => coupling_comm β u v)
    (fun u => coupling_self β u) (fun u v => coupling_nonneg hβ _ _) (fun _ => h) ⟨x, hxn⟩ ⟨u, hun⟩
    hβ (ite_eq_left hxu) ?_ _ (fun _ _ hστ => spin_mono (hστ _)) fun σ τ hστ => ?_
  · exact add_le_add hh (sum_coupling_le hβ (cube n) x)
  · have hne : (⟨y, hyn⟩ : cube n) ≠ ⟨x, hxn⟩ := fun e => hy (congrArg Subtype.val e)
    simp only [hστ ⟨y, hyn⟩ hne]

/-- The pair covariance at a site `x ≠ 0` is at least a constant times the one at a neighbour. -/
theorem neighbour_pairCov_le {h H : ℝ} (hh : |h| ≤ H) {x u : Site} (hxu : Adjacent x u)
    (hx : x ≠ 0) : neighbourConst β (H + 6 * β) * pairCov β h u ≤ pairCov β h x :=
  neighbour_covar_le hβ hplus hh hxu hx.symm

/-- One step along the axis. -/
theorem pairCov_axis_succ {h H : ℝ} (hh : |h| ≤ H) (j : ℕ) :
    neighbourConst β (H + 6 * β) * pairCov β h (axisPoint j) ≤ pairCov β h (axisPoint (j + 1)) :=
  neighbour_pairCov_le hβ hplus hh (adjacent_axisPoint j) (axisPoint_ne_zero j)

end Lattice

end IsingMag
