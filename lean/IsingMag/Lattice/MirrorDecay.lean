-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PlaneReflection
public import IsingMag.Lattice.SmearCovariance
import IsingMag.Proofs.Sequences

/-!
# Decay of reflected covariances on the lattice

For a function `G` of finitely many spins with positive first coordinate let `θ G` be its mirror
image and `τ_n G` its translate by `n e₁`.

* `mirrorForm_sq_le`, `mirrorForm_nonneg`: the sequence `i ↦ E[(θ K) τ_{2 i} K]` is nonnegative and
  log convex, by reflections through sites and invariance under translations.
* `pairCov_le_exp`: if `K_h(j e₁)` decays with the rate `μ`, then `K_h(x) ≤ exp (-μ' x₁)` for every
  `μ' < μ` and all `x` with large `x₁`, for every transverse displacement.
* `mirror_covar_decay`: `Cov(θ G, τ_{2 i} G) ≤ exp (-2 i μ) Cov(θ G, G)` for all `i`, without a
  further constant.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {β : ℝ}

/-! ### Translations in time -/

/-- The configuration seen from the site `n e₁`. -/
def timeStep (n : ℕ) (σ : Site → Bool) : Site → Bool := fun z => σ (z + axisPoint n)

theorem continuous_timeStep (n : ℕ) : Continuous (timeStep n) :=
  continuous_pi fun z => continuous_apply (z + axisPoint n)

theorem axisPoint_zero : axisPoint 0 = 0 := by
  simp [axisPoint]

theorem timeStep_zero (σ : Site → Bool) : timeStep 0 σ = σ := by
  funext z
  rw [timeStep, axisPoint_zero, add_zero]

theorem axisPoint_add (m n : ℕ) : axisPoint (m + n) = axisPoint m + axisPoint n := by
  simp only [axisPoint, ← Pi.single_add, Nat.cast_add]

theorem axisPoint_apply_zero (n : ℕ) : axisPoint n 0 = n := by
  simp [axisPoint]

theorem mirror_add_axis (z : Site) (n : ℕ) :
    mirror (z + axisPoint n) = mirror z - axisPoint n := by
  funext i
  by_cases hi : i = 0
  · subst hi
    simp only [mirror, ite_true, Pi.add_apply, Pi.sub_apply]
    ring
  · simp [mirror, hi, axisPoint]

theorem OnRight.timeStep {K : (Site → Bool) → ℝ} (hK : OnRight K) (n : ℕ) :
    OnRight fun σ => K (timeStep n σ) := fun σ τ h => by
  refine hK _ _ fun z hz => h _ ?_
  rw [Pi.add_apply, axisPoint_apply_zero]
  omega

/-! ### The reflected form -/

theorem boxExpect_mirror_sq_le (hβ : 0 ≤ β) (n : ℕ) (h : ℝ) {K K' : (Site → Bool) → ℝ}
    (hK : OnRight K) (hK' : OnRight K') :
    boxExpect β (cube n) (fun _ => h) (fun σ => K (fun z => σ (mirror z)) * K' σ) ^ 2
      ≤ boxExpect β (cube n) (fun _ => h) (fun σ => K (fun z => σ (mirror z)) * K σ)
        * boxExpect β (cube n) (fun _ => h) fun σ => K' (fun z => σ (mirror z)) * K' σ := by
  have h1 := gibbsMean_reflect_sq_le (isReflection_mirror hβ n h) (hK.onSide n) (hK'.onSide n)
  simp only [extend_boxMirror] at h1
  exact h1

/-- The mean of the mirror image of `K` times the translate of `K` by `n e₁`. -/
noncomputable def mirrorForm (β h : ℝ) (K : (Site → Bool) → ℝ) (n : ℕ) : ℝ :=
  stateExpect β (constField h) fun σ => K (fun z => σ (mirror z)) * K (timeStep n σ)

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- The inequality of Cauchy and Schwarz for the reflected product in infinite volume. -/
theorem stateExpect_mirror_sq_le (h : ℝ) {K K' : (Site → Bool) → ℝ} (hK : OnRight K)
    (hc : Continuous K) (hK' : OnRight K') (hc' : Continuous K') :
    stateExpect β (constField h) (fun σ => K (fun z => σ (mirror z)) * K' σ) ^ 2
      ≤ stateExpect β (constField h) (fun σ => K (fun z => σ (mirror z)) * K σ)
        * stateExpect β (constField h) fun σ => K' (fun z => σ (mirror z)) * K' σ :=
  le_of_tendsto_of_tendsto'
    ((tendsto_boxExpect_cube hβ hplus _ ((hc.comp continuous_mirror).mul hc')).pow 2)
    ((tendsto_boxExpect_cube hβ hplus _ ((hc.comp continuous_mirror).mul hc)).mul
      (tendsto_boxExpect_cube hβ hplus _ ((hc'.comp continuous_mirror).mul hc')))
    fun n => boxExpect_mirror_sq_le hβ n h hK hK'

/-- Two translates of `K` reflected against each other. -/
theorem mirrorForm_add (h : ℝ) {K : (Site → Bool) → ℝ} (hc : Continuous K) (s s' : ℕ) :
    stateExpect β (constField h)
        (fun σ => K (timeStep s fun z => σ (mirror z)) * K (timeStep s' σ))
      = mirrorForm β h K (s + s') := by
  have hcont : Continuous fun σ : Site → Bool =>
      K (timeStep s fun z => σ (mirror z)) * K (timeStep s' σ) :=
    (hc.comp ((continuous_timeStep s).comp continuous_mirror)).mul (hc.comp (continuous_timeStep s'))
  rw [stateExpect_translate hβ hplus h (-axisPoint s) hcont, mirrorForm]
  congr 1
  funext σ
  have h1 : (timeStep s fun z => σ (mirror z - -axisPoint s)) = fun z => σ (mirror z) := by
    funext z
    simp only [timeStep]
    rw [mirror_add_axis]
    congr 1
    abel
  have h2 : (timeStep s' fun z => σ (z - -axisPoint s)) = timeStep (s + s') σ := by
    funext z
    simp only [timeStep]
    rw [axisPoint_add]
    congr 1
    abel
  rw [h1, h2]

theorem mirrorForm_nonneg (h : ℝ) {K : (Site → Bool) → ℝ} (hK : OnRight K) (hc : Continuous K)
    (i : ℕ) : 0 ≤ mirrorForm β h K (2 * i) := by
  rw [two_mul, ← mirrorForm_add hβ hplus h hc i i]
  exact stateExpect_mirror_nonneg hβ hplus h (hK.timeStep i) (hc.comp (continuous_timeStep i))

/-- The even terms of the reflected form are log convex. -/
theorem mirrorForm_sq_le (h : ℝ) {K : (Site → Bool) → ℝ} (hK : OnRight K) (hc : Continuous K)
    (i : ℕ) : mirrorForm β h K (2 * (i + 1)) ^ 2
      ≤ mirrorForm β h K (2 * i) * mirrorForm β h K (2 * (i + 2)) := by
  have key := stateExpect_mirror_sq_le hβ hplus h (hK.timeStep i) (hc.comp (continuous_timeStep i))
    (hK.timeStep (i + 2)) (hc.comp (continuous_timeStep (i + 2)))
  rw [mirrorForm_add hβ hplus h hc i (i + 2), mirrorForm_add hβ hplus h hc i i,
    mirrorForm_add hβ hplus h hc (i + 2) (i + 2)] at key
  rwa [show i + (i + 2) = 2 * (i + 1) by ring, show i + i = 2 * i by ring,
    show i + 2 + (i + 2) = 2 * (i + 2) by ring] at key

theorem stateExpect_timeStep (h : ℝ) {G : (Site → Bool) → ℝ} (hc : Continuous G) (n : ℕ) :
    stateExpect β (constField h) (fun σ => G (timeStep n σ)) = stateExpect β (constField h) G := by
  rw [stateExpect_translate hβ hplus h (-axisPoint n) hc]
  congr 1
  funext σ
  refine congrArg G (funext fun z => ?_)
  rw [timeStep, sub_neg_eq_add]

/-- The covariance of the mirror image and a translate is the reflected form of the centred
function. -/
theorem covar_mirror_eq (h : ℝ) {G : (Site → Bool) → ℝ} (hc : Continuous G) (n : ℕ) :
    covar β (constField h) (fun σ => G fun z => σ (mirror z)) (fun σ => G (timeStep n σ))
      = mirrorForm β h (fun σ => G σ - stateExpect β (constField h) G) n := by
  set m := stateExpect β (constField h) G with hm
  have hX : Continuous fun σ : Site → Bool => G fun z => σ (mirror z) := hc.comp continuous_mirror
  have hY : Continuous fun σ : Site → Bool => G (timeStep n σ) := hc.comp (continuous_timeStep n)
  have hYm : stateExpect β (constField h) (fun σ => G (timeStep n σ)) = m :=
    stateExpect_timeStep hβ hplus h hc n
  have hconst : ∀ c : ℝ, stateExpect β (constField h) (fun _ => c) = c := fun c => by
    simp [stateExpect]
  have hmul : ∀ {F : (Site → Bool) → ℝ}, stateExpect β (constField h) (fun σ => m * F σ)
      = m * stateExpect β (constField h) F := fun {F} => integral_const_mul _ _
  have h1 : mirrorForm β h (fun σ => G σ - m) n
      = stateExpect β (constField h) fun σ =>
        ((G fun z => σ (mirror z)) * G (timeStep n σ) - m * G fun z => σ (mirror z))
          - (m * G (timeStep n σ) - m * m) := by
    unfold mirrorForm
    congr 1
    funext σ
    ring
  have hXY : Continuous fun σ : Site → Bool => (G fun z => σ (mirror z)) * G (timeStep n σ) :=
    hX.mul hY
  have hmX : Continuous fun σ : Site → Bool => m * G fun z => σ (mirror z) :=
    continuous_const.mul hX
  have hmY : Continuous fun σ : Site → Bool => m * G (timeStep n σ) := continuous_const.mul hY
  have hmm : Continuous fun _ : Site → Bool => m * m := continuous_const
  have hleft : Continuous fun σ : Site → Bool =>
      (G fun z => σ (mirror z)) * G (timeStep n σ) - m * G fun z => σ (mirror z) := hXY.sub hmX
  have hright : Continuous fun σ : Site → Bool => m * G (timeStep n σ) - m * m := hmY.sub hmm
  rw [h1, stateExpect_sub β _ hleft hright, stateExpect_sub β _ hXY hmX,
    stateExpect_sub β _ hmY hmm, hmul, hmul, hconst, hYm, covar_eq β _ hX hY, hYm]
  ring

/-! ### Decay of the pair covariance for all transverse displacements -/

/-- The inequality of Cauchy and Schwarz for the pair covariance at the time `s + t`. -/
theorem pairCov_transverse_sq_le (h : ℝ) {x : Site} {s t : ℕ} (hx : x 0 = s + t) :
    pairCov β h x ^ 2 ≤ pairCov β h (axisPoint (2 * s)) * pairCov β h (axisPoint (2 * t)) := by
  let a : Site := Pi.single 0 (-(s : ℤ))
  let b : Site := fun i => if i = 0 then -(t : ℤ) else -x i
  have ha : a ∈ {z : Site | z 0 < 0} ∨ a ∈ {z : Site | z 0 = 0} := by
    simp only [Set.mem_ofPred_eq, a, Pi.single_eq_same]
    omega
  have hb : b ∈ {z : Site | z 0 < 0} ∨ b ∈ {z : Site | z 0 = 0} := by
    simp only [Set.mem_ofPred_eq, b, ite_true]
    omega
  have key := covar_reflect_sq_le hβ hplus isPlaneReflection_axis h ha hb
  rw [covar_eq_pairCov hβ hplus, covar_eq_pairCov hβ hplus, covar_eq_pairCov hβ hplus] at key
  have h1 : b - axisReflect a = -x := by
    funext i
    by_cases hi : i = 0
    · subst hi
      simp only [Pi.sub_apply, Pi.neg_apply, b, a, axisReflect, ite_true, Pi.single_eq_same, hx]
      ring
    · simp [b, a, axisReflect, hi]
  have h2 : a - axisReflect a = -axisPoint (2 * s) := by
    funext i
    by_cases hi : i = 0
    · subst hi
      simp only [Pi.sub_apply, Pi.neg_apply, a, axisReflect, axisPoint, ite_true, Pi.single_eq_same]
      push_cast
      ring
    · simp [a, axisReflect, axisPoint, hi]
  have h3 : b - axisReflect b = -axisPoint (2 * t) := by
    funext i
    by_cases hi : i = 0
    · subst hi
      simp only [Pi.sub_apply, Pi.neg_apply, b, axisReflect, axisPoint, ite_true, Pi.single_eq_same]
      push_cast
      ring
    · simp [b, axisReflect, axisPoint, hi]
  rwa [h1, h2, h3, pairCov_neg hβ hplus, pairCov_neg hβ hplus, pairCov_neg hβ hplus] at key

/-- If the pair covariance decays along the axis with the rate `μ`, then it decays with every
smaller rate in the first coordinate, for every transverse displacement. -/
theorem pairCov_le_exp {h μ μ' : ℝ}
    (hlim : Tendsto (fun j : ℕ => -Real.log (pairCov β h (axisPoint j)) / j) atTop (𝓝 μ))
    (hμ : μ' < μ) :
    ∃ J : ℕ, ∀ (n : ℕ) (x : Site), J ≤ n → x 0 = n → pairCov β h x ≤ Real.exp (-(μ' * n)) := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp ((hlim.eventually_const_lt hμ).and (eventually_ge_atTop 1))
  have haxis : ∀ j, J ≤ j → pairCov β h (axisPoint j) ≤ Real.exp (-(μ' * j)) := fun j hj => by
    obtain ⟨h1, h2⟩ := hJ j hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast h2
    rcases (pairCov_nonneg hβ hplus h (axisPoint j)).eq_or_lt with h3 | h3
    · rw [← h3]
      exact (Real.exp_pos _).le
    · rw [lt_div_iff₀ hj0] at h1
      rw [← Real.log_le_iff_le_exp h3]
      linarith
  refine ⟨J + 1, fun n x hn hx => ?_⟩
  have hs : x 0 = ((n / 2 : ℕ) : ℤ) + ((n - n / 2 : ℕ) : ℤ) := by omega
  have h1 := pairCov_transverse_sq_le hβ hplus h hs
  have h2 := haxis (2 * (n / 2)) (by omega)
  have h3 := haxis (2 * (n - n / 2)) (by omega)
  have h4 : pairCov β h x ^ 2 ≤ Real.exp (-(μ' * n)) ^ 2 := by
    refine h1.trans ((mul_le_mul h2 h3 (pairCov_nonneg hβ hplus h _) (Real.exp_pos _).le).trans
      (le_of_eq ?_))
    have h5 : ((2 * (n / 2) : ℕ) : ℝ) + ((2 * (n - n / 2) : ℕ) : ℝ) = 2 * n := by
      exact_mod_cast (by omega : 2 * (n / 2) + 2 * (n - n / 2) = 2 * n)
    rw [← Real.exp_add, sq, ← Real.exp_add]
    congr 1
    linear_combination (-μ') * h5
  exact (pow_le_pow_iff_left₀ (pairCov_nonneg hβ hplus h x) (Real.exp_pos _).le two_ne_zero).mp h4

end State

/-! ### Majorants of images -/

/-- A dominated function in the configuration moved by a bijection of the lattice. -/
theorem Dominated.relabel {A : Finset Site} {d : Site → ℝ} {G : (Site → Bool) → ℝ}
    (hG : Dominated A d G) (e : Site ≃ Site) :
    Dominated (A.map e.toEmbedding) (fun z => d (e.symm z)) fun σ => G fun z => σ (e z) := by
  have hsum : ∀ σ : Site → Bool, linearSum (A.map e.toEmbedding) (fun z => d (e.symm z)) σ
      = linearSum A d fun z => σ (e z) := fun σ => by
    simp only [linearSum, Finset.sum_map, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  have hmono : Monotone fun (σ : Site → Bool) z => σ (e z) := fun σ τ h z => h (e z)
  refine ⟨fun x hx => ?_, fun σ τ h => ?_, ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    simpa using hG.nonneg y hy
  · exact hG.dependsOn fun x hx =>
      h (e x) (Finset.mem_coe.mpr (Finset.mem_map_of_mem e.toEmbedding hx))
  · simp only [hsum]
    exact hG.add_mono.comp hmono
  · simp only [hsum]
    exact hG.sub_mono.comp hmono

/-! ### The decay without a constant -/

/-- **Decay of reflected covariances.**  If the pair covariance decays along the axis with the rate
`μ > 0`, then the covariance of the mirror image of `G` and the translate of `G` by `2 i e₁` is at
most `exp (-2 i μ)` times its value at `i = 0`. -/
theorem mirror_covar_decay (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) {h μ : ℝ}
    (hμ : 0 < μ)
    (hlim : Tendsto (fun j : ℕ => -Real.log (pairCov β h (axisPoint j)) / j) atTop (𝓝 μ))
    {A : Finset Site} {d : Site → ℝ} {G : (Site → Bool) → ℝ} (hG : Dominated A d G)
    (hA : ∀ z ∈ A, 0 < z 0) (i : ℕ) :
    0 ≤ covar β (constField h) (fun σ => G fun z => σ (mirror z)) G ∧
    covar β (constField h) (fun σ => G fun z => σ (mirror z)) (fun σ => G (timeStep (2 * i) σ))
      ≤ Real.exp (-(2 * i * μ)) * covar β (constField h) (fun σ => G fun z => σ (mirror z)) G := by
  have hc : Continuous G := hG.continuous
  set K : (Site → Bool) → ℝ := fun σ => G σ - stateExpect β (constField h) G with hK
  have hKc : Continuous K := hc.sub continuous_const
  have hKr : OnRight K := fun σ τ hστ => by
    have h1 : G σ = G τ := hG.dependsOn fun x hx => hστ x (hA x hx)
    simp only [hK, h1]
  have hform : ∀ n, covar β (constField h) (fun σ => G fun z => σ (mirror z))
      (fun σ => G (timeStep n σ)) = mirrorForm β h K n := covar_mirror_eq hβ hplus h hc
  have hzero : covar β (constField h) (fun σ => G fun z => σ (mirror z)) G
      = mirrorForm β h K (2 * 0) := by
    rw [mul_zero, ← hform 0]
    simp only [timeStep_zero]
  -- a bound with a constant
  set D : ℝ := ∑ x ∈ A, ∑ y ∈ A, d x * d y with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy =>
    mul_nonneg (hG.nonneg x hx) (hG.nonneg y hy)
  have hbound : ∀ ν : ℝ, 0 ≤ ν → ν < 2 * μ → ∀ᶠ k : ℕ in atTop,
      mirrorForm β h K (2 * k) ≤ D * Real.exp (-(ν * k)) := fun ν hν0 hν => by
    obtain ⟨J, hJ⟩ := pairCov_le_exp hβ hplus hlim (show ν / 2 < μ by linarith)
    filter_upwards [eventually_ge_atTop J] with k hk
    rw [← hform]
    have h1 := hG.relabel mirror_involutive.toPerm
    have h2 := hG.relabel (Equiv.addRight (axisPoint (2 * k)))
    refine (le_abs_self _).trans ((abs_covar_le_linear hβ hplus _ h1 h2).trans ?_)
    rw [covar_linearSum_linearSum hβ hplus, Finset.sum_map, hD, Finset.sum_mul]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.sum_map, Finset.sum_mul]
    refine Finset.sum_le_sum fun y hy => ?_
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hG.nonneg x hx) (hG.nonneg y hy))
    have hx0 := hA x hx
    have hy0 := hA y hy
    have hcoord : (y + axisPoint (2 * k) - mirror x) 0
        = ((2 * k + (x 0).toNat + (y 0).toNat : ℕ) : ℤ) := by
      have h3 : mirror x 0 = -x 0 := by simp [mirror]
      rw [Pi.sub_apply, Pi.add_apply, axisPoint_apply_zero, h3]
      push_cast
      rw [Int.toNat_of_nonneg hx0.le, Int.toNat_of_nonneg hy0.le]
      ring
    refine (hJ _ _ (by omega) hcoord).trans (Real.exp_le_exp.mpr ?_)
    push_cast
    have h4 : (0 : ℝ) ≤ (x 0).toNat := Nat.cast_nonneg _
    have h5 : (0 : ℝ) ≤ (y 0).toNat := Nat.cast_nonneg _
    nlinarith [mul_nonneg hν0 h4, mul_nonneg hν0 h5]
  have hrate : ∀ ν, ν < 2 * μ → ∀ᶠ k : ℕ in atTop,
      mirrorForm β h K (2 * k) ≤ Real.exp (-ν * k) := fun ν hν => by
    obtain ⟨ν₁, h1, h2⟩ := exists_between (max_lt hν (show 0 < 2 * μ by linarith))
    have h3 : 0 < ν₁ - ν := sub_pos.mpr ((le_max_left _ _).trans_lt h1)
    have h4 : Tendsto (fun k : ℕ => Real.exp ((ν₁ - ν) * k)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop h3)
    filter_upwards [hbound ν₁ ((le_max_right _ _).trans h1.le) h2, h4.eventually_ge_atTop D]
      with k h5 h6
    refine h5.trans ((mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le).trans (le_of_eq ?_))
    rw [← Real.exp_add]
    congr 1
    ring
  have key := sec6_1_logconvex_decay_proof (fun k => mirrorForm β h K (2 * k))
    (mirrorForm_nonneg hβ hplus h hKr hKc) (fun k hk => by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact mirrorForm_sq_le hβ hplus h hKr hKc j) (2 * μ) hrate i
  rw [hzero, hform]
  refine ⟨mirrorForm_nonneg hβ hplus h hKr hKc 0, key.trans (le_of_eq ?_)⟩
  rw [mul_comm]
  congr 2
  ring

end IsingMag
