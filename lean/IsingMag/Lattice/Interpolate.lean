-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.StateBounds

/-!
# Lemma 3.1: the oscillation bound in a constant field

The printed bound (15.9) of Huang holds for fields of finite support that vanish on the cube `H B`.
Here it is extended to a constant field.  First the support of the field is exhausted.  Then the
field on `H B` is raised from `0` to `h`.  Along this path the range on `H B` does not change, and the
derivatives of the range on `B` and of the covariance with the block spin are at most the range on
`H B` times standard deviations of block spins, which are bounded at zero field.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

open Filter Topology MeasureTheory Finset

namespace IsingMag

section Abstract

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem weight_add_smul (J : V → V → ℝ) (g φ : V → ℝ) (s : ℝ) (σ : V → Bool) :
    weight J (fun v => g v + s * φ v) σ = weight J g σ * Real.exp (s * linearSpin φ σ) := by
  rw [weight, weight, ← Real.exp_add]
  congr 1
  simp only [interaction, linearSpin, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  ring

theorem pinWeight_add_smul (J : V → V → ℝ) (g φ : V → ℝ) (P : Set V) (η : V → Bool) (s : ℝ)
    (σ : V → Bool) :
    pinWeight (weight J fun v => g v + s * φ v) P η σ
      = pinWeight (weight J g) P η σ * Real.exp (s * linearSpin φ σ) := by
  by_cases h : ∀ x ∈ P, σ x = η x
  · rw [pinWeight_of_agree _ h, pinWeight_of_agree _ h, weight_add_smul]
  · rw [pinWeight_of_not _ h, pinWeight_of_not _ h, zero_mul]

/-- The derivative of a conditional mean in the field is a conditional covariance. -/
theorem hasDerivAt_pinMean (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (g φ : V → ℝ) (P : Set V)
    (η : V → Bool) (F : (V → Bool) → ℝ) (s : ℝ) :
    HasDerivAt (fun s => pinMean (weight J fun v => g v + s * φ v) P η F)
      (pinCov (weight J fun v => g v + s * φ v) P η F (linearSpin φ)) s := by
  have hexp : ∀ σ : V → Bool, HasDerivAt (fun s : ℝ => Real.exp (s * linearSpin φ σ))
      (Real.exp (s * linearSpin φ σ) * linearSpin φ σ) s := fun σ => by
    simpa using ((hasDerivAt_id s).mul_const (linearSpin φ σ)).exp
  have hsum : ∀ K : (V → Bool) → ℝ,
      HasDerivAt (fun s => ∑ σ, pinWeight (weight J fun v => g v + s * φ v) P η σ * K σ)
        (∑ σ, pinWeight (weight J fun v => g v + s * φ v) P η σ * (K σ * linearSpin φ σ)) s := by
    intro K
    simp only [pinWeight_add_smul]
    refine HasDerivAt.fun_sum fun σ _ => ?_
    have := ((hexp σ).const_mul (pinWeight (weight J g) P η σ)).mul_const (K σ)
    convert this using 1
    ring
  have hZ := sum_pinWeight_pos (isSpinWeight_weight J hJ fun v => g v + s * φ v) P η
  have hone := hsum fun _ => 1
  simp only [mul_one, one_mul] at hone
  have hquot := (hsum F).div hone hZ.ne'
  have hval : ((∑ σ, pinWeight (weight J fun v => g v + s * φ v) P η σ * (F σ * linearSpin φ σ))
        * ∑ σ, pinWeight (weight J fun v => g v + s * φ v) P η σ
      - (∑ σ, pinWeight (weight J fun v => g v + s * φ v) P η σ * F σ)
        * ∑ σ, pinWeight (weight J fun v => g v + s * φ v) P η σ * linearSpin φ σ)
        / (∑ σ, pinWeight (weight J fun v => g v + s * φ v) P η σ) ^ 2
      = pinCov (weight J fun v => g v + s * φ v) P η F (linearSpin φ) := by
    have halg : ∀ a b c z : ℝ, z ≠ 0 → (a * z - b * c) / z ^ 2 = a / z - b / z * (c / z) := by
      intro a b c z hz
      field_simp
    exact halg _ _ _ _ hZ.ne'
  rw [← hval]
  exact hquot

variable {w : (V → Bool) → ℝ} (hw : IsSpinWeight w)

include hw

theorem pinMean_nonneg (P : Set V) (η : V → Bool) {F : (V → Bool) → ℝ} (h : ∀ σ, 0 ≤ F σ) :
    0 ≤ pinMean w P η F := by
  have := pinMean_le_pinMean hw P η (F := fun _ => 0) (G := F) fun σ _ => h σ
  rwa [pinMean_const hw] at this

/-- The inequality of Cauchy and Schwarz for conditional means. -/
theorem pinMean_abs_mul_le (P : Set V) (η : V → Bool) (X Y : (V → Bool) → ℝ) :
    pinMean w P η (fun σ => |X σ * Y σ|)
      ≤ √(pinMean w P η fun σ => X σ ^ 2) * √(pinMean w P η fun σ => Y σ ^ 2) := by
  have hZ := sum_pinWeight_pos hw P η
  set Z := ∑ σ, pinWeight w P η σ
  have hp : ∀ σ, 0 ≤ pinWeight w P η σ / Z := fun σ =>
    div_nonneg (pinWeight_nonneg hw P η σ) hZ.le
  have hform : ∀ K : (V → Bool) → ℝ, pinMean w P η K = ∑ σ, pinWeight w P η σ / Z * K σ := by
    intro K
    rw [pinMean, Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun σ : V → Bool => √(pinWeight w P η σ / Z) * |X σ|)
    fun σ => √(pinWeight w P η σ / Z) * |Y σ|
  have e1 : ∑ σ, pinWeight w P η σ / Z * |X σ * Y σ|
      = ∑ σ, √(pinWeight w P η σ / Z) * |X σ| * (√(pinWeight w P η σ / Z) * |Y σ|) :=
    Finset.sum_congr rfl fun σ _ => by
      have := Real.mul_self_sqrt (hp σ)
      rw [abs_mul]
      linear_combination -(|X σ| * |Y σ|) * this
  have e2 : ∀ K : (V → Bool) → ℝ, ∑ σ, pinWeight w P η σ / Z * K σ ^ 2
      = ∑ σ, (√(pinWeight w P η σ / Z) * |K σ|) ^ 2 := fun K =>
    Finset.sum_congr rfl fun σ _ => by rw [mul_pow, Real.sq_sqrt (hp σ), sq_abs]
  rw [hform, hform, hform, e1, e2, e2]
  exact h

end Abstract

/-! ### Conditional covariances of spins in a box -/

variable {β : ℝ}

/-- With pins, too, the covariance of two spins is at most the zero-field correlation. -/
theorem pinCov_spin_le (hβ : 0 ≤ β) (Λ P : Finset Site) (g : Site → ℝ) (η : Site → Bool)
    (x y : Site) :
    pinCov (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u)
        (Subtype.val ⁻¹' (P : Set Site)) (fun v => η v) (fun σ => spin (extend Λ σ x))
        (fun σ => spin (extend Λ σ y)) ≤ stateCorr β 2 ![x, y] := by
  have hw := isSpinWeight_box hβ Λ g
  -- a spin outside the box or on a pinned site is constant
  have hconst : ∀ z : Site, z ∉ Λ \ P → ∃ c : ℝ, ∀ σ : Λ → Bool,
      (∀ v ∈ (Subtype.val ⁻¹' (P : Set Site) : Set Λ), σ v = η v) → spin (extend Λ σ z) = c := by
    intro z hz
    by_cases hzΛ : z ∈ Λ
    · have hzP : z ∈ P := by
        by_contra h
        exact hz (mem_sdiff.mpr ⟨hzΛ, h⟩)
      refine ⟨spin (η z), fun σ hσ => ?_⟩
      have := hσ ⟨z, hzΛ⟩ hzP
      simp only [extend, hzΛ, dite_true, this]
    · exact ⟨spin true, fun σ _ => by simp only [extend, hzΛ, dite_false]⟩
  by_cases hx : x ∈ Λ \ P
  · by_cases hy : y ∈ Λ \ P
    · have h1 : pinCov (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u)
          (Subtype.val ⁻¹' (P : Set Site)) (fun v => η v) (fun σ => spin (extend Λ σ x))
          (fun σ => spin (extend Λ σ y))
          = boxCov β (Λ \ P) (pinnedField β Λ P g η) (fun σ => spin (σ x)) fun σ => spin (σ y) := by
        have e1 := boxPin_eq_boxExpect β Λ P g η (F := fun σ => spin (σ x)) fun σ τ h => by
          simp only [h x hx]
        have e2 := boxPin_eq_boxExpect β Λ P g η (F := fun σ => spin (σ y)) fun σ τ h => by
          simp only [h y hy]
        have e3 := boxPin_eq_boxExpect β Λ P g η (F := fun σ => spin (σ x) * spin (σ y))
          fun σ τ h => by simp only [h x hx, h y hy]
        rw [boxCov, ← e1, ← e2, ← e3]
        rfl
      rw [h1]
      exact boxCov_spin_le hβ _ _ x y
    · obtain ⟨c, hc⟩ := hconst y hy
      have : pinCov (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u)
          (Subtype.val ⁻¹' (P : Set Site)) (fun v => η v) (fun σ => spin (extend Λ σ x))
          (fun σ => spin (extend Λ σ y)) = 0 := by
        unfold pinCov
        rw [pinMean_congr _ (fun _ _ => rfl) (G := fun σ => spin (extend Λ σ x) * c)
            fun σ hσ => by simp only [hc σ hσ],
          pinMean_congr (F := fun σ => spin (extend Λ σ y)) _ (fun _ _ => rfl) (G := fun _ => c)
            fun σ hσ => hc σ hσ, pinMean_mul_const, pinMean_const hw, sub_self]
      rw [this]
      exact stateCorr_nonneg hβ _
  · obtain ⟨c, hc⟩ := hconst x hx
    have : pinCov (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u)
        (Subtype.val ⁻¹' (P : Set Site)) (fun v => η v) (fun σ => spin (extend Λ σ x))
        (fun σ => spin (extend Λ σ y)) = 0 := by
      unfold pinCov
      rw [pinMean_congr _ (fun _ _ => rfl) (G := fun σ => c * spin (extend Λ σ y))
          fun σ hσ => by simp only [hc σ hσ],
        pinMean_congr (F := fun σ => spin (extend Λ σ x)) _ (fun _ _ => rfl) (G := fun _ => c)
          fun σ hσ => hc σ hσ, pinMean_const_mul, pinMean_const hw, sub_self]
    rw [this]
    exact stateCorr_nonneg hβ _

/-- The zero-field quadratic form that bounds the variance of a linear combination of spins. -/
noncomputable def quadForm (β : ℝ) (Q : Finset Site) (d : Site → ℝ) : ℝ :=
  ∑ x ∈ Q, ∑ y ∈ Q, d x * d y * stateCorr β 2 ![x, y]

/-- The conditional variance of a linear combination of spins with nonnegative coefficients. -/
theorem pinCov_linearSum_le (hβ : 0 ≤ β) (Λ P : Finset Site) (g : Site → ℝ) (η : Site → Bool)
    (Q : Finset Site) {d : Site → ℝ} (hd : ∀ x ∈ Q, 0 ≤ d x) :
    pinCov (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u)
        (Subtype.val ⁻¹' (P : Set Site)) (fun v => η v) (fun σ => linearSum Q d (extend Λ σ))
        (fun σ => linearSum Q d (extend Λ σ)) ≤ quadForm β Q d := by
  set w := weight (fun u v : Λ => coupling β u v) fun u : Λ => g u
  have hexp : pinCov w (Subtype.val ⁻¹' (P : Set Site)) (fun v => η v)
      (fun σ => linearSum Q d (extend Λ σ)) (fun σ => linearSum Q d (extend Λ σ))
      = ∑ x ∈ Q, ∑ y ∈ Q, d x * d y * pinCov w (Subtype.val ⁻¹' (P : Set Site)) (fun v => η v)
          (fun σ => spin (extend Λ σ x)) fun σ => spin (extend Λ σ y) := by
    have h1 : (fun σ : Λ → Bool => linearSum Q d (extend Λ σ) * linearSum Q d (extend Λ σ))
        = fun σ => ∑ x ∈ Q, ∑ y ∈ Q, d x * d y * (spin (extend Λ σ x) * spin (extend Λ σ y)) := by
      funext σ
      unfold linearSum
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have h2 : pinMean w (Subtype.val ⁻¹' (P : Set Site)) (fun v => η v)
        (fun σ => linearSum Q d (extend Λ σ))
        = ∑ x ∈ Q, d x * pinMean w (Subtype.val ⁻¹' (P : Set Site)) (fun v => η v)
          fun σ => spin (extend Λ σ x) := by
      unfold linearSum
      rw [pinMean_sum]
      exact Finset.sum_congr rfl fun x _ => pinMean_const_mul _ _ _ _
    unfold pinCov
    rw [h1, h2, pinMean_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pinMean_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [pinMean_const_mul]
    ring
  rw [hexp]
  exact Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
    mul_le_mul_of_nonneg_left (pinCov_spin_le hβ Λ P g η x y) (mul_nonneg (hd x hx) (hd y hy))

theorem boxCov_linearSum_le (hβ : 0 ≤ β) (Λ : Finset Site) (g : Site → ℝ) (Q : Finset Site)
    {d : Site → ℝ} (hd : ∀ x ∈ Q, 0 ≤ d x) :
    boxCov β Λ g (linearSum Q d) (linearSum Q d) ≤ quadForm β Q d := by
  have h := pinCov_linearSum_le hβ Λ ∅ g (fun _ => true) Q hd
  rw [Finset.coe_empty, Set.preimage_empty] at h
  rwa [boxCov_eq_pinCov β Λ g fun _ => true]

/-! ### Changing the field on a finite set -/

open scoped Classical in
/-- The field `g`, raised by `h` on `Q`. -/
noncomputable def raise (g : Site → ℝ) (Q : Finset Site) (h : ℝ) (x : Site) : ℝ :=
  g x + h * if x ∈ Q then 1 else 0

theorem linearSpin_indicator (Λ Q : Finset Site) (hQ : Q ⊆ Λ) (h : ℝ) (σ : Λ → Bool) :
    linearSpin (fun v : Λ => h * if (v : Site) ∈ Q then 1 else 0) σ
      = linearSum Q (fun _ => h) (extend Λ σ) := by
  rw [linearSpin_eq_sum Λ Q hQ (fun x => h * if x ∈ Q then 1 else 0) fun z hz => by simp [hz]]
  exact Finset.sum_congr rfl fun x hx => by rw [if_pos hx, mul_one]

section Raise

variable (hβ : 0 ≤ β) (Λ : Finset Site) (g : Site → ℝ) {Q B : Finset Site} (hQ : Q ⊆ Λ)
  (hB : B ⊆ Q) {F : (Site → Bool) → ℝ} (hF : Monotone F)

include hβ hQ hB hF

end Raise

/-! ### Infinite volume -/

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (g : Site → ℝ)

include hβ hplus

theorem abs_stateExpect_sub_le {m n : ℕ} {F : (Site → Bool) → ℝ}
    (hdep : DependsOn F (cube m : Set Site)) {M : ℝ} (hM : ∀ σ, |F σ| ≤ M) (hmn : m ≤ n)
    {g₁ g₂ : Site → ℝ} (hg : ∀ y ∈ cube n, g₁ y = g₂ y) :
    |stateExpect β g₁ F - stateExpect β g₂ F| ≤ 6 * ((cube m).card * M) * plusMean β (n - m) := by
  have hF : Continuous F := IsLocal.continuous ⟨m, hdep⟩
  have h := ((tendsto_boxExpect_cube hβ hplus g₁ hF).sub
    (tendsto_boxExpect_cube hβ hplus g₂ hF)).abs
  refine le_of_tendsto h ((eventually_ge_atTop n).mono fun N hN => ?_)
  exact abs_boxExpect_sub_le_of_bounded hβ hdep hM hmn (cube_mono hN) (cube_mono hN) hg

/-- Expectations of local functions are continuous in the field, for fields that agree on larger and
larger cubes. -/
theorem tendsto_stateExpect {ι : Type*} {l : Filter ι} {G : ι → Site → ℝ}
    (hG : ∀ m, ∀ᶠ i in l, ∀ y ∈ cube m, G i y = g y) {F : (Site → Bool) → ℝ} (hF : IsLocal F) :
    Tendsto (fun i => stateExpect β (G i) F) l (𝓝 (stateExpect β g F)) := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  obtain ⟨m, hm⟩ := hF
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall : Tendsto (fun r => 6 * ((cube m).card * M) * plusMean β r) atTop (𝓝 0) := by
    simpa using hplus.const_mul (6 * ((cube m).card * M))
  obtain ⟨r, hr⟩ := (hsmall.eventually_lt_const hε).exists
  filter_upwards [hG (r + m)] with i hi
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_stateExpect_sub_le hβ hplus hm hM (Nat.le_add_left m r) hi) ?_
  rwa [Nat.add_sub_cancel]

theorem IsLocal.mul {F K : (Site → Bool) → ℝ} (hF : IsLocal F) (hK : IsLocal K) :
    IsLocal fun σ => F σ * K σ := by
  obtain ⟨m, hm⟩ := hF
  obtain ⟨n, hn⟩ := hK
  refine ⟨max m n, fun σ τ h => ?_⟩
  simp only
  rw [hm fun x hx => h x (cube_mono (le_max_left m n) hx),
    hn fun x hx => h x (cube_mono (le_max_right m n) hx)]

end State

end IsingMag
