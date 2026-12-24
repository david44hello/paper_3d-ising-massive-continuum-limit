-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.FourSpins
public import IsingMag.Units.ReturnToBond
public import IsingMag.Units.Analysis
public import IsingMag.Thermal.UnitDrop
public import IsingMag.Thermal.CouplingChange
public import IsingMag.Radial.OverlapState

/-!
# The covariance of two pairs of spins in infinite volume

`G` is the pair function `thermalPair β` of the zero-field state at a coupling `β ≥ 0`.
* `unit71_pairCovariance_nonneg`, `unit71_pairCovariance_le`:
  `0 ≤ Cov(σ_x σ_y, σ_a σ_b) ≤ G(a - x) G(b - y) + G(b - x) G(a - y)`.
* `unit71_four_point`: the covariance is at least `|G(a - x) G(b - y) - G(b - x) G(a - y)|`.
* `unit71_defect_form`: the difference of the two sides of the upper bound is a positive semidefinite
  matrix in `x`, `y`.
* `unit71_pairCovariance_translate`: translation invariance.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {β : ℝ}

theorem unit71_extend_of_mem {Λ : Finset Site} (σ : Λ → Bool) {x : Site} (hx : x ∈ Λ) :
    extend Λ σ x = σ ⟨x, hx⟩ := by rw [extend, dif_pos hx]

theorem unit71_isCoupling (hβ : 0 ≤ β) : IsCoupling 0 β (coupling β) := isCoupling_coupling hβ le_rfl

theorem unit71_isLocal_four (x y a b : Site) : IsLocal fun σ => bondSpin x y σ * bondSpin a b σ :=
  (isLocal_bondSpin x y).mul' (isLocal_bondSpin a b)

theorem unit71_pair_comm (x y : Site) : bondSpin x y = bondSpin y x := funext fun _ => mul_comm _ _

theorem unit71_pair_eq (hβ : 0 ≤ β) (x y : Site) :
    couplingMean (coupling β) (bondSpin x y) = thermalPair β (y - x) := unit_coupling_pair_eq hβ x y

theorem unit71_thermalPair_neg (hβ : 0 ≤ β) (x : Site) : thermalPair β (-x) = thermalPair β x := by
  have h1 := unit71_pair_eq hβ x 0
  have h2 := unit71_pair_eq hβ 0 x
  rw [unit71_pair_comm x 0, h2, sub_zero, zero_sub] at h1
  exact h1.symm

theorem unit71_thermalPair_sub (hβ : 0 ≤ β) (x y : Site) : thermalPair β (x - y) = thermalPair β (y - x) := by
  rw [← unit71_thermalPair_neg hβ, neg_sub]

theorem unit71_pairCovariance_eq (hβ : 0 ≤ β) (x y a b : Site) :
    pairCovariance β (bondSpin x y) (a, b)
      = (couplingMean (coupling β) fun σ => bondSpin x y σ * bondSpin a b σ)
        - thermalPair β (y - x) * thermalPair β (b - a) := by
  rw [pairCovariance, unit71_pair_eq hβ, unit71_pair_eq hβ]

theorem unit71_pairCovariance_nonneg (hβ : 0 ≤ β) (x y : Site) (p : Site × Site) :
    0 ≤ pairCovariance β (bondSpin x y) p :=
  sub_nonneg.mpr (unit_couplingMean_pair_mul (unit71_isCoupling hβ) x y p.1 p.2)

/-- An inequality between means in finite cubes passes to the state. -/
theorem unit71_eventually_mem (s : Finset Site) : ∀ᶠ n in atTop, s ⊆ cube n := unit_eventually_cube s

theorem unit71_freeMean_eq {Λ : Finset Site} {F : (Site → Bool) → ℝ} {G : (Λ → Bool) → ℝ}
    (h : ∀ σ, F (extend Λ σ) = G σ) :
    freeMean (coupling β) Λ F = gibbsMean (fun u v : Λ => coupling β u v) 0 G := by
  rw [freeMean]
  change gibbsMean _ 0 _ = _
  congr 1
  funext σ
  exact h σ

theorem unit71_freeMean_pair {Λ : Finset Site} {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    freeMean (coupling β) Λ (bondSpin x y)
      = gibbsMean (fun u v : Λ => coupling β u v) 0 fun σ => spin (σ ⟨x, hx⟩) * spin (σ ⟨y, hy⟩) :=
  unit71_freeMean_eq fun σ => by
    rw [bondSpin, unit71_extend_of_mem σ hx, unit71_extend_of_mem σ hy]

theorem unit71_freeMean_four {Λ : Finset Site} {x y a b : Site} (hx : x ∈ Λ) (hy : y ∈ Λ) (ha : a ∈ Λ)
    (hb : b ∈ Λ) :
    freeMean (coupling β) Λ (fun σ => bondSpin x y σ * bondSpin a b σ)
      = gibbsMean (fun u v : Λ => coupling β u v) 0 fun σ =>
          spin (σ ⟨x, hx⟩) * spin (σ ⟨y, hy⟩) * (spin (σ ⟨a, ha⟩) * spin (σ ⟨b, hb⟩)) :=
  unit71_freeMean_eq fun σ => by
    rw [bondSpin, bondSpin, unit71_extend_of_mem σ hx, unit71_extend_of_mem σ hy,
      unit71_extend_of_mem σ ha, unit71_extend_of_mem σ hb]

theorem unit71_tendsto_pair (hβ : 0 ≤ β) (x y : Site) :
    Tendsto (fun n => freeMean (coupling β) (cube n) (bondSpin x y)) atTop (𝓝 (thermalPair β (y - x))) := by
  rw [← unit71_pair_eq hβ]
  exact tendsto_freeMean (unit71_isCoupling hβ) (isLocal_bondSpin x y)

theorem unit71_tendsto_four (hβ : 0 ≤ β) (x y a b : Site) :
    Tendsto (fun n => freeMean (coupling β) (cube n) fun σ => bondSpin x y σ * bondSpin a b σ) atTop
      (𝓝 (couplingMean (coupling β) fun σ => bondSpin x y σ * bondSpin a b σ)) :=
  tendsto_freeMean (unit71_isCoupling hβ) (unit71_isLocal_four x y a b)

theorem unit71_pairCovariance_le (hβ : 0 ≤ β) (x y a b : Site) :
    pairCovariance β (bondSpin x y) (a, b)
      ≤ thermalPair β (a - x) * thermalPair β (b - y) + thermalPair β (b - x) * thermalPair β (a - y) := by
  rw [unit71_pairCovariance_eq hβ, sub_le_iff_le_add]
  refine le_of_tendsto_of_tendsto (unit71_tendsto_four hβ x y a b)
    ((((unit71_tendsto_pair hβ x a).mul (unit71_tendsto_pair hβ y b)).add
      ((unit71_tendsto_pair hβ x b).mul (unit71_tendsto_pair hβ y a))).add
        ((unit71_tendsto_pair hβ x y).mul (unit71_tendsto_pair hβ a b))) ?_
  filter_upwards [unit71_eventually_mem {x, y, a, b}] with n hn
  have hx : x ∈ cube n := hn (by simp)
  have hy : y ∈ cube n := hn (by simp)
  have ha : a ∈ cube n := hn (by simp)
  have hb : b ∈ cube n := hn (by simp)
  rw [unit71_freeMean_four hx hy ha hb, unit71_freeMean_pair hx ha, unit71_freeMean_pair hy hb,
    unit71_freeMean_pair hx hb, unit71_freeMean_pair hy ha, unit71_freeMean_pair hx hy,
    unit71_freeMean_pair ha hb]
  have h := unit71_four_le (V := cube n) (J := fun u v => coupling β u v)
    (fun u v => coupling_nonneg hβ _ _) ⟨x, hx⟩ ⟨y, hy⟩ ⟨a, ha⟩ ⟨b, hb⟩
  linarith

/-- **The four-point inequality.** -/
theorem unit71_four_point (hβ : 0 ≤ β) (x y a b : Site) :
    |thermalPair β (a - x) * thermalPair β (b - y) - thermalPair β (b - x) * thermalPair β (a - y)|
      ≤ pairCovariance β (bondSpin x y) (a, b) := by
  have hsign : ∀ s : ℝ, |s| = 1 → s * (thermalPair β (a - x) * thermalPair β (b - y)
      - thermalPair β (b - x) * thermalPair β (a - y)) ≤ pairCovariance β (bondSpin x y) (a, b) := by
    intro s hs
    rw [unit71_pairCovariance_eq hβ]
    have hbox : ∀ᶠ n in atTop, s * (freeMean (coupling β) (cube n) (bondSpin x a)
          * freeMean (coupling β) (cube n) (bondSpin y b)
        - freeMean (coupling β) (cube n) (bondSpin x b) * freeMean (coupling β) (cube n) (bondSpin y a))
        ≤ (freeMean (coupling β) (cube n) fun σ => bondSpin x y σ * bondSpin a b σ)
          - freeMean (coupling β) (cube n) (bondSpin x y) * freeMean (coupling β) (cube n) (bondSpin a b) := by
      filter_upwards [unit71_eventually_mem {x, y, a, b}] with n hn
      have hx : x ∈ cube n := hn (by simp)
      have hy : y ∈ cube n := hn (by simp)
      have ha : a ∈ cube n := hn (by simp)
      have hb : b ∈ cube n := hn (by simp)
      have h := boxExpect_overlap_nonneg hβ (cube n) ![x, y] ![a, b]
        (by intro i; fin_cases i <;> assumption) (by intro i; fin_cases i <;> assumption)
        (F := fun ω => 1 - s * (spin (ω x) * spin (ω a))) fun ω => by
          have h1 : |s * (spin (ω x) * spin (ω a))| ≤ 1 := by
            rw [abs_mul, hs, one_mul]
            cases ω x <;> cases ω a <;> norm_num [spin]
          linarith [(abs_le.mp h1).2]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, spin_beq] at h
      have hfree : ∀ F, boxExpect β (cube n) 0 F = freeMean (coupling β) (cube n) F := fun F => rfl
      have hsq : ∀ (σ : Site → Bool) (z : Site), spin (σ z) * spin (σ z) = 1 := fun σ z => spin_mul_self _
      have hin : ∀ σ : Site → Bool, boxExpect β (cube n) 0 (fun τ =>
          (spin (σ x) * spin (σ y) - spin (τ x) * spin (τ y))
            * (1 - s * (spin (σ x) * spin (τ x) * (spin (σ a) * spin (τ a))))
            * (spin (σ a) * spin (σ b) - spin (τ a) * spin (τ b)))
          = bondSpin x y σ * bondSpin a b σ
            + (-freeMean (coupling β) (cube n) (bondSpin a b)) * bondSpin x y σ
            + (-freeMean (coupling β) (cube n) (bondSpin x y)) * bondSpin a b σ
            + (freeMean (coupling β) (cube n) fun σ => bondSpin x y σ * bondSpin a b σ)
            + (-s * freeMean (coupling β) (cube n) (bondSpin x a)) * bondSpin y b σ
            + (s * freeMean (coupling β) (cube n) (bondSpin x b)) * bondSpin y a σ
            + (s * freeMean (coupling β) (cube n) (bondSpin y a)) * bondSpin x b σ
            + (-s * freeMean (coupling β) (cube n) (bondSpin y b)) * bondSpin x a σ := fun σ => by
        have hexp : (fun τ : Site → Bool => (spin (σ x) * spin (σ y) - spin (τ x) * spin (τ y))
            * (1 - s * (spin (σ x) * spin (τ x) * (spin (σ a) * spin (τ a))))
            * (spin (σ a) * spin (σ b) - spin (τ a) * spin (τ b)))
            = fun τ => bondSpin x y σ * bondSpin a b σ * 1 + (-bondSpin x y σ) * bondSpin a b τ
              + (-bondSpin a b σ) * bondSpin x y τ + (bondSpin x y τ * bondSpin a b τ)
              + (-s * bondSpin y b σ) * bondSpin x a τ + (s * bondSpin y a σ) * bondSpin x b τ
              + (s * bondSpin x b σ) * bondSpin y a τ + (-s * bondSpin x a σ) * bondSpin y b τ := by
          funext τ
          simp only [bondSpin]
          linear_combination (-(s * spin (σ y) * spin (σ b) * spin (τ x) * spin (τ a))
              * (spin (σ a) * spin (σ a))) * hsq σ x
            + (-(s * spin (σ y) * spin (σ b) * spin (τ x) * spin (τ a))) * hsq σ a
            + (s * spin (σ y) * spin (σ a) * spin (τ x) * spin (τ b) * (spin (τ a) * spin (τ a))) * hsq σ x
            + (s * spin (σ y) * spin (σ a) * spin (τ x) * spin (τ b)) * hsq τ a
            + (s * spin (σ x) * spin (σ b) * spin (τ y) * spin (τ a) * (spin (σ a) * spin (σ a))) * hsq τ x
            + (s * spin (σ x) * spin (σ b) * spin (τ y) * spin (τ a)) * hsq σ a
            + (-(s * spin (σ x) * spin (σ a) * spin (τ y) * spin (τ b)) * (spin (τ a) * spin (τ a))) * hsq τ x
            + (-(s * spin (σ x) * spin (σ a) * spin (τ y) * spin (τ b))) * hsq τ a
        rw [hexp]
        simp only [boxExpect_add, boxExpect_const_mul]
        have h1 : boxExpect β (cube n) 0 (fun _ => (1 : ℝ)) = 1 := by
          rw [boxExpect_eq_integral]; simp
        rw [h1]
        simp only [hfree]
        ring
      simp only [hin, boxExpect_add, boxExpect_const_mul] at h
      have h1 : ∀ c : ℝ, boxExpect β (cube n) 0 (fun _ => c) = c := fun c => by
        rw [boxExpect_eq_integral]; simp
      rw [h1] at h
      simp only [hfree] at h
      linarith
    exact le_of_tendsto_of_tendsto ((((unit71_tendsto_pair hβ x a).mul (unit71_tendsto_pair hβ y b)).sub
      ((unit71_tendsto_pair hβ x b).mul (unit71_tendsto_pair hβ y a))).const_mul s)
      ((unit71_tendsto_four hβ x y a b).sub
        ((unit71_tendsto_pair hβ x y).mul (unit71_tendsto_pair hβ a b))) hbox
  rw [abs_le]
  have h1 := hsign 1 (by norm_num)
  have h2 := hsign (-1) (by norm_num)
  constructor <;> linarith

/-- The deficit in the upper bound of the covariance. -/
noncomputable def pairDefect (β : ℝ) (x y : Site) (p : Site × Site) : ℝ :=
  thermalPair β (p.1 - x) * thermalPair β (p.2 - y) + thermalPair β (p.2 - x) * thermalPair β (p.1 - y)
    - pairCovariance β (bondSpin x y) p

/-- For fixed `a`, `b` the deficit is a positive semidefinite matrix in `x`, `y`. -/
theorem unit71_defect_form (hβ : 0 ≤ β) (p : Site × Site) (s : Finset Site) (ξ : Site → ℝ) :
    0 ≤ ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * pairDefect β x y p := by
  obtain ⟨a, b⟩ := p
  have hlim : Tendsto (fun n => ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y
      * (freeMean (coupling β) (cube n) (bondSpin x a) * freeMean (coupling β) (cube n) (bondSpin y b)
        + freeMean (coupling β) (cube n) (bondSpin x b) * freeMean (coupling β) (cube n) (bondSpin y a)
        - ((freeMean (coupling β) (cube n) fun σ => bondSpin x y σ * bondSpin a b σ)
          - freeMean (coupling β) (cube n) (bondSpin x y) * freeMean (coupling β) (cube n) (bondSpin a b))))
      atTop (𝓝 (∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * pairDefect β x y (a, b))) := by
    refine tendsto_finset_sum _ fun x _ => tendsto_finset_sum _ fun y _ => ?_
    rw [pairDefect, unit71_pairCovariance_eq hβ]
    exact ((((unit71_tendsto_pair hβ x a).mul (unit71_tendsto_pair hβ y b)).add
      ((unit71_tendsto_pair hβ x b).mul (unit71_tendsto_pair hβ y a))).sub
        ((unit71_tendsto_four hβ x y a b).sub
          ((unit71_tendsto_pair hβ x y).mul (unit71_tendsto_pair hβ a b)))).const_mul _
  refine ge_of_tendsto hlim ?_
  classical
  filter_upwards [unit71_eventually_mem (insert a (insert b s))] with n hn
  have ha : a ∈ cube n := hn (by simp)
  have hb : b ∈ cube n := hn (by simp)
  have hs : s ⊆ cube n := fun x hx => hn (by simp [hx])
  set J : cube n → cube n → ℝ := fun u v => coupling β u v with hJ
  let η : cube n → ℝ := fun u => if (u : Site) ∈ s then ξ u else 0
  have h := unit71_square_cov_le (V := cube n) (J := J) (fun u v => coupling_nonneg hβ _ _)
    (fun u v => coupling_comm β u v) (fun v => by simp [hJ, coupling, Adjacent]) η ⟨a, ha⟩ ⟨b, hb⟩
  -- the linear combination as a sum over `s`
  let X : (Site → Bool) → ℝ := fun σ => ∑ x ∈ s, ξ x * spin (σ x)
  have hX : ∀ σ : cube n → Bool, linearSpin η σ = X (extend (cube n) σ) := fun σ => by
    have h1 : ∀ x ∈ s, ξ x * spin (extend (cube n) σ x)
        = (if x ∈ s then ξ x else 0) * spin (extend (cube n) σ x) := fun x hx => by rw [if_pos hx]
    change ∑ v, η v * spin (σ v) = ∑ x ∈ s, ξ x * spin (extend (cube n) σ x)
    rw [Finset.sum_congr rfl h1, Finset.sum_subset hs fun x _ hx => by rw [if_neg hx, zero_mul],
      ← Finset.sum_coe_sort (cube n)]
    exact Finset.sum_congr rfl fun u _ => by rw [unit71_extend_of_mem σ u.2]
  have e1 : gibbsMean J 0 (fun σ => spin (σ ⟨a, ha⟩) * spin (σ ⟨b, hb⟩) * linearSpin η σ ^ 2)
      = ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y
        * freeMean (coupling β) (cube n) fun σ => bondSpin x y σ * bondSpin a b σ := by
    rw [← unit71_freeMean_eq (F := fun σ => ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * (bondSpin x y σ * bondSpin a b σ))
      fun σ => ?_]
    · simp only [freeMean_sum, freeMean_const_mul]
    · rw [hX, pow_two, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [bondSpin, bondSpin, unit71_extend_of_mem σ ha, unit71_extend_of_mem σ hb]
      ring
  have e2 : gibbsMean J 0 (fun σ => linearSpin η σ ^ 2)
      = ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * freeMean (coupling β) (cube n) (bondSpin x y) := by
    rw [← unit71_freeMean_eq (F := fun σ => ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * bondSpin x y σ) fun σ => ?_]
    · simp only [freeMean_sum, freeMean_const_mul]
    · rw [hX, pow_two, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [bondSpin]
      ring
  have e3 : ∀ (c : Site) (hc : c ∈ cube n), gibbsMean J 0 (fun σ => spin (σ ⟨c, hc⟩) * linearSpin η σ)
      = ∑ x ∈ s, ξ x * freeMean (coupling β) (cube n) (bondSpin x c) := fun c hc => by
    rw [← unit71_freeMean_eq (F := fun σ => ∑ x ∈ s, ξ x * bondSpin x c σ) fun σ => ?_]
    · simp only [freeMean_sum, freeMean_const_mul]
    · rw [hX, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [bondSpin, unit71_extend_of_mem σ hc]
      ring
  have e4 : gibbsMean J 0 (fun σ => spin (σ ⟨a, ha⟩) * spin (σ ⟨b, hb⟩))
      = freeMean (coupling β) (cube n) (bondSpin a b) := (unit71_freeMean_pair ha hb).symm
  rw [e1, e2, e3 a ha, e3 b hb, e4] at h
  have e5 : ∀ c d : Site, (∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * (freeMean (coupling β) (cube n) (bondSpin x c)
        * freeMean (coupling β) (cube n) (bondSpin y d)))
      = (∑ x ∈ s, ξ x * freeMean (coupling β) (cube n) (bondSpin x c))
        * ∑ x ∈ s, ξ x * freeMean (coupling β) (cube n) (bondSpin x d) := fun c d => by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have e6 : (∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * freeMean (coupling β) (cube n) (bondSpin x y))
        * freeMean (coupling β) (cube n) (bondSpin a b)
      = ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * (freeMean (coupling β) (cube n) (bondSpin x y)
        * freeMean (coupling β) (cube n) (bondSpin a b)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, e5]
  rw [← e6]
  linarith

theorem unit71_couplingMean_translate (hβ : 0 ≤ β) (c x y a b : Site) :
    (couplingMean (coupling β) fun σ => bondSpin (x + c) (y + c) σ * bondSpin (a + c) (b + c) σ)
      = couplingMean (coupling β) fun σ => bondSpin x y σ * bondSpin a b σ := by
  have h : ∀ x y a b : Site, (couplingMean (coupling β) fun σ => bondSpin x y σ * bondSpin a b σ)
      = stateCorr β 4 ![x, y, a, b] := fun x y a b => by
    rw [← couplingMean_coupling_prod hβ]
    congr 1
    funext σ
    rw [Fin.prod_univ_four]
    simp only [bondSpin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [h, h, ← stateCorr_translate hβ ![x, y, a, b] c]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem unit71_pairCovariance_translate (hβ : 0 ≤ β) (c x y a b : Site) :
    pairCovariance β (bondSpin (x + c) (y + c)) (a + c, b + c) = pairCovariance β (bondSpin x y) (a, b) := by
  rw [unit71_pairCovariance_eq hβ, unit71_pairCovariance_eq hβ, unit71_couplingMean_translate hβ,
    add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

end IsingMag
