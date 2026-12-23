-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.CondMean
public import IsingMag.Lattice.EuclidShell

/-!
# Rings and the balls inside them

* `ringSites a s x`: the sites `y` with `s e^{-a} < |y - x| < s e^a`, as a finite set.
* `coreSites a s x`: the sites `y` with `|y - x| ≤ s e^{-a}`.
* `encloses_ringSites`: a ring encloses its core.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

theorem exp_le_two {a : ℝ} (ha : a ≤ 1 / 2) : Real.exp a ≤ 2 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp a ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr ha
  have h3 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

theorem half_le_exp_neg {a : ℝ} (ha : a ≤ 1 / 2) : 1 / 2 ≤ Real.exp (-a) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (Real.exp_pos a) (exp_le_two ha)

theorem exp_neg_le_one {a : ℝ} (ha : 0 < a) : Real.exp (-a) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

theorem norm_scaled_sub_comm (x y : Site) : ‖scaled 1 (y - x)‖ = ‖scaled 1 (x - y)‖ := by
  have h := siteNorm_neg (x - y)
  rwa [neg_sub] at h

theorem norm_scaled_self (x : Site) : ‖scaled 1 (x - x)‖ = 0 := by
  rw [sub_self]
  exact siteNorm_zero

theorem norm_scaled_adjacent {x y : Site} (h : Adjacent x y) : ‖scaled 1 (y - x)‖ = 1 :=
  siteNorm_adjacent h

open scoped Classical in
/-- The sites of the ring `s e^{-a} < |y - x| < s e^a`. -/
noncomputable def ringSites (a s : ℝ) (x : Site) : Finset Site :=
  (closedCube x ⌈s * Real.exp a⌉₊).filter fun y =>
    s * Real.exp (-a) < ‖scaled 1 (y - x)‖ ∧ ‖scaled 1 (y - x)‖ < s * Real.exp a

open scoped Classical in
/-- The sites `y` with `|y - x| ≤ s e^{-a}`, inside the ring. -/
noncomputable def coreSites (a s : ℝ) (x : Site) : Finset Site :=
  (closedCube x ⌈s * Real.exp (-a)⌉₊).filter fun y => ‖scaled 1 (y - x)‖ ≤ s * Real.exp (-a)

theorem mem_ringSites {a s : ℝ} {x y : Site} : y ∈ ringSites a s x ↔
    s * Real.exp (-a) < ‖scaled 1 (y - x)‖ ∧ ‖scaled 1 (y - x)‖ < s * Real.exp a := by
  rw [ringSites, Finset.mem_filter, and_iff_right_iff_imp, mem_closedCube]
  exact fun h => (dist_le_norm_scaled x y).trans (h.2.le.trans (Nat.le_ceil _))

theorem coe_ringSites (a s : ℝ) (x : Site) : (ringSites a s x : Set Site) = ringSet a s x := by
  ext y
  rw [Finset.mem_coe, mem_ringSites]
  rfl

theorem mem_coreSites {a s : ℝ} {x y : Site} :
    y ∈ coreSites a s x ↔ ‖scaled 1 (y - x)‖ ≤ s * Real.exp (-a) := by
  rw [coreSites, Finset.mem_filter, and_iff_right_iff_imp, mem_closedCube]
  exact fun h => (dist_le_norm_scaled x y).trans (h.trans (Nat.le_ceil _))

variable {a s : ℝ} {x : Site}

/-- A ring encloses its core. -/
theorem encloses_ringSites (ha : 0 < a) (hs : 1 ≤ a * s) :
    Encloses (ringSites a s x) (coreSites a s x) := by
  have hs0 : 0 < s := by
    by_contra h
    nlinarith [not_lt.mp h]
  refine ⟨Finset.disjoint_left.mpr fun y h1 h2 => ?_, fun y hy z hyz => ?_⟩
  · exact absurd (mem_ringSites.mp h2).1 (not_lt.mpr (mem_coreSites.mp h1))
  · rw [Finset.mem_union, mem_coreSites, mem_ringSites]
    rcases le_or_gt ‖scaled 1 (z - x)‖ (s * Real.exp (-a)) with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have h1 := norm_scaled_sub_le x z y
      rw [norm_scaled_adjacent hyz] at h1
      have h2 := mem_coreSites.mp hy
      have h3 : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
      have h4 : Real.exp (-a) ≤ 1 := exp_neg_le_one ha
      have h5 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      nlinarith

/-- A function of the spins at distance at most `s / 2` lives on the core. -/
theorem core_of_le (ha : a ≤ 1 / 2) (hs : 0 ≤ s) {y : Site} (h : ‖scaled 1 (y - x)‖ ≤ s / 2) :
    y ∈ coreSites a s x :=
  mem_coreSites.mpr (h.trans (by nlinarith [half_le_exp_neg ha]))

/-- The core and the ring lie within distance `2 s`. -/
theorem lt_two_mul_of_mem (ha0 : 0 < a) (ha : a ≤ 1 / 2) (hs : 0 < s) {y : Site}
    (h : y ∈ coreSites a s x ∪ ringSites a s x) : ‖scaled 1 (y - x)‖ < 2 * s := by
  rcases Finset.mem_union.mp h with h | h
  · have h1 := mem_coreSites.mp h
    nlinarith [exp_neg_le_one ha0]
  · have h1 := (mem_ringSites.mp h).2
    nlinarith [exp_le_two ha]

theorem lt_of_mem_ringSites (ha : a ≤ 1 / 2) (hs : 0 < s) {y : Site}
    (h : y ∈ ringSites a s x) : s / 2 < ‖scaled 1 (y - x)‖ := by
  have h1 := (mem_ringSites.mp h).1
  nlinarith [half_le_exp_neg ha]

/-- A ring at a scale at least four times larger does not meet the core. -/
theorem disjoint_ringSites_coreSites (ha0 : 0 < a) (ha : a ≤ 1 / 2) {s' : ℝ} (hs : 0 < s)
    (h : s ≤ s') : Disjoint (ringSites a s' x) (coreSites a s x) := by
  refine Finset.disjoint_left.mpr fun y h1 h2 => ?_
  have h3 := (mem_ringSites.mp h1).1
  have h4 := mem_coreSites.mp h2
  nlinarith [Real.exp_pos (-a)]

/-! ### Centred bonds -/

theorem dependsOn_centred {J : Site → Site → ℝ} {F : (Site → Bool) → ℝ} {S : Set Site}
    (h : DependsOn F S) : DependsOn (centred J F) S := fun σ τ hs => by
  rw [centred, centred, h hs]

theorem dependsOn_bond_pair (x x' : Site) : DependsOn (bondSpin x x') ({x, x'} : Set Site) :=
  fun σ τ h => by rw [bondSpin, bondSpin, h x (by simp), h x' (by simp)]

theorem bondSpin_flip (x x' : Site) (σ : Site → Bool) :
    (bondSpin x x' fun y => !σ y) = bondSpin x x' σ := by
  have h (b : Bool) : spin (!b) = -spin b := by cases b <;> simp [spin]
  rw [bondSpin, bondSpin, h, h, neg_mul_neg]

/-- A centred bond is a centred even function of the spins near its centre. -/
theorem isCentredEven_bond {J : Site → Site → ℝ} {x x' : Site} (hx : Adjacent x x') {S : Set Site}
    (hS : ∀ y, ‖scaled 1 (y - x)‖ ≤ 1 → y ∈ S) :
    IsCentredEven (couplingState J : Measure (Site → Bool)) S (centred J (bondSpin x x')) := by
  refine ⟨?_, fun σ => ?_, ?_⟩
  · refine dependsOn_centred fun σ τ h => dependsOn_bond_pair x x' fun y hy => h y (hS y ?_)
    rcases hy with rfl | hy
    · rw [norm_scaled_self]
      exact zero_le_one
    · rw [mem_singleton_iff.mp hy, norm_scaled_adjacent hx]
  · rw [centred, centred, bondSpin_flip]
  · change ∫ σ, (bondSpin x x' σ - couplingMean J (bondSpin x x')) ∂_ = 0
    rw [integral_sub ((isLocal_bondSpin x x').integrable _) (integrable_const _), integral_const]
    simp [couplingMean]

end IsingMag
