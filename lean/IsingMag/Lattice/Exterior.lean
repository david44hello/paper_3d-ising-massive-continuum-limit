-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Finite

/-!
# Changing the field far away on the cubic lattice

The nearest-neighbour Ising model on finite subsets of `ℤ³`, with real spins `±1` and an arbitrary
external field.  If two fields agree near a site, then the two means of the spin at that site differ
by at most twice the zero-field mean with plus boundary.  The theorem of
Ding, Song and Sun, `DingSongSunComparison`, is a hypothesis in this file.  It is proved in
`Lattice/DingSongSun.lean`.
-/

@[expose] public section

namespace IsingMag

open Finset

/-! ### Elementary geometry -/

theorem adjacent_comm (u v : Site) : Adjacent u v ↔ Adjacent v u := by
  simp only [Adjacent, abs_sub_comm]

theorem not_adjacent_self (u : Site) : ¬ Adjacent u u := by simp [Adjacent]

theorem adjacent_sub (u v x : Site) : Adjacent (u - x) (v - x) ↔ Adjacent u v := by
  simp only [Adjacent, Pi.sub_apply, sub_sub_sub_cancel_right]

theorem coupling_comm (β : ℝ) (u v : Site) : coupling β u v = coupling β v u := by
  simp only [coupling, adjacent_comm u v]

theorem coupling_self (β : ℝ) (u : Site) : coupling β u u = 0 := by
  simp [coupling, not_adjacent_self]

theorem coupling_nonneg {β : ℝ} (hβ : 0 ≤ β) (u v : Site) : 0 ≤ coupling β u v := by
  unfold coupling; split_ifs <;> simp [hβ]

theorem mem_openCube {x y : Site} {r : ℕ} :
    y ∈ openCube x r ↔ ∀ i, x i - r < y i ∧ y i < x i + r := by
  simp [openCube]

theorem mem_neighbours {u v : Site} : u ∈ neighbours v ↔ Adjacent v u := by
  simp only [neighbours, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h i
  have hi : |v i - u i| ≤ 1 := by
    have h' : ∑ j, |v j - u j| = 1 := h
    rw [← h']
    exact Finset.single_le_sum (f := fun j => |v j - u j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
  rw [abs_le] at hi
  constructor <;> linarith [hi.1, hi.2]

theorem boundaryField_nonneg {β : ℝ} (hβ : 0 ≤ β) (D : Finset Site) (v : Site) :
    0 ≤ boundaryField β D (fun _ => 1) v :=
  mul_nonneg hβ (Finset.sum_nonneg fun _ _ => zero_le_one)

theorem boundaryField_translate (β : ℝ) (x : Site) (r : ℕ) (v : Site) :
    boundaryField β (openCube x r) (fun _ => 1) v
      = boundaryField β (openCube 0 r) (fun _ => 1) (v - x) := by
  have hcube : ∀ u, u - x ∈ openCube 0 r ↔ u ∈ openCube x r := fun u => by
    simp only [mem_openCube, Pi.sub_apply, Pi.zero_apply]
    exact forall_congr' fun i => by constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  unfold boundaryField
  congr 1
  refine Finset.sum_nbij' (fun u => u - x) (fun u => u + x) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_sdiff, mem_neighbours] at hu ⊢
    exact ⟨(adjacent_sub v u x).mpr hu.1, fun h => hu.2 ((hcube u).mp h)⟩
  · intro u hu
    rw [Finset.mem_sdiff, mem_neighbours] at hu ⊢
    refine ⟨(adjacent_sub v (u + x) x).mp (by simpa using hu.1), fun h => hu.2 ?_⟩
    simpa using (hcube (u + x)).mpr h
  · intro u _; simp
  · intro u _; simp
  · intro u _; rfl

theorem abs_spin (a : Bool) : |spin a| = 1 := by cases a <;> norm_num [spin]

/-- The mean of a spin inside the box in terms of the finite model. -/
theorem boxMean_of_mem (β : ℝ) {Λ : Finset Site} (g : Site → ℝ) {x : Site} (h : x ∈ Λ) :
    boxMean β Λ g x
      = spinMean (fun u v : Λ => coupling β u v) (fun u : Λ => g u) ⟨x, h⟩ := by
  simp only [boxMean, boxExpect, spinMean, extend, h, dite_true]

/-! ### The comparison -/

/-- The spins of `Λ` outside `D` act on a site of `D` at most as strongly as plus spins at all
sites outside `D`. -/
theorem abs_exterior_le {β : ℝ} (hβ : 0 ≤ β) (Λ D : Finset Site) (u : Site)
    (η : {v : Λ // ¬ (v : Site) ∈ D} → Bool) :
    |∑ v : {v : Λ // ¬ (v : Site) ∈ D}, coupling β u v * spin (η v)|
      ≤ boundaryField β D (fun _ => 1) u := by
  let place : {v : Λ // ¬ (v : Site) ∈ D} ↪ Site :=
    ⟨fun v => v.1.1, fun a b h => Subtype.ext (Subtype.ext h)⟩
  calc |∑ v : {v : Λ // ¬ (v : Site) ∈ D}, coupling β u v * spin (η v)|
      ≤ ∑ v : {v : Λ // ¬ (v : Site) ∈ D}, coupling β u (place v) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
        rw [abs_mul, abs_spin, mul_one, abs_of_nonneg (coupling_nonneg hβ _ _)]
        exact le_rfl
    _ = ∑ w ∈ Finset.univ.map place, coupling β u w := (Finset.sum_map _ _ _).symm
    _ = ∑ w ∈ (Finset.univ.map place).filter (Adjacent u), β := by
        rw [Finset.sum_filter]; rfl
    _ ≤ ∑ w ∈ neighbours u \ D, β := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) (fun _ _ _ => hβ)
        obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp hw
        obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hmem
        exact Finset.mem_sdiff.mpr ⟨mem_neighbours.mpr hadj, v.2⟩
    _ = boundaryField β D (fun _ => 1) u := by
        simp [boundaryField, mul_comm]

theorem mem_openCube_shift {x y : Site} {r : ℕ} : y ∈ openCube x r ↔ y - x ∈ openCube 0 r := by
  simp only [mem_openCube, Pi.sub_apply, Pi.zero_apply]
  exact forall_congr' fun i => by constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem self_mem_openCube (x : Site) {r : ℕ} (hr : 1 ≤ r) : x ∈ openCube x r := by
  have : (1 : ℤ) ≤ r := by exact_mod_cast hr
  exact mem_openCube.mpr fun i => by constructor <;> linarith

/-- The finite model on the part of a box inside a cube about `x` is the model on the cube about
the origin. -/
theorem spinMean_inside_eq (β : ℝ) {Λ : Finset Site} {x : Site} {r : ℕ} (hΛ : openCube x r ⊆ Λ)
    (hx : x ∈ openCube x r) (k : Site → ℝ) :
    spinMean (fun u v : {v : Λ // (v : Site) ∈ openCube x r} => coupling β u v)
        (fun v => k v) ⟨⟨x, hΛ hx⟩, hx⟩
      = boxMean β (openCube 0 r) (fun y => k (x + y)) 0 := by
  have hzero : (0 : Site) ∈ openCube 0 r := by
    have := mem_openCube_shift.mp hx
    rwa [sub_self] at this
  let shift : {v : Λ // (v : Site) ∈ openCube x r} ≃ (openCube 0 r : Finset Site) :=
    { toFun := fun v => ⟨(v : Site) - x, mem_openCube_shift.mp v.2⟩
      invFun := fun w =>
        have hw : (w : Site) + x ∈ openCube x r :=
          mem_openCube_shift.mpr (by rw [add_sub_cancel_right]; exact w.2)
        ⟨⟨(w : Site) + x, hΛ hw⟩, hw⟩
      left_inv := fun v => by apply Subtype.ext; apply Subtype.ext; simp
      right_inv := fun w => by apply Subtype.ext; simp }
  rw [boxMean_of_mem _ _ hzero]
  have hcenter : (⟨0, hzero⟩ : (openCube 0 r : Finset Site))
      = shift ⟨⟨x, hΛ hx⟩, hx⟩ := by
    apply Subtype.ext
    change (0 : Site) = x - x
    simp
  rw [hcenter]
  refine spinMean_relabel shift _ _ _ _ (fun u v => ?_) (fun u => ?_) _
  · change coupling β _ _ = coupling β ((u : Site) - x) ((v : Site) - x)
    simp only [coupling, adjacent_sub]
  · change k u = k (x + ((u : Site) - x))
    rw [add_sub_cancel]

/-- The mean of a spin is at most the mean with plus spins outside a cube about its site. -/
theorem boxMean_le_plus {β : ℝ} (hβ : 0 ≤ β) {Λ : Finset Site} {x : Site} {r : ℕ} (hr : 1 ≤ r)
    (hΛ : openCube x r ⊆ Λ) (g : Site → ℝ) :
    boxMean β Λ g x ≤ boxMean β (openCube 0 r)
      (fun y => g (x + y) + boundaryField β (openCube 0 r) (fun _ => 1) y) 0 := by
  have hx := self_mem_openCube x hr
  have h := spinMean_inside_eq β hΛ hx
    (fun y => g y + boundaryField β (openCube x r) (fun _ => 1) y)
  simp only [boundaryField_translate β x r, add_sub_cancel_left] at h
  rw [boxMean_of_mem β g (hΛ hx), ← h]
  refine spinMean_le_of_conditional (fun v : Λ => (v : Site) ∈ openCube x r) _
    (fun u v => coupling_comm β u v) _ ⟨⟨x, hΛ hx⟩, hx⟩ _
    fun η => spinMean_mono _ (fun u v => coupling_nonneg hβ _ _) (fun v => ?_) _
  have := (abs_le.mp (abs_exterior_le hβ Λ (openCube x r) (v : Site) η)).2
  rw [← boundaryField_translate β x r]
  exact add_le_add le_rfl this

/-- The mean of a spin is at least the mean with minus spins outside a cube about its site. -/
theorem minus_le_boxMean {β : ℝ} (hβ : 0 ≤ β) {Λ : Finset Site} {x : Site} {r : ℕ} (hr : 1 ≤ r)
    (hΛ : openCube x r ⊆ Λ) (g : Site → ℝ) :
    boxMean β (openCube 0 r)
      (fun y => g (x + y) - boundaryField β (openCube 0 r) (fun _ => 1) y) 0 ≤ boxMean β Λ g x := by
  have hx := self_mem_openCube x hr
  have h := spinMean_inside_eq β hΛ hx
    (fun y => g y - boundaryField β (openCube x r) (fun _ => 1) y)
  simp only [boundaryField_translate β x r, add_sub_cancel_left] at h
  rw [boxMean_of_mem β g (hΛ hx), ← h]
  refine le_spinMean_of_conditional (fun v : Λ => (v : Site) ∈ openCube x r) _
    (fun u v => coupling_comm β u v) _ ⟨⟨x, hΛ hx⟩, hx⟩ _
    fun η => spinMean_mono _ (fun u v => coupling_nonneg hβ _ _) (fun v => ?_) _
  have := (abs_le.mp (abs_exterior_le hβ Λ (openCube x r) (v : Site) η)).1
  rw [← boundaryField_translate β x r]
  simp only [inducedField, sub_eq_add_neg]
  exact add_le_add le_rfl this

theorem abs_boxMean_le_one (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (x : Site) :
    |boxMean β Λ g x| ≤ 1 := by
  have hsum : |∑ σ : Λ → Bool, weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u) σ
      * spin (extend Λ σ x)| ≤ partitionFn (fun u v : Λ => coupling β u v) (fun u : Λ => g u) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [abs_mul, abs_spin, mul_one, abs_of_pos (weight_pos _ _ σ)]
  rw [boxMean, boxExpect, gibbsMean, abs_div, abs_of_pos (partitionFn_pos _ _),
    div_le_one (partitionFn_pos _ _)]
  exact hsum

theorem plusMean_zero (β : ℝ) : plusMean β 0 = 1 := by
  have h : ∀ σ : (openCube 0 0 : Finset Site) → Bool, spin (extend (openCube 0 0) σ 0) = 1 := by
    intro σ
    have : (0 : Site) ∉ openCube 0 0 := by simp [mem_openCube]
    simp [extend, this, spin]
  rw [plusMean, boxMean, boxExpect, gibbsMean]
  simp only [h, mul_one]
  exact div_self (partitionFn_pos _ _).ne'

/-- **Finite conditional comparison.**  Take two finite boxes, a site in each, and two external
fields that agree on the cubes of radius `r` about these sites.  Then the two means of the spin
differ by at most twice the zero-field mean of a central spin with plus boundary at distance `r`. -/
theorem abs_boxMean_sub_boxMean_le (hDSS : DingSongSunComparison) {β : ℝ} (hβ : 0 ≤ β)
    {Λ₁ Λ₂ : Finset Site} {x₁ x₂ : Site} (r : ℕ)
    (h₁ : openCube x₁ r ⊆ Λ₁) (h₂ : openCube x₂ r ⊆ Λ₂) (g₁ g₂ : Site → ℝ)
    (hg : ∀ y ∈ openCube 0 r, g₁ (x₁ + y) = g₂ (x₂ + y)) :
    |boxMean β Λ₁ g₁ x₁ - boxMean β Λ₂ g₂ x₂| ≤ 2 * plusMean β r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [plusMean_zero]
    have := abs_sub (boxMean β Λ₁ g₁ x₁) (boxMean β Λ₂ g₂ x₂)
    linarith [abs_boxMean_le_one β Λ₁ g₁ x₁, abs_boxMean_le_one β Λ₂ g₂ x₂]
  have hzero : (0 : Site) ∈ openCube 0 r := self_mem_openCube 0 hr
  have hcongr : ∀ k k' : Site → ℝ, (∀ y ∈ openCube 0 r, k y = k' y) →
      boxMean β (openCube 0 r) k 0 = boxMean β (openCube 0 r) k' 0 := by
    intro k k' hk
    rw [boxMean_of_mem _ _ hzero, boxMean_of_mem _ _ hzero]
    congr 1
    funext u
    exact hk u u.2
  have hwidth := hDSS (openCube 0 r : Finset Site) (fun u v => coupling β u v)
    (fun u v => coupling_comm β u v) (fun u => coupling_self β u)
    (fun u v => coupling_nonneg hβ _ _) (fun u => g₁ (x₁ + u))
    (fun u => boundaryField β (openCube 0 r) (fun _ => 1) u)
    (fun u => boundaryField_nonneg hβ _ _) ⟨0, hzero⟩
  rw [spinMean_neg, ← boxMean_of_mem β (fun y => g₁ (x₁ + y)
      + boundaryField β (openCube 0 r) (fun _ => 1) y) hzero,
    ← boxMean_of_mem β (fun y => g₁ (x₁ + y)
      - boundaryField β (openCube 0 r) (fun _ => 1) y) hzero,
    ← boxMean_of_mem β (boundaryField β (openCube 0 r) (fun _ => 1)) hzero] at hwidth
  change _ ≤ plusMean β r - -plusMean β r at hwidth
  have h1u := boxMean_le_plus hβ hr h₁ g₁
  have h1l := minus_le_boxMean hβ hr h₁ g₁
  have h2u := boxMean_le_plus hβ hr h₂ g₂
  have h2l := minus_le_boxMean hβ hr h₂ g₂
  rw [hcongr _ (fun y => g₁ (x₁ + y) + boundaryField β (openCube 0 r) (fun _ => 1) y)
    fun y hy => by rw [hg y hy]] at h2u
  rw [hcongr _ (fun y => g₁ (x₁ + y) - boundaryField β (openCube 0 r) (fun _ => 1) y)
    fun y hy => by rw [hg y hy]] at h2l
  rw [abs_le]
  constructor <;> linarith

/-- The comparison for one box and one site. -/
theorem abs_boxMean_sub_le (hDSS : DingSongSunComparison) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset Site) (x : Site) (r : ℕ) (hΛ : openCube x r ⊆ Λ)
    (g₁ g₂ : Site → ℝ) (hg : ∀ y ∈ openCube x r, g₁ y = g₂ y) :
    |boxMean β Λ g₁ x - boxMean β Λ g₂ x| ≤ 2 * plusMean β r :=
  abs_boxMean_sub_boxMean_le hDSS hβ r hΛ hΛ g₁ g₂ fun y hy =>
    hg _ (mem_openCube_shift.mpr (by rwa [add_sub_cancel_left]))

end IsingMag
