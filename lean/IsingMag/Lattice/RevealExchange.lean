-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Decay
public import IsingMag.Lattice.Symmetry

/-!
# Revealing a separating set, with the roles of the two functions exchanged

`S` separates an inner region, which contains `B`, from the sites on which the increasing function
`F` depends.  In `stateRange_le_reveal` the steps of the normalized indicators of the constant
assignments of `B` are bounded when `S` is revealed, and the ranges of `F` on the patches enter.
Here the steps of `F` are bounded, by its range on a set `E` that contains `S`, and the ranges of the
two normalized indicators on the patches enter.

* `boxRange_le_exchange`: the bound in a finite box.
* `stateRange_le_exchange`: the bound in infinite volume.
* `stateRange_le_two`: the range of a function with values in `[-1, 1]` is at most `2`.
* `stateRange_signedAgree_translate`: translation invariance in a constant field, for the constant
  assignments of cubes.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β : ℝ}

theorem pinCov_comm {V : Type*} [Fintype V] [DecidableEq V] (w : (V → Bool) → ℝ) (P : Set V)
    (η : V → Bool) (F G : (V → Bool) → ℝ) : pinCov w P η F G = pinCov w P η G F := by
  unfold pinCov
  rw [mul_comm (pinMean w P η F)]
  congr 2
  funext σ
  ring

/-- **Revealing a separating set, with the roles exchanged, in a box.** -/
theorem boxRange_le_exchange (hβ : 0 ≤ β) {Λ B S E : Finset Site} {I : Set Site} (hBΛ : B ⊆ Λ)
    (hBI : (B : Set Site) ⊆ I) (hSE : S ⊆ E)
    (hsep : ∀ u ∈ I, ∀ v, Adjacent u v → v ∈ I ∨ v ∈ S)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (T : ι → Finset Site) (hTS : ∀ i ∈ s, T i ⊆ S)
    (hcover : ∀ x ∈ S, ∃ i ∈ s, x ∈ T i) (g : Site → ℝ) {F : (Site → Bool) → ℝ} (hF : Monotone F)
    (hFI : DependsOn F Iᶜ) :
    boxRange β Λ g B F
      ≤ boxRange β Λ g E F * ∑ i ∈ s,
          (boxRange β Λ g (T i) (signedAgree B true) / boxExpect β Λ g (agreeOn B fun _ => true)
            + boxRange β Λ g (T i) (signedAgree B false)
              / boxExpect β Λ g (agreeOn B fun _ => false)) := by
  classical
  have hw := isSpinWeight_box hβ Λ g
  set w := weight (fun u v : Λ => coupling β u v) fun u : Λ => g u with hwdef
  let η : Λ → Bool := fun _ => true
  let F' : (Λ → Bool) → ℝ := fun σ => F (extend Λ σ)
  let W : Bool → (Λ → Bool) → ℝ := fun e σ => signedAgree B e (extend Λ σ)
  have hF' : Monotone F' := fun _ _ h => hF (extend_mono Λ h)
  have hW : ∀ e, Monotone (W e) := fun e _ _ h => signedAgree_mono B e (extend_mono Λ h)
  have hmass : ∀ e : Bool, 0 < boxExpect β Λ g (agreeOn B fun _ => e) := fun e =>
    boxExpect_agreeOn_pos _ _ _ (fun x hx => hBΛ hx) _
  -- the covariance with an indicator gives the conditional mean
  have hcov : ∀ e : Bool, pinCov w ∅ η (W e) F'
      = (if e then 1 else -1) * boxExpect β Λ g (agreeOn B fun _ => e)
        * (boxPin β Λ g B (fun _ => e) F - boxExpect β Λ g F) := by
    intro e
    have h0 : pinCov w ∅ η (W e) F' = boxCov β Λ g (signedAgree B e) F := by
      rw [hwdef, boxCov_eq_pinCov β Λ g η]
    have h1 : (fun σ => signedAgree B e σ * F σ)
        = fun σ => (if e then 1 else -1) * (agreeOn B (fun _ => e) σ * F σ) := by
      funext σ; simp only [signedAgree]; ring
    have h2 : boxExpect β Λ g (signedAgree B e)
        = (if e then 1 else -1) * boxExpect β Λ g (agreeOn B fun _ => e) :=
      boxExpect_const_mul β Λ g _ _
    rw [h0, boxCov, h1, h2, boxExpect_const_mul, boxPin_eq_div hβ Λ g (fun x hx => hBΛ hx)]
    have := (hmass e).ne'
    field_simp
  -- the reveal bound for each sign
  have hreveal : ∀ e : Bool, |pinCov w ∅ η (W e) F'|
      ≤ boxRange β Λ g E F * ∑ i ∈ s, boxRange β Λ g (T i) (signedAgree B e) := by
    intro e
    let T' : s → Set Λ := fun i => Subtype.val ⁻¹' (T i : Set Site)
    have hlist : boxRange β Λ g E F * ∑ i ∈ s, boxRange β Λ g (T i) (signedAgree B e)
        = (((univ : Finset s).toList).map fun i =>
            boxRange β Λ g E F * pinRange w ∅ η (T' i) (W e)).sum := by
      rw [Finset.sum_map_toList, Finset.mul_sum, ← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [boxRange_eq_pinRange β Λ g (T i) η]
    rw [hlist]
    refine abs_pinCov_le_reveal hw (Subtype.val ⁻¹' (S : Set Site)) T' (fun _ => boxRange β Λ g E F)
      (fun _ => boxRange_nonneg hβ Λ g E hF) (hW e) ?_ _
      (fun i _ x hx => hTS i i.2 hx) ∅ (Set.empty_subset _) η ?_
    · intro i Q hQ σ
      have hQE : Q ⊆ ∅ ∪ (Subtype.val ⁻¹' (E : Set Site) : Set Λ) := fun x hx =>
        Or.inr (hSE (hQ hx))
      have hTE : T' i ⊆ ∅ ∪ (Subtype.val ⁻¹' (E : Set Site) : Set Λ) := fun x hx =>
        Or.inr (hSE (hTS i i.2 hx))
      have h := abs_pinMean_sub_le_range hw (P := ∅) (B := (Subtype.val ⁻¹' (E : Set Site) : Set Λ))
        (η := η) (σ := σ) (τ := σ) (fun x hx => hx.elim) (fun x hx => hx.elim)
        (Set.empty_subset (Q ∪ T' i)) (Set.union_subset hQE hTE) (Set.empty_subset Q) hQE hF'
      rw [boxRange_eq_pinRange β Λ g E η]
      exact h
    · intro σ
      have hunion : (∅ ∪ ⋃ i ∈ (univ : Finset s).toList, T' i : Set Λ)
          = Subtype.val ⁻¹' (S : Set Site) := by
        ext v
        simp only [Set.empty_union, Set.mem_iUnion, Finset.mem_toList, mem_univ, exists_true_left,
          T', Set.mem_preimage, Finset.mem_coe]
        constructor
        · rintro ⟨i, hi⟩; exact hTS i i.2 hi
        · intro hv
          obtain ⟨i, hi, hvi⟩ := hcover v hv
          exact ⟨⟨i, hi⟩, hvi⟩
      rw [hunion, pinCov_comm]
      refine pinCov_eq_zero (V := Λ) (fun u v => coupling β u v)
        (fun u v => coupling_nonneg hβ _ _) (fun u v => coupling_comm β u v) _
        (I := Subtype.val ⁻¹' I) (fun u hu v hv hvS => ?_) (fun σ τ h => hFI fun x hx => ?_)
        (fun σ τ h => ?_) σ
      · have : ¬ Adjacent (u : Site) v := fun hadj => (hsep u hu v hadj).elim hv hvS
        simp only [coupling, ite_eq_right this]
      · by_cases hxΛ : x ∈ Λ
        · simp only [extend, hxΛ, dite_true]; exact h ⟨x, hxΛ⟩ hx
        · simp only [extend, hxΛ, dite_false]
      · refine dependsOn_signedAgree B e fun x hx => ?_
        have hxΛ : x ∈ Λ := hBΛ hx
        simp only [extend, hxΛ, dite_true]
        exact h ⟨x, hxΛ⟩ (Or.inl (hBI hx))
  have h1 := (abs_le.mp (hreveal true)).2
  have h2 := (abs_le.mp (hreveal false)).2
  rw [hcov] at h1 h2
  simp only [ite_true, one_mul, Bool.false_eq_true, ite_false] at h1 h2
  have h3 : boxPin β Λ g B (fun _ => true) F - boxExpect β Λ g F
      ≤ boxRange β Λ g E F * (∑ i ∈ s, boxRange β Λ g (T i) (signedAgree B true))
        / boxExpect β Λ g (agreeOn B fun _ => true) := by
    rw [le_div_iff₀ (hmass true), mul_comm]; exact h1
  have h4 : boxExpect β Λ g F - boxPin β Λ g B (fun _ => false) F
      ≤ boxRange β Λ g E F * (∑ i ∈ s, boxRange β Λ g (T i) (signedAgree B false))
        / boxExpect β Λ g (agreeOn B fun _ => false) := by
    rw [le_div_iff₀ (hmass false)]; linarith
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, mul_add, ← mul_div_assoc,
    ← mul_div_assoc, boxRange]
  linarith

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (g : Site → ℝ)

theorem continuous_signedAgree (B : Finset Site) (e : Bool) : Continuous (signedAgree B e) :=
  (isLocal_of_dependsOn (dependsOn_signedAgree B e)).continuous

include hβ hplus

theorem stateExpect_const_pos (B : Finset Site) (e : Bool) :
    0 < stateExpect β g (agreeOn B fun _ => e) :=
  stateExpect_agreeOn_pos (β := β) hβ hplus g (l := atTop) (Λ := fun n : ℕ => cube n)
    (G := fun _ => g) (fun m => eventually_cube_subset m)
    (fun _ => Eventually.of_forall fun _ _ _ => rfl) B e

/-- **Revealing a separating set, with the roles exchanged, in infinite volume.** -/
theorem stateRange_le_exchange {B S E : Finset Site} {I : Set Site}
    (hBI : (B : Set Site) ⊆ I) (hSE : S ⊆ E)
    (hsep : ∀ u ∈ I, ∀ v, Adjacent u v → v ∈ I ∨ v ∈ S)
    {κ : Type*} [DecidableEq κ] (s : Finset κ) (T : κ → Finset Site) (hTS : ∀ i ∈ s, T i ⊆ S)
    (hcover : ∀ x ∈ S, ∃ i ∈ s, x ∈ T i) {F : (Site → Bool) → ℝ} (hF : Continuous F)
    (hmono : Monotone F) (hFI : DependsOn F Iᶜ) :
    stateRange β g B F
      ≤ stateRange β g E F * ∑ i ∈ s,
          (stateRange β g (T i) (signedAgree B true) / stateExpect β g (agreeOn B fun _ => true)
            + stateRange β g (T i) (signedAgree B false)
              / stateExpect β g (agreeOn B fun _ => false)) := by
  have hterm : ∀ (i : κ) (e : Bool), Tendsto (fun n => boxRange β (cube n) g (T i) (signedAgree B e)
      / boxExpect β (cube n) g (agreeOn B fun _ => e)) atTop
      (𝓝 (stateRange β g (T i) (signedAgree B e) / stateExpect β g (agreeOn B fun _ => e))) :=
    fun i e => (tendsto_boxRange_cube hβ hplus g (T i) (continuous_signedAgree B e)).div
      (tendsto_boxExpect_cube hβ hplus g (isLocal_agreeOn B _).continuous)
      (stateExpect_const_pos hβ hplus g B e).ne'
  refine le_of_tendsto_of_tendsto (tendsto_boxRange_cube hβ hplus g B hF)
    ((tendsto_boxRange_cube hβ hplus g E hF).mul
      (tendsto_finsetSum s fun i _ => (hterm i true).add (hterm i false))) ?_
  obtain ⟨N, hN⟩ := exists_cube_superset B
  filter_upwards [eventually_ge_atTop N] with n hn
  exact boxRange_le_exchange hβ (hN n hn) hBI hSE hsep s T hTS hcover g hmono hFI

/-- The range of a function with values in `[-1, 1]` is at most `2`. -/
theorem stateRange_le_two (B : Finset Site) {F : (Site → Bool) → ℝ} (hF : Continuous F)
    (hF1 : ∀ σ, |F σ| ≤ 1) : stateRange β g B F ≤ 2 := by
  refine le_of_tendsto' (tendsto_boxRange_cube hβ hplus g B hF) fun n => ?_
  have h : ∀ e : Bool, |boxPin β (cube n) g B (fun _ => e) F| ≤ 1 := fun e =>
    abs_pinMean_le_of_le (isSpinWeight_box hβ (cube n) g) _ _ fun σ _ => hF1 _
  have h1 := abs_le.mp (h true)
  have h2 := abs_le.mp (h false)
  rw [boxRange]
  linarith [h1.2, h2.1]

/-- The range under a symmetry of the lattice, in a constant field. -/
theorem stateRange_map (φ : Site ≃ Site) (hφ : ∀ u v, Adjacent (φ u) (φ v) ↔ Adjacent u v)
    (h : ℝ) (B : Finset Site) {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    stateRange β (constField h) B (fun σ => F fun x => σ (φ.symm x))
      = stateRange β (constField h) (B.map φ.toEmbedding) F := by
  have hagree : ∀ (e : Bool) (σ : Site → Bool),
      agreeOn (B.map φ.toEmbedding : Finset Site) (fun _ => e) (fun x => σ (φ.symm x))
        = agreeOn B (fun _ => e) σ := by
    intro e σ
    have hiff : (∀ x ∈ ((B.map φ.toEmbedding : Finset Site) : Set Site), σ (φ.symm x) = e)
        ↔ ∀ x ∈ (B : Set Site), σ x = e := by
      constructor
      · intro h x hx
        have := h (φ x) (mem_coe.mpr (mem_map_of_mem φ.toEmbedding (mem_coe.mp hx)))
        rwa [Equiv.symm_apply_apply] at this
      · intro h x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (mem_coe.mp hx)
        have := h y (mem_coe.mpr hy)
        simpa using this
    by_cases h : ∀ x ∈ (B : Set Site), σ x = e
    · rw [agreeOn_of_agree h, agreeOn_of_agree (hiff.mpr h)]
    · rw [agreeOn_of_not h, agreeOn_of_not fun h' => h (hiff.mp h')]
  have hone : ∀ e : Bool, stateExpect β (constField h) (agreeOn B fun _ => e)
      = stateExpect β (constField h) (agreeOn (B.map φ.toEmbedding : Finset Site) fun _ => e) := by
    intro e
    have key := stateExpect_map hβ hplus φ hφ (constField h)
      (isLocal_agreeOn (B.map φ.toEmbedding) fun _ => e).continuous
    rw [← key]
    exact congrArg _ (funext fun σ => (hagree e σ).symm)
  have htwo : ∀ e : Bool, stateExpect β (constField h)
      (fun σ => agreeOn B (fun _ => e) σ * F fun x => σ (φ.symm x))
      = stateExpect β (constField h)
        (fun σ => agreeOn (B.map φ.toEmbedding : Finset Site) (fun _ => e) σ * F σ) := by
    intro e
    have key := stateExpect_map hβ hplus φ hφ (constField h)
      ((isLocal_agreeOn (B.map φ.toEmbedding) fun _ => e).continuous.mul hF)
    refine Eq.trans (congrArg (stateExpect β (constField h)) (funext fun σ => ?_)) key
    rw [← hagree e σ]
    rfl
  have hrange : ∀ (D : Finset Site) (K : (Site → Bool) → ℝ), stateRange β (constField h) D K
      = stateExpect β (constField h) (fun σ => agreeOn D (fun _ => true) σ * K σ)
          / stateExpect β (constField h) (agreeOn D fun _ => true)
        - stateExpect β (constField h) (fun σ => agreeOn D (fun _ => false) σ * K σ)
          / stateExpect β (constField h) (agreeOn D fun _ => false) := by
    intro D K
    rw [stateRange, pinnedRange, setIntegral_agree, setIntegral_agree]; rfl
  rw [hrange, hrange, htwo, htwo, hone, hone]

/-- The normalized range of a constant assignment of a cube, moved by `w`. -/
theorem stateRange_signedAgree_translate (h : ℝ) (w z : Site) (a : ℕ) (e : Bool) :
    stateRange β (constField h) (closedCube z a) (signedAgree (closedCube w a) e)
        = stateRange β (constField h) (closedCube (z - w) a) (signedAgree (closedCube 0 a) e) ∧
      stateExpect β (constField h) (agreeOn (closedCube w a) fun _ => e)
        = stateExpect β (constField h) (agreeOn (closedCube 0 a) fun _ => e) := by
  let φ : Site ≃ Site := Equiv.addRight w
  have hφ : ∀ u v : Site, Adjacent (φ u) (φ v) ↔ Adjacent u v := fun u v => by
    simp only [φ, Adjacent, Equiv.coe_addRight, Pi.add_apply, add_sub_add_right_eq_sub]
  have hcube : ∀ y : Site, (closedCube y a).map φ.toEmbedding = closedCube (y + w) a := by
    intro y
    ext x
    simp only [Finset.mem_map, mem_closedCube]
    constructor
    · rintro ⟨u, hu, rfl⟩
      change dist (u + w) (y + w) ≤ a
      rwa [dist_add_right]
    · intro hx
      refine ⟨x - w, ?_, sub_add_cancel x w⟩
      rwa [← dist_add_right _ _ w, sub_add_cancel]
  have hagree : ∀ σ : Site → Bool,
      agreeOn (closedCube w a) (fun _ => e) (fun x => σ (φ.symm x))
        = agreeOn (closedCube 0 a) (fun _ => e) σ := by
    intro σ
    have hiff : (∀ x ∈ ((closedCube w a : Finset Site) : Set Site), σ (φ.symm x) = e)
        ↔ ∀ x ∈ ((closedCube 0 a : Finset Site) : Set Site), σ x = e := by
      have hw : closedCube w a = (closedCube 0 a).map φ.toEmbedding := by rw [hcube, zero_add]
      rw [hw]
      constructor
      · intro h x hx
        have := h (φ x) (mem_coe.mpr (mem_map_of_mem φ.toEmbedding (mem_coe.mp hx)))
        rwa [Equiv.symm_apply_apply] at this
      · intro h x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (mem_coe.mp hx)
        have := h y (mem_coe.mpr hy)
        simpa using this
    by_cases h : ∀ x ∈ ((closedCube 0 a : Finset Site) : Set Site), σ x = e
    · rw [agreeOn_of_agree h, agreeOn_of_agree (hiff.mpr h)]
    · rw [agreeOn_of_not h, agreeOn_of_not fun h' => h (hiff.mp h')]
  constructor
  · have key := stateRange_map hβ hplus φ hφ h (closedCube (z - w) a)
      (continuous_signedAgree (closedCube w a) e)
    rw [hcube, sub_add_cancel] at key
    rw [← key]
    exact congrArg _ (funext fun σ => by simp only [signedAgree, hagree])
  · have key := stateExpect_map hβ hplus φ hφ (constField h)
      (isLocal_agreeOn (closedCube w a) fun _ => e).continuous
    rw [← key]
    exact congrArg _ (funext hagree)

end State

end IsingMag
