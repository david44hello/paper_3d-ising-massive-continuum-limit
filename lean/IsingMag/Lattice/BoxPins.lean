-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Finite
public import IsingMag.Lattice.Riemann
public import IsingMag.Lattice.LocalLimit
public import IsingMag.Lattice.Objects

/-!
# Pinned spins in a box

`boxPin β Λ g P η F` is the mean of `F` in the box `Λ`, given that the spins in `P` have the values
`η`.  The model with pinned spins is the model on the box without the pinned sites, in a changed
field.  So the bounds of `ConditionalOdds`, which hold for all finite boxes and all fields, control
the steps of the conditional probability of an assignment when further spins are revealed.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

open Filter Topology MeasureTheory Finset

namespace IsingMag

section Abstract

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The configuration `ξ` on `p`, completed by `η`. -/
def glue (p : V → Prop) [DecidablePred p] (ξ : {v // p v} → Bool) (η : V → Bool) (v : V) : Bool :=
  if h : p v then ξ ⟨v, h⟩ else η v

/-- The mean with pinned spins is the mean in the remaining model under the induced field. -/
theorem pinMean_eq_gibbsMean (J : V → V → ℝ) (hJ : ∀ u v, J u v = J v u) (g : V → ℝ)
    (p : V → Prop) [DecidablePred p] (η : V → Bool) (F : (V → Bool) → ℝ) :
    pinMean (weight J g) {v | ¬ p v} η F
      = gibbsMean (fun u v : {v // p v} => J u v) (inducedField p J g fun v => η v)
          fun ξ => F (glue p ξ η) := by
  classical
  let η' : {v // ¬ p v} → Bool := fun v => η v
  let G : ({v // ¬ p v} → Bool) → ℝ := fun ζ => if ζ = η' then 1 else 0
  have hagree : ∀ σ : V → Bool, (∀ x ∈ {v | ¬ p v}, σ x = η x) ↔ (fun v : {v // ¬ p v} => σ v) = η' :=
    fun σ => ⟨fun h => funext fun v => h v v.2, fun h x hx => congrFun h ⟨x, hx⟩⟩
  have hpin : ∀ (F' : ({v // p v} → Bool) → ℝ) (σ : V → Bool),
      pinWeight (weight J g) {v | ¬ p v} η σ * F' (fun v => σ v)
        = weight J g σ * (F' (fun v => σ v) * G fun v => σ v) := by
    intro F' σ
    by_cases h : ∀ x ∈ {v | ¬ p v}, σ x = η x
    · rw [pinWeight_of_agree _ h]
      simp only [G, (hagree σ).mp h, if_true, mul_one]
    · rw [pinWeight_of_not _ h]
      simp only [G, if_neg fun hh => h ((hagree σ).mpr hh), mul_zero, zero_mul]
  have hsum : ∀ F' : ({v // p v} → Bool) → ℝ,
      ∑ σ, pinWeight (weight J g) {v | ¬ p v} η σ * F' (fun v => σ v)
        = outerWeight p J g η' * ∑ ξ, weight (fun u v : {v // p v} => J u v)
            (inducedField p J g η') ξ * F' ξ := by
    intro F'
    simp only [hpin]
    rw [sum_weight_split p J hJ g F' G, Finset.sum_eq_single η']
    · simp only [G, if_true, one_mul]
    · intro ζ _ hζ
      simp only [G, if_neg hζ, zero_mul, mul_zero]
    · exact fun h => (h (mem_univ _)).elim
  have hF : ∀ σ, pinWeight (weight J g) {v | ¬ p v} η σ * F σ
      = pinWeight (weight J g) {v | ¬ p v} η σ * F (glue p (fun v => σ v) η) := by
    intro σ
    by_cases h : ∀ x ∈ {v | ¬ p v}, σ x = η x
    · congr 2
      funext v
      by_cases hv : p v
      · simp only [glue, dif_pos hv]
      · simp only [glue, dif_neg hv]; exact h v hv
    · rw [pinWeight_of_not _ h, zero_mul, zero_mul]
  have hout : outerWeight p J g η' ≠ 0 := (Real.exp_pos _).ne'
  have h1 := hsum fun ξ => F (glue p ξ η)
  have h2 := hsum fun _ => 1
  simp only [mul_one] at h2
  unfold pinMean
  rw [Finset.sum_congr rfl fun σ _ => hF σ, h1, h2, mul_div_mul_left _ _ hout]
  rfl

end Abstract

/-- The mean of `F` in the box `Λ`, given that the spins in `P` have the values `η`. -/
noncomputable def boxPin (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (P : Set Site) (η : Site → Bool)
    (F : (Site → Bool) → ℝ) : ℝ :=
  pinMean (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u) (Subtype.val ⁻¹' P)
    (fun v => η v) fun σ => F (extend Λ σ)

/-- The range of the conditional mean over the assignments of `B` in a box. -/
noncomputable def boxRange (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (B : Set Site)
    (F : (Site → Bool) → ℝ) : ℝ :=
  boxPin β Λ g B (fun _ => true) F - boxPin β Λ g B (fun _ => false) F

theorem agreeOn_of_agree {S : Set Site} {τ σ : Site → Bool} (h : ∀ x ∈ S, σ x = τ x) :
    agreeOn S τ σ = 1 := by simp only [agreeOn, if_pos h]

theorem agreeOn_of_not {S : Set Site} {τ σ : Site → Bool} (h : ¬ ∀ x ∈ S, σ x = τ x) :
    agreeOn S τ σ = 0 := by simp only [agreeOn, if_neg h]

theorem agreeOn_nonneg (S : Set Site) (τ σ : Site → Bool) : 0 ≤ agreeOn S τ σ := by
  by_cases h : ∀ x ∈ S, σ x = τ x
  · rw [agreeOn_of_agree h]; exact zero_le_one
  · rw [agreeOn_of_not h]

theorem agreeOn_union (S T : Set Site) (τ σ : Site → Bool) :
    agreeOn (S ∪ T) τ σ = agreeOn S τ σ * agreeOn T τ σ := by
  by_cases hS : ∀ x ∈ S, σ x = τ x
  · by_cases hT : ∀ x ∈ T, σ x = τ x
    · rw [agreeOn_of_agree hS, agreeOn_of_agree hT, agreeOn_of_agree fun x hx =>
        hx.elim (hS x) (hT x), mul_one]
    · rw [agreeOn_of_not hT, agreeOn_of_not (S := S ∪ T) fun h => hT fun x hx =>
        h x (Or.inr hx), mul_zero]
  · rw [agreeOn_of_not hS, agreeOn_of_not (S := S ∪ T) fun h => hS fun x hx =>
      h x (Or.inl hx), zero_mul]

theorem dependsOn_agreeOn (S : Set Site) (τ : Site → Bool) : DependsOn (agreeOn S τ) S := by
  intro σ σ' h
  have hiff : (∀ x ∈ S, σ x = τ x) ↔ ∀ x ∈ S, σ' x = τ x :=
    ⟨fun hs x hx => (h x hx).symm.trans (hs x hx), fun hs x hx => (h x hx).trans (hs x hx)⟩
  by_cases hs : ∀ x ∈ S, σ x = τ x
  · rw [agreeOn_of_agree hs, agreeOn_of_agree (hiff.mp hs)]
  · rw [agreeOn_of_not hs, agreeOn_of_not fun hh => hs (hiff.mpr hh)]

theorem isLocal_agreeOn (S : Finset Site) (τ : Site → Bool) : IsLocal (agreeOn S τ) :=
  isLocal_of_dependsOn (dependsOn_agreeOn _ τ)

variable {β : ℝ}

theorem isSpinWeight_box (hβ : 0 ≤ β) (Λ : Finset Site) (g : Site → ℝ) :
    IsSpinWeight (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u) :=
  isSpinWeight_weight _ (fun u v => coupling_nonneg hβ _ _) _

theorem boxPin_empty (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (η : Site → Bool)
    (F : (Site → Bool) → ℝ) : boxPin β Λ g ∅ η F = boxExpect β Λ g F := by
  rw [boxPin, Set.preimage_empty, pinMean_empty]
  rfl

theorem boxRange_eq_pinRange (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (B : Set Site)
    (η : Λ → Bool) (F : (Site → Bool) → ℝ) :
    boxRange β Λ g B F = pinRange (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u) ∅ η
      (Subtype.val ⁻¹' B) fun σ => F (extend Λ σ) := by
  have h : ∀ b : Bool, boxPin β Λ g B (fun _ => b) F
      = pinMean (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u)
        (∅ ∪ Subtype.val ⁻¹' B) (setOn (Subtype.val ⁻¹' B) b η) fun σ => F (extend Λ σ) := by
    intro b
    rw [Set.empty_union]
    exact pinMean_congr _ (fun x hx => (setOn_of_mem hx).symm) fun _ _ => rfl
  rw [boxRange, h, h, pinRange]

/-- The field on the box without `P` when the spins in `P` have the values `η`. -/
noncomputable def pinnedField (β : ℝ) (Λ P : Finset Site) (g : Site → ℝ) (η : Site → Bool)
    (y : Site) : ℝ :=
  g y + ∑ u ∈ Λ ∩ P, coupling β y u * spin (η u)

/-- **Pinned sites are removed sites with a changed field.** -/
theorem boxPin_eq_boxExpect (β : ℝ) (Λ P : Finset Site) (g : Site → ℝ) (η : Site → Bool)
    {F : (Site → Bool) → ℝ} (hF : DependsOn F ((Λ \ P : Finset Site) : Set Site)) :
    boxPin β Λ g P η F = boxExpect β (Λ \ P) (pinnedField β Λ P g η) F := by
  classical
  have hset : (Subtype.val ⁻¹' (P : Set Site) : Set Λ) = {v : Λ | ¬ (v : Site) ∉ P} := by
    ext v; simp
  rw [boxPin, hset, pinMean_eq_gibbsMean (V := Λ) (fun u v => coupling β u v)
    (fun u v => coupling_comm β u v) (fun u => g u) (fun v => (v : Site) ∉ P) (fun v => η v)
    fun σ => F (extend Λ σ)]
  let e : {v : Λ // (v : Site) ∉ P} ≃ (Λ \ P : Finset Site) :=
    { toFun := fun v => ⟨v, mem_sdiff.mpr ⟨v.1.2, v.2⟩⟩
      invFun := fun q => ⟨⟨q, (mem_sdiff.mp q.2).1⟩, (mem_sdiff.mp q.2).2⟩
      left_inv := fun v => rfl
      right_inv := fun q => rfl }
  have hrel := gibbsMean_relabel e (fun u v => coupling β u v)
    (fun u v : (Λ \ P : Finset Site) => coupling β u v)
    (inducedField (fun v : Λ => (v : Site) ∉ P) (fun u v => coupling β u v) (fun u => g u)
      fun v => η v) (fun u => pinnedField β Λ P g η u) (fun u v => rfl) (fun u => ?_)
    fun σ => F (extend (Λ \ P) σ)
  · rw [boxExpect, ← hrel]
    unfold gibbsMean
    congr 1
    refine Finset.sum_congr rfl fun ξ _ => ?_
    congr 1
    refine hF fun x hx => ?_
    have hx2 : x ∈ Λ \ P := hx
    have hx' := mem_sdiff.mp hx2
    simp only [extend, hx'.1, dite_true, glue, hx'.2, not_false_eq_true]
    rw [dif_pos hx2]
    rfl
  · change g u + _ = g u + _
    congr 1
    let place : {v : Λ // ¬ (v : Site) ∉ P} ↪ Site :=
      ⟨fun v => v.1.1, fun a b h => Subtype.ext (Subtype.ext h)⟩
    have hmap : (univ : Finset {v : Λ // ¬ (v : Site) ∉ P}).map place = Λ ∩ P := by
      ext y
      simp only [Finset.mem_map, mem_univ, true_and, mem_inter]
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨v.1.2, not_not.mp v.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨⟨y, h1⟩, not_not.mpr h2⟩, rfl⟩
    rw [← hmap, Finset.sum_map]
    rfl

theorem boxExpect_agreeOn (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (S : Finset Site)
    (τ : Site → Bool) :
    boxExpect β Λ g (agreeOn S τ) = assignmentMass (boxLaw β Λ g : Measure (Site → Bool)) S τ := by
  have hset : MeasurableSet {σ : Site → Bool | ∀ x ∈ S, σ x = τ x} := by
    have : {σ : Site → Bool | ∀ x ∈ S, σ x = τ x} = ⋂ x ∈ S, (fun σ => σ x) ⁻¹' {τ x} := by
      ext σ; simp
    rw [this]
    exact Finset.measurableSet_biInter S fun x _ => measurable_pi_apply x (measurableSet_singleton _)
  have hind : agreeOn (S : Set Site) τ
      = {σ : Site → Bool | ∀ x ∈ S, σ x = τ x}.indicator fun _ => (1 : ℝ) := by
    funext σ
    by_cases h : ∀ x ∈ S, σ x = τ x
    · have hm : σ ∈ {σ : Site → Bool | ∀ x ∈ S, σ x = τ x} := h
      rw [agreeOn_of_agree h, Set.indicator_of_mem hm]
    · have hm : σ ∉ {σ : Site → Bool | ∀ x ∈ S, σ x = τ x} := h
      rw [agreeOn_of_not h, Set.indicator_of_notMem hm]
  rw [boxExpect_eq_integral, hind, integral_indicator_const _ hset, assignmentMass]
  simp

/-- Assignments of sites of the box have positive probability. -/
theorem boxExpect_agreeOn_pos (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) {S : Set Site}
    (hS : S ⊆ Λ) (τ : Site → Bool) : 0 < boxExpect β Λ g (agreeOn S τ) := by
  refine div_pos (Finset.sum_pos' (fun σ _ => mul_nonneg (weight_pos _ _ σ).le
    (agreeOn_nonneg _ _ _)) ⟨fun v => τ v, mem_univ _, ?_⟩) (partitionFn_pos _ _)
  have hone : agreeOn S τ (extend Λ fun v => τ v) = 1 := agreeOn_of_agree fun x hx => by
    have hx' : x ∈ Λ := hS hx
    simp only [extend, hx', dite_true]
  change 0 < weight _ _ (fun v : Λ => τ v) * agreeOn S τ (extend Λ fun v => τ v)
  rw [hone, mul_one]
  exact weight_pos _ _ _

/-- The conditional mean as a ratio of two means. -/
theorem boxPin_eq_div (hβ : 0 ≤ β) (Λ : Finset Site) (g : Site → ℝ) {P : Set Site} (hP : P ⊆ Λ)
    (η : Site → Bool) (F : (Site → Bool) → ℝ) :
    boxPin β Λ g P η F
      = boxExpect β Λ g (fun σ => agreeOn P η σ * F σ) / boxExpect β Λ g (agreeOn P η) := by
  have hiff : ∀ σ : Λ → Bool, (∀ x ∈ (Subtype.val ⁻¹' P : Set Λ), σ x = η x)
      ↔ ∀ x ∈ P, extend Λ σ x = η x := by
    intro σ
    constructor
    · intro h x hx
      have hx' : x ∈ Λ := hP hx
      simp only [extend, hx', dite_true]
      exact h ⟨x, hx'⟩ hx
    · intro h x hx
      have := h x hx
      simpa only [extend, x.2, dite_true] using this
  have hterm : ∀ (σ : Λ → Bool), pinWeight (weight (fun u v : Λ => coupling β u v)
      fun u : Λ => g u) (Subtype.val ⁻¹' P) (fun v => η v) σ
      = weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u) σ * agreeOn P η (extend Λ σ) := by
    intro σ
    by_cases h : ∀ x ∈ (Subtype.val ⁻¹' P : Set Λ), σ x = η x
    · rw [pinWeight_of_agree _ h, agreeOn_of_agree ((hiff σ).mp h), mul_one]
    · rw [pinWeight_of_not _ h, agreeOn_of_not fun hh => h ((hiff σ).mpr hh), mul_zero]
  have hZ := (partitionFn_pos (fun u v : Λ => coupling β u v) fun u : Λ => g u).ne'
  unfold boxPin pinMean boxExpect gibbsMean
  rw [div_div_div_cancel_right₀ hZ]
  simp only [hterm, mul_assoc]

/-! ### Conditional odds under pins -/

/-- The conditional probability of the assignment `τ` on `B`. -/
noncomputable def pinProb (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (P : Set Site)
    (η : Site → Bool) (B : Set Site) (τ : Site → Bool) : ℝ :=
  boxPin β Λ g P η (agreeOn B τ)

/-- A bound `b` for the logarithm of the odds of two assignments that holds in every finite box and
every field. -/
def OddsBound (β : ℝ) (B D : Finset Site) (b : ℝ) : Prop :=
  ∀ (Λ D' : Finset Site) (g : Site → ℝ) (τ : Site → Bool), D' ⊆ D → B ⊆ Λ → D' ⊆ Λ →
    |logOdds (boxLaw β Λ g : Measure (Site → Bool)) B D' τ| ≤ b

theorem pinProb_eq_mass (β : ℝ) (Λ P : Finset Site) (g : Site → ℝ) (η : Site → Bool)
    {B : Finset Site} (hB : B ⊆ Λ \ P) (τ : Site → Bool) :
    pinProb β Λ g P η B τ
      = assignmentMass (boxLaw β (Λ \ P) (pinnedField β Λ P g η) : Measure (Site → Bool)) B τ := by
  rw [pinProb, boxPin_eq_boxExpect β Λ P g η, boxExpect_agreeOn]
  exact fun σ σ' h => dependsOn_agreeOn _ τ fun x hx => h x (hB hx)

theorem pinProb_pos (hβ : 0 ≤ β) (Λ P : Finset Site) (g : Site → ℝ) (η : Site → Bool)
    {B : Finset Site} (hB : B ⊆ Λ \ P) (τ : Site → Bool) : 0 < pinProb β Λ g P η B τ := by
  rw [pinProb_eq_mass β Λ P g η hB, ← boxExpect_agreeOn]
  exact boxExpect_agreeOn_pos _ _ _ hB _

/-- Pinning the further set `T` multiplies the conditional probability of an assignment on `B` by a
factor whose logarithm is bounded by the odds bound. -/
theorem abs_log_pinProb_ratio_le (hβ : 0 ≤ β) {Λ B P T : Finset Site} (hP : P ⊆ Λ) (hT : T ⊆ Λ)
    (hBΛ : B ⊆ Λ) (hBP : Disjoint B P) (hBT : Disjoint B T) {b : ℝ} (hb : OddsBound β B T b)
    (g : Site → ℝ) (η τ : Site → Bool) :
    |Real.log (pinProb β Λ g ((P : Set Site) ∪ T) η B τ / pinProb β Λ g P η B τ)| ≤ b := by
  classical
  -- only the part of `T` outside `P` matters
  let T' : Finset Site := T \ P
  have hunion : ((P : Set Site) ∪ T) = ((P ∪ T' : Finset Site) : Set Site) := by
    ext x; simp [T']
  have hBout : B ⊆ Λ \ P := fun x hx => mem_sdiff.mpr
    ⟨hBΛ hx, fun h => (Finset.disjoint_left.mp hBP hx) h⟩
  have hT'out : T' ⊆ Λ \ P := fun x hx => mem_sdiff.mpr
    ⟨hT (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  have hBT' : Disjoint B T' := Finset.disjoint_left.mpr fun x hx h =>
    (Finset.disjoint_left.mp hBT hx) (mem_sdiff.mp h).1
  -- the values pinned on `T'` and those asked for on `B`
  let ζ : Site → Bool := fun x => if x ∈ B then τ x else η x
  have hζB : ∀ x ∈ B, ζ x = τ x := fun x hx => by simp only [ζ, if_pos hx]
  have hζT : ∀ x ∈ T', ζ x = η x := fun x hx => by
    simp only [ζ, if_neg fun h => (Finset.disjoint_left.mp hBT' h) hx]
  have hag : ∀ (S : Finset Site) (a c : Site → Bool), (∀ x ∈ S, a x = c x) →
      agreeOn (S : Set Site) a = agreeOn S c := by
    intro S a c h
    funext σ
    by_cases hs : ∀ x ∈ (S : Set Site), σ x = a x
    · rw [agreeOn_of_agree hs, agreeOn_of_agree fun x hx => (hs x hx).trans (h x hx)]
    · rw [agreeOn_of_not hs, agreeOn_of_not fun hh => hs fun x hx => (hh x hx).trans (h x hx).symm]
  have hbayes : pinProb β Λ g ((P : Set Site) ∪ T) η B τ
      = pinProb β Λ g P η (B ∪ T' : Finset Site) ζ / pinProb β Λ g P η T' ζ := by
    have hPT : ((P ∪ T' : Finset Site) : Set Site) ⊆ Λ := fun x hx => by
      rcases Finset.mem_union.mp (show x ∈ P ∪ T' from hx) with h | h
      · exact hP h
      · exact hT (mem_sdiff.mp h).1
    have hP' : (P : Set Site) ⊆ Λ := fun x hx => hP hx
    have hZ := (boxExpect_agreeOn_pos β Λ g hP' η).ne'
    rw [hunion, pinProb, pinProb, pinProb, boxPin_eq_div hβ Λ g hPT, boxPin_eq_div hβ Λ g hP',
      boxPin_eq_div hβ Λ g hP', div_div_div_cancel_right₀ hZ]
    congr 2
    · funext σ
      rw [Finset.coe_union, Finset.coe_union, agreeOn_union, agreeOn_union, hag B ζ τ hζB,
        hag T' ζ η hζT]
      ring
    · funext σ
      rw [Finset.coe_union, agreeOn_union, hag T' ζ η hζT]
  have hBζ : pinProb β Λ g P η B τ = pinProb β Λ g P η B ζ := by
    rw [pinProb, pinProb, hag B ζ τ hζB]
  have hBT'out : B ∪ T' ⊆ Λ \ P := Finset.union_subset hBout hT'out
  rw [hbayes, hBζ, pinProb_eq_mass β Λ P g η hBT'out, pinProb_eq_mass β Λ P g η hT'out,
    pinProb_eq_mass β Λ P g η hBout, div_div]
  have := hb (Λ \ P) T' (pinnedField β Λ P g η) ζ sdiff_subset hBout hT'out
  rwa [logOdds, mul_comm (assignmentMass _ B ζ)] at this

/-- **The steps of a normalized indicator.**  `W` is the indicator of the assignment `τ` on `B`
divided by its probability.  Pinning `P` changes its mean at most by the factor `exp c`, and pinning
a further set `T` changes the mean by at most `exp c (exp b - 1)`. -/
theorem abs_step_le (hβ : 0 ≤ β) {Λ B S T : Finset Site} (hS : S ⊆ Λ) (hT : T ⊆ S)
    (hBΛ : B ⊆ Λ) (hBS : Disjoint B S) {b c : ℝ} (hb : OddsBound β B T b)
    (hc : OddsBound β B S c) (g : Site → ℝ) (η τ : Site → Bool) {P : Finset Site} (hP : P ⊆ S) :
    |boxPin β Λ g ((P : Set Site) ∪ T) η (fun σ => agreeOn B τ σ / boxExpect β Λ g (agreeOn B τ))
      - boxPin β Λ g P η (fun σ => agreeOn B τ σ / boxExpect β Λ g (agreeOn B τ))|
      ≤ Real.exp c * (Real.exp b - 1) := by
  classical
  have hmass : 0 < boxExpect β Λ g (agreeOn B τ) := boxExpect_agreeOn_pos _ _ _ hBΛ _
  have hdiv : ∀ Q : Set Site, boxPin β Λ g Q η
      (fun σ => agreeOn B τ σ / boxExpect β Λ g (agreeOn B τ))
      = pinProb β Λ g Q η B τ / boxExpect β Λ g (agreeOn B τ) := by
    intro Q
    simp only [div_eq_mul_inv, boxPin, pinProb]
    rw [pinMean_mul_const]
  have hBP : Disjoint B P := Finset.disjoint_of_subset_right hP hBS
  have hBT : Disjoint B T := Finset.disjoint_of_subset_right hT hBS
  have hBout : B ⊆ Λ \ P := fun x hx => mem_sdiff.mpr
    ⟨hBΛ hx, fun h => (Finset.disjoint_left.mp hBP hx) h⟩
  have hBout' : B ⊆ Λ \ (P ∪ T) := fun x hx => mem_sdiff.mpr
    ⟨hBΛ hx, fun h => (Finset.mem_union.mp h).elim (Finset.disjoint_left.mp hBP hx)
      (Finset.disjoint_left.mp hBT hx)⟩
  have hpos := pinProb_pos hβ Λ P g η hBout τ
  have hpos' := pinProb_pos hβ Λ (P ∪ T) g η hBout' τ
  rw [Finset.coe_union] at hpos'
  have hstep := abs_log_pinProb_ratio_le hβ (hP.trans hS) (hT.trans hS) hBΛ hBP hBT hb g η τ
  have hzero : pinProb β Λ g (∅ : Set Site) η B τ = boxExpect β Λ g (agreeOn B τ) := by
    rw [pinProb, boxPin_empty]
  have hbase := abs_log_pinProb_ratio_le hβ (P := ∅) (T := P) (Finset.empty_subset _)
    (hP.trans hS) hBΛ (Finset.disjoint_empty_right _) hBP
    (fun Λ' D' g' τ' hD' h1 h2 => hc Λ' D' g' τ' (hD'.trans hP) h1 h2) g η τ
  rw [Finset.coe_empty, Set.empty_union, hzero] at hbase
  rw [hdiv, hdiv, ← sub_div]
  set x := pinProb β Λ g ((P : Set Site) ∪ T) η B τ
  set y := pinProb β Λ g P η B τ
  set z := boxExpect β Λ g (agreeOn B τ)
  have hb0 : 0 ≤ b := (abs_nonneg _).trans hstep
  have h1 : |x / y - 1| ≤ Real.exp b - 1 := by
    have hr := div_pos hpos' hpos
    have h2 := abs_le.mp hstep
    have hup : x / y ≤ Real.exp b := by
      rw [← Real.exp_log hr]; exact Real.exp_le_exp.mpr h2.2
    have hlo : Real.exp (-b) ≤ x / y := by
      rw [← Real.exp_log hr]; exact Real.exp_le_exp.mpr h2.1
    have h3 : 2 - Real.exp b ≤ Real.exp (-b) := by
      have hm : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add]; simp
      have := Real.exp_pos b
      nlinarith [sq_nonneg (Real.exp b - 1), Real.exp_pos (-b)]
    rw [abs_le]
    constructor <;> linarith
  have h2 : y / z ≤ Real.exp c := by
    have hr := div_pos hpos hmass
    rw [← Real.exp_log hr]
    exact Real.exp_le_exp.mpr (abs_le.mp hbase).2
  have h3 : (x - y) / z = y / z * (x / y - 1) := by field_simp
  rw [h3, abs_mul, abs_of_pos (div_pos hpos hmass)]
  exact mul_le_mul h2 h1 (abs_nonneg _) (Real.exp_pos _).le

end IsingMag
