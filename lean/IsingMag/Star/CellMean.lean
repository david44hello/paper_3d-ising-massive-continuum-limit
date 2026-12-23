-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Pinned
public import IsingMag.Lattice.Exterior
public import IsingMag.Star.SetSeries

/-!
# Conditional means over the spins of a cell

For a positive weight `w` on the configurations of a finite set `Λ` of sites, `cellMean w U f` is the
average of `f` over the spins in `U`, with all other spins fixed.  `localRing Λ T` is the ring of the
functions of the spins in `T`.

* Rules for `cellMean`: linear, contraction, tower property, factors that do not depend on `U`.
* `CellWeight`: positive, even and Markov: the average over `U` of a function of the spins in `U` and
  next to `U` depends only on the spins next to `U`.
* `seriesMean`: the mean of the coefficients of a square-free series, and
  `seriesMean_mul_prod`: the means over independent cells factorize.
-/

@[expose] public section

open Finset

namespace IsingMag

variable {Λ : Finset Site}

/-- The functions of the spins in `T`. -/
def localRing (Λ T : Finset Site) : Subring ((Λ → Bool) → ℝ) where
  carrier := {f | ∀ σ σ' : Λ → Bool, (∀ v : Λ, (v : Site) ∈ T → σ v = σ' v) → f σ = f σ'}
  mul_mem' hf hg := fun σ σ' h => by rw [Pi.mul_apply, Pi.mul_apply, hf σ σ' h, hg σ σ' h]
  one_mem' := fun _ _ _ => rfl
  add_mem' hf hg := fun σ σ' h => by rw [Pi.add_apply, Pi.add_apply, hf σ σ' h, hg σ σ' h]
  zero_mem' := fun _ _ _ => rfl
  neg_mem' hf := fun σ σ' h => by rw [Pi.neg_apply, Pi.neg_apply, hf σ σ' h]

theorem mem_localRing {T : Finset Site} {f : (Λ → Bool) → ℝ} :
    f ∈ localRing Λ T ↔ ∀ σ σ' : Λ → Bool, (∀ v : Λ, (v : Site) ∈ T → σ v = σ' v) → f σ = f σ' :=
  Iff.rfl

theorem localRing_mono {T T' : Finset Site} (h : T ⊆ T') : localRing Λ T ≤ localRing Λ T' :=
  fun _ hf σ σ' h' => hf σ σ' fun v hv => h' v (h hv)

private theorem cellMean_localRing_inter {T T' : Finset Site} {f : (Λ → Bool) → ℝ}
    (hf : f ∈ localRing Λ T) (hf' : f ∈ localRing Λ T') :
    f ∈ localRing Λ (T ∩ T') := by
  classical
  intro σ σ' h
  let ρ : Λ → Bool := fun v => if (v : Site) ∈ T then σ v else σ' v
  calc
    f σ = f ρ := by
      apply hf
      intro v hv
      simp only [ρ, if_pos hv]
    _ = f σ' := by
      apply hf'
      intro v hv'
      by_cases hv : (v : Site) ∈ T
      · simpa only [ρ, if_pos hv] using h v (Finset.mem_inter.mpr ⟨hv, hv'⟩)
      · simp only [ρ, if_neg hv]

private theorem cellMean_sdiff_mono {T T' : Finset Site} (h : T ⊆ T') :
    Λ \ T' ⊆ Λ \ T := by
  intro v hv
  rcases Finset.mem_sdiff.mp hv with ⟨hvΛ, hvT'⟩
  exact Finset.mem_sdiff.mpr ⟨hvΛ, fun hvT => hvT' (h hvT)⟩

/-- The configuration with all spins reversed, as a homomorphism on functions. -/
def flipHom (Λ : Finset Site) : ((Λ → Bool) → ℝ) →+* ((Λ → Bool) → ℝ) where
  toFun f := fun σ => f fun v => !σ v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem flipHom_apply (f : (Λ → Bool) → ℝ) (σ : Λ → Bool) : flipHom Λ f σ = f fun v => !σ v := rfl

/-- The mean over the spins in `U`, all other spins fixed. -/
noncomputable def cellMean (w : (Λ → Bool) → ℝ) (U : Finset Site) (f : (Λ → Bool) → ℝ) :
    (Λ → Bool) → ℝ :=
  fun τ => pinMean w {v : Λ | (v : Site) ∉ U} τ f

private theorem cellMean_pinWeight_nonneg {X : Type*} {w : (X → Bool) → ℝ}
    (hw : ∀ σ, 0 < w σ) (P : Set X) (η σ : X → Bool) :
    0 ≤ pinWeight w P η σ := by
  classical
  unfold pinWeight
  split_ifs
  · exact (hw σ).le
  · exact le_rfl

private theorem cellMean_sum_pinWeight_pos {X : Type*} [Fintype X] [DecidableEq X]
    {w : (X → Bool) → ℝ} (hw : ∀ σ, 0 < w σ) (P : Set X) (η : X → Bool) :
    0 < ∑ σ, pinWeight w P η σ := by
  classical
  refine Finset.sum_pos' (fun σ _ => cellMean_pinWeight_nonneg hw P η σ) ?_
  refine ⟨η, Finset.mem_univ η, ?_⟩
  rw [pinWeight_of_agree w (P := P) (η := η) (σ := η) (fun _ _ => rfl)]
  exact hw η

private theorem cellMean_pinMean_const {X : Type*} [Fintype X] [DecidableEq X]
    {w : (X → Bool) → ℝ} (hw : ∀ σ, 0 < w σ) (P : Set X) (η : X → Bool) (c : ℝ) :
    pinMean w P η (fun _ => c) = c := by
  classical
  unfold pinMean
  apply (div_eq_iff (ne_of_gt (cellMean_sum_pinWeight_pos hw P η))).2
  rw [← Finset.sum_mul]
  exact mul_comm _ _

private theorem cellMean_abs_pinMean_le_of_le {X : Type*} [Fintype X] [DecidableEq X]
    {w : (X → Bool) → ℝ} (hw : ∀ σ, 0 < w σ) (P : Set X) (η : X → Bool)
    {F : (X → Bool) → ℝ} {c : ℝ}
    (h : ∀ σ, (∀ x ∈ P, σ x = η x) → |F σ| ≤ c) :
    |pinMean w P η F| ≤ c := by
  classical
  have hD := cellMean_sum_pinWeight_pos hw P η
  unfold pinMean
  rw [abs_div, abs_of_pos hD]
  apply (div_le_iff₀ hD).2
  calc
    |∑ σ, pinWeight w P η σ * F σ|
        ≤ ∑ σ, |pinWeight w P η σ * F σ| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ, pinWeight w P η σ * c := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, abs_of_nonneg (cellMean_pinWeight_nonneg hw P η σ)]
      by_cases ha : ∀ x ∈ P, σ x = η x
      · exact mul_le_mul_of_nonneg_left (h σ ha) (cellMean_pinWeight_nonneg hw P η σ)
      · simp only [pinWeight_of_not w ha, zero_mul, le_refl]
    _ = c * ∑ σ, pinWeight w P η σ := by
      rw [← Finset.sum_mul, mul_comm]

private theorem cellMean_pinMean_tower {X : Type*} [Fintype X] [DecidableEq X]
    {w : (X → Bool) → ℝ} (hw : ∀ σ, 0 < w σ) {P Q : Set X} (hPQ : P ⊆ Q)
    (η : X → Bool) (F : (X → Bool) → ℝ) :
    pinMean w P η (fun σ => pinMean w Q σ F) = pinMean w P η F := by
  classical
  have hsym : ∀ σ τ : X → Bool,
      pinWeight w P η σ * (pinWeight w Q σ τ / ∑ ρ, pinWeight w Q σ ρ) =
        pinWeight w P η τ * (pinWeight w Q τ σ / ∑ ρ, pinWeight w Q τ ρ) := by
    intro σ τ
    by_cases h : ∀ x ∈ Q, τ x = σ x
    · have h' : ∀ x ∈ Q, σ x = τ x := fun x hx => (h x hx).symm
      have hZ : ∑ ρ, pinWeight w Q σ ρ = ∑ ρ, pinWeight w Q τ ρ :=
        Finset.sum_congr rfl fun ρ _ => pinWeight_congr w h' ρ
      rw [pinWeight_of_agree w h, pinWeight_of_agree w h', hZ]
      by_cases hs : ∀ x ∈ P, σ x = η x
      · have ht : ∀ x ∈ P, τ x = η x :=
          fun x hx => (h x (hPQ hx)).trans (hs x hx)
        rw [pinWeight_of_agree w hs, pinWeight_of_agree w ht]
        ring
      · have ht : ¬ ∀ x ∈ P, τ x = η x := fun ht =>
          hs fun x hx => (h' x (hPQ hx)).trans (ht x hx)
        rw [pinWeight_of_not w hs, pinWeight_of_not w ht, zero_mul, zero_mul]
    · have h' : ¬ ∀ x ∈ Q, σ x = τ x := fun h' =>
        h fun x hx => (h' x hx).symm
      rw [pinWeight_of_not w h, pinWeight_of_not w h', zero_div, zero_div,
        mul_zero, mul_zero]
  unfold pinMean
  congr 1
  calc
    (∑ σ, pinWeight w P η σ *
        ((∑ τ, pinWeight w Q σ τ * F τ) / ∑ ρ, pinWeight w Q σ ρ))
        = ∑ σ, ∑ τ,
            pinWeight w P η σ * (pinWeight w Q σ τ / ∑ ρ, pinWeight w Q σ ρ) * F τ := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.sum_div, Finset.mul_sum]
          exact Finset.sum_congr rfl fun τ _ => by ring
    _ = ∑ τ, ∑ σ,
          pinWeight w P η τ * (pinWeight w Q τ σ / ∑ ρ, pinWeight w Q τ ρ) * F τ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun τ _ =>
          Finset.sum_congr rfl fun σ _ => by rw [hsym]
    _ = ∑ τ, pinWeight w P η τ * F τ := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div,
          div_self (cellMean_sum_pinWeight_pos hw Q τ).ne', mul_one]

section Rules

variable {w : (Λ → Bool) → ℝ} (hw : ∀ σ, 0 < w σ)

theorem cellMean_add (w : (Λ → Bool) → ℝ) (U : Finset Site) (f g : (Λ → Bool) → ℝ) :
    cellMean w U (f + g) = cellMean w U f + cellMean w U g := by
  funext τ
  exact pinMean_add _ _ _ _

/-- The mean over the spins in `U` as an additive homomorphism. -/
noncomputable def cellMeanHom (w : (Λ → Bool) → ℝ) (U : Finset Site) :
    ((Λ → Bool) → ℝ) →+ ((Λ → Bool) → ℝ) :=
  AddMonoidHom.mk' (cellMean w U) (cellMean_add w U)

theorem cellMeanHom_apply (w : (Λ → Bool) → ℝ) (U : Finset Site) (f : (Λ → Bool) → ℝ) :
    cellMeanHom w U f = cellMean w U f := rfl

include hw in
theorem cellMean_one (U : Finset Site) : cellMean w U 1 = 1 := by
  funext τ
  exact cellMean_pinMean_const hw {v : Λ | (v : Site) ∉ U} τ 1

include hw in
theorem norm_cellMean_le (U : Finset Site) (f : (Λ → Bool) → ℝ) : ‖cellMean w U f‖ ≤ ‖f‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg f)).2
  intro τ
  change ‖pinMean w {v : Λ | (v : Site) ∉ U} τ f‖ ≤ ‖f‖
  rw [Real.norm_eq_abs]
  apply cellMean_abs_pinMean_le_of_le hw
  intro σ _
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm f σ

/-- The mean over the spins in `U` depends only on the other spins. -/
theorem cellMean_mem_localRing (w : (Λ → Bool) → ℝ) (U : Finset Site) (f : (Λ → Bool) → ℝ) :
    cellMean w U f ∈ localRing Λ (Λ \ U) := by
  intro σ σ' h
  exact pinMean_dependsOn {v : Λ | (v : Site) ∉ U} f σ σ'
    (fun v hv => h v (Finset.mem_sdiff.mpr ⟨v.property, hv⟩))

include hw in
theorem cellMean_mul_of_mem (U : Finset Site) {h : (Λ → Bool) → ℝ} (hh : h ∈ localRing Λ (Λ \ U))
    (f : (Λ → Bool) → ℝ) : cellMean w U (h * f) = h * cellMean w U f := by
  funext σ
  change pinMean w {v : Λ | (v : Site) ∉ U} σ (fun τ => h τ * f τ) =
    h σ * pinMean w {v : Λ | (v : Site) ∉ U} σ f
  calc
    _ = pinMean w {v : Λ | (v : Site) ∉ U} σ (fun τ => h σ * f τ) := by
      apply pinMean_congr _ (fun _ _ => rfl)
      intro τ hτ
      rw [hh τ σ (fun v hv => hτ v (Finset.mem_sdiff.mp hv).2)]
    _ = _ := pinMean_const_mul _ _ _ _

include hw in
theorem cellMean_of_mem (U : Finset Site) {h : (Λ → Bool) → ℝ} (hh : h ∈ localRing Λ (Λ \ U)) :
    cellMean w U h = h := by
  simpa only [mul_one, cellMean_one hw U] using cellMean_mul_of_mem hw U hh 1

include hw in
theorem cellMean_cellMean {U U' : Finset Site} (h : U ⊆ U') (f : (Λ → Bool) → ℝ) :
    cellMean w U' (cellMean w U f) = cellMean w U' f := by
  funext η
  exact cellMean_pinMean_tower hw
    (P := {v : Λ | (v : Site) ∉ U'})
    (Q := {v : Λ | (v : Site) ∉ U})
    (by
      intro v hv hvU
      exact hv (h hvU))
    η f

/-- The mean over all spins is a constant. -/
theorem cellMean_full_mem (w : (Λ → Bool) → ℝ) (f : (Λ → Bool) → ℝ) :
    cellMean w Λ f ∈ localRing Λ ∅ := by
  intro σ σ' _
  exact pinMean_dependsOn {v : Λ | (v : Site) ∉ Λ} f σ σ'
    (fun v hv => (hv v.property).elim)

theorem cellMean_flipHom (heven : ∀ σ, (w fun v => !σ v) = w σ) (U : Finset Site)
    (f : (Λ → Bool) → ℝ) : cellMean w U (flipHom Λ f) = flipHom Λ (cellMean w U f) := by
  classical
  funext η
  let P : Set Λ := {v : Λ | (v : Site) ∉ U}
  let e : (Λ → Bool) ≃ (Λ → Bool) :=
    { toFun := fun σ v => !σ v
      invFun := fun σ v => !σ v
      left_inv := by
        intro σ
        funext v
        simp
      right_inv := by
        intro σ
        funext v
        simp }
  have hsum (F : (Λ → Bool) → ℝ) :
      (∑ σ : Λ → Bool, F σ) = ∑ σ : Λ → Bool, F (fun v => !σ v) := by
    exact (Equiv.sum_comp e F).symm
  have hp (η σ : Λ → Bool) :
      pinWeight w P (fun v => !η v) (fun v => !σ v) = pinWeight w P η σ := by
    have ha : (∀ x ∈ P, (!σ x) = (!η x)) ↔ ∀ x ∈ P, σ x = η x := by
      constructor
      · intro h x hx
        simpa using congrArg (fun b : Bool => !b) (h x hx)
      · intro h x hx
        exact congrArg (fun b : Bool => !b) (h x hx)
    by_cases h : ∀ x ∈ P, σ x = η x
    · rw [pinWeight_of_agree w (ha.mpr h), pinWeight_of_agree w h]
      exact heven σ
    · have hflip : ¬ ∀ x ∈ P, (!σ x) = (!η x) :=
        fun h' => h (ha.mp h')
      rw [pinWeight_of_not w hflip, pinWeight_of_not w h]
  have hn :
      (∑ σ, pinWeight w P (fun v => !η v) σ * f σ) =
        ∑ σ, pinWeight w P η σ * f (fun v => !σ v) := by
    rw [hsum (fun σ => pinWeight w P (fun v => !η v) σ * f σ)]
    apply Finset.sum_congr rfl
    intro σ _
    rw [hp]
  have hd :
      (∑ σ, pinWeight w P (fun v => !η v) σ) = ∑ σ, pinWeight w P η σ := by
    rw [hsum (fun σ => pinWeight w P (fun v => !η v) σ)]
    apply Finset.sum_congr rfl
    intro σ _
    exact hp η σ
  change pinMean w P η (fun σ => f (fun v => !σ v)) =
    pinMean w P (fun v => !η v) f
  unfold pinMean
  rw [hn, hd]

end Rules

/-! ### The Markov property -/

/-- The sites next to `U`. -/
def outerShell (U : Finset Site) : Finset Site := (U.biUnion neighbours) \ U

/-- What the induction uses of the law of the spins in `Λ`. -/
structure CellWeight (Λ : Finset Site) (w : (Λ → Bool) → ℝ) : Prop where
  pos : ∀ σ, 0 < w σ
  flip : ∀ σ, (w fun v => !σ v) = w σ
  markov : ∀ U : Finset Site, U ∪ outerShell U ⊆ Λ → ∀ f ∈ localRing Λ (U ∪ outerShell U),
    cellMean w U f ∈ localRing Λ (outerShell U)

/-! ### Means of series -/

open SetSeries

variable {A : Type*} [DecidableEq A]

/-- The mean over the spins in `U` of all coefficients. -/
noncomputable def seriesMean (w : (Λ → Bool) → ℝ) (U : Finset Site) :
    SetSeries A ((Λ → Bool) → ℝ) →+ SetSeries A ((Λ → Bool) → ℝ) :=
  AddMonoidHom.mk' (fun f => (fun S => cellMean w U (f S) : SetSeries A ((Λ → Bool) → ℝ)))
    fun f g => by ext1 S; exact cellMean_add w U (f S) (g S)

theorem seriesMean_apply (w : (Λ → Bool) → ℝ) (U : Finset Site)
    (f : SetSeries A ((Λ → Bool) → ℝ)) (S : Finset A) :
    seriesMean w U f S = cellMean w U (f S) := rfl

section Series

variable {w : (Λ → Bool) → ℝ} (hw : ∀ σ, 0 < w σ)

/-- The series whose coefficients depend only on the spins in `T`. -/
abbrev localSeries (A : Type*) [DecidableEq A] (Λ T : Finset Site) :
    Subring (SetSeries A ((Λ → Bool) → ℝ)) :=
  coeffRing A (localRing Λ T)

include hw in
theorem seriesMean_one (U : Finset Site) : seriesMean w U (1 : SetSeries A ((Λ → Bool) → ℝ)) = 1 := by
  apply SetSeries.ext
  intro S
  simp only [seriesMean_apply, one_apply]
  split_ifs
  · exact cellMean_one hw U
  · exact (cellMeanHom w U).map_zero

theorem seriesMean_mem (w : (Λ → Bool) → ℝ) (U : Finset Site) (f : SetSeries A ((Λ → Bool) → ℝ)) :
    seriesMean w U f ∈ localSeries A Λ (Λ \ U) := by
  change ∀ S, cellMean w U (f S) ∈ localRing Λ (Λ \ U)
  intro S
  exact cellMean_mem_localRing w U (f S)

include hw in
theorem seriesMean_mul_of_mem (U : Finset Site) {h : SetSeries A ((Λ → Bool) → ℝ)}
    (hh : h ∈ localSeries A Λ (Λ \ U)) (f : SetSeries A ((Λ → Bool) → ℝ)) :
    seriesMean w U (h * f) = h * seriesMean w U f := by
  apply SetSeries.ext
  intro S
  change cellMeanHom w U (∑ T ∈ S.powerset, h T * f (S \ T)) =
    ∑ T ∈ S.powerset, h T * cellMean w U (f (S \ T))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro T _
  exact cellMean_mul_of_mem hw U (hh T) (f (S \ T))

include hw in
theorem seriesMean_of_mem (U : Finset Site) {h : SetSeries A ((Λ → Bool) → ℝ)}
    (hh : h ∈ localSeries A Λ (Λ \ U)) : seriesMean w U h = h := by
  apply SetSeries.ext
  intro S
  exact cellMean_of_mem hw U (hh S)

include hw in
theorem seriesMean_seriesMean {U U' : Finset Site} (h : U ⊆ U')
    (f : SetSeries A ((Λ → Bool) → ℝ)) :
    seriesMean w U' (seriesMean w U f) = seriesMean w U' f := by
  apply SetSeries.ext
  intro S
  exact cellMean_cellMean hw h (f S)

theorem seriesMean_full_mem (w : (Λ → Bool) → ℝ) (f : SetSeries A ((Λ → Bool) → ℝ)) :
    seriesMean w Λ f ∈ localSeries A Λ ∅ := by
  change ∀ S, cellMean w Λ (f S) ∈ localRing Λ ∅
  intro S
  exact cellMean_full_mem w (f S)

theorem seriesMean_twist (heven : ∀ σ, (w fun v => !σ v) = w σ) (U : Finset Site) (D : Finset A)
    (f : SetSeries A ((Λ → Bool) → ℝ)) :
    seriesMean w U (twist D (flipHom Λ) f) = twist D (flipHom Λ) (seriesMean w U f) := by
  apply SetSeries.ext
  intro S
  simp only [seriesMean_apply, twist_apply]
  have hc :
      (-1 : (Λ → Bool) → ℝ) ^ (S ∩ D).card =
        fun _ => (-1 : ℝ) ^ (S ∩ D).card := by
    funext σ
    simp
  simp only [hc]
  calc
    _ = (fun _ : Λ → Bool => (-1 : ℝ) ^ (S ∩ D).card) *
        cellMean w U (flipHom Λ (f S)) := by
      funext η
      exact pinMean_const_mul _ _ _ _
    _ = _ := by
      rw [cellMean_flipHom heven U (f S)]

private theorem cellMean_localSeries_inter {T T' : Finset Site}
    {f : SetSeries A ((Λ → Bool) → ℝ)}
    (hf : f ∈ localSeries A Λ T) (hf' : f ∈ localSeries A Λ T') :
    f ∈ localSeries A Λ (T ∩ T') := by
  change ∀ S, f S ∈ localRing Λ (T ∩ T')
  intro S
  exact cellMean_localRing_inter (hf S) (hf' S)

include hw in
/-- The means over independent cells factorize.  The cell `U i` lies in `Λ`, the factor `f i` depends
on the spins in `V i`, which does not meet the other cells, and `h` does not depend on any cell. -/
theorem seriesMean_mul_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (U V : ι → Finset Site)
    (hU : ∀ i ∈ s, U i ⊆ V i) (hV : ∀ i ∈ s, V i ⊆ Λ)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (V i) (U j))
    (f : ι → SetSeries A ((Λ → Bool) → ℝ)) (hf : ∀ i ∈ s, f i ∈ localSeries A Λ (V i))
    (hmean : ∀ i ∈ s, seriesMean w (U i) (f i) ∈ localSeries A Λ (V i))
    {h : SetSeries A ((Λ → Bool) → ℝ)} (hh : h ∈ localSeries A Λ (Λ \ s.biUnion U)) :
    seriesMean w (s.biUnion U) (h * ∏ i ∈ s, f i)
      = h * ∏ i ∈ s, seriesMean w (U i) (f i) := by
  classical
  let W : Finset Site := s.biUnion U
  let g : ι → SetSeries A ((Λ → Bool) → ℝ) := fun i => seriesMean w (U i) (f i)
  change seriesMean w W (h * ∏ i ∈ s, f i) = h * ∏ i ∈ s, g i
  have hg : ∀ i ∈ s, g i ∈ localSeries A Λ (Λ \ W) := by
    intro i hi
    have hinter : g i ∈ localSeries A Λ (V i ∩ (Λ \ U i)) :=
      cellMean_localSeries_inter (hmean i hi) (seriesMean_mem w (U i) (f i))
    have hsub : V i ∩ (Λ \ U i) ⊆ Λ \ W := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxV, hxrest⟩
      rcases Finset.mem_sdiff.mp hxrest with ⟨hxΛ, hxU⟩
      refine Finset.mem_sdiff.mpr ⟨hxΛ, ?_⟩
      intro hxW
      change x ∈ s.biUnion U at hxW
      rcases Finset.mem_biUnion.mp hxW with ⟨j, hj, hxj⟩
      by_cases hij : i = j
      · subst j
        exact hxU hxj
      · exact Finset.disjoint_left.mp (hdisj i hi j hj hij) hxV hxj
    exact coeffRing_mono (localRing_mono hsub) hinter
  have hclaim : ∀ J : Finset ι, J ⊆ s →
      ∀ k : SetSeries A ((Λ → Bool) → ℝ),
        k ∈ localSeries A Λ (Λ \ J.biUnion U) →
        seriesMean w W (k * ∏ i ∈ J, f i) =
          seriesMean w W (k * ∏ i ∈ J, g i) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
        intro hJs k hk
        simp only [Finset.prod_empty]
    | @insert i J hi ih =>
        intro hJs k hk
        have his : i ∈ s := hJs (Finset.mem_insert_self i J)
        have hJs' : J ⊆ s := fun j hj => hJs (Finset.mem_insert_of_mem hj)
        have hJins : J.biUnion U ⊆ (insert i J).biUnion U := by
          intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_insert_of_mem hj, hxj⟩
        have hUiins : U i ⊆ (insert i J).biUnion U := by
          intro x hx
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_insert_self i J, hx⟩
        have hUiW : U i ⊆ W := by
          intro x hx
          exact Finset.mem_biUnion.mpr ⟨i, his, hx⟩
        have hkJ : k ∈ localSeries A Λ (Λ \ J.biUnion U) :=
          coeffRing_mono (localRing_mono (cellMean_sdiff_mono hJins)) hk
        have hki : k ∈ localSeries A Λ (Λ \ U i) :=
          coeffRing_mono (localRing_mono (cellMean_sdiff_mono hUiins)) hk
        have hViJ : V i ⊆ Λ \ J.biUnion U := by
          intro x hx
          refine Finset.mem_sdiff.mpr ⟨hV i his hx, ?_⟩
          intro hxJ
          rcases Finset.mem_biUnion.mp hxJ with ⟨j, hj, hxj⟩
          have hij : i ≠ j := by
            intro hij
            subst j
            exact hi hj
          exact Finset.disjoint_left.mp (hdisj i his j (hJs' hj) hij) hx hxj
        have hfiJ : f i ∈ localSeries A Λ (Λ \ J.biUnion U) :=
          coeffRing_mono (localRing_mono hViJ) (hf i his)
        have hkfi : k * f i ∈ localSeries A Λ (Λ \ J.biUnion U) :=
          (localSeries A Λ (Λ \ J.biUnion U)).mul_mem hkJ hfiJ
        have hgprod : (∏ j ∈ J, g j) ∈ localSeries A Λ (Λ \ U i) := by
          apply (localSeries A Λ (Λ \ U i)).prod_mem
          intro j hj
          exact coeffRing_mono (localRing_mono (cellMean_sdiff_mono hUiW))
            (hg j (hJs' hj))
        have hkprod : k * ∏ j ∈ J, g j ∈ localSeries A Λ (Λ \ U i) :=
          (localSeries A Λ (Λ \ U i)).mul_mem hki hgprod
        calc
          seriesMean w W (k * ∏ j ∈ insert i J, f j)
              = seriesMean w W ((k * f i) * ∏ j ∈ J, f j) := by
                  rw [Finset.prod_insert hi, mul_assoc]
          _ = seriesMean w W ((k * f i) * ∏ j ∈ J, g j) :=
            ih hJs' (k * f i) hkfi
          _ = seriesMean w W ((k * ∏ j ∈ J, g j) * f i) := by
            congr 1
            ring
          _ = seriesMean w W
                (seriesMean w (U i) ((k * ∏ j ∈ J, g j) * f i)) :=
            (seriesMean_seriesMean hw hUiW _).symm
          _ = seriesMean w W ((k * ∏ j ∈ J, g j) * g i) := by
            rw [seriesMean_mul_of_mem hw (U i) hkprod]
          _ = seriesMean w W (k * ∏ j ∈ insert i J, g j) := by
            rw [Finset.prod_insert hi]
            congr 1
            ring
  calc
    seriesMean w W (h * ∏ i ∈ s, f i)
        = seriesMean w W (h * ∏ i ∈ s, g i) :=
      hclaim s (fun _ hi => hi) h hh
    _ = h * ∏ i ∈ s, g i := by
      apply seriesMean_of_mem hw W
      exact (localSeries A Λ (Λ \ W)).mul_mem hh
        ((localSeries A Λ (Λ \ W)).prod_mem fun i hi => hg i hi)

end Series

end IsingMag
