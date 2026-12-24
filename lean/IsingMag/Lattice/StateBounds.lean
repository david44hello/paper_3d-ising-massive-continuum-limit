-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Reveal

/-!
# Ranges and covariances in the infinite-volume state

The ranges `D_g(F, B)` and the covariances of functions of finitely many spins in the state
`fieldState β g` are limits of the same quantities in finite boxes.  So the monotonicity in `B`, the
covariance bounds and the reveal bound (3.4) pass to infinite volume with the same constants.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β : ℝ}

theorem continuous_spin_apply (x : Site) : Continuous fun σ : Site → Bool => spin (σ x) :=
  (continuous_of_discreteTopology (f := spin)).comp (continuous_apply x)

theorem isLocal_spin (x : Site) : IsLocal fun σ : Site → Bool => spin (σ x) :=
  isLocal_of_dependsOn (A := {x}) fun σ τ h => by rw [h x (by simp)]

theorem dependsOn_spin (x : Site) :
    DependsOn (fun σ : Site → Bool => spin (σ x)) ({x} : Set Site) := fun σ τ h => by
  simp only [h x rfl]

theorem spin_monotone (x : Site) : Monotone fun σ : Site → Bool => spin (σ x) :=
  fun _ _ h => spin_mono (h x)

theorem agreeOn_singleton (x : Site) (e : Bool) (σ : Site → Bool) :
    agreeOn {x} (fun _ => e) σ = if σ x = e then 1 else 0 := by
  by_cases h : σ x = e
  · rw [agreeOn_of_agree fun y hy => by rw [Set.mem_singleton_iff.mp hy, h], if_pos h]
  · rw [if_neg h, agreeOn_of_not (S := {x}) fun hh => h (hh x (Set.mem_singleton x))]

/-- A lower bound for the probability that a spin is plus, uniform in the box. -/
theorem exists_plus_prob_lower (hβ : 0 ≤ β) (g : Site → ℝ) (x : Site) :
    ∃ a : ℝ, 0 < a ∧ ∀ (Λ : Finset Site) (G : Site → ℝ), openCube x 1 ⊆ Λ → G x = g x →
      a ≤ boxExpect β Λ G (agreeOn {x} fun _ => true) ∧
        a ≤ boxExpect β Λ G (agreeOn {x} fun _ => false) := by
  have h0 : (0 : Site) ∈ openCube 0 1 := self_mem_openCube 0 le_rfl
  set k₁ : Site → ℝ := fun y => g (x + y) - boundaryField β (openCube 0 1) (fun _ => 1) y
  set k₂ : Site → ℝ := fun y => g (x + y) + boundaryField β (openCube 0 1) (fun _ => 1) y
  have h1 : -1 < boxMean β (openCube 0 1) k₁ 0 := by
    rw [boxMean_of_mem _ _ h0]; exact (abs_spinMean_lt_one _ _ _).1
  have h2 : boxMean β (openCube 0 1) k₂ 0 < 1 := by
    rw [boxMean_of_mem _ _ h0]; exact (abs_spinMean_lt_one _ _ _).2
  refine ⟨min ((1 + boxMean β (openCube 0 1) k₁ 0) / 2) ((1 - boxMean β (openCube 0 1) k₂ 0) / 2),
    lt_min (by linarith) (by linarith), fun Λ G hΛ hG => ?_⟩
  have honly : ∀ y ∈ openCube 0 1, y = (0 : Site) := fun y hy => funext fun i => by
    have := mem_openCube.mp hy i
    simp only [Pi.zero_apply, Nat.cast_one, zero_sub, zero_add] at this ⊢
    omega
  have hfield : ∀ y ∈ openCube 0 1, G (x + y) = g (x + y) := fun y hy => by
    rw [honly y hy, add_zero, hG]
  have hlo := minus_le_boxMean hβ (r := 1) le_rfl hΛ G
  have hhi := boxMean_le_plus hβ (r := 1) le_rfl hΛ G
  have e1 : boxMean β (openCube 0 1)
      (fun y => G (x + y) - boundaryField β (openCube 0 1) (fun _ => 1) y) 0
      = boxMean β (openCube 0 1) k₁ 0 :=
    boxExpect_congr_field β (fun y hy => by simp only [k₁, hfield y hy]) _
  have e2 : boxMean β (openCube 0 1)
      (fun y => G (x + y) + boundaryField β (openCube 0 1) (fun _ => 1) y) 0
      = boxMean β (openCube 0 1) k₂ 0 :=
    boxExpect_congr_field β (fun y hy => by simp only [k₂, hfield y hy]) _
  rw [e1] at hlo
  rw [e2] at hhi
  have hplus : boxExpect β Λ G (agreeOn {x} fun _ => true) = (1 + boxMean β Λ G x) / 2 := by
    have : (agreeOn {x} fun _ => true) = fun σ : Site → Bool => 2⁻¹ * (1 + spin (σ x)) := by
      funext σ
      rw [agreeOn_singleton]
      cases σ x <;> norm_num [spin]
    rw [this, boxExpect_const_mul, boxExpect_add]
    have : boxExpect β Λ G (fun _ => 1) = 1 := gibbsMean_const _ _ 1
    rw [this, boxMean]
    ring
  have hminus : boxExpect β Λ G (agreeOn {x} fun _ => false) = (1 - boxMean β Λ G x) / 2 := by
    have : (agreeOn {x} fun _ => false) = fun σ : Site → Bool => 2⁻¹ * (1 - spin (σ x)) := by
      funext σ
      rw [agreeOn_singleton]
      cases σ x <;> norm_num [spin]
    rw [this, boxExpect_const_mul, boxExpect_sub]
    have : boxExpect β Λ G (fun _ => 1) = 1 := gibbsMean_const _ _ 1
    rw [this, boxMean]
    ring
  rw [hplus, hminus]
  exact ⟨(min_le_left _ _).trans (by linarith), (min_le_right _ _).trans (by linarith)⟩

theorem agreeOn_true_mono (S : Set Site) : Monotone (agreeOn S fun _ => true) := fun σ τ h => by
  by_cases hs : ∀ x ∈ S, σ x = true
  · rw [agreeOn_of_agree hs, agreeOn_of_agree fun x hx => ?_]
    have := h x
    rw [hs x hx] at this
    exact Bool.eq_true_of_true_le this
  · rw [agreeOn_of_not hs]; exact agreeOn_nonneg _ _ _

theorem agreeOn_false_anti (S : Set Site) : Antitone (agreeOn S fun _ => false) := fun σ τ h => by
  by_cases hs : ∀ x ∈ S, τ x = false
  · rw [agreeOn_of_agree hs, agreeOn_of_agree fun x hx => ?_]
    have := h x
    rw [hs x hx] at this
    exact Bool.eq_false_of_le_false this
  · rw [agreeOn_of_not hs]; exact agreeOn_nonneg _ _ _

/-- The probability of a constant assignment on a finite set stays away from zero as the box
grows. -/
theorem exists_const_prob_lower (hβ : 0 ≤ β) (g : Site → ℝ) (B : Finset Site) (e : Bool) :
    ∃ a : ℝ, 0 < a ∧ ∀ (Λ : Finset Site) (G : Site → ℝ), (∀ x ∈ B, openCube x 1 ⊆ Λ) →
      (∀ x ∈ B, G x = g x) → a ≤ boxExpect β Λ G (agreeOn B fun _ => e) := by
  induction B using Finset.induction_on with
  | empty =>
    refine ⟨1, one_pos, fun Λ G _ _ => ?_⟩
    have : (agreeOn ((∅ : Finset Site) : Set Site) fun _ => e) = fun _ => (1 : ℝ) :=
      funext fun σ => agreeOn_of_agree fun x hx => by simp at hx
    rw [this]
    exact (gibbsMean_const _ _ 1).ge
  | insert x B hx ih =>
    obtain ⟨a, ha, h1⟩ := ih
    obtain ⟨c, hc, h2⟩ := exists_plus_prob_lower hβ g x
    refine ⟨a * c, mul_pos ha hc, fun Λ G hΛ hG => ?_⟩
    have hB := h1 Λ G (fun y hy => hΛ y (mem_insert_of_mem hy)) fun y hy =>
      hG y (mem_insert_of_mem hy)
    have hx' := h2 Λ G (hΛ x (mem_insert_self x B)) (hG x (mem_insert_self x B))
    have hset : ((insert x B : Finset Site) : Set Site) = (B : Set Site) ∪ {x} := by
      ext y; simp [or_comm]
    have hprod : (agreeOn ((insert x B : Finset Site) : Set Site) fun _ => e)
        = fun σ => agreeOn B (fun _ => e) σ * agreeOn {x} (fun _ => e) σ := by
      funext σ; rw [hset, agreeOn_union]
    have hcov : boxExpect β Λ G (agreeOn B fun _ => e) * boxExpect β Λ G (agreeOn {x} fun _ => e)
        ≤ boxExpect β Λ G (agreeOn ((insert x B : Finset Site) : Set Site) fun _ => e) := by
      rw [hprod]
      cases e with
      | true =>
        have := boxCov_nonneg hβ Λ G (agreeOn_true_mono (B : Set Site)) (agreeOn_true_mono {x})
        unfold boxCov at this
        linarith
      | false =>
        have hneg : ∀ S : Set Site, Monotone fun σ => -1 * agreeOn S (fun _ => false) σ :=
          fun S σ τ h => by have := agreeOn_false_anti S h; simp only; linarith
        have := boxCov_nonneg hβ Λ G (hneg B) (hneg {x})
        unfold boxCov at this
        rw [boxExpect_const_mul, boxExpect_const_mul] at this
        have e1 : (fun σ => -1 * agreeOn (B : Set Site) (fun _ => false) σ
            * (-1 * agreeOn {x} (fun _ => false) σ))
            = fun σ => agreeOn (B : Set Site) (fun _ => false) σ * agreeOn {x} (fun _ => false) σ :=
          funext fun σ => by ring
        rw [e1] at this
        linarith
    refine le_trans ?_ hcov
    refine mul_le_mul hB ?_ hc.le (ha.le.trans hB)
    cases e
    · exact hx'.2
    · exact hx'.1

/-! ### Limits of ranges and covariances -/

/-- The expectation in the infinite-volume state. -/
noncomputable def stateExpect (β : ℝ) (g : Site → ℝ) (F : (Site → Bool) → ℝ) : ℝ :=
  ∫ σ, F σ ∂(fieldState β g : Measure (Site → Bool))

/-- The range `D_g(F, B)` in the infinite-volume state. -/
noncomputable def stateRange (β : ℝ) (g : Site → ℝ) (B : Finset Site) (F : (Site → Bool) → ℝ) : ℝ :=
  pinnedRange (fieldState β g) F B

/-- The covariance in the infinite-volume state. -/
noncomputable def covar (β : ℝ) (g : Site → ℝ) (F G : (Site → Bool) → ℝ) : ℝ :=
  ProbabilityTheory.covariance F G (fieldState β g : Measure (Site → Bool))

theorem integrable_of_continuous {F : (Site → Bool) → ℝ} (hF : Continuous F)
    (μ : Measure (Site → Bool)) [IsFiniteMeasure μ] : Integrable F μ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact Integrable.of_bound hF.aestronglyMeasurable M (Eventually.of_forall fun σ => hM σ trivial)

theorem covar_eq (β : ℝ) (g : Site → ℝ) {F G : (Site → Bool) → ℝ} (hF : Continuous F)
    (hG : Continuous G) : covar β g F G
      = stateExpect β g (fun σ => F σ * G σ) - stateExpect β g F * stateExpect β g G := by
  have h2 : ∀ {K : (Site → Bool) → ℝ}, Continuous K →
      MemLp K 2 (fieldState β g : Measure (Site → Bool)) := fun {K} hK => by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
    exact MemLp.of_bound hK.aestronglyMeasurable M (Eventually.of_forall fun σ => hM σ trivial)
  rw [covar, ProbabilityTheory.covariance_eq_sub (h2 hF) (h2 hG)]
  rfl

section Limits

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (g : Site → ℝ)
  {ι : Type*} {l : Filter ι} {Λ : ι → Finset Site} {G : ι → Site → ℝ}
  (hΛ : ∀ m, ∀ᶠ i in l, cube m ⊆ Λ i) (hG : ∀ m, ∀ᶠ i in l, ∀ y ∈ cube m, G i y = g y)

include hβ hplus hΛ hG

theorem tendsto_boxCov {F K : (Site → Bool) → ℝ} (hF : Continuous F) (hK : Continuous K) :
    Tendsto (fun i => boxCov β (Λ i) (G i) F K) l (𝓝 (covar β g F K)) := by
  rw [covar_eq β g hF hK]
  exact (tendsto_boxExpect hβ hplus g hΛ hG (hF.mul hK)).sub
    ((tendsto_boxExpect hβ hplus g hΛ hG hF).mul (tendsto_boxExpect hβ hplus g hΛ hG hK))

theorem eventually_subset (B : Finset Site) : ∀ᶠ i in l, (∀ x ∈ B, openCube x 1 ⊆ Λ i) ∧ B ⊆ Λ i ∧
    ∀ x ∈ B, G i x = g x := by
  obtain ⟨N, hN⟩ := exists_cube_superset (B ∪ B.biUnion fun x => openCube x 1)
  have hsub := hN N le_rfl
  filter_upwards [hΛ N, hG N] with i h1 h2
  exact ⟨fun x hx y hy => h1 (hsub (mem_union_right _ (mem_biUnion.mpr ⟨x, hx, hy⟩))),
    fun x hx => h1 (hsub (mem_union_left _ hx)), fun x hx => h2 x (hsub (mem_union_left _ hx))⟩

theorem stateExpect_agreeOn_pos [l.NeBot] (B : Finset Site) (e : Bool) :
    0 < stateExpect β g (agreeOn B fun _ => e) := by
  obtain ⟨a, ha, h⟩ := exists_const_prob_lower hβ g B e
  refine ha.trans_le (ge_of_tendsto (tendsto_boxExpect hβ hplus g hΛ hG
    (isLocal_agreeOn B _).continuous) ?_)
  filter_upwards [eventually_subset hβ hplus g hΛ hG B] with i hi
  exact h _ _ hi.1 hi.2.2

omit hβ hplus hΛ hG in
theorem setIntegral_agree (μ : Measure (Site → Bool)) [IsFiniteMeasure μ] (B : Finset Site)
    (e : Bool) (F : (Site → Bool) → ℝ) :
    (∫ σ in {σ | ∀ x ∈ B, σ x = e}, F σ ∂μ) / μ.real {σ | ∀ x ∈ B, σ x = e}
      = (∫ σ, agreeOn B (fun _ => e) σ * F σ ∂μ) / ∫ σ, agreeOn B (fun _ => e) σ ∂μ := by
  have hset : MeasurableSet {σ : Site → Bool | ∀ x ∈ B, σ x = e} := by
    have : {σ : Site → Bool | ∀ x ∈ B, σ x = e} = ⋂ x ∈ B, (fun σ => σ x) ⁻¹' {e} := by
      ext σ; simp
    rw [this]
    exact Finset.measurableSet_biInter B fun x _ => measurable_pi_apply x (measurableSet_singleton _)
  have hind : ∀ K : (Site → Bool) → ℝ, (fun σ => agreeOn B (fun _ => e) σ * K σ)
      = {σ : Site → Bool | ∀ x ∈ B, σ x = e}.indicator K := by
    intro K
    funext σ
    by_cases h : ∀ x ∈ B, σ x = e
    · have hm : σ ∈ {σ : Site → Bool | ∀ x ∈ B, σ x = e} := h
      rw [agreeOn_of_agree h, Set.indicator_of_mem hm, one_mul]
    · have hm : σ ∉ {σ : Site → Bool | ∀ x ∈ B, σ x = e} := h
      rw [agreeOn_of_not h, Set.indicator_of_notMem hm, zero_mul]
  have hone := hind fun _ => 1
  simp only [mul_one] at hone
  rw [hind, integral_indicator hset, hone, integral_indicator hset, setIntegral_const]
  simp

theorem tendsto_boxPin [l.NeBot] (B : Finset Site) (e : Bool) {F : (Site → Bool) → ℝ}
    (hF : Continuous F) :
    Tendsto (fun i => boxPin β (Λ i) (G i) B (fun _ => e) F) l
      (𝓝 (stateExpect β g (fun σ => agreeOn B (fun _ => e) σ * F σ)
        / stateExpect β g (agreeOn B fun _ => e))) := by
  have hcont := (isLocal_agreeOn B fun _ => e).continuous
  have h := (tendsto_boxExpect hβ hplus g hΛ hG (hcont.mul hF)).div
    (tendsto_boxExpect hβ hplus g hΛ hG hcont) (stateExpect_agreeOn_pos hβ hplus g hΛ hG B e).ne'
  refine h.congr' ?_
  filter_upwards [eventually_subset hβ hplus g hΛ hG B] with i hi
  exact (boxPin_eq_div hβ _ _ (fun x hx => hi.2.1 hx) _ _).symm

/-- The ranges in finite boxes converge to the range in the infinite-volume state. -/
theorem tendsto_boxRange [l.NeBot] (B : Finset Site) {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    Tendsto (fun i => boxRange β (Λ i) (G i) B F) l (𝓝 (stateRange β g B F)) := by
  have h := (tendsto_boxPin hβ hplus g hΛ hG B true hF).sub
    (tendsto_boxPin hβ hplus g hΛ hG B false hF)
  rw [stateRange, pinnedRange, setIntegral_agree _ B true F, setIntegral_agree _ B false F]
  exact h

end Limits

/-! ### The bounds in infinite volume -/

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (g : Site → ℝ)

include hβ hplus

theorem tendsto_boxRange_cube (B : Finset Site) {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    Tendsto (fun n => boxRange β (cube n) g B F) atTop (𝓝 (stateRange β g B F)) :=
  tendsto_boxRange hβ hplus g eventually_cube_subset (fun _ => Eventually.of_forall fun _ _ _ => rfl)
    B hF

theorem tendsto_boxCov_cube {F K : (Site → Bool) → ℝ} (hF : Continuous F) (hK : Continuous K) :
    Tendsto (fun n => boxCov β (cube n) g F K) atTop (𝓝 (covar β g F K)) :=
  tendsto_boxCov hβ hplus g eventually_cube_subset (fun _ => Eventually.of_forall fun _ _ _ => rfl)
    hF hK

theorem stateRange_nonneg (B : Finset Site) {F : (Site → Bool) → ℝ} (hF : Continuous F)
    (hmono : Monotone F) : 0 ≤ stateRange β g B F :=
  ge_of_tendsto' (tendsto_boxRange_cube hβ hplus g B hF) fun n => boxRange_nonneg hβ _ g B hmono

theorem stateRange_mono {B B' : Finset Site} (h : B ⊆ B') {F : (Site → Bool) → ℝ}
    (hF : Continuous F) (hmono : Monotone F) : stateRange β g B F ≤ stateRange β g B' F :=
  le_of_tendsto_of_tendsto' (tendsto_boxRange_cube hβ hplus g B hF)
    (tendsto_boxRange_cube hβ hplus g B' hF) fun n => boxRange_mono hβ _ g (fun _ hx => h hx) hmono

theorem covar_nonneg {F K : (Site → Bool) → ℝ} (hF : Continuous F) (hK : Continuous K)
    (hFm : Monotone F) (hKm : Monotone K) : 0 ≤ covar β g F K :=
  ge_of_tendsto' (tendsto_boxCov_cube hβ hplus g hF hK) fun n => boxCov_nonneg hβ _ g hFm hKm

theorem covar_spin_le (x y : Site) :
    covar β g (fun σ => spin (σ x)) (fun σ => spin (σ y)) ≤ stateCorr β 2 ![x, y] :=
  le_of_tendsto' (tendsto_boxCov_cube hβ hplus g (continuous_spin_apply x) (continuous_spin_apply y))
    fun n => boxCov_spin_le hβ _ g x y

/-- (3.5): the covariance with a function of the spins in `Q`. -/
theorem abs_covar_le_range_mul (Q : Finset Site) {F Z : (Site → Bool) → ℝ} (hF : Continuous F)
    (hmono : Monotone F) (hZ : DependsOn Z (Q : Set Site)) :
    |covar β g F Z| ≤ stateRange β g Q F * √(covar β g Z Z) := by
  have hZc : Continuous Z := (isLocal_of_dependsOn hZ).continuous
  exact le_of_tendsto_of_tendsto' (tendsto_boxCov_cube hβ hplus g hF hZc).abs
    ((tendsto_boxRange_cube hβ hplus g Q hF).mul
      ((tendsto_boxCov_cube hβ hplus g hZc hZc).sqrt)) fun n =>
        abs_boxCov_le_range_mul hβ _ g hmono hZ

/-- (3.4): revealing a separating set, in infinite volume. -/
theorem stateRange_le_reveal {B S : Finset Site} {I : Set Site}
    (hBI : (B : Set Site) ⊆ I) (hSI : ∀ x ∈ S, x ∉ I)
    (hsep : ∀ u ∈ I, ∀ v, Adjacent u v → v ∈ I ∨ v ∈ S)
    {κ : Type*} [DecidableEq κ] (s : Finset κ) (T : κ → Finset Site) (hTS : ∀ i ∈ s, T i ⊆ S)
    (hcover : ∀ x ∈ S, ∃ i ∈ s, x ∈ T i) {b : κ → ℝ} {c : ℝ} (hb0 : ∀ i ∈ s, 0 ≤ b i)
    (hb : ∀ i ∈ s, OddsBound β B (T i) (b i)) (hc : OddsBound β B S c)
    {F : (Site → Bool) → ℝ} (hF : Continuous F) (hmono : Monotone F) (hFI : DependsOn F Iᶜ) :
    stateRange β g B F
      ≤ ∑ i ∈ s, 2 * (Real.exp c * (Real.exp (b i) - 1)) * stateRange β g (T i) F := by
  refine le_of_tendsto_of_tendsto (tendsto_boxRange_cube hβ hplus g B hF)
    (tendsto_finset_sum s fun i _ => (tendsto_boxRange_cube hβ hplus g (T i) hF).const_mul _) ?_
  obtain ⟨N, hN⟩ := exists_cube_superset (B ∪ S)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hsub := hN n hn
  exact boxRange_le_reveal hβ (fun x hx => hsub (mem_union_left _ hx))
    (fun x hx => hsub (mem_union_right _ hx)) hBI hSI hsep s T hTS hcover hb0 hb hc g hmono hFI

end State

end IsingMag
