-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Averages
public import IsingMag.Lattice.CylinderEvents
public import IsingMag.Lattice.Decay
public import IsingMag.Lattice.Finite
public import IsingMag.Lattice.Riemann
public import IsingMag.Lattice.Objects
public import IsingMag.Lattice.Flip
public import IsingMag.Lattice.Steps
public import IsingMag.Lattice.LawLimit

/-!
# Uniform mixing of the spins of a bounded set and of a set at comparable distance

The conditional odds estimate with bounded ratio of diameter and distance, passed to infinite volume:
the joint law of the spins in a bounded set `B` and in a set `D`, whose distance from `B` is at least a
fixed multiple of the diameter of `B`, has a bounded density against the product of the two laws.  The
bound depends only on the ratio, not on the external field, which is arbitrary.  The set `D` may be
infinite.

* `exists_state_event_bound`: the bound for events.
* `exists_state_mixing`: the bound for functions with values in `[0, ∞]`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal

namespace IsingMag

/-! ### One assignment -/

/-- A bound for the logarithm of the odds is a bound for the joint mass. -/
theorem assignmentMass_box_le {β C : ℝ} {Λ B D : Finset Site} {g : Site → ℝ} {τ : Site → Bool}
    (hB : B ⊆ Λ) (hD : D ⊆ Λ) (h : |logOdds (boxLaw β Λ g) B D τ| ≤ C) :
    assignmentMass (boxLaw β Λ g) (B ∪ D) τ
      ≤ Real.exp C * (assignmentMass (boxLaw β Λ g) B τ * assignmentMass (boxLaw β Λ g) D τ) := by
  have hpos : ∀ S : Finset Site, S ⊆ Λ →
      0 < assignmentMass (boxLaw β Λ g : Measure (Site → Bool)) S τ := fun S hS => by
    rw [← boxExpect_agreeOn]
    exact boxExpect_agreeOn_pos β Λ g (fun x hx => hS hx) τ
  have h1 := hpos _ (Finset.union_subset hB hD)
  have h2 := mul_pos (hpos B hB) (hpos D hD)
  have h3 := (le_abs_self _).trans h
  rw [logOdds, Real.log_le_iff_le_exp (div_pos h1 h2), div_le_iff₀ h2] at h3
  exact h3

theorem measurableSet_assignment (S : Finset Site) (τ : Site → Bool) :
    MeasurableSet {σ : Site → Bool | ∀ x ∈ S, σ x = τ x} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun (measurable_pi_apply x) measurable_const

/-- The mass of an assignment is the mean of its indicator. -/
theorem radial_assignmentMass_eq_integral (μ : Measure (Site → Bool)) (S : Finset Site)
    (τ : Site → Bool) : assignmentMass μ S τ = ∫ σ, agreeOn S τ σ ∂μ := by
  classical
  have hind : agreeOn (S : Set Site) τ
      = {σ : Site → Bool | ∀ x ∈ S, σ x = τ x}.indicator fun _ => (1 : ℝ) := by
    funext σ
    simp only [agreeOn, Set.indicator_apply, Set.mem_ofPred_eq, Finset.mem_coe]
  rw [hind, integral_indicator_const _ (measurableSet_assignment S τ), smul_eq_mul, mul_one]
  rfl

/-- The masses of assignments converge as the box grows. -/
theorem tendsto_assignmentMass {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (g : Site → ℝ) (S : Finset Site) (τ : Site → Bool) :
    Tendsto (fun n => assignmentMass (boxLaw β (cube n) g : Measure (Site → Bool)) S τ) atTop
      (𝓝 (assignmentMass (fieldState β g : Measure (Site → Bool)) S τ)) := by
  rw [radial_assignmentMass_eq_integral (fieldState β g : Measure (Site → Bool)) S τ]
  simpa only [boxExpect_agreeOn] using
    (tendsto_boxExpect_cube hβ hplus g (isLocal_agreeOn S τ).continuous)

/-! ### Events on two finite sets -/

/-- The events on a finite set are determined by the restriction to the set. -/
theorem exists_restriction_event (V : Finset Site) {E : Set (Site → Bool)}
    (hE : MeasurableSet[cylinderEvents (V : Set Site)] E) :
    ∃ A : Set (V → Bool), (fun (σ : Site → Bool) (x : V) => σ x) ⁻¹' A = E := by
  have hle : cylinderEvents (X := fun _ : Site => Bool) (V : Set Site)
      ≤ (inferInstance : MeasurableSpace (V → Bool)).comap
        fun (σ : Site → Bool) (x : V) => σ x := by
    unfold cylinderEvents
    refine iSup₂_le fun x hx => ?_
    rintro s ⟨t, ht, rfl⟩
    exact ⟨(fun i : V → Bool => i ⟨x, hx⟩) ⁻¹' t, ht.preimage (measurable_pi_apply (⟨x, hx⟩ : V)),
      rfl⟩
  obtain ⟨A, -, hA⟩ := hle E hE
  exact ⟨A, hA⟩

/-- A bound for all assignments of two disjoint finite sets gives the bound for all events. -/
theorem event_bound_of_assignments (P : Measure (Site → Bool)) [IsProbabilityMeasure P]
    {V D : Finset Site} (hVD : Disjoint V D) {K : ℝ}
    (h : ∀ τ, assignmentMass P (V ∪ D) τ ≤ K * (assignmentMass P V τ * assignmentMass P D τ))
    {E F : Set (Site → Bool)} (hE : MeasurableSet[cylinderEvents (V : Set Site)] E)
    (hF : MeasurableSet[cylinderEvents (D : Set Site)] F) :
    P.real (E ∩ F) ≤ K * (P.real E * P.real F) := by
  classical
  obtain ⟨A, rfl⟩ := exists_restriction_event V hE
  obtain ⟨B, rfl⟩ := exists_restriction_event D hF
  set rV : (Site → Bool) → V → Bool := fun σ x => σ x with hrV
  set rD : (Site → Bool) → D → Bool := fun σ x => σ x with hrD
  have hmV : Measurable rV := by rw [hrV]; fun_prop
  have hmD : Measurable rD := by rw [hrD]; fun_prop
  -- the probabilities as sums over atoms
  have hsumV : ∀ A : Set (V → Bool), P.real (rV ⁻¹' A) = ∑ i ∈ A.toFinset, P.real (rV ⁻¹' {i}) := by
    intro A
    have hA : rV ⁻¹' A = ⋃ i ∈ A.toFinset, rV ⁻¹' {i} := by ext σ; simp
    conv_lhs => rw [hA]
    refine measureReal_biUnion_finset (fun i _ j _ hij => ?_) fun i _ =>
      hmV (measurableSet_singleton i)
    exact Disjoint.preimage _ (Set.disjoint_singleton.mpr hij)
  have hsumD : ∀ B : Set (D → Bool), P.real (rD ⁻¹' B) = ∑ j ∈ B.toFinset, P.real (rD ⁻¹' {j}) := by
    intro B
    have hB : rD ⁻¹' B = ⋃ j ∈ B.toFinset, rD ⁻¹' {j} := by ext σ; simp
    conv_lhs => rw [hB]
    refine measureReal_biUnion_finset (fun i _ j _ hij => ?_) fun i _ =>
      hmD (measurableSet_singleton i)
    exact Disjoint.preimage _ (Set.disjoint_singleton.mpr hij)
  have hsum : P.real (rV ⁻¹' A ∩ rD ⁻¹' B)
      = ∑ p ∈ A.toFinset ×ˢ B.toFinset, P.real (rV ⁻¹' {p.1} ∩ rD ⁻¹' {p.2}) := by
    have hAB : rV ⁻¹' A ∩ rD ⁻¹' B
        = ⋃ p ∈ A.toFinset ×ˢ B.toFinset, rV ⁻¹' {p.1} ∩ rD ⁻¹' {p.2} := by
      ext σ
      simp only [Set.mem_inter_iff, Set.mem_preimage, Finset.mem_product, Set.mem_toFinset,
        Set.mem_singleton_iff, Set.mem_iUnion, exists_prop, Prod.exists]
      exact ⟨fun hσ => ⟨_, _, hσ, rfl, rfl⟩, by rintro ⟨i, j, ⟨hi, hj⟩, rfl, rfl⟩; exact ⟨hi, hj⟩⟩
    conv_lhs => rw [hAB]
    refine measureReal_biUnion_finset (fun p _ q _ hpq => ?_) fun p _ =>
      (hmV (measurableSet_singleton _)).inter (hmD (measurableSet_singleton _))
    refine Set.disjoint_left.mpr fun σ h1 h2 => hpq (Prod.ext ?_ ?_)
    · exact h1.1.symm.trans h2.1
    · exact h1.2.symm.trans h2.2
  -- one atom
  have hatom : ∀ (i : V → Bool) (j : D → Bool), P.real (rV ⁻¹' {i} ∩ rD ⁻¹' {j})
      ≤ K * (P.real (rV ⁻¹' {i}) * P.real (rD ⁻¹' {j})) := by
    intro i j
    let τ : Site → Bool := fun x =>
      if hx : x ∈ V then i ⟨x, hx⟩ else if hx : x ∈ D then j ⟨x, hx⟩ else true
    have hτV : ∀ x (hx : x ∈ V), τ x = i ⟨x, hx⟩ := fun x hx => by simp only [τ, hx, dite_true]
    have hτD : ∀ x (hx : x ∈ D), τ x = j ⟨x, hx⟩ := fun x hx => by
      have hxV : x ∉ V := fun h => Finset.disjoint_left.mp hVD h hx
      simp only [τ, hx, hxV, dite_true, dite_false]
    have e1 : rV ⁻¹' {i} = {σ | ∀ x ∈ V, σ x = τ x} := by
      ext σ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hrV, funext_iff]
      exact ⟨fun h x hx => (h ⟨x, hx⟩).trans (hτV x hx).symm,
        fun h x => (h x x.2).trans (hτV x x.2)⟩
    have e2 : rD ⁻¹' {j} = {σ | ∀ x ∈ D, σ x = τ x} := by
      ext σ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hrD, funext_iff]
      exact ⟨fun h x hx => (h ⟨x, hx⟩).trans (hτD x hx).symm,
        fun h x => (h x x.2).trans (hτD x x.2)⟩
    have e3 : rV ⁻¹' {i} ∩ rD ⁻¹' {j} = {σ | ∀ x ∈ V ∪ D, σ x = τ x} := by
      rw [e1, e2]
      ext σ
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union, or_imp, forall_and]
    rw [e3, e1, e2]
    exact h τ
  rw [hsum, hsumV A, hsumD B, Finset.sum_mul_sum, ← Finset.sum_product', Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => hatom p.1 p.2

/-! ### Infinite volume -/

/-- **Mixing for events.**  In the state of the external field `g`, for a set `B` of diameter at most
`C₁ L` and any set `D` at distance at least `c₁ L` from `B`, the probability of the intersection of an
event on `B` and an event on `D` is at most `K` times the product of the probabilities.  The constant
`K` depends only on `c₁` and `C₁`. -/
theorem exists_state_event_bound {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    {a : ℕ → ℝ} (hodds : ConditionalOdds β a) {c₁ C₁ : ℝ} (hc : 0 < c₁) (hC : 0 < C₁) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (g : Site → ℝ) (B D : Set Site) (L : ℕ), 1 ≤ L →
      (∀ b ∈ B, ∀ b' ∈ B, dist b b' ≤ C₁ * L) → (∀ b ∈ B, ∀ d ∈ D, c₁ * L ≤ dist b d) →
      ∀ E F : Set (Site → Bool), MeasurableSet[cylinderEvents B] E →
        MeasurableSet[cylinderEvents D] F →
        (fieldState β g : Measure (Site → Bool)).real (E ∩ F)
          ≤ K * ((fieldState β g : Measure (Site → Bool)).real E
            * (fieldState β g : Measure (Site → Bool)).real F) := by
  classical
  obtain ⟨C, hodd⟩ := hodds.bounded_ratio c₁ C₁ hc hC
  refine ⟨Real.exp (max C 0), Real.one_le_exp (le_max_right _ _),
    fun g B D L hL hB hBD E F hE hF => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  set P := (fieldState β g : Measure (Site → Bool)) with hP
  -- the first set is finite
  have hfin : B.Finite := by
    rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
    · exact Set.finite_empty
    · refine (closedCube b₀ ⌈C₁ * L⌉₊).finite_toSet.subset fun b hb => ?_
      exact Finset.mem_coe.mpr (mem_closedCube.mpr ((hB b hb b₀ hb₀).trans (Nat.le_ceil _)))
  obtain ⟨V, rfl⟩ := hfin.exists_finset_coe
  have hK0 : 0 ≤ Real.exp (max C 0) * P.real E := by positivity
  have hfinD : ∀ D' : Finset Site, (D' : Set Site) ⊆ D → ∀ F,
      MeasurableSet[cylinderEvents (D' : Set Site)] F →
        0 * P.real F ≤ P.real (E ∩ F) ∧
          P.real (E ∩ F) ≤ Real.exp (max C 0) * P.real E * P.real F := by
    intro D' hD' F hF
    refine ⟨by rw [zero_mul]; exact measureReal_nonneg, ?_⟩
    have hdisj : Disjoint V D' := Finset.disjoint_left.mpr fun x hx hx' => by
      have := hBD x (Finset.mem_coe.mpr hx) x (hD' (Finset.mem_coe.mpr hx'))
      rw [dist_self] at this
      exact absurd this (not_le.mpr (mul_pos hc hL0))
    rw [mul_assoc]
    refine event_bound_of_assignments P hdisj (fun τ => ?_) hE hF
    obtain ⟨N, hN⟩ := exists_cube_superset (V ∪ D')
    refine le_of_tendsto_of_tendsto (tendsto_assignmentMass hβ hplus g (V ∪ D') τ)
      (((tendsto_assignmentMass hβ hplus g V τ).mul
        (tendsto_assignmentMass hβ hplus g D' τ)).const_mul _) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hVn : V ⊆ cube n := Finset.subset_union_left.trans (hN n hn)
    have hDn : D' ⊆ cube n := Finset.subset_union_right.trans (hN n hn)
    exact assignmentMass_box_le hVn hDn ((hodd (cube n) V D' g τ hVn hDn hdisj L hL
      (fun b hb b' hb' => hB b (Finset.mem_coe.mpr hb) b' (Finset.mem_coe.mpr hb'))
      fun b hb d hd => hBD b (Finset.mem_coe.mpr hb) d (hD' (Finset.mem_coe.mpr hd))).trans
        (le_max_left _ _))
  have hEm : MeasurableSet E := cylinderEvents_le_pi E hE
  have h1 := (cylinder_bound P D hEm le_rfl hK0 hfinD F hF).2
  rwa [mul_assoc] at h1

/-! ### Functions -/

/-- An inequality between measures on the events of a smaller `σ`-algebra gives the inequality between
the integrals of the functions that are measurable for it. -/
theorem lintegral_le_of_events {Ω : Type*} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0)
    {μ ν : Measure Ω} (h : ∀ E, MeasurableSet[m] E → μ E ≤ ν E) {F : Ω → ℝ≥0∞}
    (hF : Measurable[m] F) : ∫⁻ ω, F ω ∂μ ≤ ∫⁻ ω, F ω ∂ν := by
  rw [← lintegral_trim hm hF, ← lintegral_trim hm hF]
  refine lintegral_mono' (Measure.le_iff.mpr fun E hE => ?_) le_rfl
  rw [trim_measurableSet_eq hm hE, trim_measurableSet_eq hm hE]
  exact h E hE

/-- A product bound for the events of two `σ`-algebras gives the product bound for functions. -/
theorem lintegral_mul_le_of_events {Ω : Type*} {m₁ m₂ m0 : MeasurableSpace Ω} (h₁ : m₁ ≤ m0)
    (h₂ : m₂ ≤ m0) {P : Measure Ω} {K : ℝ≥0∞}
    (h : ∀ E F, MeasurableSet[m₁] E → MeasurableSet[m₂] F → P (E ∩ F) ≤ K * (P E * P F))
    {F G : Ω → ℝ≥0∞} (hF : Measurable[m₁] F) (hG : Measurable[m₂] G) :
    ∫⁻ ω, F ω * G ω ∂P ≤ K * ((∫⁻ ω, F ω ∂P) * ∫⁻ ω, G ω ∂P) := by
  have hF0 : Measurable F := hF.mono h₁ le_rfl
  have hG0 : Measurable G := hG.mono h₂ le_rfl
  -- an event of the first algebra and a function of the second one
  have hstep : ∀ E, MeasurableSet[m₁] E → ∫⁻ ω in E, G ω ∂P ≤ K * (∫⁻ ω, G ω ∂P) * P E := by
    intro E hE
    have h1 := lintegral_le_of_events (μ := P.restrict E) (ν := (K * P E) • P) h₂ (fun A hA => by
      rw [Measure.restrict_apply (h₂ A hA), Set.inter_comm, Measure.smul_apply, smul_eq_mul,
        mul_assoc]
      exact h E A hE hA) hG
    rw [lintegral_smul_measure, smul_eq_mul] at h1
    exact h1.trans (le_of_eq (by ring))
  have h2 := lintegral_le_of_events (μ := P.withDensity G) (ν := (K * ∫⁻ ω, G ω ∂P) • P) h₁
    (fun E hE => by
      rw [withDensity_apply _ (h₁ E hE), Measure.smul_apply, smul_eq_mul]
      exact hstep E hE) hF
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_withDensity_eq_lintegral_mul _ hG0 hF0] at h2
  calc ∫⁻ ω, F ω * G ω ∂P = ∫⁻ ω, (G * F) ω ∂P :=
        lintegral_congr fun ω => mul_comm _ _
    _ ≤ _ := h2
    _ = _ := by ring

/-- **Mixing for functions.**  For a set `B` of diameter at most `C₁ L` and any set `D` at distance at
least `c₁ L` from `B`, the mean of `F G` is at most `K` times the product of the means, for all
functions `F ≥ 0` of the spins in `B` and `G ≥ 0` of the spins in `D`.  The constant depends only on
`c₁` and `C₁`, not on the external field `g`. -/
theorem exists_state_mixing {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    {a : ℕ → ℝ} (hodds : ConditionalOdds β a) {c₁ C₁ : ℝ} (hc : 0 < c₁) (hC : 0 < C₁) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (g : Site → ℝ) (B D : Set Site) (L : ℕ), 1 ≤ L →
      (∀ b ∈ B, ∀ b' ∈ B, dist b b' ≤ C₁ * L) → (∀ b ∈ B, ∀ d ∈ D, c₁ * L ≤ dist b d) →
      ∀ F G : (Site → Bool) → ℝ≥0∞, Measurable[cylinderEvents B] F →
        Measurable[cylinderEvents D] G →
        ∫⁻ σ, F σ * G σ ∂(fieldState β g : Measure (Site → Bool))
          ≤ ENNReal.ofReal K * ((∫⁻ σ, F σ ∂(fieldState β g : Measure (Site → Bool)))
            * ∫⁻ σ, G σ ∂(fieldState β g : Measure (Site → Bool))) := by
  obtain ⟨K, hK1, hK⟩ := exists_state_event_bound hβ hplus hodds hc hC
  refine ⟨K, hK1, fun g B D L hL hB hBD F G hF hG => ?_⟩
  refine lintegral_mul_le_of_events cylinderEvents_le_pi cylinderEvents_le_pi
    (fun E A hE hA => ?_) hF hG
  have h1 := ENNReal.ofReal_le_ofReal (hK g B D L hL hB hBD E A hE hA)
  rwa [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal,
    ofReal_measureReal, ofReal_measureReal] at h1

/-- The product bound for the means of absolute values, from the bound for functions with values in
`[0, ∞]`. -/
theorem integral_abs_mul_le_of_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K : ℝ}
    (hK : 0 ≤ K) {F G : Ω → ℝ} (hF : Integrable F P) (hG : Integrable G P)
    (h : ∫⁻ ω, ‖F ω‖ₑ * ‖G ω‖ₑ ∂P
      ≤ ENNReal.ofReal K * ((∫⁻ ω, ‖F ω‖ₑ ∂P) * ∫⁻ ω, ‖G ω‖ₑ ∂P)) :
    Integrable (fun ω => F ω * G ω) P ∧
      ∫ ω, |F ω * G ω| ∂P ≤ K * ((∫ ω, |F ω| ∂P) * ∫ ω, |G ω| ∂P) := by
  have hmeas : AEStronglyMeasurable (fun ω => F ω * G ω) P := hF.1.mul hG.1
  have htop : ENNReal.ofReal K * ((∫⁻ ω, ‖F ω‖ₑ ∂P) * ∫⁻ ω, ‖G ω‖ₑ ∂P) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hF.2.ne hG.2.ne)
  simp only [← enorm_mul] at h
  refine ⟨⟨hmeas, h.trans_lt htop.lt_top⟩, ?_⟩
  have h1 := ENNReal.toReal_mono htop h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK,
    ← integral_norm_eq_lintegral_enorm hmeas, ← integral_norm_eq_lintegral_enorm hF.1,
    ← integral_norm_eq_lintegral_enorm hG.1] at h1
  simpa only [Real.norm_eq_abs] using h1

end IsingMag
