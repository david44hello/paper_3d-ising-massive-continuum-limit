-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.ReturnPositive
public import IsingMag.Units.ResponseNorm
public import IsingMag.Units.ResponseLower
public import IsingMag.Star.StateWeight

/-!
# The response of near functions as a mean against one function of far spins

By the Markov property the response functional, divided by its norm at the radius `ρ`, is the mean against the
function `returnFunction β r ρ` of the spins just outside the cube of radius `40 ρ`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

/-- The outer neighbours of the cube of radius `40 ρ`. -/
def returnShell (ρ : ℕ) : Finset Site := outerShell (closedCube 0 (40 * ρ))

/-- The response of the events that the spins of the shell have given values, divided by the norm at `ρ` and by
the probability. -/
noncomputable def returnFunction (β : ℝ) (r ρ : ℕ) (τ : Site → Bool) : ℝ :=
  responseFunctional β r (agreeOn (returnShell ρ : Set Site) τ)
    / (responseNorm β r ρ * couplingMean (coupling β) (agreeOn (returnShell ρ : Set Site) τ))

theorem mem_returnShell {ρ : ℕ} {y : Site} (hy : y ∈ returnShell ρ) :
    40 * (ρ : ℝ) ≤ ‖y‖ ∧ ‖y‖ ≤ 40 * (ρ : ℝ) + 1 := by
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨x, hx, hxy⟩ := Finset.mem_biUnion.mp h1
  rw [mem_closedCube, dist_zero_right] at h2 hx
  push_cast at h2 hx
  have h3 := norm_scaled_sub_of_adjacent (mem_neighbours.mp hxy)
  have h4 := dist_le_norm_scaled x y
  rw [h3, dist_eq_norm] at h4
  have h5 := norm_sub_norm_le y x
  exact ⟨(not_le.mp h2).le, by linarith⟩

theorem returnShell_subset {ρ : ℕ} (hρ : 1 ≤ ρ) : (returnShell ρ : Set Site) ⊆ (closedCube 0 (64 * ρ) : Set Site) := by
  intro y hy
  rw [Finset.mem_coe, mem_closedCube, dist_zero_right]
  have h1 := (mem_returnShell (Finset.mem_coe.mp hy)).2
  have h2 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  push_cast
  linarith

theorem dependsOn_returnFunction (β : ℝ) (r ρ : ℕ) : DependsOn (returnFunction β r ρ) (returnShell ρ : Set Site) :=
  fun τ τ' h => by rw [returnFunction, returnFunction, agreeOn_congr h]

theorem isLocal_returnFunction (β : ℝ) (r ρ : ℕ) : IsLocal (returnFunction β r ρ) :=
  isLocal_of_dependsOn (dependsOn_returnFunction β r ρ)

section Setup

variable {β C Cp C₁ : ℝ} {r ρ : ℕ}

theorem ResponseSetup.coupled (h : ResponseSetup β C Cp r) : IsCoupling 0 criticalCoupling (coupling β) :=
  isCoupling_coupling h.nonneg h.le

theorem abs_returnFunction_le (h : ResponseSetup β C Cp r) (hρ : 1 ≤ ρ) (hr : 256 * ρ ≤ r)
    (hn : 0 < responseNorm β r ρ) (hnn : responseNorm β r (64 * ρ) ≤ C₁ * responseNorm β r ρ) (τ : Site → Bool) :
    |returnFunction β r ρ τ| ≤ C₁ := by
  have h1 := couplingMean_agreeOn_pos h.coupled (returnShell ρ) τ
  have h2 : DependsOn (agreeOn (returnShell ρ : Set Site) τ) (closedCube 0 (64 * ρ) : Set Site) :=
    dependsOn_mono (fun σ σ' hσ => by
      by_cases h3 : ∀ x ∈ (returnShell ρ : Set Site), σ x = τ x
      · rw [agreeOn_of_agree h3, agreeOn_of_agree fun x hx => (hσ x hx).symm.trans (h3 x hx)]
      · rw [agreeOn, if_neg h3, agreeOn, if_neg fun h4 => h3 fun x hx => (hσ x hx).trans (h4 x hx)])
      (returnShell_subset hρ)
  have h3 := unit71_functional_le_norm h (by omega : 4 * (64 * ρ) ≤ r) h2
  simp only [abs_of_nonneg (agreeOn_nonneg _ _ _)] at h3
  rw [returnFunction, abs_div, abs_of_pos (mul_pos hn h1), div_le_iff₀ (mul_pos hn h1)]
  calc _ ≤ responseNorm β r (64 * ρ) * couplingMean (coupling β) (agreeOn (returnShell ρ : Set Site) τ) := h3
    _ ≤ C₁ * responseNorm β r ρ * couplingMean (coupling β) (agreeOn (returnShell ρ : Set Site) τ) := by gcongr
    _ = _ := by ring

/-- The response sees only the prediction from the shell. -/
theorem responseFunctional_predict (h : ResponseSetup β C Cp r) (hr : 256 * ρ ≤ r) {F : (Site → Bool) → ℝ}
    (hF : DependsOn F (closedCube 0 (40 * ρ) : Set Site)) :
    responseFunctional β r F = responseFunctional β r (predict (coupling β) (returnShell ρ) F) := by
  rw [responseFunctional, responseFunctional]
  refine tsum_congr fun p => ?_
  split_ifs with hp
  · rfl
  · push Not at hp
    have hsub : ∀ y : Site, y ∉ closedCube 0 (8 * r) → y ∉ closedCube 0 (40 * ρ) := fun y hy hy' => hy (by
      rw [mem_closedCube] at hy' ⊢
      refine hy'.trans ?_
      exact_mod_cast (by omega : 40 * ρ ≤ 8 * r))
    have hb : DependsOn (bondSpin p.1 p.2) ((closedCube 0 (40 * ρ) : Set Site)ᶜ) :=
      dependsOn_mono (dependsOn_bondSpin p.1 p.2) fun y hy => by
        rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact fun h1 => hsub _ hp.1 (Finset.mem_coe.mp h1)
        · exact fun h1 => hsub _ hp.2 (Finset.mem_coe.mp h1)
    rw [pairCovariance, pairCovariance, couplingMean_mul_eq h.coupled (encloses_outerShell (closedCube 0 (40 * ρ)))
      (dependsOn_mono hF (by rw [Finset.coe_union]; exact subset_union_left)) (isLocal_bondSpin _ _) hb,
      ← couplingMean_predict h.coupled (outerShell (closedCube 0 (40 * ρ))) (isLocal_of_dependsOn hF)]
    rfl

/-- **The response as a mean.** -/
theorem returnFunction_mean (h : ResponseSetup β C Cp r) (hρ : 1 ≤ ρ) (hr : 256 * ρ ≤ r) {F : (Site → Bool) → ℝ}
    (hF : DependsOn F (closedCube 0 (40 * ρ) : Set Site)) :
    (couplingMean (coupling β) fun σ => F σ * returnFunction β r ρ σ)
      = responseFunctional β r F / responseNorm β r ρ := by
  set S := returnShell ρ with hS
  have hFl : IsLocal F := isLocal_of_dependsOn hF
  have hg := dependsOn_returnFunction β r ρ
  have h1 : predict (coupling β) S F
      = fun σ => ∑ τ : S → Bool, predict (coupling β) S F (extend S τ) * agreeOn (S : Set Site) (extend S τ) σ :=
    funext fun σ => (sum_agreeOn_extend S _ (dependsOn_predict _ S F) σ).symm
  have hdep : ∀ τ : Site → Bool, DependsOn (agreeOn (S : Set Site) τ) (closedCube 0 (64 * ρ) : Set Site) := fun τ =>
    dependsOn_mono (fun σ σ' hσ => by
      by_cases h3 : ∀ x ∈ (S : Set Site), σ x = τ x
      · rw [agreeOn_of_agree h3, agreeOn_of_agree fun x hx => (hσ x hx).symm.trans (h3 x hx)]
      · rw [agreeOn, if_neg h3, agreeOn, if_neg fun h4 => h3 fun x hx => (hσ x hx).trans (h4 x hx)])
      (returnShell_subset hρ)
  have h2 : responseFunctional β r F
      = ∑ τ : S → Bool, predict (coupling β) S F (extend S τ) * responseFunctional β r (agreeOn (S : Set Site) (extend S τ)) := by
    refine (responseFunctional_predict h hr hF).trans ((congrArg _ h1).trans ?_)
    refine (unit71_functional_sum h (by omega : 4 * (64 * ρ) ≤ r) Finset.univ
      (f := fun τ σ => predict (coupling β) S F (extend S τ) * agreeOn (S : Set Site) (extend S τ) σ)
      fun τ _ σ σ' hσ => ?_).trans ?_
    · beta_reduce
      rw [hdep (extend S τ) hσ]
    · exact Finset.sum_congr rfl fun τ _ => unit71_functional_smul _ _ _ _
  rw [couplingMean_eq_sum _ S (hFl.mul' (isLocal_returnFunction β r ρ)), h2, Finset.sum_div]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h3 : (fun σ => agreeOn (S : Set Site) (extend S τ) σ * (F σ * returnFunction β r ρ σ))
      = fun σ => returnFunction β r ρ (extend S τ) * (agreeOn (S : Set Site) (extend S τ) σ * F σ) := funext fun σ => by
    have h4 := agreeOn_mul_of_dependsOn hg (extend S τ) σ
    calc agreeOn (S : Set Site) (extend S τ) σ * (F σ * returnFunction β r ρ σ)
        = (agreeOn (S : Set Site) (extend S τ) σ * returnFunction β r ρ σ) * F σ := by ring
      _ = (agreeOn (S : Set Site) (extend S τ) σ * returnFunction β r ρ (extend S τ)) * F σ := by rw [h4]
      _ = _ := by ring
  rw [h3, couplingMean_const_mul, predict_eq, returnFunction, ← hS]
  have h5 := (couplingMean_agreeOn_pos h.coupled S (extend S τ)).ne'
  by_cases hn : responseNorm β r ρ = 0
  · rw [hn, zero_mul, div_zero, div_zero, zero_mul]
  · field_simp

/-- The function has mean zero. -/
theorem returnFunction_mean_zero (h : ResponseSetup β C Cp r) (hρ : 1 ≤ ρ) (hr : 256 * ρ ≤ r) :
    couplingMean (coupling β) (returnFunction β r ρ) = 0 := by
  have h1 := returnFunction_mean h hρ hr (F := fun _ => 1) fun _ _ _ => rfl
  simp only [one_mul] at h1
  have h2 : responseFunctional β r (fun _ => 1) = 0 := by
    rw [responseFunctional]
    refine (tsum_congr fun p => ?_).trans tsum_zero
    split_ifs
    · rfl
    · rw [pairCovariance, couplingMean_const]
      simp only [one_mul, sub_self]
  rw [h2, zero_div] at h1
  exact h1

theorem responseFunctional_flip (h : ResponseSetup β C Cp r) {F : (Site → Bool) → ℝ} (hF : IsLocal F) :
    responseFunctional β r (fun σ => F fun x => !σ x) = responseFunctional β r F := by
  rw [responseFunctional, responseFunctional]
  refine tsum_congr fun p => ?_
  split_ifs
  · rfl
  · rw [pairCovariance, pairCovariance, couplingMean_flip h.coupled hF,
      ← couplingMean_flip h.coupled (hF.mul' (isLocal_bondSpin p.1 p.2))]
    congr 2
    funext σ
    simp only [bondSpin, spin_not, neg_mul_neg]

/-- The function is even. -/
theorem returnFunction_even (h : ResponseSetup β C Cp r) (τ : Site → Bool) :
    returnFunction β r ρ (fun x => !τ x) = returnFunction β r ρ τ := by
  have h1 : agreeOn (returnShell ρ : Set Site) (fun x => !τ x)
      = fun σ => agreeOn (returnShell ρ : Set Site) τ fun x => !σ x := funext fun σ => by
    have h2 : (∀ x ∈ (returnShell ρ : Set Site), σ x = !τ x) ↔ ∀ x ∈ (returnShell ρ : Set Site), (!σ x) = τ x :=
      forall₂_congr fun x _ => by cases σ x <;> cases τ x <;> simp
    by_cases h3 : ∀ x ∈ (returnShell ρ : Set Site), (!σ x) = τ x
    · rw [agreeOn, if_pos (h2.mpr h3), agreeOn, if_pos h3]
    · rw [agreeOn, if_neg fun h4 => h3 (h2.mp h4), agreeOn, if_neg h3]
  have hl := isLocal_agreeOn (returnShell ρ) τ
  rw [returnFunction, h1, responseFunctional_flip h hl, couplingMean_flip h.coupled hl, returnFunction]

theorem dependsOn_bond_cube (hρ : 1 ≤ ρ) {x x' : Site} (hx : Adjacent x x') (hxρ : ‖x‖ ≤ 4 * (ρ : ℝ)) :
    DependsOn (bondSpin x x') (closedCube 0 (40 * ρ) : Set Site) := by
  refine dependsOn_mono (dependsOn_bondSpin x x') fun y hy => ?_
  have h2 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h3 := dist_le_norm_scaled x x'
  rw [norm_scaled_sub_of_adjacent hx, dist_eq_norm] at h3
  have h4 := norm_sub_norm_le x' x
  rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy
  rw [Finset.mem_coe, mem_closedCube, dist_zero_right]
  push_cast
  rcases hy with rfl | rfl <;> linarith

/-- The means of the bonds. -/
theorem returnFunction_bond {Δ : ℝ} (hin : CriticalInputs Δ) (h : ResponseSetup β C Cp r) (hρ : 1 ≤ ρ)
    (hr : 256 * ρ ≤ r) (hn : 0 < responseNorm β r ρ) {κ : ℝ}
    (hκ : pairResponse β (axisPoint 1) ≤ κ * responseNorm β r ρ) {x x' : Site} (hx : Adjacent x x')
    (hxρ : ‖x‖ ≤ 4 * (ρ : ℝ)) : (couplingMean (coupling β) fun σ => bondSpin x x' σ * returnFunction β r ρ σ) ≤ κ := by
  rw [returnFunction_mean h hρ hr (dependsOn_bond_cube hρ hx hxρ), div_le_iff₀ hn]
  refine ((unit71_functional_pair_le h.nonneg h.summable r x x').2).trans ?_
  rwa [pairResponse_adjacent hin h.nonneg h.le hx]

/-! ### Overlaps -/

theorem spinOverlap_exchange (σ : Fin 2 → Site → Bool) : spinOverlap (exchangeConf σ) = spinOverlap σ :=
  funext fun _ => Bool.beq_comm

/-- The mean over the second copy. -/
noncomputable def overlapMean (β : ℝ) (f A : (Site → Bool) → ℝ) (σ : Site → Bool) : ℝ :=
  couplingMean (coupling β) fun τ => f (spinOverlap (twoConf σ τ)) * (A σ - A τ)

/-- The bracket of a function of the products of the spins as a mean of one copy. -/
theorem integral_overlap_eq {f A G : (Site → Bool) → ℝ} (hf : Continuous f) (hA : Continuous A) (hG : Continuous G) :
    ∫ σ, f (spinOverlap σ) * ((A (σ 0) - A (σ 1)) * (G (σ 0) - G (σ 1))) ∂pairLaw β
      = 2 * couplingMean (coupling β) fun σ => overlapMean β f A σ * G σ := by
  have h0 : Continuous fun σ : Fin 2 → Site → Bool => σ 0 := continuous_apply 0
  have hfo := hf.comp continuous_spinOverlap
  have hc : Continuous fun σ : Fin 2 → Site → Bool => f (spinOverlap σ) * (A (σ 0) - A (σ 1)) * G (σ 0) :=
    (hfo.mul (continuous_diff hA)).mul (hG.comp h0)
  have h1 := integral_exchange (β := β) hc
  have h2 : ∫ σ, f (spinOverlap σ) * (A (σ 0) - A (σ 1)) * G (σ 0) ∂pairLaw β
      = couplingMean (coupling β) fun σ => overlapMean β f A σ * G σ := by
    rw [integral_pairLaw hc]
    refine congrArg _ (funext fun σ => ?_)
    exact integral_mul_const (G σ) _
  have h3 := pairLaw_integral_add (β := β) hc (hc.comp continuous_exchangeConf)
  rw [← h2, two_mul]
  nth_rewrite 2 [← h1]
  refine Eq.trans ?_ h3
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  change _ = f (spinOverlap σ) * (A (σ 0) - A (σ 1)) * G (σ 0)
    + f (spinOverlap (exchangeConf σ)) * (A (σ 1) - A (σ 0)) * G (σ 1)
  rw [spinOverlap_exchange]
  ring

/-- The brackets of the bonds near the origin are nonnegative. -/
theorem returnFunction_overlap {Δ : ℝ} (hin : CriticalInputs Δ) (h : ResponseSetup β C Cp r) (hρ : 1 ≤ ρ)
    (hr : 256 * ρ ≤ r) {x x' : Site} (hx : Adjacent x x') (hxρ : ‖x‖ ≤ 4 * (ρ : ℝ)) {f : (Site → Bool) → ℝ}
    (hf0 : ∀ ω, 0 ≤ f ω) (hf : DependsOn f {y : Site | ‖y‖ ≤ 12 * (ρ : ℝ)}) :
    0 ≤ ∫ σ, f (spinOverlap σ) * ((bondSpin x x' (σ 0) - bondSpin x x' (σ 1))
      * (returnFunction β r ρ (σ 0) - returnFunction β r ρ (σ 1))) ∂pairLaw β := by
  have hsub : {y : Site | ‖y‖ ≤ 12 * (ρ : ℝ)} ⊆ (closedCube 0 (40 * ρ) : Set Site) := fun y hy => by
    rw [Finset.mem_coe, mem_closedCube, dist_zero_right]
    have h1 : ‖y‖ ≤ 12 * (ρ : ℝ) := hy
    have h2 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
    push_cast
    linarith
  have hfl : IsLocal f := isLocal_of_dependsOn (dependsOn_mono hf hsub)
  have hAd := dependsOn_bond_cube hρ hx hxρ
  have hA := (isLocal_bondSpin x x').continuous
  set k := overlapMean β f (bondSpin x x') with hk
  have hkd : DependsOn k (closedCube 0 (40 * ρ) : Set Site) := fun σ σ' hσ => by
    change couplingMean (coupling β) _ = couplingMean (coupling β) _
    refine congrArg _ (funext fun τ => ?_)
    have h1 : f (spinOverlap (twoConf σ τ)) = f (spinOverlap (twoConf σ' τ)) :=
      hf fun y hy => congrArg (· == τ y) (hσ y (hsub hy))
    rw [h1, show bondSpin x x' σ = bondSpin x x' σ' from hAd hσ]
  have hk0 : couplingMean (coupling β) k = 0 := by
    have h1 := integral_overlap_eq (β := β) hfl.continuous hA (G := fun _ => 1) continuous_const
    simp only [sub_self, mul_zero, integral_zero, mul_one] at h1
    have h2 : couplingMean (coupling β) (fun σ => overlapMean β f (bondSpin x x') σ) = 0 := by linarith
    exact h2
  rw [integral_overlap_eq hfl.continuous hA (isLocal_returnFunction β r ρ).continuous, returnFunction_mean h hρ hr hkd]
  refine mul_nonneg two_pos.le (div_nonneg (tsum_nonneg fun p => ?_) (unit71_norm_nonneg β r ρ))
  split_ifs
  · exact le_rfl
  · rw [pairCovariance, hk0, zero_mul, sub_zero]
    have h1 := integral_overlap_nonneg hin h.nonneg h.le x x' p.1 p.2 hf0 hfl.continuous
    rw [integral_overlap_eq hfl.continuous hA (isLocal_bondSpin _ _).continuous] at h1
    linarith

/-- A function near the origin with a large mean. -/
theorem returnFunction_witness (h : ResponseSetup β C Cp r) (hρ : 1 ≤ ρ) (hr : 256 * ρ ≤ r)
    (hn : 0 < responseNorm β r ρ) : ∃ F : (Site → Bool) → ℝ, DependsOn F (closedCube 0 ρ : Set Site) ∧
      (couplingMean (coupling β) fun σ => |F σ|) ≤ 1 ∧
        1 / 2 ≤ couplingMean (coupling β) fun σ => F σ * returnFunction β r ρ σ := by
  obtain ⟨F, hF, h1, h2⟩ := unit71_exists_norm_half hn
  refine ⟨F, hF, h1, ?_⟩
  rw [returnFunction_mean h hρ hr (dependsOn_mono hF fun y hy => ?_), le_div_iff₀ hn]
  · linarith
  · rw [Finset.mem_coe, mem_closedCube] at hy ⊢
    refine hy.trans ?_
    exact_mod_cast (by omega : ρ ≤ 40 * ρ)

end Setup

end IsingMag
