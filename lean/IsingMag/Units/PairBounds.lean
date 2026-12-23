-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.OriginFamily

/-!
# The bound of a bracket by a one-copy bound

If `A` has the bound `M` against functions of the far spins, then the mean of `H(σ, τ) (A(σ) - A(τ)) (G(σ) - G(τ))`,
`H` and `G` functions of the far spins and `|G| ≤ C₁`, is at most `4 C₁ M` times the norm of `H`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

/-- A continuous function of two copies that is, in each copy, a local function of the spins in `S`. -/
structure FarPair (S : Set Site) (H : (Fin 2 → Site → Bool) → ℝ) : Prop where
  cont : Continuous H
  loc_left : ∀ τ, IsLocal fun σ => H (twoConf σ τ)
  dep_left : ∀ τ, DependsOn (fun σ => H (twoConf σ τ)) S
  loc_right : ∀ σ, IsLocal fun τ => H (twoConf σ τ)
  dep_right : ∀ σ, DependsOn (fun τ => H (twoConf σ τ)) S

variable {S : Set Site} {H K : (Fin 2 → Site → Bool) → ℝ} {β : ℝ}

theorem IsLocal.comp_real₂ {F G : (Site → Bool) → ℝ} (hF : IsLocal F) (hG : IsLocal G) (φ : ℝ → ℝ → ℝ) :
    IsLocal fun σ => φ (F σ) (G σ) :=
  isLocal_family (F := ![F, G]) (fun j => by fin_cases j; exacts [hF, hG]) fun y => φ (y 0) (y 1)

theorem InRegion.exchange {U : Set Space} {Z : FieldPoly (Fin 2)} (hZ : InRegion U Z) : InRegion U (exchangeCopies Z) :=
  hZ.rename (Equiv.swap (0 : Fin 2) 1)

theorem pairAt_exchange (r : ℝ) (Z : FieldPoly (Fin 2)) (σ : Fin 2 → Site → Bool) :
    pairAt r (exchangeCopies Z) σ = pairAt r Z (exchangeConf σ) := by
  rw [pairAt, exchangeCopies, MvPolynomial.eval_rename, pairAt]
  congr 1
  congr 1
  funext y
  obtain ⟨i, f⟩ := y
  fin_cases i <;> rfl

theorem exchangeConf_twoConf (σ τ : Site → Bool) : exchangeConf (twoConf σ τ) = twoConf τ σ := rfl

theorem FarPair.exchange (h : FarPair S H) : FarPair S fun σ => H (exchangeConf σ) where
  cont := h.cont.comp continuous_exchangeConf
  loc_left := h.loc_right
  dep_left := h.dep_right
  loc_right := h.loc_left
  dep_right := h.dep_left

/-- A function of the values of two such functions. -/
theorem FarPair.comp₂ (h : FarPair S H) (k : FarPair S K) {φ : ℝ → ℝ → ℝ} (hφ : Continuous fun x : ℝ × ℝ => φ x.1 x.2) :
    FarPair S fun σ => φ (H σ) (K σ) where
  cont := hφ.comp (h.cont.prodMk k.cont)
  loc_left τ := (h.loc_left τ).comp_real₂ (k.loc_left τ) φ
  dep_left τ := fun σ σ' hσ => by
    change φ (H (twoConf σ τ)) (K (twoConf σ τ)) = φ (H (twoConf σ' τ)) (K (twoConf σ' τ))
    rw [show H (twoConf σ τ) = H (twoConf σ' τ) from h.dep_left τ hσ,
      show K (twoConf σ τ) = K (twoConf σ' τ) from k.dep_left τ hσ]
  loc_right τ := (h.loc_right τ).comp_real₂ (k.loc_right τ) φ
  dep_right τ := fun σ σ' hσ => by
    change φ (H (twoConf τ σ)) (K (twoConf τ σ)) = φ (H (twoConf τ σ')) (K (twoConf τ σ'))
    rw [show H (twoConf τ σ) = H (twoConf τ σ') from h.dep_right τ hσ,
      show K (twoConf τ σ) = K (twoConf τ σ') from k.dep_right τ hσ]

theorem dependsOn_mono {T S : Set Site} {F : (Site → Bool) → ℝ} (hF : DependsOn F T) (h : T ⊆ S) : DependsOn F S :=
  fun _ _ hσ => hF fun x hx => hσ x (h hx)

theorem farPair_diff {G : (Site → Bool) → ℝ} (hG : IsLocal G) (hS : DependsOn G S) :
    FarPair S fun σ => G (σ 0) - G (σ 1) where
  cont := continuous_diff hG.continuous
  loc_left τ := isLocal_sub' hG (isLocal_const (G τ))
  dep_left τ := fun σ σ' hσ => congrArg (· - G τ) (hS hσ)
  loc_right σ := isLocal_sub' (isLocal_const (G σ)) hG
  dep_right σ := fun τ τ' hτ => congrArg (G σ - ·) (hS hτ)

theorem farPair_pairAt {r : ℝ} (hr : 0 < r) {U : Set Space} {Z : FieldPoly (Fin 2)} (hZ : InRegion U Z)
    (hU : ∀ y : Site, scaled r y ∈ U → y ∈ S) : FarPair S (pairAt r Z) where
  cont := continuous_pairAt hr Z
  loc_left τ := (pairAt_section hr hZ τ).1
  dep_left τ := dependsOn_mono (pairAt_section hr hZ τ).2 hU
  loc_right σ := by
    have h1 := (pairAt_section hr (Z := exchangeCopies Z) (hZ.exchange) σ).1
    simpa only [pairAt_exchange, exchangeConf_twoConf] using h1
  dep_right σ := by
    have h1 := (pairAt_section hr (Z := exchangeCopies Z) (hZ.exchange) σ).2
    simp only [pairAt_exchange, exchangeConf_twoConf] at h1
    exact dependsOn_mono h1 hU

/-- One copy. -/
theorem abs_bracket_one_le {A G : (Site → Bool) → ℝ} (hA : Continuous A) (hG : IsLocal G) (hGS : DependsOn G S)
    {C₁ M N : ℝ} (hC : 0 < C₁) (hGC : ∀ σ, |G σ| ≤ C₁) (hM : 0 ≤ M) (hN : 0 < N)
    (hAM : ∀ F, IsLocal F → DependsOn F S → |couplingMean (coupling β) fun σ => A σ * F σ| ≤ M * couplingNorm (coupling β) F)
    (hH : FarPair S H) (hHN : ∫ σ, H σ ^ 2 ∂pairLaw β ≤ N ^ 2) :
    |∫ σ, A (σ 0) * (H σ * (G (σ 0) - G (σ 1))) ∂pairLaw β| ≤ M * (2 * C₁ * N) := by
  have h1 : FarPair S fun σ => H σ * (G (σ 0) - G (σ 1)) :=
    hH.comp₂ (farPair_diff hG hGS) (φ := fun x y => x * y) (by fun_prop)
  refine abs_pair_mean_le hA h1.cont hM (by positivity) (fun τ => hAM _ (h1.loc_left τ) (h1.dep_left τ)) ?_
  calc ∫ σ, (H σ * (G (σ 0) - G (σ 1))) ^ 2 ∂pairLaw β ≤ ∫ σ, (2 * C₁) ^ 2 * H σ ^ 2 ∂pairLaw β := by
        refine integral_mono (integrable_pairLaw (h1.cont.pow 2)) (integrable_pairLaw (continuous_const.mul (hH.cont.pow 2)))
          fun σ => ?_
        have h2 : |G (σ 0) - G (σ 1)| ≤ 2 * C₁ := (abs_sub _ _).trans (by linarith [hGC (σ 0), hGC (σ 1)])
        have h3 : (G (σ 0) - G (σ 1)) ^ 2 ≤ (2 * C₁) ^ 2 := sq_le_sq' (by linarith [(abs_le.mp h2).1]) (abs_le.mp h2).2
        calc (H σ * (G (σ 0) - G (σ 1))) ^ 2 = (G (σ 0) - G (σ 1)) ^ 2 * H σ ^ 2 := by ring
          _ ≤ (2 * C₁) ^ 2 * H σ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    _ = (2 * C₁) ^ 2 * ∫ σ, H σ ^ 2 ∂pairLaw β := integral_const_mul _ _
    _ ≤ (2 * C₁) ^ 2 * N ^ 2 := mul_le_mul_of_nonneg_left hHN (by positivity)
    _ = (2 * C₁ * N) ^ 2 := by ring

/-- The difference of both copies. -/
theorem abs_bracket_le {A G : (Site → Bool) → ℝ} (hA : Continuous A) (hG : IsLocal G) (hGS : DependsOn G S)
    {C₁ M N : ℝ} (hC : 0 < C₁) (hGC : ∀ σ, |G σ| ≤ C₁) (hM : 0 ≤ M) (hN : 0 < N)
    (hAM : ∀ F, IsLocal F → DependsOn F S → |couplingMean (coupling β) fun σ => A σ * F σ| ≤ M * couplingNorm (coupling β) F)
    (hH : FarPair S H) (hHN : ∫ σ, H σ ^ 2 ∂pairLaw β ≤ N ^ 2) :
    |∫ σ, H σ * ((A (σ 0) - A (σ 1)) * (G (σ 0) - G (σ 1))) ∂pairLaw β| ≤ 4 * C₁ * M * N := by
  have hH' : ∫ σ, H (exchangeConf σ) ^ 2 ∂pairLaw β ≤ N ^ 2 := by
    rwa [integral_exchange (F := fun σ => H σ ^ 2) (hH.cont.pow 2)]
  have h1 := abs_bracket_one_le hA hG hGS hC hGC hM hN hAM hH hHN
  have h2 := abs_bracket_one_le hA hG hGS hC hGC hM hN hAM hH.exchange hH'
  have hA0 : Continuous fun σ : Fin 2 → Site → Bool => A (σ 0) := hA.comp (continuous_apply 0)
  have hA1 : Continuous fun σ : Fin 2 → Site → Bool => A (σ 1) := hA.comp (continuous_apply 1)
  have hD := continuous_diff hG.continuous
  have h3 : ∫ σ, A (σ 1) * (H σ * (G (σ 0) - G (σ 1))) ∂pairLaw β
      = -∫ σ, A (σ 0) * (H (exchangeConf σ) * (G (σ 0) - G (σ 1))) ∂pairLaw β := by
    rw [← integral_exchange (F := fun σ => A (σ 1) * (H σ * (G (σ 0) - G (σ 1)))) (hA1.mul (hH.cont.mul hD)),
      ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    change A (σ 0) * (H (exchangeConf σ) * (G (σ 1) - G (σ 0))) = -(A (σ 0) * (H (exchangeConf σ) * (G (σ 0) - G (σ 1))))
    ring
  have h4 : ∫ σ, H σ * ((A (σ 0) - A (σ 1)) * (G (σ 0) - G (σ 1))) ∂pairLaw β
      = ∫ σ, A (σ 0) * (H σ * (G (σ 0) - G (σ 1))) ∂pairLaw β
        - ∫ σ, A (σ 1) * (H σ * (G (σ 0) - G (σ 1))) ∂pairLaw β := by
    refine (integral_congr_ae (Eventually.of_forall fun σ => ?_)).trans
      (pairLaw_integral_sub (F := fun σ => A (σ 0) * (H σ * (G (σ 0) - G (σ 1))))
        (K := fun σ => A (σ 1) * (H σ * (G (σ 0) - G (σ 1)))) (hA0.mul (hH.cont.mul hD)) (hA1.mul (hH.cont.mul hD)))
    ring
  rw [h4, h3, sub_neg_eq_add]
  refine (abs_add_le _ _).trans ?_
  linarith

end IsingMag
