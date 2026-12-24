-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.CouplingState
public import IsingMag.Lattice.Reveal
public import IsingMag.Lattice.ShellBound

/-!
# Conditional means on finite sets and the Markov property

`predict J S F` is the conditional mean of `F` given the spins in the finite set `S`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {J J' : Site → Site → ℝ} {I S S' : Finset Site} {f g : (Site → Bool) → ℝ}

/-! ### Means of local functions -/

theorem IsLocal.add' {F G : (Site → Bool) → ℝ} (hF : IsLocal F) (hG : IsLocal G) :
    IsLocal fun σ => F σ + G σ := by
  obtain ⟨m, hm⟩ := hF
  obtain ⟨n, hn⟩ := hG
  refine ⟨max m n, fun σ τ h => ?_⟩
  change F σ + G σ = F τ + G τ
  rw [hm fun x hx => h x (cube_mono (le_max_left m n) (Finset.mem_coe.mp hx)),
    hn fun x hx => h x (cube_mono (le_max_right m n) (Finset.mem_coe.mp hx))]

theorem IsLocal.mul' {F G : (Site → Bool) → ℝ} (hF : IsLocal F) (hG : IsLocal G) :
    IsLocal fun σ => F σ * G σ := by
  obtain ⟨m, hm⟩ := hF
  obtain ⟨n, hn⟩ := hG
  refine ⟨max m n, fun σ τ h => ?_⟩
  change F σ * G σ = F τ * G τ
  rw [hm fun x hx => h x (cube_mono (le_max_left m n) (Finset.mem_coe.mp hx)),
    hn fun x hx => h x (cube_mono (le_max_right m n) (Finset.mem_coe.mp hx))]

theorem isLocal_const (c : ℝ) : IsLocal fun _ : Site → Bool => c := ⟨0, fun _ _ _ => rfl⟩

theorem couplingMean_const (J : Site → Site → ℝ) (c : ℝ) : (couplingMean J fun _ => c) = c := by
  simp [couplingMean]

theorem couplingMean_add (J : Site → Site → ℝ) (hf : IsLocal f) (hg : IsLocal g) :
    (couplingMean J fun σ => f σ + g σ) = couplingMean J f + couplingMean J g :=
  integral_add (hf.integrable _) (hg.integrable _)

theorem couplingMean_sub (J : Site → Site → ℝ) (hf : IsLocal f) (hg : IsLocal g) :
    (couplingMean J fun σ => f σ - g σ) = couplingMean J f - couplingMean J g :=
  integral_sub (hf.integrable _) (hg.integrable _)

theorem couplingMean_mono (J : Site → Site → ℝ) (hf : IsLocal f) (hg : IsLocal g)
    (h : ∀ σ, f σ ≤ g σ) : couplingMean J f ≤ couplingMean J g :=
  integral_mono (hf.integrable _) (hg.integrable _) h

theorem couplingMean_nonneg (J : Site → Site → ℝ) (h : ∀ σ, 0 ≤ f σ) : 0 ≤ couplingMean J f :=
  integral_nonneg h

theorem abs_couplingMean_le (J : Site → Site → ℝ) (f : (Site → Bool) → ℝ) :
    |couplingMean J f| ≤ couplingMean J fun σ => |f σ| :=
  abs_integral_le_integral_abs

theorem couplingMean_agreeOn_pos (hJ : IsCoupling 0 criticalCoupling J) (S : Finset Site)
    (τ : Site → Bool) : 0 < couplingMean J (agreeOn (S : Set Site) τ) := by
  obtain ⟨κ, hκ, -, h⟩ := exists_pow_le_couplingMean_agreeOn
  exact (pow_pos hκ _).trans_le (h J hJ S τ)

theorem predict_eq (J : Site → Site → ℝ) (S : Finset Site) (f : (Site → Bool) → ℝ)
    (τ : Site → Bool) : predict J S f τ
      = (couplingMean J fun σ => agreeOn (S : Set Site) τ σ * f σ)
        / couplingMean J (agreeOn (S : Set Site) τ) := rfl

theorem agreeOn_congr {T : Set Site} {τ τ' : Site → Bool} (h : ∀ x ∈ T, τ x = τ' x) :
    agreeOn T τ = agreeOn T τ' := by
  funext σ
  by_cases hs : ∀ x ∈ T, σ x = τ x
  · rw [agreeOn_of_agree hs, agreeOn_of_agree fun x hx => (hs x hx).trans (h x hx)]
  · rw [agreeOn_of_not hs, agreeOn_of_not fun hh => hs fun x hx => (hh x hx).trans (h x hx).symm]

/-- On the event `σ = τ` on `S`, a function of the spins in `S` has the value at `τ`. -/
theorem agreeOn_mul_of_dependsOn {T : Set Site} (hg : DependsOn g T) (τ σ : Site → Bool) :
    agreeOn T τ σ * g σ = agreeOn T τ σ * g τ := by
  by_cases hs : ∀ x ∈ T, σ x = τ x
  · rw [hg hs]
  · rw [agreeOn_of_not hs, zero_mul, zero_mul]

theorem dependsOn_predict (J : Site → Site → ℝ) (S : Finset Site) (f : (Site → Bool) → ℝ) :
    DependsOn (predict J S f) (S : Set Site) := by
  intro τ τ' h
  rw [predict_eq, predict_eq, agreeOn_congr h]

theorem isLocal_predict (J : Site → Site → ℝ) (S : Finset Site) (f : (Site → Bool) → ℝ) :
    IsLocal (predict J S f) := isLocal_of_dependsOn (dependsOn_predict J S f)

theorem predict_add (J : Site → Site → ℝ) (S : Finset Site) (hf : IsLocal f) (hg : IsLocal g)
    (τ : Site → Bool) :
    predict J S (fun σ => f σ + g σ) τ = predict J S f τ + predict J S g τ := by
  simp only [predict_eq, mul_add]
  rw [couplingMean_add J ((isLocal_agreeOn S τ).mul' hf) ((isLocal_agreeOn S τ).mul' hg), add_div]

theorem predict_const_mul (J : Site → Site → ℝ) (S : Finset Site) (c : ℝ) (f : (Site → Bool) → ℝ)
    (τ : Site → Bool) : predict J S (fun σ => c * f σ) τ = c * predict J S f τ := by
  simp only [predict_eq, mul_left_comm _ c]
  rw [couplingMean_const_mul, mul_div_assoc]

/-- A function of the spins in `S` is its own conditional mean. -/
theorem predict_of_dependsOn (hJ : IsCoupling 0 criticalCoupling J) (hf : DependsOn f (S : Set Site)) :
    predict J S f = f := by
  funext τ
  rw [predict_eq]
  have h : (fun σ => agreeOn (S : Set Site) τ σ * f σ)
      = fun σ => f τ * agreeOn (S : Set Site) τ σ := funext fun σ => by
    rw [agreeOn_mul_of_dependsOn hf, mul_comm]
  rw [h, couplingMean_const_mul, mul_div_assoc, div_self (couplingMean_agreeOn_pos hJ S τ).ne', mul_one]

theorem abs_predict_le (hJ : IsCoupling 0 criticalCoupling J) (S : Finset Site) (hf : IsLocal f)
    {M : ℝ} (hM : ∀ σ, |f σ| ≤ M) (τ : Site → Bool) : |predict J S f τ| ≤ M := by
  have hpos := couplingMean_agreeOn_pos hJ S τ
  rw [predict_eq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, ← couplingMean_const_mul]
  refine (abs_couplingMean_le J _).trans (couplingMean_mono J ?_ ((isLocal_agreeOn S τ).const_mul' M)
    fun σ => ?_)
  · obtain ⟨m, hm⟩ := (isLocal_agreeOn S τ).mul' hf
    exact ⟨m, fun σ σ' h => congrArg abs (hm h)⟩
  · rw [abs_mul, abs_of_nonneg (agreeOn_nonneg _ _ _), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM σ) (agreeOn_nonneg _ _ _)

/-- The mean as a sum over the assignments of `S`. -/
theorem couplingMean_eq_sum (J : Site → Site → ℝ) (S : Finset Site) (hf : IsLocal f) :
    couplingMean J f
      = ∑ τ : S → Bool, couplingMean J fun σ => agreeOn (S : Set Site) (extend S τ) σ * f σ := by
  rw [← couplingMean_sum J Finset.univ (fun τ σ => agreeOn (S : Set Site) (extend S τ) σ * f σ)
    fun τ _ => (isLocal_agreeOn S _).mul' hf]
  congr 1
  funext σ
  have h := sum_agreeOn_extend S (fun _ => 1) (fun _ _ _ => rfl) σ
  simp only [one_mul] at h
  rw [← Finset.sum_mul, h, one_mul]

theorem couplingMean_predict_mul (hJ : IsCoupling 0 criticalCoupling J) (hf : IsLocal f)
    (hg : DependsOn g (S : Set Site)) :
    (couplingMean J fun σ => predict J S f σ * g σ) = couplingMean J fun σ => f σ * g σ := by
  have hgl : IsLocal g := isLocal_of_dependsOn hg
  rw [couplingMean_eq_sum J S ((isLocal_predict J S f).mul' hgl), couplingMean_eq_sum J S (hf.mul' hgl)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  set ρ := extend S τ with hρ
  have h1 : (fun σ => agreeOn (S : Set Site) ρ σ * (predict J S f σ * g σ))
      = fun σ => (predict J S f ρ * g ρ) * agreeOn (S : Set Site) ρ σ := funext fun σ => by
    rw [← mul_assoc, agreeOn_mul_of_dependsOn (dependsOn_predict J S f), mul_right_comm,
      agreeOn_mul_of_dependsOn hg]
    ring
  have h2 : (fun σ => agreeOn (S : Set Site) ρ σ * (f σ * g σ))
      = fun σ => g ρ * (agreeOn (S : Set Site) ρ σ * f σ) := funext fun σ => by
    have h3 := agreeOn_mul_of_dependsOn hg ρ σ
    linear_combination (f σ) * h3
  rw [h1, h2, couplingMean_const_mul, couplingMean_const_mul, predict_eq]
  field_simp [(couplingMean_agreeOn_pos hJ S ρ).ne']

theorem couplingMean_predict (hJ : IsCoupling 0 criticalCoupling J) (S : Finset Site) (hf : IsLocal f) :
    couplingMean J (predict J S f) = couplingMean J f := by
  have h := couplingMean_predict_mul hJ (S := S) hf (g := fun _ => 1) fun _ _ _ => rfl
  simpa only [mul_one] using h

theorem couplingNorm_sq (J : Site → Site → ℝ) (f : (Site → Bool) → ℝ) :
    couplingNorm J f ^ 2 = couplingMean J fun σ => f σ ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem couplingNorm_nonneg (J : Site → Site → ℝ) (f : (Site → Bool) → ℝ) : 0 ≤ couplingNorm J f :=
  Real.sqrt_nonneg _

theorem couplingNorm_predict_sq (hJ : IsCoupling 0 criticalCoupling J) (S : Finset Site)
    (hf : IsLocal f) :
    couplingNorm J (predict J S f) ^ 2 = couplingMean J fun σ => f σ * predict J S f σ := by
  rw [couplingNorm_sq, ← couplingMean_predict_mul hJ hf (dependsOn_predict J S f)]
  simp only [sq]

theorem isLocal_sq (hf : IsLocal f) : IsLocal fun σ => f σ ^ 2 := by
  simpa only [sq] using hf.mul' hf

/-- The inequality of Cauchy and Schwarz. -/
theorem abs_couplingMean_mul_le (J : Site → Site → ℝ) (hf : IsLocal f) (hg : IsLocal g) :
    |couplingMean J fun σ => f σ * g σ| ≤ couplingNorm J f * couplingNorm J g := by
  have key : ∀ t : ℝ, 0 ≤ (couplingMean J fun σ => f σ ^ 2) * (t * t)
      + (2 * couplingMean J fun σ => f σ * g σ) * t + couplingMean J fun σ => g σ ^ 2 := by
    intro t
    have h0 : 0 ≤ couplingMean J fun σ => (t * f σ + g σ) ^ 2 :=
      couplingMean_nonneg J fun _ => sq_nonneg _
    have h1 : (fun σ => (t * f σ + g σ) ^ 2)
        = fun σ => (t * t) * f σ ^ 2 + ((2 * t) * (f σ * g σ) + g σ ^ 2) := funext fun σ => by ring
    rw [h1, couplingMean_add J ((isLocal_sq hf).const_mul' _)
      (((hf.mul' hg).const_mul' _).add' (isLocal_sq hg)),
      couplingMean_add J ((hf.mul' hg).const_mul' _) (isLocal_sq hg), couplingMean_const_mul,
      couplingMean_const_mul] at h0
    linarith
  have hd := discrim_le_zero key
  rw [discrim, ← couplingNorm_sq, ← couplingNorm_sq] at hd
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (couplingNorm_nonneg _ _) (couplingNorm_nonneg _ _))
  nlinarith

theorem couplingNorm_predict_le (hJ : IsCoupling 0 criticalCoupling J) (S : Finset Site)
    (hf : IsLocal f) : couplingNorm J (predict J S f) ≤ couplingNorm J f := by
  have h1 := couplingNorm_predict_sq hJ S hf
  have h2 := (le_abs_self _).trans (abs_couplingMean_mul_le J hf (isLocal_predict J S f))
  rw [← h1, sq] at h2
  rcases (couplingNorm_nonneg J (predict J S f)).eq_or_lt with h | h
  · rw [← h]; exact couplingNorm_nonneg _ _
  · exact le_of_mul_le_mul_right h2 h

theorem predict_flip (hJ : IsCoupling 0 criticalCoupling J) (S : Finset Site) (hf : IsLocal f)
    (heven : ∀ σ, (f fun x => !σ x) = f σ) (τ : Site → Bool) :
    predict J S f (fun x => !τ x) = predict J S f τ := by
  have h : ∀ σ : Site → Bool, agreeOn (S : Set Site) (fun x => !τ x) (fun x => !σ x)
      = agreeOn (S : Set Site) τ σ := fun σ => by
    by_cases hs : ∀ x ∈ (S : Set Site), σ x = τ x
    · rw [agreeOn_of_agree hs, agreeOn_of_agree fun x hx => by simp only [hs x hx]]
    · rw [agreeOn_of_not hs, agreeOn_of_not fun hh => hs fun x hx => by
        have := hh x hx
        revert this
        cases σ x <;> cases τ x <;> simp]
  rw [predict_eq, predict_eq]
  congr 1
  · rw [← couplingMean_flip hJ ((isLocal_agreeOn S _).mul' hf)]
    congr 1
    funext σ
    rw [h, heven]
  · rw [← couplingMean_flip hJ (isLocal_agreeOn S _)]
    congr 1
    funext σ
    exact h σ

theorem isCentredEven_predict (hJ : IsCoupling 0 criticalCoupling J) (S : Finset Site) {A : Finset Site}
    (hf : IsCentredEven (couplingState J : Measure (Site → Bool)) (A : Set Site) f) :
    IsCentredEven (couplingState J : Measure (Site → Bool)) (S : Set Site) (predict J S f) := by
  have hl : IsLocal f := isLocal_of_dependsOn hf.dep
  exact ⟨dependsOn_predict J S f, predict_flip hJ S hl hf.even,
    (couplingMean_predict hJ S hl).trans hf.mean⟩

/-! ### The Markov property -/

/-- The Markov property in a free box: given an assignment of the enclosing set, a function of the
spins in `I ∪ S` and one of the spins off `I` are independent. -/
theorem freeMean_agreeOn_mul (hJ : ∀ u v, 0 ≤ J u v) (hsymm : ∀ u v, J u v = J v u)
    (hzero : ∀ u v, ¬ Adjacent u v → J u v = 0) (hS : Encloses S I) {Λ : Finset Site} (hSΛ : S ⊆ Λ)
    (hf : DependsOn f ((I ∪ S : Finset Site) : Set Site)) (hg : DependsOn g ((I : Set Site)ᶜ))
    (τ : Site → Bool) :
    (freeMean J Λ fun σ => agreeOn (S : Set Site) τ σ * (f σ * g σ))
        * freeMean J Λ (agreeOn (S : Set Site) τ)
      = (freeMean J Λ fun σ => agreeOn (S : Set Site) τ σ * f σ)
        * freeMean J Λ fun σ => agreeOn (S : Set Site) τ σ * g σ := by
  set w := weight (fun u v : Λ => J u v) (fun _ => 0) with hw
  set P : Set Λ := {v | (v : Site) ∈ S} with hP
  set η : Λ → Bool := fun v => τ v with hη
  have hsep : ∀ u ∈ {v : Λ | (v : Site) ∈ I}, ∀ v : Λ, v ∉ {v : Λ | (v : Site) ∈ I} → v ∉ P →
      J u v = 0 := by
    intro u hu v hv hvS
    refine hzero _ _ fun hadj => ?_
    rcases Finset.mem_union.mp (hS.mem u hu v hadj) with h | h
    · exact hv h
    · exact hvS h
  have hcov := pinCov_eq_zero (fun u v : Λ => J u v) (fun u v => hJ _ _) (fun u v => hsymm _ _)
    (fun _ => 0) (I := {v : Λ | (v : Site) ∈ I}) (S := P) hsep
    (F := fun σ => g (extend Λ σ)) (W := fun σ => f (extend Λ σ))
    (fun σ τ' h => hg fun x hx => by
      by_cases hxΛ : x ∈ Λ
      · rw [extend, extend, dif_pos hxΛ, dif_pos hxΛ]; exact h ⟨x, hxΛ⟩ hx
      · rw [extend, extend, dif_neg hxΛ, dif_neg hxΛ])
    (fun σ τ' h => hf fun x hx => by
      by_cases hxΛ : x ∈ Λ
      · rw [extend, extend, dif_pos hxΛ, dif_pos hxΛ]
        exact h ⟨x, hxΛ⟩ (Finset.mem_union.mp (Finset.mem_coe.mp hx))
      · rw [extend, extend, dif_neg hxΛ, dif_neg hxΛ]) η
  have hpin : ∀ (h : (Site → Bool) → ℝ) (σ : Λ → Bool),
      pinWeight w P η σ * h (extend Λ σ)
        = w σ * (agreeOn (S : Set Site) τ (extend Λ σ) * h (extend Λ σ)) := by
    intro h σ
    by_cases hs : ∀ x ∈ P, σ x = η x
    · rw [pinWeight_of_agree w hs, agreeOn_of_agree, one_mul]
      intro x hx
      have hxΛ := hSΛ (Finset.mem_coe.mp hx)
      rw [extend, dif_pos hxΛ]
      exact hs ⟨x, hxΛ⟩ hx
    · rw [pinWeight_of_not w hs, agreeOn_of_not]
      · simp only [zero_mul, mul_zero]
      intro hh
      refine hs fun x hx => ?_
      have := hh x hx
      rwa [extend, dif_pos x.2] at this
  have hsum : ∀ h : (Site → Bool) → ℝ, ∑ σ, pinWeight w P η σ * h (extend Λ σ)
      = ∑ σ, w σ * (agreeOn (S : Set Site) τ (extend Λ σ) * h (extend Λ σ)) := fun h =>
    Finset.sum_congr rfl fun σ _ => hpin h σ
  have hone : ∑ σ, pinWeight w P η σ = ∑ σ, w σ * agreeOn (S : Set Site) τ (extend Λ σ) := by
    have := hsum fun _ => 1
    simpa only [mul_one] using this
  have hZ : 0 < ∑ σ, pinWeight w P η σ :=
    sum_pinWeight_pos (isSpinWeight_weight _ (fun u v => hJ _ _) _) P η
  have hcov' : (∑ σ, pinWeight w P η σ * (g (extend Λ σ) * f (extend Λ σ))) * ∑ σ, pinWeight w P η σ
      = (∑ σ, pinWeight w P η σ * g (extend Λ σ)) * ∑ σ, pinWeight w P η σ * f (extend Λ σ) := by
    rw [pinCov, pinMean, pinMean, pinMean, ← hw, sub_eq_zero, div_mul_div_comm,
      div_eq_div_iff hZ.ne' (mul_pos hZ hZ).ne'] at hcov
    have := mul_right_cancel₀ hZ.ne' (show (∑ σ, pinWeight w P η σ * (g (extend Λ σ) * f (extend Λ σ)))
      * (∑ σ, pinWeight w P η σ) * (∑ σ, pinWeight w P η σ)
        = (∑ σ, pinWeight w P η σ * g (extend Λ σ)) * (∑ σ, pinWeight w P η σ * f (extend Λ σ))
          * (∑ σ, pinWeight w P η σ) by rw [mul_assoc]; exact hcov)
    exact this
  rw [hsum g, hsum f, hone, hsum fun σ => g σ * f σ] at hcov'
  simp only [freeMean, gibbsMean, ← hw]
  rw [div_mul_div_comm, div_mul_div_comm]
  congr 1
  simp only [mul_comm (f _) (g _)]
  rw [hcov', mul_comm]

theorem couplingMean_agreeOn_mul (hJ : IsCoupling 0 criticalCoupling J) (hS : Encloses S I)
    (hf : DependsOn f ((I ∪ S : Finset Site) : Set Site)) (hg : IsLocal g)
    (hg' : DependsOn g ((I : Set Site)ᶜ)) (τ : Site → Bool) :
    (couplingMean J fun σ => agreeOn (S : Set Site) τ σ * (f σ * g σ))
        * couplingMean J (agreeOn (S : Set Site) τ)
      = (couplingMean J fun σ => agreeOn (S : Set Site) τ σ * f σ)
        * couplingMean J fun σ => agreeOn (S : Set Site) τ σ * g σ := by
  have hfl : IsLocal f := isLocal_of_dependsOn hf
  have ha := isLocal_agreeOn S τ
  obtain ⟨N, hN⟩ := exists_cube fun i : Fin S.card => (S.equivFin.symm i : Site)
  have hsub : ∀ n, N ≤ n → S ⊆ cube n := fun n hn y hy => by
    have := hN n hn (S.equivFin ⟨y, hy⟩)
    simpa using this
  refine tendsto_nhds_unique
    ((tendsto_freeMean hJ (ha.mul' (hfl.mul' hg))).mul (tendsto_freeMean hJ ha))
    (((tendsto_freeMean hJ (ha.mul' hfl)).mul (tendsto_freeMean hJ (ha.mul' hg))).congr'
      ((eventually_ge_atTop N).mono fun n hn => ?_))
  exact (freeMean_agreeOn_mul hJ.nonneg hJ.symm hJ.zero hS (hsub n hn) hf hg' τ).symm

/-- The Markov property: given the spins of an enclosing set `S`, a function of the spins in `I ∪ S`
and a function of the spins outside `I` are independent. -/
theorem couplingMean_mul_eq (hJ : IsCoupling 0 criticalCoupling J) (hS : Encloses S I)
    (hf : DependsOn f ((I ∪ S : Finset Site) : Set Site)) (hg : IsLocal g)
    (hg' : DependsOn g ((I : Set Site)ᶜ)) :
    (couplingMean J fun σ => f σ * g σ) = couplingMean J fun σ => predict J S f σ * g σ := by
  have hfl : IsLocal f := isLocal_of_dependsOn hf
  rw [couplingMean_eq_sum J S (hfl.mul' hg), couplingMean_eq_sum J S ((isLocal_predict J S f).mul' hg)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  set ρ := extend S τ with hρ
  have h1 : (fun σ => agreeOn (S : Set Site) ρ σ * (predict J S f σ * g σ))
      = fun σ => predict J S f ρ * (agreeOn (S : Set Site) ρ σ * g σ) := funext fun σ => by
    rw [← mul_assoc, agreeOn_mul_of_dependsOn (dependsOn_predict J S f)]
    ring
  rw [h1, couplingMean_const_mul, predict_eq, div_mul_eq_mul_div,
    eq_div_iff (couplingMean_agreeOn_pos hJ S ρ).ne']
  exact couplingMean_agreeOn_mul hJ hS hf hg hg' ρ

/-- The tower property for a set `S'` outside `I`. -/
theorem predict_eq_predict_predict (hJ : IsCoupling 0 criticalCoupling J) (hS : Encloses S I)
    (hf : DependsOn f ((I ∪ S : Finset Site) : Set Site)) (hS' : Disjoint S' I) :
    predict J S' f = predict J S' (predict J S f) := by
  funext τ
  rw [predict_eq, predict_eq]
  congr 1
  have h := couplingMean_mul_eq hJ hS hf (isLocal_agreeOn S' τ)
    (dependsOn_mono_set (fun x hx hxI => Finset.disjoint_left.mp hS' (Finset.mem_coe.mp hx)
      (Finset.mem_coe.mp hxI)) (dependsOn_agreeOn (S' : Set Site) τ))
  simpa only [mul_comm (agreeOn _ _ _)] using h

theorem couplingNorm_predict_le_predict (hJ : IsCoupling 0 criticalCoupling J) (hS : Encloses S I)
    (hf : DependsOn f ((I ∪ S : Finset Site) : Set Site)) (hS' : Disjoint S' I) :
    couplingNorm J (predict J S' f) ≤ couplingNorm J (predict J S f) := by
  rw [predict_eq_predict_predict hJ hS hf hS']
  exact couplingNorm_predict_le hJ S' (isLocal_predict J S f)

/-! ### Balls and rims, the prediction of a bond -/

theorem norm_scaled_sub_of_adjacent {x y : Site} (h : Adjacent x y) : ‖scaled 1 (y - x)‖ = 1 := by
  have h1 : ∑ i, |x i - y i| = 1 := h
  have hsq : ∑ i, (x i - y i) ^ 2 = 1 := by
    rw [Fin.sum_univ_three] at h1 ⊢
    have h0 := abs_nonneg (x 0 - y 0)
    have h1' := abs_nonneg (x 1 - y 1)
    have h2 := abs_nonneg (x 2 - y 2)
    rw [← sq_abs (x 0 - y 0), ← sq_abs (x 1 - y 1), ← sq_abs (x 2 - y 2)]
    have hc : (|x 0 - y 0| = 1 ∧ |x 1 - y 1| = 0 ∧ |x 2 - y 2| = 0)
        ∨ (|x 0 - y 0| = 0 ∧ |x 1 - y 1| = 1 ∧ |x 2 - y 2| = 0)
        ∨ (|x 0 - y 0| = 0 ∧ |x 1 - y 1| = 0 ∧ |x 2 - y 2| = 1) := by omega
    rcases hc with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a, b, c] <;> norm_num
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  have : ∀ i, ‖scaled 1 (y - x) i‖ ^ 2 = (((x i - y i) ^ 2 : ℤ) : ℝ) := fun i => by
    simp only [scaled, Pi.sub_apply, div_one, Real.norm_eq_abs, sq_abs]
    push_cast
    ring
  simp only [this]
  exact_mod_cast hsq

theorem norm_scaled_sub_le (x y z : Site) :
    ‖scaled 1 (y - x)‖ ≤ ‖scaled 1 (y - z)‖ + ‖scaled 1 (z - x)‖ := by
  have h : scaled 1 (y - x) = scaled 1 (y - z) + scaled 1 (z - x) := by
    ext i
    simp only [scaled, Pi.sub_apply, PiLp.add_apply, div_one]
    push_cast
    ring
  rw [h]
  exact norm_add_le _ _

/-- The rim encloses the ball. -/
theorem encloses_eRim (x : Site) {r : ℝ} (hr : 0 ≤ r) : Encloses (eRim x r) (eBall x r) := by
  constructor
  · rw [Finset.disjoint_left]
    intro y hy hy'
    exact absurd (mem_eBall.mp hy) (not_lt.mpr (mem_eRim.mp hy').1)
  · intro y hy z hyz
    rw [Finset.mem_union, mem_eBall, mem_eRim]
    have h1 := norm_scaled_sub_le x z y
    rw [norm_scaled_sub_of_adjacent hyz] at h1
    have h2 := mem_eBall.mp hy
    rcases lt_or_ge ‖scaled 1 (z - x)‖ r with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by linarith⟩

theorem dependsOn_bondSpin (x x' : Site) : DependsOn (bondSpin x x') (({x, x'} : Finset Site) : Set Site) := by
  intro σ τ h
  rw [bondSpin, bondSpin, h x (by simp), h x' (by simp)]

theorem isLocal_centred_bondSpin (J : Site → Site → ℝ) (x x' : Site) :
    IsLocal (centred J (bondSpin x x')) := by
  obtain ⟨m, hm⟩ := isLocal_of_dependsOn (dependsOn_bondSpin x x')
  exact ⟨m, fun σ τ h => congrArg (· - couplingMean J (bondSpin x x')) (hm h)⟩

theorem dependsOn_centred_bondSpin (J : Site → Site → ℝ) (x x' : Site) :
    DependsOn (centred J (bondSpin x x')) (({x, x'} : Finset Site) : Set Site) := fun _ _ h =>
  congrArg (· - couplingMean J (bondSpin x x')) (dependsOn_bondSpin x x' h)

theorem dependsOn_bond_ball {J : Site → Site → ℝ} {x x' : Site} (hx : Adjacent x x') {r : ℝ}
    (hr : 1 < r) (T : Finset Site) :
    DependsOn (centred J (bondSpin x x')) ((eBall x r ∪ T : Finset Site) : Set Site) := by
  refine dependsOn_mono_set (fun y hy => ?_) (dependsOn_centred_bondSpin J x x')
  refine Finset.mem_coe.mpr (Finset.mem_union_left _ (mem_eBall.mpr ?_))
  rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy
  · have : scaled 1 (y - y) = 0 := by ext i; simp [scaled]
    rw [this, norm_zero]; linarith
  · rw [Finset.mem_singleton.mp hy, norm_scaled_sub_of_adjacent hx]; exact hr

theorem predNorm_nonneg (J : Site → Site → ℝ) (x x' : Site) (r : ℝ) : 0 ≤ predNorm J x x' r :=
  couplingNorm_nonneg _ _

theorem abs_bondSpin (x x' : Site) (σ : Site → Bool) : |bondSpin x x' σ| = 1 := by
  rw [bondSpin, abs_mul, abs_spin, abs_spin, mul_one]

theorem isLocal_bondSpin (x x' : Site) : IsLocal (bondSpin x x') :=
  isLocal_of_dependsOn (dependsOn_bondSpin x x')

theorem couplingNorm_bond_le_one (J : Site → Site → ℝ) (x x' : Site) :
    couplingNorm J (centred J (bondSpin x x')) ≤ 1 := by
  refine (sq_le_one_iff₀ (couplingNorm_nonneg _ _)).mp ?_
  rw [couplingNorm_sq]
  set m := couplingMean J (bondSpin x x') with hm
  have h : (fun σ => centred J (bondSpin x x') σ ^ 2)
      = fun σ => (1 + m ^ 2) + (-(2 * m)) * bondSpin x x' σ := funext fun σ => by
    have h1 : bondSpin x x' σ ^ 2 = 1 := by rw [← sq_abs, abs_bondSpin, one_pow]
    rw [centred, ← hm, sub_sq, h1]
    ring
  rw [h, couplingMean_add J (isLocal_const _) ((isLocal_bondSpin x x').const_mul' _), couplingMean_const,
    couplingMean_const_mul, ← hm]
  nlinarith [sq_nonneg m]

theorem predNorm_le_one (hJ : IsCoupling 0 criticalCoupling J) (x x' : Site) (r : ℝ) :
    predNorm J x x' r ≤ 1 :=
  (couplingNorm_predict_le hJ _ (isLocal_centred_bondSpin J x x')).trans
    (couplingNorm_bond_le_one J x x')

/-- A set outside a ball predicts a bond at the centre at most as well as the rim. -/
theorem couplingNorm_predict_bond_le (hJ : IsCoupling 0 criticalCoupling J) {x x' : Site}
    (hx : Adjacent x x') {r : ℝ} (hr : 4 ≤ r) (hS : ∀ y ∈ S, r ≤ ‖scaled 1 (y - x)‖) :
    couplingNorm J (predict J S (centred J (bondSpin x x'))) ≤ predNorm J x x' r := by
  rw [predNorm, max_eq_left hr]
  refine couplingNorm_predict_le_predict hJ (encloses_eRim x (by linarith))
    (dependsOn_bond_ball hx (by linarith) _) (Finset.disjoint_left.mpr fun y hy hy' => ?_)
  exact absurd (mem_eBall.mp hy') (not_lt.mpr (hS y hy))

theorem predNorm_antitone (hJ : IsCoupling 0 criticalCoupling J) {x x' : Site} (hx : Adjacent x x') :
    Antitone (predNorm J x x') := by
  intro r r' h
  have h1 : predNorm J x x' r = predNorm J x x' (max r 4) := by
    rw [predNorm, predNorm, max_eq_left (le_max_right r 4)]
  rw [h1]
  refine couplingNorm_predict_bond_le hJ hx (le_max_right r 4) fun y hy => ?_
  exact (max_le_max_right 4 h).trans (mem_eRim.mp hy).1

/-! ### Couplings that agree near `I` -/

/-- The difference of the energies of two couplings that agree on the bonds that meet `I` does not
depend on the spins in `I`. -/
theorem freeMean_agreeOn_congr (hJ : IsCoupling 0 criticalCoupling J)
    (hJ' : IsCoupling 0 criticalCoupling J') (h : ∀ u ∈ I, ∀ v, J u v = J' u v) (hS : Encloses S I)
    {Λ : Finset Site} (hSΛ : S ⊆ Λ) (hf : DependsOn f ((I ∪ S : Finset Site) : Set Site))
    (τ : Site → Bool) :
    (freeMean J Λ fun σ => agreeOn (S : Set Site) τ σ * f σ) * freeMean J' Λ (agreeOn (S : Set Site) τ)
      = (freeMean J' Λ fun σ => agreeOn (S : Set Site) τ σ * f σ)
        * freeMean J Λ (agreeOn (S : Set Site) τ) := by
  set g : (Site → Bool) → ℝ := fun σ =>
    Real.exp ((1 / 2) * ∑ u ∈ Λ, ∑ v ∈ Λ, (J u v - J' u v) * (spin (σ u) * spin (σ v))) with hg
  have hgdep : DependsOn g ((I : Set Site)ᶜ) := by
    intro σ σ' hs
    simp only [hg]
    congr 2
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hu : u ∈ I
    · rw [h u hu v, sub_self, zero_mul, zero_mul]
    · by_cases hv : v ∈ I
      · rw [hJ.symm u v, hJ'.symm u v, h v hv u, sub_self, zero_mul, zero_mul]
      · rw [hs u hu, hs v hv]
  have hweight : ∀ σ : Λ → Bool, weight (fun u v : Λ => J u v) (fun _ => 0) σ
      = weight (fun u v : Λ => J' u v) (fun _ => 0) σ * g (extend Λ σ) := by
    intro σ
    rw [weight, weight, hg, ← Real.exp_add]
    congr 1
    have hs : ∀ u : Λ, extend Λ σ u = σ u := fun u => by rw [extend, dif_pos u.2]
    simp only [interaction, zero_mul, Finset.sum_const_zero, add_zero]
    rw [← Finset.sum_coe_sort Λ, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_coe_sort Λ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hs, hs]
    ring
  set Z := partitionFn (fun u v : Λ => J u v) (fun _ : Λ => 0) with hZ
  set Z' := partitionFn (fun u v : Λ => J' u v) (fun _ : Λ => 0) with hZ'
  have hZpos : 0 < Z := partitionFn_pos _ _
  have hZpos' : 0 < Z' := partitionFn_pos _ _
  have hchange : ∀ F : (Site → Bool) → ℝ, freeMean J Λ F
      = (Z' / Z) * freeMean J' Λ fun σ => F σ * g σ := by
    intro F
    rw [freeMean, freeMean, gibbsMean, gibbsMean, ← hZ, ← hZ', div_mul_div_comm, mul_comm Z',
      mul_div_mul_right _ _ hZpos'.ne']
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hweight]
    ring
  have hm := freeMean_agreeOn_mul hJ'.nonneg hJ'.symm hJ'.zero hS hSΛ hf hgdep τ
  rw [hchange fun σ => agreeOn (S : Set Site) τ σ * f σ, hchange (agreeOn (S : Set Site) τ)]
  simp only [mul_assoc] at hm ⊢
  rw [hm]
  ring

/-- The conditional mean depends only on the couplings of the bonds that meet `I`. -/
theorem predict_congr_coupling (hJ : IsCoupling 0 criticalCoupling J)
    (hJ' : IsCoupling 0 criticalCoupling J') (h : ∀ u ∈ I, ∀ v, J u v = J' u v) (hS : Encloses S I)
    (hf : DependsOn f ((I ∪ S : Finset Site) : Set Site)) : predict J S f = predict J' S f := by
  funext τ
  have hfl : IsLocal f := isLocal_of_dependsOn hf
  have ha := isLocal_agreeOn S τ
  rw [predict_eq, predict_eq, div_eq_div_iff (couplingMean_agreeOn_pos hJ S τ).ne'
    (couplingMean_agreeOn_pos hJ' S τ).ne']
  obtain ⟨N, hN⟩ := exists_cube fun i : Fin S.card => (S.equivFin.symm i : Site)
  have hsub : ∀ n, N ≤ n → S ⊆ cube n := fun n hn y hy => by
    have := hN n hn (S.equivFin ⟨y, hy⟩)
    simpa using this
  refine tendsto_nhds_unique
    ((tendsto_freeMean hJ (ha.mul' hfl)).mul (tendsto_freeMean hJ' ha))
    (((tendsto_freeMean hJ' (ha.mul' hfl)).mul (tendsto_freeMean hJ ha)).congr'
      ((eventually_ge_atTop N).mono fun n hn => ?_))
  exact (freeMean_agreeOn_congr hJ hJ' h hS (hsub n hn) hf τ).symm

end IsingMag
