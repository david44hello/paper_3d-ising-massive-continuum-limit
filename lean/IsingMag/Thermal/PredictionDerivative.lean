-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.CouplingChange

/-!
# The derivative of the norm of a prediction along a segment of couplings
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

private theorem predDeriv_local_const (c : ℝ) :
    IsLocal (fun _ : Site → Bool => c) := by
  refine ⟨0, ?_⟩
  intro σ τ hστ
  rfl

private theorem predDeriv_local₂ {F G : (Site → Bool) → ℝ}
    (hF : IsLocal F) (hG : IsLocal G) (φ : ℝ → ℝ → ℝ) :
    IsLocal (fun σ => φ (F σ) (G σ)) := by
  obtain ⟨m, hm⟩ := hF
  obtain ⟨n, hn⟩ := hG
  refine ⟨max m n, ?_⟩
  intro σ τ hστ
  have hFστ : F σ = F τ := by
    apply hm
    intro x hx
    apply hστ
    exact cube_mono (Nat.le_max_left m n) hx
  have hGστ : G σ = G τ := by
    apply hn
    intro x hx
    apply hστ
    exact cube_mono (Nat.le_max_right m n) hx
  change φ (F σ) (G σ) = φ (F τ) (G τ)
  rw [hFστ, hGστ]

private theorem predDeriv_local_add {F G : (Site → Bool) → ℝ}
    (hF : IsLocal F) (hG : IsLocal G) :
    IsLocal (fun σ => F σ + G σ) :=
  predDeriv_local₂ hF hG (fun x y => x + y)

private theorem predDeriv_local_mul {F G : (Site → Bool) → ℝ}
    (hF : IsLocal F) (hG : IsLocal G) :
    IsLocal (fun σ => F σ * G σ) :=
  predDeriv_local₂ hF hG (fun x y => x * y)

private theorem predDeriv_local_sub {F G : (Site → Bool) → ℝ}
    (hF : IsLocal F) (hG : IsLocal G) :
    IsLocal (fun σ => F σ - G σ) :=
  predDeriv_local₂ hF hG (fun x y => x - y)

private theorem predDeriv_local_pow {F : (Site → Bool) → ℝ}
    (hF : IsLocal F) (n : ℕ) :
    IsLocal (fun σ => F σ ^ n) :=
  predDeriv_local₂ hF hF (fun x _ => x ^ n)

private theorem predDeriv_mean_const (J : Site → Site → ℝ) (c : ℝ) :
    couplingMean J (fun _ => c) = c := by
  simp [couplingMean]

private theorem predDeriv_mean_const_mul (J : Site → Site → ℝ)
    (c : ℝ) (F : (Site → Bool) → ℝ) :
    couplingMean J (fun σ => c * F σ) = c * couplingMean J F := by
  simp only [couplingMean, integral_const_mul]

private theorem predDeriv_mean_add (J : Site → Site → ℝ)
    {F G : (Site → Bool) → ℝ} (hF : IsLocal F) (hG : IsLocal G) :
    couplingMean J (fun σ => F σ + G σ) =
      couplingMean J F + couplingMean J G := by
  exact integral_add (hF.integrable _) (hG.integrable _)

private theorem predDeriv_mean_sub (J : Site → Site → ℝ)
    {F G : (Site → Bool) → ℝ} (hF : IsLocal F) (hG : IsLocal G) :
    couplingMean J (fun σ => F σ - G σ) =
      couplingMean J F - couplingMean J G := by
  exact integral_sub (hF.integrable _) (hG.integrable _)

private theorem predDeriv_predict_sub_const {J : Site → Site → ℝ}
    (hJ : IsCoupling 0 criticalCoupling J) (S : Finset Site)
    {F : (Site → Bool) → ℝ} (hF : IsLocal F) (c : ℝ) :
    predict J S (fun σ => F σ - c) = fun τ => predict J S F τ - c := by
  have hconst :
      DependsOn (fun _ : Site → Bool => (-c : ℝ)) (S : Set Site) := by
    intro σ τ hστ
    rfl
  have hc :
      predict J S (fun _ : Site → Bool => (-c : ℝ)) =
        (fun _ : Site → Bool => (-c : ℝ)) :=
    predict_of_dependsOn hJ hconst
  funext τ
  have hadd := predict_add J S hF (predDeriv_local_const (-c)) τ
  simpa only [hc, sub_eq_add_neg] using hadd

/-- Removing the centring and the square root leaves a prediction variance. -/
private theorem predDeriv_norm_predict_centred_sq {J : Site → Site → ℝ}
    (hJ : IsCoupling 0 criticalCoupling J) (S : Finset Site)
    {B : (Site → Bool) → ℝ} (hB : IsLocal B) :
    couplingNorm J (predict J S (centred J B)) ^ 2 =
      couplingMean J (fun σ => predict J S B σ ^ 2) - couplingMean J B ^ 2 := by
  let X : (Site → Bool) → ℝ := predict J S B
  let m : ℝ := couplingMean J B
  have hX : IsLocal X :=
    isLocal_of_dependsOn (dependsOn_predict J S B)
  have hm : IsLocal (fun _ : Site → Bool => m) :=
    predDeriv_local_const m
  have hb : IsLocal (centred J B) :=
    predDeriv_local_sub hB hm
  have hpred :
      predict J S (centred J B) = fun σ => X σ - m :=
    predDeriv_predict_sub_const hJ S hB m
  have hmeanX : couplingMean J X = m :=
    couplingMean_predict hJ S hB
  have hcross :
      couplingMean J (fun σ => B σ * X σ) =
        couplingMean J (fun σ => X σ ^ 2) := by
    simpa only [X, pow_two] using
      (couplingMean_predict_mul (S := S) hJ hB
        (dependsOn_predict J S B)).symm
  rw [couplingNorm_predict_sq hJ S hb, hpred]
  change couplingMean J (fun σ => (B σ - m) * (X σ - m)) =
    couplingMean J (fun σ => X σ ^ 2) - m ^ 2
  have hpoly :
      (fun σ : Site → Bool => (B σ - m) * (X σ - m)) =
        (fun σ => (B σ * X σ - m * B σ) - m * X σ + m ^ 2) := by
    funext σ
    ring
  rw [hpoly]
  rw [predDeriv_mean_add J
    (predDeriv_local_sub
      (predDeriv_local_sub (predDeriv_local_mul hB hX)
        (predDeriv_local_mul hm hB))
      (predDeriv_local_mul hm hX))
    (predDeriv_local_const (m ^ 2))]
  rw [predDeriv_mean_sub J
    (predDeriv_local_sub (predDeriv_local_mul hB hX)
      (predDeriv_local_mul hm hB))
    (predDeriv_local_mul hm hX)]
  rw [predDeriv_mean_sub J (predDeriv_local_mul hB hX)
    (predDeriv_local_mul hm hB)]
  simp only [predDeriv_mean_const_mul, predDeriv_mean_const]
  rw [hcross, hmeanX]
  dsimp only [m]
  ring

private theorem predDeriv_mass_pos {J : Site → Site → ℝ}
    (hJ : IsCoupling 0 criticalCoupling J) (S : Finset Site) (τ : Site → Bool) :
    0 < couplingMean J (agreeOn (S : Set Site) τ) := by
  obtain ⟨κ, hκ, _, hbound⟩ := exists_pow_le_couplingMean_agreeOn
  exact lt_of_lt_of_le (pow_pos hκ S.card) (hbound J hJ S τ)

/-- Each value of the prediction has the usual conditional-covariance derivative. -/
private theorem predDeriv_hasDerivWithinAt_predict
    {J : Site → Site → ℝ} {Λ : Finset Site} {w : Site → Site → ℝ}
    (hw : ∀ u v, ¬(u ∈ Λ ∧ v ∈ Λ) → w u v = 0)
    (hJ : ∀ θ ∈ Icc (0 : ℝ) 1,
      IsCoupling 0 criticalCoupling fun u v => J u v - θ * w u v)
    (S : Finset Site) {B : (Site → Bool) → ℝ} (hB : IsLocal B)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (τ : Site → Bool) :
    HasDerivWithinAt
      (fun s : ℝ => predict (fun u v => J u v - s * w u v) S B τ)
      (-(predict (fun u v => J u v - θ * w u v) S
          (fun σ => B σ * pairEnergy Λ w σ) τ
        - predict (fun u v => J u v - θ * w u v) S B τ
          * predict (fun u v => J u v - θ * w u v) S (pairEnergy Λ w) τ))
      (Icc 0 1) θ := by
  let K : ℝ → Site → Site → ℝ := fun s u v => J u v - s * w u v
  let A : (Site → Bool) → ℝ := agreeOn (S : Set Site) τ
  let H : (Site → Bool) → ℝ := pairEnergy Λ w
  have hA : IsLocal A := isLocal_agreeOn S τ
  have hn :
      HasDerivWithinAt
        (fun s : ℝ => couplingMean (K s) (fun σ => A σ * B σ))
        (-(couplingMean (K θ) (fun σ => (A σ * B σ) * H σ)
          - couplingMean (K θ) (fun σ => A σ * B σ)
            * couplingMean (K θ) H))
        (Icc 0 1) θ :=
    hasDerivWithinAt_couplingMean hw hJ (predDeriv_local_mul hA hB) hθ
  have hd :
      HasDerivWithinAt
        (fun s : ℝ => couplingMean (K s) A)
        (-(couplingMean (K θ) (fun σ => A σ * H σ)
          - couplingMean (K θ) A * couplingMean (K θ) H))
        (Icc 0 1) θ :=
    hasDerivWithinAt_couplingMean hw hJ hA hθ
  have hp : couplingMean (K θ) A ≠ 0 :=
    ne_of_gt (predDeriv_mass_pos (hJ θ hθ) S τ)
  have hq := hn.div hd hp
  change HasDerivWithinAt
    (fun s : ℝ =>
      couplingMean (K s) (fun σ => A σ * B σ) / couplingMean (K s) A)
    (-(couplingMean (K θ) (fun σ => A σ * (B σ * H σ)) /
          couplingMean (K θ) A
      - (couplingMean (K θ) (fun σ => A σ * B σ) /
          couplingMean (K θ) A)
        * (couplingMean (K θ) (fun σ => A σ * H σ) /
          couplingMean (K θ) A)))
    (Icc 0 1) θ
  convert hq using 1 <;>
    simp only [mul_assoc] <;>
    field_simp [hp] <;>
    ring

/-- An assignment indicator selects exactly the restriction of the configuration. -/
private theorem predDeriv_agreeOn_extend (S : Finset Site)
    (a : S → Bool) (σ : Site → Bool) :
    agreeOn (S : Set Site) (extend S a) σ =
      if (fun x : S => σ x) = a then 1 else 0 := by
  classical
  by_cases h : (fun x : S => σ x) = a
  · rw [if_pos h]
    apply agreeOn_of_agree
    intro x hx
    have hx' : x ∈ S := hx
    have he := congrFun h (⟨x, hx'⟩ : S)
    simpa only [extend, dif_pos hx'] using he
  · rw [if_neg h]
    apply agreeOn_of_not
    intro ha
    apply h
    funext x
    have he := ha x x.property
    simpa only [extend, dif_pos x.property] using he

/-- Pointwise expansion of a function of the spins in `S`. -/
private theorem predDeriv_partition (S : Finset Site)
    {F : (Site → Bool) → ℝ} (hF : DependsOn F (S : Set Site))
    (σ : Site → Bool) :
    F σ = ∑ a : S → Bool,
      F (extend S a) * agreeOn (S : Set Site) (extend S a) σ := by
  classical
  calc
    F σ = F (extend S fun x : S => σ x) := dependsOn_eq_comp hF σ
    _ = ∑ a : S → Bool,
        F (extend S a) * agreeOn (S : Set Site) (extend S a) σ := by
      simp [predDeriv_agreeOn_extend, mul_ite]

/-- Weighted integration of the finite assignment partition. -/
private theorem predDeriv_mean_partition_mul (J : Site → Site → ℝ)
    (S : Finset Site) {F G : (Site → Bool) → ℝ}
    (hF : DependsOn F (S : Set Site)) (hG : IsLocal G) :
    couplingMean J (fun σ => F σ * G σ) =
      ∑ a : S → Bool, F (extend S a) *
        couplingMean J (fun σ =>
          agreeOn (S : Set Site) (extend S a) σ * G σ) := by
  classical
  have hfun :
      (fun σ : Site → Bool => F σ * G σ) =
        (fun σ => ∑ a : S → Bool,
          F (extend S a) *
            (agreeOn (S : Set Site) (extend S a) σ * G σ)) := by
    funext σ
    rw [predDeriv_partition S hF σ, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    exact mul_assoc _ _ _
  rw [hfun]
  unfold couplingMean
  rw [integral_finset_sum Finset.univ
    (fun a _ =>
      (predDeriv_local_mul
        (predDeriv_local_const (F (extend S a)))
        (predDeriv_local_mul
          (isLocal_agreeOn S (extend S a)) hG)).integrable
            (couplingState J : Measure (Site → Bool)))]
  simp only [integral_const_mul]

private theorem predDeriv_mean_partition (J : Site → Site → ℝ)
    (S : Finset Site) {F : (Site → Bool) → ℝ}
    (hF : DependsOn F (S : Set Site)) :
    couplingMean J F =
      ∑ a : S → Bool, F (extend S a) *
        couplingMean J (agreeOn (S : Set Site) (extend S a)) := by
  have hp := predDeriv_mean_partition_mul J S hF (predDeriv_local_const 1)
  simpa only [mul_one] using hp

/-- The algebraic identity converting the uncentred derivative to centred form. -/
private theorem predDeriv_centred_identity {J : Site → Site → ℝ}
    (hJ : IsCoupling 0 criticalCoupling J) (S : Finset Site)
    {B H : (Site → Bool) → ℝ} (hB : IsLocal B) (hH : IsLocal H) :
    ((couplingMean J fun σ =>
        predict J S (centred J B) σ ^ 2 * centred J H σ)
      - 2 * couplingMean J fun σ =>
        predict J S (centred J B) σ * centred J B σ * centred J H σ) =
      couplingMean J (fun σ => predict J S B σ ^ 2 * H σ)
        - 2 * couplingMean J (fun σ => predict J S B σ * B σ * H σ)
        + couplingMean J H * couplingMean J (fun σ => predict J S B σ ^ 2)
        + 2 * couplingMean J B *
          (couplingMean J (fun σ => B σ * H σ)
            - couplingMean J B * couplingMean J H) := by
  let X : (Site → Bool) → ℝ := predict J S B
  let m : ℝ := couplingMean J B
  let h : ℝ := couplingMean J H
  have hX : IsLocal X :=
    isLocal_of_dependsOn (dependsOn_predict J S B)
  have hpred :
      predict J S (centred J B) = fun σ => X σ - m :=
    predDeriv_predict_sub_const hJ S hB m
  have hcross :
      couplingMean J (fun σ => X σ * B σ) =
        couplingMean J (fun σ => X σ ^ 2) := by
    calc
      couplingMean J (fun σ => X σ * B σ) =
          couplingMean J (fun σ => B σ * X σ) := by
        apply congrArg (couplingMean J)
        funext σ
        ring
      _ = couplingMean J (fun σ => X σ ^ 2) := by
        simpa only [X, pow_two] using
          (couplingMean_predict_mul (S := S) hJ hB
            (dependsOn_predict J S B)).symm
  have hxm : IsLocal (fun σ => X σ - m) :=
    predDeriv_local_sub hX (predDeriv_local_const m)
  have hbm : IsLocal (fun σ => B σ - m) :=
    predDeriv_local_sub hB (predDeriv_local_const m)
  have hHh : IsLocal (fun σ => H σ - h) :=
    predDeriv_local_sub hH (predDeriv_local_const h)
  have hf : IsLocal (fun σ => (X σ - m) ^ 2 * (H σ - h)) :=
    predDeriv_local_mul (predDeriv_local_pow hxm 2) hHh
  have hg : IsLocal (fun σ => (X σ - m) * (B σ - m) * (H σ - h)) :=
    predDeriv_local_mul (predDeriv_local_mul hxm hbm) hHh
  rw [hpred]
  change
    couplingMean J (fun σ => (X σ - m) ^ 2 * (H σ - h))
      - 2 * couplingMean J (fun σ => (X σ - m) * (B σ - m) * (H σ - h)) =
      couplingMean J (fun σ => X σ ^ 2 * H σ)
        - 2 * couplingMean J (fun σ => X σ * B σ * H σ)
        + h * couplingMean J (fun σ => X σ ^ 2)
        + 2 * m * (couplingMean J (fun σ => B σ * H σ) - m * h)
  have hcombine :
      couplingMean J (fun σ => (X σ - m) ^ 2 * (H σ - h))
        - 2 * couplingMean J
          (fun σ => (X σ - m) * (B σ - m) * (H σ - h)) =
      couplingMean J (fun σ =>
        (X σ - m) ^ 2 * (H σ - h)
          - 2 * ((X σ - m) * (B σ - m) * (H σ - h))) := by
    rw [predDeriv_mean_sub J hf
      (predDeriv_local_mul (predDeriv_local_const 2) hg),
      predDeriv_mean_const_mul]
  rw [hcombine]
  have hpoly :
      (fun σ : Site → Bool =>
        (X σ - m) ^ 2 * (H σ - h)
          - 2 * ((X σ - m) * (B σ - m) * (H σ - h))) =
      (fun σ =>
        X σ ^ 2 * H σ - 2 * (X σ * B σ * H σ)
          + (2 * m) * (B σ * H σ)
          - m ^ 2 * H σ
          - h * (X σ ^ 2)
          + (2 * h) * (X σ * B σ)
          - (2 * h * m) * B σ
          + h * m ^ 2) := by
    funext σ
    ring
  rw [hpoly]
  have h₁ := predDeriv_local_mul (predDeriv_local_pow hX 2) hH
  have h₂ := predDeriv_local_mul (predDeriv_local_const (2 : ℝ))
    (predDeriv_local_mul (predDeriv_local_mul hX hB) hH)
  have h₃ := predDeriv_local_mul (predDeriv_local_const (2 * m))
    (predDeriv_local_mul hB hH)
  have h₄ := predDeriv_local_mul (predDeriv_local_const (m ^ 2)) hH
  have h₅ := predDeriv_local_mul (predDeriv_local_const h)
    (predDeriv_local_pow hX 2)
  have h₆ := predDeriv_local_mul (predDeriv_local_const (2 * h))
    (predDeriv_local_mul hX hB)
  have h₇ := predDeriv_local_mul (predDeriv_local_const (2 * h * m)) hB
  have h₁₂ := predDeriv_local_sub h₁ h₂
  have h₁₂₃ := predDeriv_local_add h₁₂ h₃
  have h₁₂₃₄ := predDeriv_local_sub h₁₂₃ h₄
  have h₁₂₃₄₅ := predDeriv_local_sub h₁₂₃₄ h₅
  have h₁₂₃₄₅₆ := predDeriv_local_add h₁₂₃₄₅ h₆
  have h₁₂₃₄₅₆₇ := predDeriv_local_sub h₁₂₃₄₅₆ h₇
  rw [predDeriv_mean_add J h₁₂₃₄₅₆₇ (predDeriv_local_const (h * m ^ 2)),
    predDeriv_mean_sub J h₁₂₃₄₅₆ h₇,
    predDeriv_mean_add J h₁₂₃₄₅ h₆,
    predDeriv_mean_sub J h₁₂₃₄ h₅,
    predDeriv_mean_sub J h₁₂₃ h₄,
    predDeriv_mean_add J h₁₂ h₃,
    predDeriv_mean_sub J h₁ h₂]
  simp only [predDeriv_mean_const_mul, predDeriv_mean_const]
  rw [hcross]
  dsimp only [m, h]
  ring

/--
The remaining calculus step is only the derivative of the uncentred second moment.
The finite-partition integration lemmas above apply for every parameter value.
-/
private theorem predDeriv_prediction_secondMoment_derivative
    {J : Site → Site → ℝ} {Λ : Finset Site}
    {w : Site → Site → ℝ} (hw : ∀ u v, ¬(u ∈ Λ ∧ v ∈ Λ) → w u v = 0)
    (hJ : ∀ θ ∈ Icc (0 : ℝ) 1,
      IsCoupling 0 criticalCoupling fun u v => J u v - θ * w u v)
    (S : Finset Site) {B : (Site → Bool) → ℝ} (hB : IsLocal B)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun s : ℝ =>
        couplingMean (fun u v => J u v - s * w u v)
          (fun σ => predict (fun u v => J u v - s * w u v) S B σ ^ 2))
      (couplingMean (fun u v => J u v - θ * w u v)
          (fun σ =>
            predict (fun u v => J u v - θ * w u v) S B σ ^ 2
              * pairEnergy Λ w σ)
        - 2 * couplingMean (fun u v => J u v - θ * w u v)
          (fun σ =>
            predict (fun u v => J u v - θ * w u v) S B σ
              * B σ * pairEnergy Λ w σ)
        + couplingMean (fun u v => J u v - θ * w u v) (pairEnergy Λ w)
          * couplingMean (fun u v => J u v - θ * w u v)
            (fun σ => predict (fun u v => J u v - θ * w u v) S B σ ^ 2))
      (Icc 0 1) θ := by
  classical
  let K : ℝ → Site → Site → ℝ := fun s u v => J u v - s * w u v
  let H : (Site → Bool) → ℝ := pairEnergy Λ w
  let A : (S → Bool) → (Site → Bool) → ℝ :=
    fun a => agreeOn (S : Set Site) (extend S a)
  let X : ℝ → (Site → Bool) → ℝ := fun s => predict (K s) S B
  let q : ℝ → (S → Bool) → ℝ := fun s a => X s (extend S a)
  let p : ℝ → (S → Bool) → ℝ := fun s a => couplingMean (K s) (A a)
  let t : (S → Bool) → ℝ :=
    fun a => couplingMean (K θ) (fun σ => A a σ * H σ)
  let r : (S → Bool) → ℝ :=
    fun a => couplingMean (K θ) (fun σ => A a σ * (B σ * H σ))
  let h : ℝ := couplingMean (K θ) H
  let d : (S → Bool) → ℝ := fun a =>
    q θ a ^ 2 * t a - 2 * (q θ a * r a)
      + h * (q θ a ^ 2 * p θ a)
  have hH : IsLocal H := pairEnergy_isLocal Λ w
  have hA (a : S → Bool) : IsLocal (A a) :=
    isLocal_agreeOn S (extend S a)
  have hdep (s : ℝ) : DependsOn (X s) (S : Set Site) :=
    dependsOn_predict (K s) S B
  have hdep2 (s : ℝ) :
      DependsOn (fun σ => X s σ ^ 2) (S : Set Site) := by
    intro σ τ hστ
    have he : X s σ = X s τ := by
      apply hdep s
      exact hστ
    change X s σ ^ 2 = X s τ ^ 2
    rw [he]
  have hsq (s : ℝ) :
      couplingMean (K s) (fun σ => X s σ ^ 2) =
        ∑ a : S → Bool, q s a ^ 2 * p s a :=
    predDeriv_mean_partition (K s) S (hdep2 s)
  have hX2H :
      couplingMean (K θ) (fun σ => X θ σ ^ 2 * H σ) =
        ∑ a : S → Bool, q θ a ^ 2 * t a :=
    predDeriv_mean_partition_mul (K θ) S (hdep2 θ) hH
  have hXBH :
      couplingMean (K θ) (fun σ => X θ σ * B σ * H σ) =
        ∑ a : S → Bool, q θ a * r a := by
    simpa only [mul_assoc] using
      (predDeriv_mean_partition_mul (K θ) S (hdep θ)
        (predDeriv_local_mul hB hH))
  have hterm (a : S → Bool) :
      HasDerivWithinAt
        (fun s : ℝ => q s a ^ 2 * p s a)
        (d a) (Icc 0 1) θ := by
    have hx :
        HasDerivWithinAt
          (fun s : ℝ => q s a)
          (-(r a / p θ a - q θ a * (t a / p θ a)))
          (Icc 0 1) θ := by
      exact predDeriv_hasDerivWithinAt_predict hw hJ S hB hθ (extend S a)
    have hp :
        HasDerivWithinAt
          (fun s : ℝ => p s a)
          (-(t a - p θ a * h))
          (Icc 0 1) θ :=
      hasDerivWithinAt_couplingMean hw hJ (hA a) hθ
    have hp0 : p θ a ≠ 0 :=
      ne_of_gt (predDeriv_mass_pos (hJ θ hθ) S (extend S a))
    refine ((hx.pow 2).mul hp).congr_deriv ?_
    dsimp only [d, Pi.pow_apply]
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hp0] <;> ring
  have hsum :
      HasDerivWithinAt
        (fun s : ℝ => ∑ a : S → Bool, q s a ^ 2 * p s a)
        (∑ a : S → Bool, d a) (Icc 0 1) θ :=
    HasDerivWithinAt.fun_sum (fun a _ => hterm a)
  change HasDerivWithinAt
    (fun s : ℝ => couplingMean (K s) (fun σ => X s σ ^ 2))
    (couplingMean (K θ) (fun σ => X θ σ ^ 2 * H σ)
      - 2 * couplingMean (K θ) (fun σ => X θ σ * B σ * H σ)
      + h * couplingMean (K θ) (fun σ => X θ σ ^ 2))
    (Icc 0 1) θ
  refine (hsum.congr_deriv ?_).congr ?_ ?_
  · rw [hX2H, hXBH, hsq θ]
    dsimp only [d]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  · intro s hs
    exact hsq s
  · exact hsq θ

/--
The remaining finite-partition calculation. Its left-hand side has no norm,
square root, or parameter-dependent centred observable.
-/
private theorem predDeriv_variance_derivative
    {J : Site → Site → ℝ} {Λ : Finset Site}
    {w : Site → Site → ℝ} (hw : ∀ u v, ¬(u ∈ Λ ∧ v ∈ Λ) → w u v = 0)
    (hJ : ∀ θ ∈ Icc (0 : ℝ) 1, IsCoupling 0 criticalCoupling fun u v => J u v - θ * w u v)
    (S : Finset Site) {B : (Site → Bool) → ℝ} (hB : IsLocal B) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun s : ℝ =>
        couplingMean (fun u v => J u v - s * w u v)
          (fun σ => predict (fun u v => J u v - s * w u v) S B σ ^ 2)
        - couplingMean (fun u v => J u v - s * w u v) B ^ 2)
      ((couplingMean (fun u v => J u v - θ * w u v) fun σ =>
          predict (fun u v => J u v - θ * w u v) S (centred (fun u v => J u v - θ * w u v) B) σ ^ 2
            * centred (fun u v => J u v - θ * w u v) (pairEnergy Λ w) σ)
        - 2 * couplingMean (fun u v => J u v - θ * w u v) fun σ =>
          predict (fun u v => J u v - θ * w u v) S (centred (fun u v => J u v - θ * w u v) B) σ
            * centred (fun u v => J u v - θ * w u v) B σ
            * centred (fun u v => J u v - θ * w u v) (pairEnergy Λ w) σ)
      (Icc 0 1) θ := by
  have hq := predDeriv_prediction_secondMoment_derivative hw hJ S hB hθ
  have hm := hasDerivWithinAt_couplingMean hw hJ hB hθ
  refine (hq.sub (hm.pow 2)).congr_deriv ?_
  rw [predDeriv_centred_identity (hJ θ hθ) S hB (pairEnergy_isLocal Λ w)]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- With `x = predict S b`, `b = B - E B` and the centred energy `H - E H` of the change of the
couplings, the derivative of `‖x‖²` is `E[x² (H - E H)] - 2 E[x b (H - E H)]`. -/
theorem hasDerivWithinAt_couplingNorm_predict {J : Site → Site → ℝ} {Λ : Finset Site}
    {w : Site → Site → ℝ} (hw : ∀ u v, ¬(u ∈ Λ ∧ v ∈ Λ) → w u v = 0)
    (hJ : ∀ θ ∈ Icc (0 : ℝ) 1, IsCoupling 0 criticalCoupling fun u v => J u v - θ * w u v)
    (S : Finset Site) {B : (Site → Bool) → ℝ} (hB : IsLocal B) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun s : ℝ => couplingNorm (fun u v => J u v - s * w u v)
        (predict (fun u v => J u v - s * w u v) S (centred (fun u v => J u v - s * w u v) B)) ^ 2)
      ((couplingMean (fun u v => J u v - θ * w u v) fun σ =>
          predict (fun u v => J u v - θ * w u v) S (centred (fun u v => J u v - θ * w u v) B) σ ^ 2
            * centred (fun u v => J u v - θ * w u v) (pairEnergy Λ w) σ)
        - 2 * couplingMean (fun u v => J u v - θ * w u v) fun σ =>
          predict (fun u v => J u v - θ * w u v) S (centred (fun u v => J u v - θ * w u v) B) σ
            * centred (fun u v => J u v - θ * w u v) B σ
            * centred (fun u v => J u v - θ * w u v) (pairEnergy Λ w) σ)
      (Icc 0 1) θ := by
  refine (predDeriv_variance_derivative hw hJ S hB hθ).congr ?_ ?_
  · intro s hs
    exact predDeriv_norm_predict_centred_sq (hJ s hs) S hB
  · exact predDeriv_norm_predict_centred_sq (hJ θ hθ) S hB

end IsingMag
