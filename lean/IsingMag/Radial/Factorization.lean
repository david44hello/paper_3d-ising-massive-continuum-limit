-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.OverlapTransport

/-!
# The leading vector of one overlap on `v ⊗ Ω - Ω ⊗ v`

Overlaps with the tests `x_m ρ(|x|)` near the origin make from `v ⊗ Ω - Ω ⊗ v` a vector of two copies
whose component of the total energy `2 Δ + 1` is a nonzero combination of `P_n ⊗ σ - σ ⊗ P_n`, and whose
components of lower energy vanish.  So the orthogonality of `w` and `v` under an even number of overlaps
gives the orthogonality of `w ⊗ Ω - Ω ⊗ w` and all `P_n ⊗ σ - σ ⊗ P_n` under an odd number of overlaps.
This is the factorization of the pairings in the form in which it is used.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

section Setup

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

namespace RadialSetup

variable {s a b : ℝ}

/-! ### Components of an insertion along eigenvectors of low energy -/

/-- The odd part of a vector. -/
noncomputable def oddPart (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (x : H) : H :=
  (1 / 2 : ℝ) • (x - h.flipOp x)

theorem oddPart_odd (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (x : H) : IsSpinOdd vec (h.oddPart x) := by
  rw [h.spinOdd_iff, oddPart, map_smul, map_sub, h.flipOp_flipOp, ← smul_neg, neg_sub]

theorem oddPart_energy (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {l : ℝ} {x : H} (hx : HasEnergy Δ vec l x) :
    HasEnergy Δ vec l (h.oddPart x) := h.energy_of_scaleOp fun t ht ht1 => by
  rw [oddPart, map_smul, map_sub, ← h.flipOp_scaleOp ht ht1, h.scaleOp_of_energy hx ht ht1, map_smul,
    ← smul_sub, smul_comm]

/-- Pairings with odd vectors see only the odd part. -/
theorem inner_oddPart (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (x : H) {y : H} (hy : h.flipOp y = -y) :
    ⟪h.oddPart x, y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [oddPart, real_inner_smul_left, inner_sub_left, h.flipOp_symm, hy, inner_neg_right]
  ring

theorem flipOp_spinOp_even (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hsa : s < a) (hab : a ≤ b)
    (hb : b < 1) {v : H} (hv : IsSpinEven vec v) {g : OffTest}
    (hg : tsupport (g.1 : Space → ℝ) ⊆ closedShell a b) :
    h.flipOp (spinOp Δ Ψ s g v) = -spinOp Δ Ψ s g v := by
  rw [h.flipOp_spinOp hs hsa hab hb hg, h.spinEven_iff.mp hv]

theorem flipOp_single (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {g : OffTest}
    (hg : tsupport (g.1 : Space → ℝ) ⊆ unitBall) :
    h.flipOp (Ψ (MvPolynomial.X (0, g))) = -Ψ (MvPolynomial.X (0, g)) := by
  have h1 := h.flipOp_product (f := fun _ : Fin 1 => g) fun _ => hg
  rwa [spinProduct_one, pow_one, neg_one_smul] at h1

/-- The odd part of a vector of an energy below `Δ` vanishes. -/
theorem oddPart_eq_zero (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {l : ℝ} (hl : l < Δ) {x : H}
    (hx : HasEnergy Δ vec l x) : h.oddPart x = 0 :=
  h.eq_zero_of_low_energy hl.le (h.oddPart_energy hx) (h.oddPart_odd x)
    (h.inner_eq_zero_of_energy hl.ne (h.oddPart_energy hx) h.energy_spinZero)

/-- At the energy `Δ` the odd part is a multiple of `σ`. -/
theorem oddPart_eq_smul (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {x : H} (hx : HasEnergy Δ vec Δ x) :
    h.oddPart x = (⟪x, h.spinZero⟫_ℝ / point_pairConst Δ) • h.spinZero := by
  obtain ⟨r, C, -, -, -, hJ⟩ := h.spinExpansion
  have hc := (pairConst_pos Δ).ne'
  refine sub_eq_zero.mp (h.eq_zero_of_low_energy le_rfl (h.energy_of_scaleOp fun t ht ht1 => ?_) ?_ ?_)
  · rw [map_sub, map_smul, h.scaleOp_of_energy (h.oddPart_energy hx) ht ht1,
      (h.scaleOp_spinStates ht ht1).1, smul_sub, smul_comm]
  · rw [h.spinOdd_iff, map_sub, map_smul, h.spinOdd_iff.mp (h.oddPart_odd x), h.flipOp_spinStates.1,
      smul_neg]
    abel
  · rw [inner_sub_left, h.inner_oddPart x h.flipOp_spinStates.1, real_inner_smul_left, hJ.zero_zero,
      div_mul_cancel₀ _ hc, sub_self]

/-- The insertion of a spin with the test `x_m ρ(|x|)` along an eigenvector of energy between `Δ` and
`Δ + 1`. -/
theorem inner_spinOp_low (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hsa : s < a) (hab : a ≤ b)
    (hb : b < 1) {v : H} (hve : IsSpinEven vec v) (hv : IsProperRotationInvariant vec v) {ρ : OffTest}
    (hρ : tsupport (ρ.1 : Space → ℝ) ⊆ closedShell a b) (hρr : ∀ x y : Space, ‖x‖ = ‖y‖ → ρ.1 x = ρ.1 y)
    {l : ℝ} (hl0 : Δ ≤ l) (hl : l ≤ Δ + 1) {x : H} (hx : HasEnergy Δ vec l x) (m : Fin 3) :
    ⟪x, spinOp Δ Ψ s (coordTest m ρ) v⟫_ℝ
      = ⟪x, h.spinZero⟫_ℝ / point_pairConst Δ * ⟪h.spinZero, spinOp Δ Ψ s (coordTest m ρ) v⟫_ℝ
        + ∑ n, ⟪x, h.spinOne n⟫_ℝ / (2 * Δ * point_pairConst Δ)
          * ⟪h.spinOne n, spinOp Δ Ψ s (coordTest m ρ) v⟫_ℝ := by
  obtain ⟨r, C, -, -, -, hJ⟩ := h.spinExpansion
  have hc := pairConst_pos Δ
  have hΔ := h.delta_pos
  have hd : 2 * Δ * point_pairConst Δ ≠ 0 := by positivity
  have hg := (tsupport_coordTest m ρ).trans hρ
  have hflip := h.flipOp_spinOp_even hs hsa hab hb hve hg
  rw [← h.inner_oddPart x hflip]
  rcases hl0.eq_or_lt with hlΔ | hlΔ
  · subst hlΔ
    have h1 : ∀ n, ⟪x, h.spinOne n⟫_ℝ = 0 := fun n =>
      h.inner_eq_zero_of_energy (by linarith) hx (h.energy_spinOne n)
    simp only [h1, zero_div, zero_mul, Finset.sum_const_zero, add_zero]
    rw [h.oddPart_eq_smul hx, real_inner_smul_left]
  · have h0 : ⟪x, h.spinZero⟫_ℝ = 0 := h.inner_eq_zero_of_energy hlΔ.ne' hx h.energy_spinZero
    rw [h0, zero_div, zero_mul, zero_add]
    set y := h.oddPart x - ∑ n, (⟪x, h.spinOne n⟫_ℝ / (2 * Δ * point_pairConst Δ)) • h.spinOne n with hy
    have hyE : HasEnergy Δ vec l y := h.energy_of_scaleOp fun t ht ht1 => by
      rw [hy, map_sub, map_sum, h.scaleOp_of_energy (h.oddPart_energy hx) ht ht1, smul_sub,
        Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_smul, (h.scaleOp_spinStates ht ht1).2, smul_comm]
      by_cases hl1 : l = Δ + 1
      · rw [hl1]
      · rw [h.inner_eq_zero_of_energy hl1 hx (h.energy_spinOne n), zero_div, zero_smul, smul_zero,
          smul_zero]
    have hyo : IsSpinOdd vec y := by
      rw [h.spinOdd_iff, hy, map_sub, map_sum, h.spinOdd_iff.mp (h.oddPart_odd x)]
      simp only [map_smul, h.flipOp_spinStates.2, smul_neg, Finset.sum_neg_distrib]
      abel
    have hyP : ∀ k, ⟪y, h.spinOne k⟫_ℝ = 0 := fun k => by
      rw [hy, inner_sub_left, h.inner_oddPart x (h.flipOp_spinStates.2 k), sum_inner]
      simp only [real_inner_smul_left, hJ.one_one, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [div_mul_cancel₀ _ hd, sub_self]
    have h1 := h.inner_spinOp_coordTest_eq_zero hs hsa hab hb hv hρ hρr hl hyE hyo hyP m
    rw [hy, inner_sub_left, sum_inner, sub_eq_zero] at h1
    rw [h1]
    simp only [real_inner_smul_left]

/-! ### The leading vector -/

/-- The weights of the leading vector. -/
noncomputable def leadWeight (E : ℝ) (ρ : OffTest) (m n : Fin 3) : ℝ :=
  ∫ z, (coordTest m ρ).1 z * (z n * ‖z‖ ^ (-E))

/-- The leading vector for the test `x_m ρ(|x|)`. -/
noncomputable def leadVec (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (ρ : OffTest) (m : Fin 3) :
    UniformSpace.Completion (H ⊗[ℝ] H) :=
  ∑ n, leadWeight E ρ m n • (pairVec (h.spinOne n) h.spinZero - pairVec h.spinZero (h.spinOne n))

theorem inner_leadVec (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (ρ : OffTest) (m : Fin 3) (x y : H) :
    ⟪pairVec x y, h.leadVec ρ m⟫_ℝ = ∑ n, leadWeight E ρ m n
      * (⟪x, h.spinOne n⟫_ℝ * ⟪y, h.spinZero⟫_ℝ - ⟪x, h.spinZero⟫_ℝ * ⟪y, h.spinOne n⟫_ℝ) := by
  rw [leadVec, inner_sum]
  simp only [real_inner_smul_right, inner_sub_right, inner_pairVec]

theorem inner_leadVec_eq_zero (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (ρ : OffTest) (m : Fin 3) {l l' : ℝ}
    {x y : H} (hx : HasEnergy Δ vec l x) (hy : HasEnergy Δ vec l' y) (hl : l + l' ≠ 2 * Δ + 1) :
    ⟪pairVec x y, h.leadVec ρ m⟫_ℝ = 0 := by
  rw [h.inner_leadVec]
  refine Finset.sum_eq_zero fun n _ => ?_
  have h1 : ⟪x, h.spinOne n⟫_ℝ * ⟪y, h.spinZero⟫_ℝ = 0 := by
    by_cases h2 : l = Δ + 1
    · rw [h.inner_eq_zero_of_energy (l := l') (l' := Δ) (fun h3 => hl (by rw [h2, h3]; ring)) hy
        h.energy_spinZero, mul_zero]
    · rw [h.inner_eq_zero_of_energy h2 hx (h.energy_spinOne n), zero_mul]
  have h2 : ⟪x, h.spinZero⟫_ℝ * ⟪y, h.spinOne n⟫_ℝ = 0 := by
    by_cases h3 : l = Δ
    · rw [h.inner_eq_zero_of_energy (l := l') (l' := Δ + 1) (fun h4 => hl (by rw [h3, h4]; ring)) hy
        (h.energy_spinOne n), mul_zero]
    · rw [h.inner_eq_zero_of_energy h3 hx h.energy_spinZero, zero_mul]
  rw [h1, h2, sub_zero, mul_zero]

/-- A test `x_m ρ` cut into pieces with supports in small balls, with the operators of the overlaps. -/
structure IsOverlapCut (Δ s a b : ℝ) (Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H))
    (Q : OffTest → (Fin 2 → TemperedField) → ℝ) (g : OffTest) {N : ℕ} (x : Fin N → Space) (r : ℝ)
    (φ : Fin N → OffTest)
    (T : Fin N → UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)) :
    Prop where
  pos : 0 < r
  sum : ∑ i, φ i = g
  ball : ∀ i, Metric.closedBall (x i) (2 * r) ⊆ closedShell a b
  supp : ∀ i, tsupport ((φ i).1 : Space → ℝ) ⊆ Metric.ball (x i) r
  op : ∀ i, IsMeanOperator Δ Ψ₂ s (Q (φ i)) (T i)

/-- The matrix elements of the overlaps with a cut test on `v ⊗ Ω`. -/
theorem sum_inner_overlap (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hsa : s < a) (hab : a ≤ b)
    (hb : b < 1) {g : OffTest} {N : ℕ} {x : Fin N → Space} {r : ℝ} {φ : Fin N → OffTest}
    {T : Fin N → UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
    (hcut : IsOverlapCut Δ s a b Ψ₂ Q g x r φ T) (v y : H) {l : ℝ} (hl : l < Δ + 2) {y' : H}
    (hy' : HasEnergy Δ vec l y') :
    ∑ i, ⟪pairVec y y', T i (pairVec v (Ψ 1))⟫_ℝ
      = ⟪y', h.spinZero⟫_ℝ * ⟪y, spinOp Δ Ψ s g v⟫_ℝ
        + ∑ n, ⟪y', h.spinOne n⟫_ℝ * ⟪y, spinOp Δ Ψ s (coordTest n g) v⟫_ℝ := by
  have hφs : ∀ i, tsupport ((φ i).1 : Space → ℝ) ⊆ closedShell a b := fun i =>
    ((hcut.supp i).trans (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [hcut.pos])))).trans (hcut.ball i)
  have h1 : ∀ i, ⟪pairVec y y', T i (pairVec v (Ψ 1))⟫_ℝ
      = ⟪y', h.spinZero⟫_ℝ * ⟪y, spinOp Δ Ψ s (φ i) v⟫_ℝ
        + ∑ n, ⟪y', h.spinOne n⟫_ℝ * ⟪y, spinOp Δ Ψ s (coordTest n (φ i)) v⟫_ℝ := fun i =>
    h.inner_overlap_vacuum hs hsa hab hb hcut.pos (hcut.ball i) (hcut.supp i) (hcut.op i)
      (fun z hz0 hz1 => h.inner_spinAt_of_energy hl hy' hz0 hz1) v
  have h2 : ⟪y, spinOp Δ Ψ s g v⟫_ℝ = ∑ i, ⟪y, spinOp Δ Ψ s (φ i) v⟫_ℝ := by
    rw [← hcut.sum, h.spinOp_sum hs hsa hab hb _ _ fun i _ => hφs i, ContinuousLinearMap.sum_apply,
      inner_sum]
  have h3 : ∀ n, ⟪y, spinOp Δ Ψ s (coordTest n g) v⟫_ℝ
      = ∑ i, ⟪y, spinOp Δ Ψ s (coordTest n (φ i)) v⟫_ℝ := fun n => by
    have h4 : coordTest n g = ∑ i, coordTest n (φ i) := offTest_ext fun z => by
      rw [offTest_sum, SchwartzMap.sum_apply]
      simp only [coordTest_apply]
      rw [← Finset.mul_sum, ← hcut.sum, offTest_sum, SchwartzMap.sum_apply]
    rw [h4, h.spinOp_sum hs hsa hab hb _ _ fun i _ => (tsupport_coordTest n _).trans (hφs i),
      ContinuousLinearMap.sum_apply, inner_sum]
  simp only [h1, h2, h3]
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ => (Finset.mul_sum _ _ _).symm

/-- Up to the total energy `2 Δ + 1` the overlaps with the test `x_m ρ(|x|)` make from
`v ⊗ Ω - Ω ⊗ v` a nonzero multiple of the leading vector. -/
theorem inner_overlap_wedge (h : RadialSetup Δ E vec Ψ Ψ₂ Q) (hs : 0 < s) (hsa : s < a) (hab : a ≤ b)
    (hb : b < 1) {v : H} (hve : IsSpinEven vec v) (hv : IsProperRotationInvariant vec v) {C : ℝ}
    (hC : HasPairCoupling Δ vec E v C) {ρ : OffTest} (hρ : tsupport (ρ.1 : Space → ℝ) ⊆ closedShell a b)
    (hρr : ∀ x y : Space, ‖x‖ = ‖y‖ → ρ.1 x = ρ.1 y) (m : Fin 3) {N : ℕ} {x₀ : Fin N → Space} {r : ℝ}
    {φ : Fin N → OffTest}
    {T : Fin N → UniformSpace.Completion (H ⊗[ℝ] H) →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
    (hcut : IsOverlapCut Δ s a b Ψ₂ Q (coordTest m ρ) x₀ r φ T) {l l' : ℝ} {x y : H}
    (hx : HasEnergy Δ vec l x) (hy : HasEnergy Δ vec l' y) (hl : l + l' ≤ 2 * Δ + 1) :
    ⟪pairVec x y, ∑ i, T i (wedgeVacuum vec v)⟫_ℝ
      = -(E * C * s ^ E) / (2 * Δ * point_pairConst Δ) * ⟪pairVec x y, h.leadVec ρ m⟫_ℝ := by
  have hc := pairConst_pos Δ
  have hΔ := h.delta_pos
  have hφs : ∀ i, tsupport ((φ i).1 : Space → ℝ) ⊆ closedShell a b := fun i =>
    ((hcut.supp i).trans (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [hcut.pos])))).trans (hcut.ball i)
  have hg := (tsupport_coordTest m ρ).trans hρ
  have hgn : ∀ n, tsupport ((coordTest n (coordTest m ρ)).1 : Space → ℝ) ⊆ closedShell a b := fun n =>
    (tsupport_coordTest n _).trans hg
  -- exchange of the copies
  have hswap : ∀ i, ⟪pairVec x y, T i (pairVec (Ψ 1) v)⟫_ℝ
      = ⟪pairVec y x, T i (pairVec v (Ψ 1))⟫_ℝ := fun i =>
    h.inner_overlapOp_swap hs hsa hab hb (x := fun _ : Fin 1 => x₀ i) hcut.pos
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => hcut.ball i) (φ := fun _ => φ i)
      (fun _ => hcut.supp i) (meanOperator_fin_one (φ := fun _ => φ i) (hcut.op i)) x y (Ψ 1) v
  have hsplit : ⟪pairVec x y, ∑ i, T i (wedgeVacuum vec v)⟫_ℝ
      = ∑ i, ⟪pairVec x y, T i (pairVec v (Ψ 1))⟫_ℝ
        - ∑ i, ⟪pairVec y x, T i (pairVec v (Ψ 1))⟫_ℝ := by
    rw [inner_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.wedgeVacuum_eq, map_sub, inner_sub_right, hswap]
  -- a factor of an energy below `Δ` gives zero
  have hlow : ∀ {l : ℝ} {z : H}, HasEnergy Δ vec l z → l < Δ → ∀ z' : H,
      (∑ i, ⟪pairVec z z', T i (pairVec v (Ψ 1))⟫_ℝ = 0) ∧
        ∑ i, ⟪pairVec z' z, T i (pairVec v (Ψ 1))⟫_ℝ = 0 := fun {l z} hz hlz z' => by
    have h0 := h.oddPart_eq_zero hlz hz
    constructor
    · refine Finset.sum_eq_zero fun i _ => ?_
      refine h.inner_overlap_vacuum_eq_zero hs hsa hab hb (U := Metric.ball (x₀ i) r)
        Metric.isOpen_ball (Metric.ball_subset_closedBall.trans
          ((Metric.closedBall_subset_closedBall (by linarith [hcut.pos])).trans (hcut.ball i)))
        (hcut.supp i) (hcut.op i) (Or.inl fun f hf => ?_)
      rw [← h.inner_oddPart z (h.flipOp_spinOp_even hs hsa hab hb hve hf), h0, inner_zero_left]
    · refine Finset.sum_eq_zero fun i _ => ?_
      refine h.inner_overlap_vacuum_eq_zero hs hsa hab hb (U := Metric.ball (x₀ i) r)
        Metric.isOpen_ball (Metric.ball_subset_closedBall.trans
          ((Metric.closedBall_subset_closedBall (by linarith [hcut.pos])).trans (hcut.ball i)))
        (hcut.supp i) (hcut.op i) (Or.inr fun f hf => ?_)
      rw [← h.inner_oddPart z (h.flipOp_single (hf.trans (closedShell_subset_unitBall hb))), h0,
        inner_zero_left]
  have horth : ∀ {l : ℝ} {z : H}, HasEnergy Δ vec l z → l < Δ →
      ⟪z, h.spinZero⟫_ℝ = 0 ∧ ∀ n, ⟪z, h.spinOne n⟫_ℝ = 0 := fun hz hlz =>
    ⟨h.inner_eq_zero_of_energy hlz.ne hz h.energy_spinZero, fun n =>
      h.inner_eq_zero_of_energy (by linarith) hz (h.energy_spinOne n)⟩
  rcases lt_or_ge l Δ with hlx | hlx
  · rw [hsplit, (hlow hx hlx y).1, (hlow hx hlx y).2, h.inner_leadVec]
    simp only [(horth hx hlx).1, (horth hx hlx).2, zero_mul, sub_zero, mul_zero, Finset.sum_const_zero]
  rcases lt_or_ge l' Δ with hly | hly
  · rw [hsplit, (hlow hy hly x).1, (hlow hy hly x).2, h.inner_leadVec]
    simp only [(horth hy hly).1, (horth hy hly).2, mul_zero, sub_zero, Finset.sum_const_zero]
  -- the values of the insertions
  have hval := h.inner_spinStates_spinOp hs hsa hab hb hC hg
  have hD : ∀ n, ⟪h.spinZero, spinOp Δ Ψ s (coordTest n (coordTest m ρ)) v⟫_ℝ
      = C * s ^ E * leadWeight E ρ m n := fun n => by
    rw [(h.inner_spinStates_spinOp hs hsa hab hb hC (hgn n)).1, leadWeight]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change (z n * (coordTest m ρ).1 z) * ‖z‖ ^ (-E) = (coordTest m ρ).1 z * (z n * ‖z‖ ^ (-E))
    ring
  have hB : ∀ n, ⟪h.spinOne n, spinOp Δ Ψ s (coordTest m ρ) v⟫_ℝ
      = C * (2 * Δ - E) * s ^ E * leadWeight E ρ m n := hval.2
  -- the second sums
  have hsecond : ∀ {l l' : ℝ} {z z' : H}, HasEnergy Δ vec l z → HasEnergy Δ vec l' z' → Δ ≤ l →
      l + l' ≤ 2 * Δ + 1 → ∀ n, ⟪z', h.spinOne n⟫_ℝ
        * ⟪z, spinOp Δ Ψ s (coordTest n (coordTest m ρ)) v⟫_ℝ
        = ⟪z', h.spinOne n⟫_ℝ * (⟪z, h.spinZero⟫_ℝ / point_pairConst Δ * (C * s ^ E * leadWeight E ρ m n)) := by
    intro l l' z z' hz hz' hlz hll n
    by_cases h1 : l' = Δ + 1
    · have h2 : l = Δ := by linarith
      subst h2
      rw [← h.inner_oddPart z (h.flipOp_spinOp_even hs hsa hab hb hve (hgn n)),
        h.oddPart_eq_smul hz, real_inner_smul_left, hD]
    · rw [h.inner_eq_zero_of_energy h1 hz' (h.energy_spinOne n), zero_mul, zero_mul]
  rw [hsplit, h.sum_inner_overlap hs hsa hab hb hcut v x (by linarith) hy,
    h.sum_inner_overlap hs hsa hab hb hcut v y (by linarith) hx,
    h.inner_spinOp_low hs hsa hab hb hve hv hρ hρr hlx (by linarith) hx m,
    h.inner_spinOp_low hs hsa hab hb hve hv hρ hρr hly (by linarith) hy m,
    Finset.sum_congr rfl fun n _ => hsecond hx hy hlx hl n,
    Finset.sum_congr rfl fun n _ => hsecond hy hx hly (by linarith) n, h.inner_leadVec]
  simp only [hB, Fin.sum_univ_three]
  field_simp
  ring

end RadialSetup

end Setup

end IsingMag
