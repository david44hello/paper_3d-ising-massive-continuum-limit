-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.FilterMaps

/-!
# Symmetries of functions of smeared spins and overlaps

If two families of functions are limits in mean of the same polynomials before and after a change of the
tests, then means of functions of a polynomial and of these families agree.  The overlap field is such a
family for the inversion, for scalings, for rotations, for the exchange of the two copies and, up to
sign, for the sign change of one copy.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace

namespace IsingMag

namespace OverlapFilter

variable {Δ : ℝ} {n : ℕ}

/-- Convergence in mean gives a subsequence that converges almost everywhere. -/
theorem exists_subseq_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : ℕ → α → ℝ}
    (hg : ∀ k, Integrable (g k) μ) (h : Tendsto (fun k => ∫ x, |g k x| ∂μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun k => g (ns k) x) atTop (𝓝 0) := by
  have h1 : TendstoInMeasure μ g atTop fun _ => (0 : ℝ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
    have h2 : (fun k => eLpNorm (g k - fun _ => (0 : ℝ)) 1 μ)
        = fun k => ENNReal.ofReal (∫ x, |g k x| ∂μ) := by
      funext k
      have h3 : (g k - fun _ => (0 : ℝ)) = g k := by funext x; simp
      rw [h3, eLpNorm_one_eq_lintegral_enorm (hg k).aestronglyMeasurable, ← ofReal_integral_norm_eq_lintegral_enorm (hg k)]
      rfl
    rw [h2, ← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal h
  exact h1.exists_seq_tendsto_ae

/-- `q` and `q'` are limits in mean of the same polynomials before and after the change of tests. -/
def Transports (σ : Fin n → Fin n) (θ : Fin n → OffTest → OffTest)
    (q q' : (Fin n → TemperedField) → ℝ) : Prop :=
  Integrable q (copiesLaw (Fin n)) ∧ Integrable q' (copiesLaw (Fin n)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ p : FieldPoly (Fin n), ∫ ω, |q ω - fieldEval p ω| ∂copiesLaw (Fin n) < ε ∧
      ∫ ω, |q' ω - fieldEval (twist σ θ p) ω| ∂copiesLaw (Fin n) < ε

theorem poly_integrable' (hint : PolyIntegrable) (p : FieldPoly (Fin n)) :
    Integrable (fieldEval p) (copiesLaw (Fin n)) :=
  memLp_one_iff_integrable.mp ((hint n p).2 1 (by norm_num))

/-- The mean of a function of a polynomial and of transported functions does not change. -/
theorem integral_transport (hin : CriticalInputs Δ) (hint : PolyIntegrable)
    (σ : Equiv.Perm (Fin n)) {θ : Fin n → OffTest → OffTest} (hθ : ∀ i, KeepsMoments (θ i)) {m : ℕ}
    {q q' : Fin m → (Fin n → TemperedField) → ℝ} (hq : ∀ j, Transports σ θ (q j) (q' j))
    (P : FieldPoly (Fin n)) {F : ℝ → (Fin m → ℝ) → ℝ}
    (hF : Continuous fun y : ℝ × (Fin m → ℝ) => F y.1 y.2) {C : ℝ}
    (hb : ∀ a y, |F a y| ≤ C * (1 + |a|)) :
    ∫ ω, F (fieldEval (twist σ θ P) ω) (fun j => q' j ω) ∂copiesLaw (Fin n)
      = ∫ ω, F (fieldEval P ω) (fun j => q j ω) ∂copiesLaw (Fin n) := by
  set μ := copiesLaw (Fin n) with hμ
  have hpos (k : ℕ) : (0 : ℝ) < 1 / (k + 1) := by positivity
  choose p hp hp' using fun j (k : ℕ) => (hq j).2.2 (1 / (k + 1)) (hpos k)
  have hi (j : Fin m) (k : ℕ) : Integrable (fun ω => |q j ω - fieldEval (p j k) ω|) μ :=
    ((hq j).1.sub (poly_integrable' hint _)).abs
  have hi' (j : Fin m) (k : ℕ) :
      Integrable (fun ω => |q' j ω - fieldEval (twist σ θ (p j k)) ω|) μ :=
    ((hq j).2.1.sub (poly_integrable' hint _)).abs
  let g : ℕ → (Fin n → TemperedField) → ℝ := fun k ω =>
    ∑ j, (|q j ω - fieldEval (p j k) ω| + |q' j ω - fieldEval (twist σ θ (p j k)) ω|)
  have hg0 (k : ℕ) (ω) : 0 ≤ g k ω := Finset.sum_nonneg fun j _ => by positivity
  have hgi (k : ℕ) : Integrable (g k) μ :=
    integrable_finset_sum _ fun j _ => (hi j k).add (hi' j k)
  have hglim : Tendsto (fun k => ∫ ω, |g k ω| ∂μ) atTop (𝓝 0) := by
    have hbound (k : ℕ) : ∫ ω, |g k ω| ∂μ ≤ (2 * m) * (1 / ((k : ℝ) + 1)) := by
      simp only [abs_of_nonneg (hg0 k _)]
      have hsum := integral_finset_sum (μ := μ) (Finset.univ : Finset (Fin m))
        fun j _ => (hi j k).add (hi' j k)
      refine hsum.le.trans ?_
      refine (Finset.sum_le_sum fun j _ => ?_).trans (b := ∑ _j : Fin m, 2 * (1 / ((k : ℝ) + 1)))
        (by simp; ring_nf; rfl)
      have hadd := integral_add (hi j k) (hi' j k)
      refine hadd.le.trans ?_
      linarith [hp j k, hp' j k]
    refine squeeze_zero (fun k => integral_nonneg fun ω => abs_nonneg _) hbound ?_
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * (m : ℝ))
  obtain ⟨ns, -, hns⟩ := exists_subseq_ae hgi hglim
  have hae : ∀ᵐ ω ∂μ, ∀ j, Tendsto (fun k => fieldEval (p j (ns k)) ω) atTop (𝓝 (q j ω)) ∧
      Tendsto (fun k => fieldEval (twist σ θ (p j (ns k))) ω) atTop (𝓝 (q' j ω)) := by
    filter_upwards [hns] with ω hω j
    have h1 (k : ℕ) : |q j ω - fieldEval (p j (ns k)) ω|
        + |q' j ω - fieldEval (twist σ θ (p j (ns k))) ω| ≤ g (ns k) ω :=
      Finset.single_le_sum (f := fun j => |q j ω - fieldEval (p j (ns k)) ω|
        + |q' j ω - fieldEval (twist σ θ (p j (ns k))) ω|) (fun j _ => by positivity)
        (Finset.mem_univ j)
    constructor
    · refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hω)
      rw [dist_comm, Real.dist_eq]
      linarith [h1 k, abs_nonneg (q' j ω - fieldEval (twist σ θ (p j (ns k))) ω)]
    · refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hω)
      rw [dist_comm, Real.dist_eq]
      linarith [h1 k, abs_nonneg (q j ω - fieldEval (p j (ns k)) ω)]
  have hFm : Measurable fun y : ℝ × (Fin m → ℝ) => F y.1 y.2 := hF.measurable
  have hlim (P : FieldPoly (Fin n)) (r : Fin m → ℕ → FieldPoly (Fin n))
      (q : Fin m → (Fin n → TemperedField) → ℝ)
      (h : ∀ᵐ ω ∂μ, ∀ j, Tendsto (fun k => fieldEval (r j k) ω) atTop (𝓝 (q j ω))) :
      Tendsto (fun k => ∫ ω, F (fieldEval P ω) (fun j => fieldEval (r j k) ω) ∂μ) atTop
        (𝓝 (∫ ω, F (fieldEval P ω) (fun j => q j ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => C * (1 + |fieldEval P ω|))
      (fun k => ?_) (((integrable_const _).add (poly_integrable' hint P).abs).const_mul C)
      (fun k => Eventually.of_forall fun ω => hb _ _) ?_
    · exact (hFm.comp ((hint n P).1.prodMk
        (measurable_pi_iff.mpr fun j => (hint n (r j k)).1))).aestronglyMeasurable
    · filter_upwards [h] with ω hω
      exact (hF.tendsto (fieldEval P ω, fun j => q j ω)).comp
        (tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr hω))
  have h1 := hlim P (fun j k => p j (ns k)) q (hae.mono fun ω h j => (h j).1)
  have h2 := hlim (twist σ θ P) (fun j k => twist σ θ (p j (ns k))) q'
    (hae.mono fun ω h j => (h j).2)
  refine tendsto_nhds_unique (h2.congr fun k => ?_) h1
  simp only [eval_twist]
  exact integral_twist hin σ hθ
    (F := fun c => F (configEval P c) fun j => configEval (p j (ns k)) c)
    (hFm.comp ((measurable_configEval P).prodMk
      (measurable_pi_iff.mpr fun j => measurable_configEval (p j (ns k)))))

/-- The first absolute moment is small if the second moment is small. -/
theorem integral_abs_lt_of_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) {ε : ℝ} (hε : 0 < ε)
    (h : ∫ x, f x ^ 2 ∂μ < ε ^ 2) : ∫ x, |f x| ∂μ < ε := by
  have hsq : Integrable (fun x => f x ^ 2) μ := hf.integrable_sq
  have h2 : ∫ x, |f x| ∂μ ≤ ∫ x, (ε / 2 + (2 * ε)⁻¹ * f x ^ 2) ∂μ := by
    refine integral_mono (hf.integrable (by norm_num)).abs
      ((integrable_const _).add (hsq.const_mul _)) fun x => ?_
    have h3 : 0 ≤ (2 * ε)⁻¹ * (|f x| - ε) ^ 2 := by positivity
    have h4 : (2 * ε)⁻¹ * (|f x| - ε) ^ 2 = ε / 2 + (2 * ε)⁻¹ * f x ^ 2 - |f x| := by
      rw [sub_sq, sq_abs]
      field_simp
      ring
    change |f x| ≤ ε / 2 + (2 * ε)⁻¹ * f x ^ 2
    linarith
  rw [integral_add (integrable_const _) (hsq.const_mul _), integral_const_mul] at h2
  simp only [integral_const, probReal_univ, one_smul, smul_eq_mul, one_mul] at h2
  have h5 : (2 * ε)⁻¹ * ∫ x, f x ^ 2 ∂μ < (2 * ε)⁻¹ * ε ^ 2 :=
    mul_lt_mul_of_pos_left h (by positivity)
  have h6 : (2 * ε)⁻¹ * ε ^ 2 = ε / 2 := by field_simp
  linarith

variable {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

/-- The overlaps are transported, if the errors in mean square of approximations by sums of pairs
agree. -/
theorem overlap_transports (hov : IsOverlapField Δ Q) (hint : PolyIntegrable)
    {σ : Fin 2 → Fin 2} {θ : Fin 2 → OffTest → OffTest} {φ : OffTest}
    {q' : (Fin 2 → TemperedField) → ℝ} (hq' : MemLp q' 2 (copiesLaw (Fin 2)))
    (h : ∀ p, IsPairSum univ p → ∫ ω, (q' ω - fieldEval (twist σ θ p) ω) ^ 2 ∂copiesLaw (Fin 2)
      = ∫ ω, (Q φ ω - fieldEval p ω) ^ 2 ∂copiesLaw (Fin 2)) : Transports σ θ (Q φ) q' := by
  refine ⟨(hov.memLp φ).integrable (by norm_num), hq'.integrable (by norm_num), fun ε hε => ?_⟩
  obtain ⟨p, hp, hp2⟩ := hov.approx φ univ isOpen_univ (subset_univ _) (ε ^ 2) (by positivity)
  refine ⟨p, integral_abs_lt_of_sq ((hov.memLp φ).sub ((hint 2 p).2 2 (by norm_num))) hε hp2,
    integral_abs_lt_of_sq (hq'.sub ((hint 2 _).2 2 (by norm_num))) hε ?_⟩
  exact (h p hp).trans_lt hp2

theorem overlap_inversion (hov : IsOverlapField Δ Q) (hint : PolyIntegrable) (φ : OffTest) :
    Transports id (fun _ => invMap Δ) (Q φ) (Q (invMap (2 * Δ) φ)) :=
  overlap_transports hov hint (hov.memLp _) fun p hp =>
    hov.inverted (invMap Δ) (invMap_spec Δ) φ _ (fun x hx => by
      rw [invMap_spec (2 * Δ) φ x hx, show 2 * (2 * Δ) - 6 = 4 * Δ - 6 by ring]) p hp

theorem overlap_scaling (hov : IsOverlapField Δ Q) (hint : PolyIntegrable) {s : ℝ} (hs : 0 < s)
    (φ : OffTest) :
    Transports id (fun _ => scaleMap Δ s) (Q φ) (Q (scaleMap (2 * Δ) s φ)) :=
  overlap_transports hov hint (hov.memLp _) fun p hp =>
    hov.scaled s hs (scaleMap Δ s) (scaleMap_spec Δ hs) φ _ (scaleMap_spec (2 * Δ) hs φ) p hp

theorem overlap_rotation (hov : IsOverlapField Δ Q) (hint : PolyIntegrable)
    (g : Space ≃ₗᵢ[ℝ] Space) (φ : OffTest) :
    Transports id (fun _ => rotMap g) (Q φ) (Q (rotMap g φ)) :=
  overlap_transports hov hint (hov.memLp _) fun p hp =>
    hov.rotated g (rotMap g) (rotMap_spec g) φ _ (rotMap_spec g φ) p hp

theorem overlap_swap (hov : IsOverlapField Δ Q) (hint : PolyIntegrable) (φ : OffTest) :
    Transports (Equiv.swap (0 : Fin 2) 1) (fun _ => id) (Q φ) (Q φ) :=
  overlap_transports hov hint (hov.memLp _) fun p hp => hov.exchanged φ p hp

/-- The sign change of one of the two copies changes the sign of the overlap. -/
theorem overlap_flip (hov : IsOverlapField Δ Q) (hint : PolyIntegrable) (i : Fin 2) (φ : OffTest) :
    Transports id (flipTest {i}) (Q φ) (fun ω => -Q φ ω) := by
  refine overlap_transports hov hint (hov.memLp φ).neg fun p hp => ?_
  obtain ⟨N, c, f, g, -, rfl⟩ := hp
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have h : fieldEval (twist id (flipTest {i})
      (∑ k, MvPolynomial.C (c k) * (MvPolynomial.X (0, f k) * MvPolynomial.X (1, g k)))) ω
      = -fieldEval (∑ k, MvPolynomial.C (c k) *
        (MvPolynomial.X ((0 : Fin 2), f k) * MvPolynomial.X (1, g k))) ω := by
    simp only [twist, map_sum, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, eval_sum,
      eval_mul, eval_C, eval_X, id]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    fin_cases i
    · rw [flipTest_mem (by simp), flipTest_notMem (by simp)]
      simp [negTest_apply]
    · rw [flipTest_notMem (by simp), flipTest_mem (by simp)]
      simp [negTest_apply]
  change (-Q φ ω - _) ^ 2 = _
  rw [h]
  ring

end OverlapFilter

end IsingMag
