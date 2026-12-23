-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.OverlapMollified

/-!
# The overlap field of two copies

The mollified overlaps converge in mean square (`exists_overlap_limit`).  The mean square distance of
the limit to a sum of products of one smeared spin of each copy is `overlapError`, an expression in the
pair function alone, and it is also the limit of the mean square distances of the lattice overlap sums
(`tendsto_overlapError`).
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ENNReal

namespace IsingMag

variable {Δ : ℝ}

/-! ### Sums of products of one smeared spin of each copy -/

/-- The polynomial `∑ aᵢ Φ₀(fᵢ) Φ₁(gᵢ)`. -/
noncomputable def pairPoly {N : ℕ} (a : Fin N → ℝ) (f g : Fin N → OffTest) : FieldPoly (Fin 2) :=
  ∑ i, MvPolynomial.C (a i) * (MvPolynomial.X (0, f i) * MvPolynomial.X (1, g i))

theorem fieldEval_pairPoly {N : ℕ} (a : Fin N → ℝ) (f g : Fin N → OffTest)
    (ω : Fin 2 → TemperedField) :
    fieldEval (pairPoly a f g) ω = ∑ i, a i * (ω 0 (f i).1 * ω 1 (g i).1) := by
  simp [pairPoly]

/-- The mean square distance of the overlap field to a sum of products, as an expression in the pair
function `c |x - y| ^ (-2 Δ)`. -/
noncomputable def overlapError (Δ c : ℝ) (φ : Space → ℝ) {N : ℕ} (a : Fin N → ℝ)
    (f g : Fin N → OffTest) : ℝ :=
  c ^ 2 * (∫ x, φ x * powerPot (2 * (2 * Δ)) φ x)
    - 2 * ∑ i, a i * (c ^ 2 * ∫ x, φ x * (powerPot (2 * Δ) (f i).1 x * powerPot (2 * Δ) (g i).1 x))
    + fieldMean (pairPoly a f g * pairPoly a f g)

theorem mapTests_pairPoly (θ : OffTest → OffTest) {N : ℕ} (a : Fin N → ℝ) (f g : Fin N → OffTest) :
    mapTests θ (pairPoly a f g) = pairPoly a (fun i => θ (f i)) fun i => θ (g i) := by
  simp [pairPoly, mapTests, map_sum]

/-- The mean square distance is conformally invariant. -/
theorem overlapError_conformal {T : Space → Space} {l : Space → ℝ} (h : IsConformal T l) (c : ℝ)
    {θ : OffTest → OffTest}
    (hθ : ∀ f : OffTest, ∀ y, y ≠ 0 → (θ f).1 y = l y ^ (3 - 2 * Δ / 2) * f.1 (T y))
    (hmean : ∀ p : FieldPoly (Fin 2), fieldMean (mapTests θ p) = fieldMean p)
    {φ φ' : Space → ℝ} (hφ : ∀ y, y ≠ 0 → φ' y = l y ^ (3 - 2 * Δ) * φ (T y))
    {N : ℕ} (a : Fin N → ℝ) (f g : Fin N → OffTest) :
    overlapError Δ c φ' a (fun i => θ (f i)) (fun i => θ (g i)) = overlapError Δ c φ a f g := by
  rw [overlapError, overlapError, h.energy_eq (2 * Δ) hφ, ← mapTests_pairPoly, ← map_mul, hmean]
  congr 2
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.insertion_eq (2 * Δ) hφ (hθ (f i)) (hθ (g i))]

/-- The constant of the critical pair function. -/
def IsPairConstant (Δ c : ℝ) : Prop := 0 < c ∧
  ∀ f g : 𝓢(Space, ℝ), Tendsto (fun R => latticeMoment criticalCorr R ![⇑f, ⇑g]) atTop
    (𝓝 (c * ∫ x : Space × Space, f x.1 * g x.2 * ‖x.1 - x.2‖ ^ (-(2 * Δ))))

theorem exists_pairConstant (hin : CriticalInputs Δ) : ∃ c, IsPairConstant Δ c := hin.limit.pair

/-! ### The lattice overlap -/

/-- The mean square distances of the lattice overlap sums to a sum of products converge. -/
theorem tendsto_overlapError (hin : CriticalInputs Δ) {c : ℝ} (hc : IsPairConstant Δ c) (φ : OffTest)
    {N : ℕ} (a : Fin N → ℝ) (f g : Fin N → OffTest) :
    Tendsto (fun R => ∫ σ, (radial_latticeOverlap R φ.1 σ
      - fieldEval (pairPoly a f g) (blockPair R σ)) ^ 2 ∂pairState) atTop
      (𝓝 (overlapError Δ c φ.1 a f g)) := by
  have h1 := tendsto_overlap_sq hin hc.2 φ.1.continuous φ.2.1
  have h2 := tendsto_finsetSum Finset.univ fun i _ =>
    (tendsto_overlap_mul hin hc.2 φ.1.continuous φ.2.1 (f i).2.1 (g i).2.1).const_mul (a i)
  have h3 := tendsto_fieldEval hin (pairPoly a f g * pairPoly a f g)
  refine ((h1.sub (h2.const_mul 2)).add h3).congr' ((eventually_ge_atTop 1).mono fun R hR => ?_)
  have hQ := continuous_latticeOverlap R φ.1
  have hX := fun (i : Fin 2) (u : 𝓢(Space, ℝ)) => continuous_blockPair_apply hR i u
  have hP := continuous_fieldEval_blockPair hR (pairPoly a f g)
  have hL : ∀ {F : (Fin 2 → Site → Bool) → ℝ}, Continuous F → MemLp F 2 pairState := fun hF =>
    (memLp_two_iff_integrable_sq hF.measurable.aestronglyMeasurable).mpr
      (integrable_pairState (hF.pow 2))
  have hprod : ∀ i, Integrable (fun σ => a i * (radial_latticeOverlap R φ.1 σ
      * (blockField (criticalScale R) R (σ 0) (f i).1 * blockField (criticalScale R) R (σ 1) (g i).1)))
        pairState := fun i =>
    integrable_pairState (continuous_const.mul (hQ.mul ((hX 0 (f i).1).mul (hX 1 (g i).1))))
  have hcross : ∫ σ, radial_latticeOverlap R φ.1 σ * fieldEval (pairPoly a f g) (blockPair R σ) ∂pairState
      = ∑ i, a i * ∫ σ, radial_latticeOverlap R φ.1 σ * (blockField (criticalScale R) R (σ 0) (f i).1
          * blockField (criticalScale R) R (σ 1) (g i).1) ∂pairState := by
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => hprod i]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    change radial_latticeOverlap R φ.1 σ * fieldEval (pairPoly a f g) (blockPair R σ) = _
    rw [fieldEval_pairPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change radial_latticeOverlap R φ.1 σ * (a i * (blockField (criticalScale R) R (σ 0) (f i).1
        * blockField (criticalScale R) R (σ 1) (g i).1)) = _
    ring
  refine Eq.trans ?_ (integral_sub_sq (hL hQ) (hL hP)).symm
  rw [hcross]
  simp only [fieldEval_mul, sq]

/-! ### The means of mollified overlaps -/

theorem memLp_field_mul (hin : CriticalInputs Δ) (f g : 𝓢(Space, ℝ)) :
    MemLp (fun ω : Fin 2 → TemperedField => ω 0 f * ω 1 g) 2 (copiesLaw (Fin 2)) := by
  have hmeas : Measurable fun ω : Fin 2 → TemperedField => ω 0 f * ω 1 g :=
    ((continuous_field_apply f).measurable.comp (measurable_pi_apply 0)).mul
      ((continuous_field_apply g).measurable.comp (measurable_pi_apply 1))
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
  simp only [mul_pow]
  exact integrable_two_copies (radial_memLp_smear hin f ENNReal.ofNat_ne_top).integrable_sq
    (radial_memLp_smear hin g ENNReal.ofNat_ne_top).integrable_sq

theorem integral_bump_mul (n : ℕ) (x : Space) (f g : 𝓢(Space, ℝ)) :
    ∫ ω, bumpProduct n x ω * (ω 0 f * ω 1 g) ∂copiesLaw (Fin 2)
      = (∫ T : TemperedField, T (moll n x) * T f ∂criticalFieldLaw)
        * ∫ T : TemperedField, T (moll n x) * T g ∂criticalFieldLaw := by
  rw [copiesLaw, ← integral_two_copies]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change ω 0 (moll n x) * ω 1 (moll n x) * (ω 0 f * ω 1 g)
    = ω 0 (moll n x) * ω 0 f * (ω 1 (moll n x) * ω 1 g)
  ring

theorem aestronglyMeasurable_bump_integral (n : ℕ) {g : (Fin 2 → TemperedField) → ℝ}
    (hg : MemLp g 2 (copiesLaw (Fin 2))) :
    AEStronglyMeasurable (fun x => ∫ ω, bumpProduct n x ω * g ω ∂copiesLaw (Fin 2)) volume :=
  ((measurable_bumpProduct_uncurry n).aestronglyMeasurable.mul
    hg.aestronglyMeasurable.comp_snd).integral_prod_right'

section Means

variable (hin : CriticalInputs Δ) {c : ℝ} (hc : IsPairConstant Δ c)

include hin hc

/-- The covariance of two smears with compact support. -/
theorem integral_field_pair {f g : 𝓢(Space, ℝ)} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) : ∫ T : TemperedField, T f * T g ∂criticalFieldLaw
      = c * ∫ x, f x * powerPot (2 * Δ) g x := by
  have hΔ : 2 * Δ < 3 := by have := hin.limit.upper; linarith
  have h1 := zero_field_moments hin 2 ![f, g]
  have h2 : ∀ R : ℝ, latticeMoment criticalCorr R (fun i => ⇑((![f, g] : Fin 2 → 𝓢(Space, ℝ)) i))
      = latticeMoment criticalCorr R ![⇑f, ⇑g] := fun R => by
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [h2, Fin.prod_univ_two] at h1
  rw [← integral_pair_kernel hΔ f.continuous hf g.continuous hg]
  exact tendsto_nhds_unique h1 (hc.2 f g)

/-- The means of mollified overlaps times one smeared spin of each copy converge. -/
theorem tendsto_mollOverlap_mul {φ : Space → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    {f g : 𝓢(Space, ℝ)} (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    Tendsto (fun n => ∫ ω, mollOverlap n φ ω * (ω 0 f * ω 1 g) ∂copiesLaw (Fin 2)) atTop
      (𝓝 (c ^ 2 * ∫ x, φ x * (powerPot (2 * Δ) f x * powerPot (2 * Δ) g x))) := by
  have hΔ : 2 * Δ < 3 := by have := hin.limit.upper; linarith
  have hpot : ∀ u : 𝓢(Space, ℝ), HasCompactSupport u → Continuous (powerPot (2 * Δ) u) :=
    fun u hu => continuous_powerPot hΔ u.continuous hu
  obtain ⟨ρ, hρ⟩ := hs.isCompact.isBounded.exists_norm_le
  -- averages of a potential over a bump
  have hbound : ∀ u : 𝓢(Space, ℝ), HasCompactSupport u → ∃ B : ℝ, 0 ≤ B ∧ ∀ n x, φ x ≠ 0 →
      |∫ y, moll n x y * powerPot (2 * Δ) u y| ≤ B := fun u hu => by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Space) (ρ + 1)).exists_bound_of_continuousOn
      (hpot u hu).continuousOn
    refine ⟨|B|, abs_nonneg B, fun n x hx => ?_⟩
    have h1 := (moll_average (hpot u hu).aestronglyMeasurable (L := 0) (η := |B|) n x
      (Eventually.of_forall fun y hy => ?_)).2
    · rwa [sub_zero] at h1
    · rw [sub_zero, ← Real.norm_eq_abs]
      refine (hB y ?_).trans (le_abs_self B)
      rw [mem_closedBall_zero_iff]
      have h2 : ‖x‖ ≤ ρ := hρ x (subset_tsupport φ hx)
      have h3 : mollRadius n ≤ 1 := by
        rw [mollRadius, div_le_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have h4 := norm_le_norm_add_norm_sub' y x
      linarith
  obtain ⟨Bf, hBf0, hBf⟩ := hbound f hf
  obtain ⟨Bg, hBg0, hBg⟩ := hbound g hg
  have hval : ∀ n x, ∫ ω, bumpProduct n x ω * (ω 0 f * ω 1 g) ∂copiesLaw (Fin 2)
      = c ^ 2 * ((∫ y, moll n x y * powerPot (2 * Δ) f y) * ∫ y, moll n x y * powerPot (2 * Δ) g y) :=
    fun n x => by
      rw [integral_bump_mul, integral_field_pair hin hc (hasCompactSupport_moll n x) hf,
        integral_field_pair hin hc (hasCompactSupport_moll n x) hg]
      ring
  have hlhs : ∀ n, ∫ ω, mollOverlap n φ ω * (ω 0 f * ω 1 g) ∂copiesLaw (Fin 2)
      = ∫ x, φ x * ∫ ω, bumpProduct n x ω * (ω 0 f * ω 1 g) ∂copiesLaw (Fin 2) := fun n =>
    integral_mollOverlap_mul hin n hφ hs (memLp_field_mul hin f g)
  have hrhs : c ^ 2 * ∫ x, φ x * (powerPot (2 * Δ) f x * powerPot (2 * Δ) g x)
      = ∫ x, φ x * (c ^ 2 * (powerPot (2 * Δ) f x * powerPot (2 * Δ) g x)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  simp only [hlhs]
  rw [hrhs]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖φ x‖ * (c ^ 2 * (Bf * Bg)))
    (fun n => hφ.aestronglyMeasurable.mul
      (aestronglyMeasurable_bump_integral n (memLp_field_mul hin f g)))
    ((hφ.integrable_of_hasCompactSupport hs).norm.mul_const _)
    (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · rw [norm_mul]
    rcases eq_or_ne (φ x) 0 with h | h
    · rw [h, norm_zero, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [hval, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg c)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hBf n x h) (hBg n x h) (abs_nonneg _) hBf0)
        (sq_nonneg c)
  · simp only [hval]
    exact (((tendsto_moll_average (hpot f hf).aestronglyMeasurable (hpot f hf).continuousAt).mul
      (tendsto_moll_average (hpot g hg).aestronglyMeasurable
        (hpot g hg).continuousAt)).const_mul _).const_mul _

/-- The scalar products of mollified overlaps converge. -/
theorem tendsto_mollOverlap_pair {φ : Space → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Tendsto (fun p : ℕ × ℕ => ∫ ω, mollOverlap p.1 φ ω * mollOverlap p.2 φ ω ∂copiesLaw (Fin 2))
      (atTop ×ˢ atTop) (𝓝 (c ^ 2 * ∫ x, φ x * powerPot (2 * (2 * Δ)) φ x)) := by
  have hΔ0 : 0 ≤ 2 * Δ := by have := hin.limit.lower; linarith
  have hΔ : 2 * Δ < 3 := by have := hin.limit.upper; linarith
  have hΔ2 : 2 * (2 * Δ) < 3 := by have := hin.limit.upper; linarith
  obtain ⟨C, hC, hle⟩ := exists_mollPair_le hΔ0 hΔ
  have hbL2 : ∀ n x, MemLp (bumpProduct n x) 2 (copiesLaw (Fin 2)) := fun n x =>
    memLp_field_mul hin (moll n x) (moll n x)
  -- the mean of two bumps
  have hbb : ∀ n m x y, ∫ ω, bumpProduct m y ω * bumpProduct n x ω ∂copiesLaw (Fin 2)
      = c ^ 2 * mollPair (2 * Δ) m n y x ^ 2 := fun n m x y => by
    have h1 := integral_bump_mul m y (moll n x) (moll n x)
    rw [integral_field_pair hin hc (hasCompactSupport_moll m y) (hasCompactSupport_moll n x)] at h1
    refine h1.trans ?_
    rw [mollPair]
    ring
  let G : ℕ × ℕ → Space → ℝ := fun p x => ∫ y, φ y * (c ^ 2 * mollPair (2 * Δ) p.2 p.1 y x ^ 2)
  have hinner : ∀ (p : ℕ × ℕ) x,
      ∫ ω, bumpProduct p.1 x ω * mollOverlap p.2 φ ω ∂copiesLaw (Fin 2) = G p x := fun p x => by
    simp only [mul_comm (bumpProduct p.1 x _)]
    rw [integral_mollOverlap_mul hin p.2 hφ hs (hbL2 p.1 x)]
    simp only [hbb, G]
  have hlhs : ∀ p : ℕ × ℕ, ∫ ω, mollOverlap p.1 φ ω * mollOverlap p.2 φ ω ∂copiesLaw (Fin 2)
      = ∫ x, φ x * G p x := fun p => by
    rw [integral_mollOverlap_mul hin p.1 hφ hs (memLp_mollOverlap hin p.2 hφ hs)]
    simp only [hinner]
  have hsq : ∀ x y : Space, (‖y - x‖ ^ (-(2 * Δ))) ^ 2 = ‖x - y‖ ^ (-(2 * (2 * Δ))) := fun x y => by
    rw [norm_sub_rev, kernel_pow]
    norm_num
  have hdom : ∀ x, Integrable fun y => c ^ 2 * C ^ 2 * (|φ y| * ‖x - y‖ ^ (-(2 * (2 * Δ)))) :=
    fun x => (integrable_mul_kernel hΔ2 hφ.abs hs.abs x).const_mul _
  have hptw : ∀ (p : ℕ × ℕ) x, ∀ᵐ y, ‖φ y * (c ^ 2 * mollPair (2 * Δ) p.2 p.1 y x ^ 2)‖
      ≤ c ^ 2 * C ^ 2 * (|φ y| * ‖x - y‖ ^ (-(2 * (2 * Δ)))) := fun p x => by
    filter_upwards [ae_ne_point x] with y hy
    have h1 := hle p.2 p.1 y x hy
    have h2 : mollPair (2 * Δ) p.2 p.1 y x ^ 2 ≤ C ^ 2 * ‖x - y‖ ^ (-(2 * (2 * Δ))) := by
      rw [← hsq, ← mul_pow]
      exact pow_le_pow_left₀ (mollPair_nonneg _ _ _ _) h1 2
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    calc |φ y| * (c ^ 2 * mollPair (2 * Δ) p.2 p.1 y x ^ 2)
        ≤ |φ y| * (c ^ 2 * (C ^ 2 * ‖x - y‖ ^ (-(2 * (2 * Δ))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg c)) (abs_nonneg _)
      _ = _ := by ring
  have hmeas : ∀ (p : ℕ × ℕ) x,
      AEStronglyMeasurable (fun y => φ y * (c ^ 2 * mollPair (2 * Δ) p.2 p.1 y x ^ 2)) volume :=
    fun p x => by
      have h1 := aestronglyMeasurable_bump_integral p.2 (hbL2 p.1 x)
      simp only [hbb] at h1
      exact hφ.aestronglyMeasurable.mul h1
  have hG : ∀ x, Tendsto (fun p => G p x) (atTop ×ˢ atTop)
      (𝓝 (c ^ 2 * powerPot (2 * (2 * Δ)) φ x)) := fun x => by
    have h1 : c ^ 2 * powerPot (2 * (2 * Δ)) φ x
        = ∫ y, φ y * (c ^ 2 * (‖y - x‖ ^ (-(2 * Δ))) ^ 2) := by
      rw [powerPot, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      change c ^ 2 * (φ y * ‖x - y‖ ^ (-(2 * (2 * Δ)))) = φ y * (c ^ 2 * (‖y - x‖ ^ (-(2 * Δ))) ^ 2)
      rw [hsq]
      ring
    rw [h1]
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun p => hmeas p x)
      (Eventually.of_forall fun p => hptw p x) (hdom x) ((ae_ne_point x).mono fun y hy => ?_)
    have h2 := (tendsto_mollPair hΔ hy).comp (tendsto_snd.prodMk (tendsto_fst (f := atTop) (g := atTop)))
    exact ((h2.pow 2).const_mul _).const_mul _
  have hGle : ∀ p x, |G p x| ≤ c ^ 2 * C ^ 2 * powerPot (2 * (2 * Δ)) (fun y => |φ y|) x :=
    fun p x => by
      rw [powerPot, ← integral_const_mul]
      exact norm_integral_le_of_norm_le (hdom x) (hptw p x)
  have hrhs : c ^ 2 * ∫ x, φ x * powerPot (2 * (2 * Δ)) φ x
      = ∫ x, φ x * (c ^ 2 * powerPot (2 * (2 * Δ)) φ x) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  simp only [hlhs]
  rw [hrhs]
  have hpotabs := continuous_powerPot hΔ2 hφ.abs hs.abs
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => |φ x| * (c ^ 2 * C ^ 2 * powerPot (2 * (2 * Δ)) (fun y => |φ y|) x))
    (Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => Eventually.of_forall fun x => ?_)
    ((hφ.abs.mul (continuous_const.mul hpotabs)).integrable_of_hasCompactSupport hs.abs.mul_right)
    (Eventually.of_forall fun x => (hG x).const_mul _)
  · have h1 := aestronglyMeasurable_bump_integral p.1 (memLp_mollOverlap hin p.2 hφ hs)
    simp only [hinner] at h1
    exact hφ.aestronglyMeasurable.mul h1
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hGle p x) (abs_nonneg _)

/-- The mollified overlaps converge in mean square. -/
theorem exists_overlap_limit (φ : OffTest) : ∃ q : (Fin 2 → TemperedField) → ℝ,
    MemLp q 2 (copiesLaw (Fin 2)) ∧
      Tendsto (fun n => ∫ ω, (mollOverlap n φ.1 ω - q ω) ^ 2 ∂copiesLaw (Fin 2)) atTop (𝓝 0) := by
  have hφ := φ.1.continuous
  have hs := φ.2.1
  have hL := fun n => memLp_mollOverlap hin n hφ hs
  refine exists_sq_limit hL ?_
  have h := tendsto_mollOverlap_pair hin hc hφ hs
  have h1 := h.comp (tendsto_fst.prodMk
    (tendsto_fst (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ))))
  have h2 := h.comp (tendsto_snd.prodMk
    (tendsto_snd (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ))))
  have h3 := (h1.sub (h.const_mul 2)).add h2
  have h4 : ∀ J : ℝ, J - 2 * J + J = 0 := fun J => by ring
  rw [h4] at h3
  refine h3.congr fun p => ?_
  exact (integral_sub_sq (hL p.1) (hL p.2)).symm

end Means

end IsingMag
