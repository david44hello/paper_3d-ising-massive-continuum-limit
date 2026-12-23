-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PairingSum
public import IsingMag.Lattice.MomentBound

/-!
# The pairing weight has a finite integral

* `lintegral_pairingSum_le`: the integral of a pairing sum over a product of finite measures.  The
  measure of the first variable may be a point mass.
* `spaceWeight x = 1 + ‖x‖^(-3/2)` on `ℝ³` and `lintegral_spaceWeight_le`: its integral against a
  bounded integrable density is bounded, uniformly in the centre.
* `pairWeight_floor_le`: at the sites `⌊R x⌋`, `⌊R y⌋` the lattice weight is at most
  `3 spaceWeight (x - y)`, for every `R > 0` and `x ≠ y`.
-/

@[expose] public section

open MeasureTheory Finset Function
open scoped ENNReal

namespace IsingMag

/-! ### Integrals of products over pairs -/

section Marginal

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {X : Type*} [MeasurableSpace X]
  (μ : ι → Measure X) [∀ i, SigmaFinite (μ i)] {w : X → X → ℝ≥0∞} {K : ℝ≥0∞}

/-- One variable of every pair is integrated first, with the partner fixed. -/
theorem lmarginal_pairs_le (hw : Measurable (uncurry w)) (hK : ∀ i, μ i Set.univ ≤ K)
    (hwK : ∀ i, (∃ j, j < i) → ∀ y, ∫⁻ x, w y x ∂μ i ≤ K) {π : ι → ι} (hπ : ∀ j, π (π j) = j)
    (T : Finset ι) (x : ι → X) :
    (∫⋯∫⁻_T, (fun x => ∏ j ∈ T with π j < j, w (x (π j)) (x j)) ∂μ) x ≤ K ^ T.card := by
  have hmeas : ∀ S : Finset ι, Measurable fun x : ι → X => ∏ j ∈ S with π j < j,
      w (x (π j)) (x j) := fun S =>
    Finset.measurable_prod _ fun j _ => by
      have h : Measurable fun x : ι → X => uncurry w (x (π j), x j) :=
        hw.comp ((measurable_pi_apply (π j)).prodMk (measurable_pi_apply j))
      exact h
  induction T using Finset.induction_on generalizing x with
  | empty => simp
  | insert i T hi ih =>
    rw [Finset.card_insert_of_notMem hi, pow_succ']
    by_cases hS : π i < i
    · -- `i` is the larger member of a pair: integrate it first
      rw [lmarginal_insert' _ (hmeas _) hi]
      have hstep : ∀ x : ι → X, ∫⁻ xi, ∏ j ∈ insert i T with π j < j,
          w (update x i xi (π j)) (update x i xi j) ∂μ i
            ≤ K * ∏ j ∈ T with π j < j, w (x (π j)) (x j) := by
        intro x
        have hprod : ∀ xi, ∏ j ∈ insert i T with π j < j, w (update x i xi (π j)) (update x i xi j)
            = w (x (π i)) xi * ∏ j ∈ T with π j < j, w (x (π j)) (x j) := by
          intro xi
          rw [Finset.filter_insert, if_pos hS, Finset.prod_insert
            (fun h => hi (Finset.mem_filter.mp h).1), update_self, update_of_ne hS.ne]
          congr 1
          refine Finset.prod_congr rfl fun j hj => ?_
          obtain ⟨hjT, hj⟩ := Finset.mem_filter.mp hj
          have h1 : j ≠ i := fun h => hi (h ▸ hjT)
          have h2 : π j ≠ i := by
            intro h
            have h3 := hπ j
            rw [h] at h3
            rw [h] at hj
            exact absurd hj (not_lt.mpr (h3 ▸ hS).le)
          rw [update_of_ne h1, update_of_ne h2]
        simp only [hprod]
        have hwi : Measurable fun xi => w (x (π i)) xi := by
          have h : Measurable fun xi => uncurry w (x (π i), xi) := hw.comp measurable_prodMk_left
          exact h
        rw [lintegral_mul_const _ hwi]
        exact mul_le_mul_left (hwK i ⟨_, hS⟩ _) _
      refine (lmarginal_mono hstep x).trans ?_
      have hconst : (∫⋯∫⁻_T, (fun x => K * ∏ j ∈ T with π j < j, w (x (π j)) (x j)) ∂μ) x
          = K * (∫⋯∫⁻_T, (fun x => ∏ j ∈ T with π j < j, w (x (π j)) (x j)) ∂μ) x :=
        lintegral_const_mul _ ((hmeas T).comp measurable_updateFinset)
      rw [hconst]
      exact mul_le_mul_right (ih x) _
    · -- `i` has no smaller partner: integrate it last
      rw [lmarginal_insert _ (hmeas _) hi]
      have hset : (insert i T).filter (fun j => π j < j) = T.filter fun j => π j < j := by
        rw [Finset.filter_insert, if_neg hS]
      simp only [hset]
      calc ∫⁻ xi, (∫⋯∫⁻_T, (fun x => ∏ j ∈ T with π j < j, w (x (π j)) (x j)) ∂μ)
              (update x i xi) ∂μ i
          ≤ ∫⁻ _, K ^ T.card ∂μ i := lintegral_mono fun xi => ih _
        _ = K ^ T.card * μ i Set.univ := lintegral_const _
        _ ≤ K * K ^ T.card := by
            rw [mul_comm]
            exact mul_le_mul_left (hK i) _

/-- **The integral of a pairing sum** over a product of measures `μ i` with total mass at most `K`.  For
every index but the first the integral of `v y ·` is at most `K`, uniformly in `y`. -/
theorem lintegral_pairingSum_le {v : X → X → ℝ} (hv : Measurable (uncurry v))
    (hv0 : ∀ x y, 0 ≤ v x y) (hK : ∀ i, μ i Set.univ ≤ K)
    (hvK : ∀ i, (∃ j, j < i) → ∀ y, ∫⁻ x, ENNReal.ofReal (v y x) ∂μ i ≤ K) :
    ∫⁻ x, ENNReal.ofReal (pairingSum (fun j k => v (x j) (x k)) (fun _ => 1) Finset.univ)
        ∂Measure.pi μ
      ≤ (Fintype.card ι).factorial * K ^ Fintype.card ι := by
  classical
  have hw : Measurable (uncurry fun x y => ENNReal.ofReal (v x y)) := hv.ennreal_ofReal
  have hterm : ∀ π ∈ partialPairings (Finset.univ : Finset ι), ∀ x : ι → X,
      ENNReal.ofReal (∏ j, pairingFactor (fun j k => v (x j) (x k)) (fun _ => 1) π j)
        = ∏ j : ι with π j < j, ENNReal.ofReal (v (x (π j)) (x j)) := by
    intro π hπ x
    have h := (mem_partialPairings.mp hπ).1
    rw [ENNReal.ofReal_prod_of_nonneg fun j _ =>
      pairingFactor_nonneg (fun j k => hv0 _ _) (fun _ => zero_le_one) π j,
      Finset.prod_filter, ← Equiv.prod_comp π]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [pairingFactor, h]
    by_cases h1 : π j < j
    · rw [if_neg h1.ne', if_pos h1, if_pos h1]
    · rw [if_neg h1]
      split_ifs <;> simp
  have hsum : ∀ x : ι → X,
      ENNReal.ofReal (pairingSum (fun j k => v (x j) (x k)) (fun _ => 1) Finset.univ)
        = ∑ π ∈ partialPairings (Finset.univ : Finset ι),
            ∏ j : ι with π j < j, ENNReal.ofReal (v (x (π j)) (x j)) := by
    intro x
    rw [pairingSum, ENNReal.ofReal_sum_of_nonneg fun π _ => Finset.prod_nonneg fun j _ =>
      pairingFactor_nonneg (fun j k => hv0 _ _) (fun _ => zero_le_one) π j]
    exact Finset.sum_congr rfl fun π hπ => hterm π hπ x
  simp only [hsum]
  have hmeas : ∀ π ∈ partialPairings (Finset.univ : Finset ι), Measurable fun x : ι → X =>
      ∏ j : ι with π j < j, ENNReal.ofReal (v (x (π j)) (x j)) := fun π _ =>
    Finset.measurable_prod _ fun j _ => by
      have h : Measurable fun x : ι → X =>
          uncurry (fun x y => ENNReal.ofReal (v x y)) (x (π j), x j) :=
        hw.comp ((measurable_pi_apply (π j)).prodMk (measurable_pi_apply j))
      exact h
  rw [lintegral_finset_sum _ hmeas]
  have hone : ∀ π ∈ partialPairings (Finset.univ : Finset ι),
      ∫⁻ x, ∏ j : ι with π j < j, ENNReal.ofReal (v (x (π j)) (x j)) ∂Measure.pi μ
        ≤ K ^ Fintype.card ι := by
    intro π hπ
    rcases isEmpty_or_nonempty (ι → X) with hempty | ⟨⟨x₀⟩⟩
    · rw [lintegral_of_isEmpty]; exact bot_le
    · have h := lmarginal_pairs_le μ hw hK hvK (mem_partialPairings.mp hπ).1 Finset.univ x₀
      rwa [lmarginal_univ, Finset.card_univ] at h
  refine (Finset.sum_le_card_nsmul _ _ _ hone).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_left ?_ _
  have hcard : (partialPairings (Finset.univ : Finset ι)).card ≤ (Fintype.card ι).factorial := by
    rw [← Fintype.card_perm]
    exact Finset.card_filter_le _ _
  exact_mod_cast hcard

end Marginal

/-! ### The weight on `ℝ³` -/

/-- The weight `1 + ‖x‖^(-3/2)` of a pair of points with difference `x`. -/
noncomputable def spaceWeight (x : Space) : ℝ := 1 + ‖x‖ ^ (-(3 / 2) : ℝ)

theorem one_le_spaceWeight (x : Space) : 1 ≤ spaceWeight x :=
  le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)

theorem measurable_spaceWeight : Measurable spaceWeight :=
  measurable_const.add (measurable_norm.pow_const _)

/-- The integral of `‖x‖^(-3/2)` over the unit ball is finite. -/
theorem lintegral_ball_rpow_lt_top :
    ∫⁻ x in Metric.ball (0 : Space) 1, ENNReal.ofReal (‖x‖ ^ (-(3 / 2) : ℝ)) < ∞ := by
  have hdim : Module.finrank ℝ Space = 3 := by simp
  have h := integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure Space)) (r := 1) (C := 1)
    (α := 3 / 2) (f := fun x : Space => ‖x‖ ^ (-(3 / 2) : ℝ)) (by rw [hdim]; norm_num)
    (by rw [hdim]; norm_num)
    (Filter.Eventually.of_forall fun x => by
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
    (measurable_norm.pow_const _).aestronglyMeasurable
  have h2 := h.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)] at h2
  exact h2

/-- The integral of `spaceWeight (y - ·)` against a density that is bounded by `M` and has integral at
most `M` is bounded, uniformly in `y`. -/
theorem lintegral_spaceWeight_le {φ : Space → ℝ≥0∞} (hφ : Measurable φ) {M : ℝ≥0∞}
    (hM : ∀ x, φ x ≤ M) (hint : ∫⁻ x, φ x ≤ M) (y : Space) :
    ∫⁻ x, ENNReal.ofReal (spaceWeight (y - x)) ∂(volume.withDensity φ)
      ≤ M * (2 + ∫⁻ x in Metric.ball (0 : Space) 1, ENNReal.ofReal (‖x‖ ^ (-(3 / 2) : ℝ))) := by
  have hmw : Measurable fun x : Space => ENNReal.ofReal (spaceWeight (y - x)) :=
    (measurable_spaceWeight.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hφ hmw]
  -- outside of the unit ball about `y` the weight is at most two
  let q : Space → ℝ≥0∞ := (Metric.ball (0 : Space) 1).indicator
    fun x => ENNReal.ofReal (‖x‖ ^ (-(3 / 2) : ℝ))
  have hq : Measurable q :=
    ((measurable_norm.pow_const _).ennreal_ofReal).indicator measurableSet_ball
  have hbound : ∀ x, (φ * fun x => ENNReal.ofReal (spaceWeight (y - x))) x
      ≤ φ x * 2 + M * q (y - x) := by
    intro x
    rw [Pi.mul_apply, spaceWeight,
      ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (norm_nonneg _) _), ENNReal.ofReal_one,
      mul_add, mul_one]
    by_cases hx : y - x ∈ Metric.ball (0 : Space) 1
    · have h1 : q (y - x) = ENNReal.ofReal (‖y - x‖ ^ (-(3 / 2) : ℝ)) := Set.indicator_of_mem hx _
      rw [h1]
      refine add_le_add ?_ (mul_le_mul_left (hM x) _)
      calc φ x = φ x * 1 := (mul_one _).symm
        _ ≤ φ x * 2 := mul_le_mul_right one_le_two _
    · have h1 : ENNReal.ofReal (‖y - x‖ ^ (-(3 / 2) : ℝ)) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos ?_ (by norm_num))
        simpa [Metric.mem_ball, dist_zero_right] using hx
      calc φ x + φ x * ENNReal.ofReal (‖y - x‖ ^ (-(3 / 2) : ℝ)) ≤ φ x + φ x * 1 :=
            add_le_add le_rfl (mul_le_mul_right h1 _)
        _ = φ x * 2 := by rw [mul_one, mul_two]
        _ ≤ φ x * 2 + M * q (y - x) := le_self_add
  refine (lintegral_mono hbound).trans ?_
  have hq' : Measurable fun x => q (y - x) := hq.comp (measurable_const.sub measurable_id)
  rw [lintegral_add_left (hφ.mul_const _), lintegral_mul_const _ hφ, lintegral_const_mul _ hq',
    lintegral_sub_left_eq_self (fun x => q x) y, lintegral_indicator measurableSet_ball, mul_add]
  exact add_le_add (mul_le_mul_left hint _) le_rfl

/-! ### The lattice weight at scaled points -/

/-- The distance of two points is at most twice the distance of their sites plus one, over `R`. -/
theorem norm_sub_le_latticePoint {R : ℝ} (hR : 0 < R) (x y : Space) :
    ‖x - y‖ ≤ 2 * ((‖latticePoint R x - latticePoint R y‖ + 1) / R) := by
  -- every coordinate of `R (x - y)` is at most the maximum norm of the difference of the sites plus one
  have hcoord : ∀ i, ‖(x - y) i‖ ≤ (‖latticePoint R x - latticePoint R y‖ + 1) / R := by
    intro i
    rw [le_div_iff₀ hR]
    have h1 : |((latticePoint R x - latticePoint R y) i : ℝ)| ≤ ‖latticePoint R x - latticePoint R y‖ := by
      have h := norm_le_pi_norm (latticePoint R x - latticePoint R y) i
      rwa [Int.norm_eq_abs] at h
    have h2 : ((latticePoint R x - latticePoint R y) i : ℝ) = (⌊R * x i⌋ : ℝ) - ⌊R * y i⌋ := by
      simp [latticePoint]
    rw [h2] at h1
    have h3 := Int.floor_le (R * x i)
    have h4 := Int.lt_floor_add_one (R * x i)
    have h5 := Int.floor_le (R * y i)
    have h6 := Int.lt_floor_add_one (R * y i)
    have h7 : ‖(x - y) i‖ * R = |R * x i - R * y i| := by
      rw [PiLp.sub_apply, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hR, mul_comm]
    rw [h7, abs_le]
    have h8 := abs_le.mp h1
    constructor <;> linarith [h8.1, h8.2]
  set m := (‖latticePoint R x - latticePoint R y‖ + 1) / R with hm
  have hm0 : 0 < m := div_pos (by positivity) hR
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  calc ∑ i, ‖(x - y) i‖ ^ 2 ≤ ∑ _i : Fin 3, m ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
    _ = 3 * m ^ 2 := by simp
    _ ≤ (2 * m) ^ 2 := by nlinarith [sq_nonneg m]

/-- For `x ≠ y` the lattice weight at the scale `R` is at most a constant times the weight on `ℝ³`. -/
theorem pairWeight_floor_le {R : ℝ} (hR : 0 < R) {x y : Space} (hxy : x ≠ y) :
    pairWeight R (latticePoint R x - latticePoint R y) ≤ 3 * spaceWeight (x - y) := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hnorm := norm_sub_le_latticePoint hR x y
  set m := (‖latticePoint R x - latticePoint R y‖ + 1) / R with hm
  have hm0 : 0 < m := div_pos (by positivity) hR
  have h1 : m ^ (-(3 / 2) : ℝ) ≤ (‖x - y‖ / 2) ^ (-(3 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have h2 : (‖x - y‖ / 2) ^ (-(3 / 2) : ℝ) = 2 ^ (3 / 2 : ℝ) * ‖x - y‖ ^ (-(3 / 2) : ℝ) := by
    rw [Real.div_rpow hpos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
      mul_comm]
  have h3 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
    have h4 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2)]
  have h5 : 0 ≤ ‖x - y‖ ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hpos.le _
  rw [pairWeight, spaceWeight, ← hm]
  rw [h2] at h1
  nlinarith [mul_le_mul_of_nonneg_right h3 h5]

/-- The pairing weight on `ℝ³`. -/
noncomputable def spacePairing {ι : Type*} [Fintype ι] [LinearOrder ι] (x : ι → Space) : ℝ :=
  pairingSum (fun j k => spaceWeight (x j - x k)) (fun _ => 1) Finset.univ

/-- At different points the pairing weight of the sites `⌊R x_j⌋` is bounded for all `R` at once. -/
theorem pairingWeight_floor_le {ι : Type*} [Fintype ι] [LinearOrder ι] {R : ℝ} (hR : 0 < R)
    {x : ι → Space} (hx : Injective x) :
    pairingWeight R (fun j => latticePoint R (x j)) Finset.univ
      ≤ 3 ^ Fintype.card ι * spacePairing x := by
  refine (pairingSum_mono (fun j k => zero_le_one.trans (one_le_pairWeight hR.le _))
    (fun _ => zero_le_one) (fun j k hjk => pairWeight_floor_le hR (hx.ne hjk))
    (fun _ => by norm_num : ∀ _ : ι, (1 : ℝ) ≤ 3) Finset.univ).trans ?_
  have h := pairingSum_const_mul_le (P := fun j k => spaceWeight (x j - x k))
    (fun j k => zero_le_one.trans (one_le_spaceWeight _)) (C := 3) (by norm_num) Finset.univ
  rwa [Finset.card_univ] at h

end IsingMag
