-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Finite
public import IsingMag.Lattice.Riemann
public import IsingMag.Lattice.SpinSum
public import IsingMag.Lattice.Objects

/-!
# Uniform bounds for the smeared spin at the magnetic scale

Coefficients `d_z` with `|d_z| ≤ N / s_R * (1 + |z / R - y|)^(-4)` are called smears of size `N`.
In every field `g` with `|g| ≤ T / s_R` the exponential moment `E exp |∑ d_z σ_z|` of a smear of
size `N` is bounded by a constant that depends on `T` and `N` only (5.1), and the first absolute
moment is at most `C N` with `C` depending on `T` only.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset
open scoped SchwartzMap

namespace IsingMag

variable {β Δ : ℝ}

/-! ### Lattice sums of the translated decay -/

theorem decay_le_of_norm_sub_le {u v : Space} (h : ‖u - v‖ ≤ 2) : decay u ≤ 81 * decay v := by
  have htri : ‖v‖ ≤ ‖u‖ + 2 := by
    have := norm_sub_norm_le v u
    rw [norm_sub_rev] at this
    linarith
  have hle : (1 + ‖v‖) / 3 ≤ 1 + ‖u‖ := by linarith [norm_nonneg u]
  calc decay u ≤ ((1 + ‖v‖) / 3) ^ (-(4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)
    _ = 81 * decay v := by
        rw [Real.div_rpow (by positivity) (by norm_num), decay,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
        ring

theorem decay_eq (x : Space) : decay x = ((1 + ‖x‖) ^ 4)⁻¹ := by
  rw [decay, Real.rpow_neg (by positivity)]
  norm_cast

/-- The decay is submultiplicative. -/
theorem decay_mul_le (x y : Space) : decay x * decay y ≤ decay (x + y) := by
  rw [decay_eq, decay_eq, decay_eq, ← mul_inv, ← mul_pow]
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 4)
  nlinarith [norm_add_le x y, mul_nonneg (norm_nonneg x) (norm_nonneg y)]

theorem test_decay_sub (y : Space) : Test fun x => decay (x - y) := by
  refine ⟨test_decay.cont.comp (continuous_id.sub continuous_const), (decay y)⁻¹, fun x => ?_⟩
  rw [abs_of_pos (decay_pos _), ← div_eq_inv_mul, le_div_iff₀ (decay_pos y)]
  simpa using decay_mul_le (x - y) y

/-- The sum of the decay about any point over the lattice of mesh `1 / R` is at most `C R³`. -/
theorem exists_tsum_decay_le : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ y : Space,
    Summable (fun z : Site => decay (scaled R z - y)) ∧
      ∑' z : Site, decay (scaled R z - y) ≤ C * R ^ 3 := by
  have hI : 0 ≤ ∫ x, decay x := integral_nonneg fun x => (decay_pos x).le
  refine ⟨81 * (∫ x, decay x) + 1, by positivity, fun R hR y => ?_⟩
  have hsum := hasSum_scaled (test_decay_sub y) hR
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hint : Integrable fun x : Space => decay (x - y) := decay_integrable.comp_sub_right y
  calc ∫ x, decay (rounded R x - y) ≤ ∫ x, 81 * decay (x - y) := by
        refine integral_mono (rounded_integrable (test_decay_sub y) hR) (hint.const_mul 81)
          fun x => decay_le_of_norm_sub_le ?_
        rw [sub_sub_sub_cancel_right]
        exact (norm_rounded_sub_le (by linarith) x).trans
          (by rw [div_le_iff₀ (by linarith)]; linarith)
    _ = 81 * ∫ x, decay x := by rw [integral_const_mul, integral_sub_right_eq_self (f := decay)]
    _ ≤ _ := by linarith

/-! ### Smears -/

/-- The coefficients `d` are at most those of a test function of size `N` centred at `y`. -/
def IsSmear (β R N : ℝ) (y : Space) (d : Site → ℝ) : Prop :=
  ∀ z, |d z| ≤ N / blockScale (stateCorr β) R * decay (scaled R z - y)

theorem isSmear_smearCoef (hβ : 0 ≤ β) {R N : ℝ} (hR : 1 ≤ R) {f : Space → ℝ} {y : Space}
    (hf : ∀ x, |f x| ≤ N * decay (x - y)) : IsSmear β R N y (smearCoef β R f) := fun z => by
  have hs := blockScale_pos hβ hR
  rw [smearCoef, abs_mul, abs_of_pos (inv_pos.mpr hs), div_eq_inv_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf _) (inv_pos.mpr hs).le

theorem IsSmear.summable {R N : ℝ} {y : Space} {d : Site → ℝ} (hR : 1 ≤ R)
    (hd : IsSmear β R N y d) : Summable d := by
  obtain ⟨C, -, hC⟩ := exists_tsum_decay_le
  exact Summable.of_norm_bounded ((hC R hR y).1.mul_left _) hd

/-- The sum of the absolute values of a smear is at most `C N b_R`. -/
theorem exists_tsum_abs_smear_le (hβ : 0 ≤ β) : ∃ C : ℝ, 0 < C ∧ ∀ (R N : ℝ) (y : Space)
    (d : Site → ℝ), 1 ≤ R → 0 ≤ N → IsSmear β R N y d →
      ∑' z, |d z| ≤ C * N * bScale (blockScale (stateCorr β)) R := by
  obtain ⟨C, hC0, hC⟩ := exists_tsum_decay_le
  refine ⟨C, hC0, fun R N y d hR hN hd => ?_⟩
  have hs := blockScale_pos hβ hR
  have h1 := (hC R hR y).1.mul_left (N / blockScale (stateCorr β) R)
  calc ∑' z, |d z| ≤ ∑' z, N / blockScale (stateCorr β) R * decay (scaled R z - y) :=
        (hd.summable hR).abs.tsum_le_tsum hd h1
    _ = N / blockScale (stateCorr β) R * ∑' z, decay (scaled R z - y) := tsum_mul_left
    _ ≤ N / blockScale (stateCorr β) R * (C * R ^ 3) :=
        mul_le_mul_of_nonneg_left (hC R hR y).2 (by positivity)
    _ = C * N * bScale (blockScale (stateCorr β)) R := by rw [bScale]; ring

/-- **Uniform exponential moments (5.1).** -/
theorem exists_exp_smear_le (hβ : 0 ≤ β) (hmom : ZeroFieldMoments (stateCorr β) Δ)
    (hplusb : PlusBoundaryBound (stateCorr β) (plusMean β)) (T N : ℝ) (hT : 0 ≤ T) (hN : 0 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (y : Space) (g d : Site → ℝ), 1 ≤ R →
      (∀ z, |g z| ≤ T / blockScale (stateCorr β) R) → IsSmear β R N y d →
      ∫ σ, Real.exp |spinSum d σ| ∂(fieldState β g : Measure (Site → Bool)) ≤ C := by
  have hplus := tendsto_plusMean hβ hmom hplusb
  obtain ⟨D, hD0, hD⟩ := exists_tsum_decay_le
  obtain ⟨M, hM0, hM⟩ := exists_magnetization_le hβ hmom hplusb (t₁ := T + 2 * N + 1)
    (by positivity)
  refine ⟨2 * Real.exp (M * (2 * (N * D))), by positivity, fun R y g d hR hg hd => ?_⟩
  have hs := blockScale_pos hβ hR
  have hR0 : (0 : ℝ) < R := by linarith
  set s := blockScale (stateCorr β) R with hsdef
  have hw := (hD R hR y).1.mul_left (N / s)
  have h1 := integral_exp_abs_spinSum_le hβ hplus (g := g) (h := (T + 2 * N) / s) hw hd fun z => by
    have h2 : N / s * decay (scaled R z - y) ≤ N / s :=
      mul_le_of_le_one_right (by positivity) (decay_le_one _)
    calc |g z| + 2 * (N / s * decay (scaled R z - y)) ≤ T / s + 2 * (N / s) := by
          linarith [hg z]
      _ = (T + 2 * N) / s := by ring
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have h3 : ∑' z, N / s * decay (scaled R z - y) ≤ N / s * (D * R ^ 3) := by
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hD R hR y).2 (by positivity)
  have h4 := hM R (T + 2 * N) hR (by positivity) (by linarith)
  calc magnetization β ((T + 2 * N) / s) * (2 * ∑' z, N / s * decay (scaled R z - y))
      ≤ M * (s / R ^ 3) * (2 * (N / s * (D * R ^ 3))) := by
        refine mul_le_mul h4 (mul_le_mul_of_nonneg_left h3 zero_le_two) ?_ (by positivity)
        exact mul_nonneg zero_le_two (tsum_nonneg fun z =>
          mul_nonneg (by positivity) (decay_pos _).le)
    _ = M * (2 * (N * D)) := by field_simp

/-- The exponential of a finite sum of nonnegative numbers. -/
theorem exp_sum_le {ι : Type*} (s : Finset ι) {a : ι → ℝ} :
    Real.exp (∑ i ∈ s, a i) ≤ 1 + ∑ i ∈ s, Real.exp (s.card * a i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · obtain ⟨j, hj, hmax⟩ := s.exists_max_image a hs
    have h1 : ∑ i ∈ s, a i ≤ s.card * a j := by
      simpa using Finset.sum_le_card_nsmul s a (a j) hmax
    have h2 := Finset.single_le_sum (f := fun i => Real.exp (s.card * a i))
      (fun i _ => (Real.exp_pos _).le) hj
    linarith [Real.exp_le_exp.mpr h1]

/-- Uniform exponential moments for finitely many smears. -/
theorem exists_exp_sum_smear_le (hβ : 0 ≤ β) (hmom : ZeroFieldMoments (stateCorr β) Δ)
    (hplusb : PlusBoundaryBound (stateCorr β) (plusMean β)) (T N : ℝ) (hT : 0 ≤ T) (hN : 0 ≤ N)
    {ι : Type*} (s : Finset ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (y : ι → Space) (g : Site → ℝ) (d : ι → Site → ℝ), 1 ≤ R →
      (∀ z, |g z| ≤ T / blockScale (stateCorr β) R) → (∀ i ∈ s, IsSmear β R N (y i) (d i)) →
      ∫ σ, Real.exp (∑ i ∈ s, |spinSum (d i) σ|) ∂(fieldState β g : Measure (Site → Bool)) ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_exp_smear_le hβ hmom hplusb T (s.card * N) hT (by positivity)
  refine ⟨1 + s.card * C, by positivity, fun R y g d hR hg hd => ?_⟩
  have hcont : ∀ i ∈ s, Continuous (spinSum (d i)) := fun i hi =>
    continuous_spinSum ((hd i hi).summable hR)
  have hc1 : Continuous fun σ => ∑ i ∈ s, |spinSum (d i) σ| :=
    continuous_finsetSum _ fun i hi => (hcont i hi).abs
  have hint : ∀ i ∈ s, Integrable (fun σ => Real.exp (s.card * |spinSum (d i) σ|))
      (fieldState β g : Measure (Site → Bool)) := fun i hi => by
    have := (hcont i hi).abs
    exact integrable_of_continuous (by fun_prop) _
  set μ : Measure (Site → Bool) := (fieldState β g : Measure (Site → Bool))
  have hI : Integrable (fun σ => ∑ i ∈ s, Real.exp (s.card * |spinSum (d i) σ|)) μ :=
    integrable_finsetSum s hint
  calc ∫ σ, Real.exp (∑ i ∈ s, |spinSum (d i) σ|) ∂μ
      ≤ ∫ σ, (1 + ∑ i ∈ s, Real.exp (s.card * |spinSum (d i) σ|)) ∂μ :=
        integral_mono (integrable_of_continuous (by fun_prop) _) ((integrable_const 1).add hI)
          fun σ => exp_sum_le s
    _ = 1 + ∑ i ∈ s, ∫ σ, Real.exp (s.card * |spinSum (d i) σ|) ∂μ := by
        rw [integral_add (integrable_const 1) hI, integral_finsetSum s hint, integral_const,
          probReal_univ, one_smul]
    _ ≤ 1 + s.card * C := by
        refine add_le_add le_rfl ((Finset.sum_le_card_nsmul s _ C fun i hi => ?_).trans_eq
          (nsmul_eq_mul _ _))
        have h2 := hC R (y i) g (fun z => s.card * d i z) hR hg fun z => by
          rw [abs_mul, Nat.abs_cast]
          calc (s.card : ℝ) * |d i z| ≤ s.card * (N / blockScale (stateCorr β) R
                * decay (scaled R z - y i)) :=
                mul_le_mul_of_nonneg_left (hd i hi z) (Nat.cast_nonneg _)
            _ = _ := by ring
        simpa only [spinSum_const_mul, abs_mul, Nat.abs_cast] using h2

/-- The first absolute moment is linear in the size of the smear. -/
theorem exists_abs_smear_le (hβ : 0 ≤ β) (hmom : ZeroFieldMoments (stateCorr β) Δ)
    (hplusb : PlusBoundaryBound (stateCorr β) (plusMean β)) (T : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R N : ℝ) (y : Space) (g d : Site → ℝ), 1 ≤ R → 0 ≤ N →
      (∀ z, |g z| ≤ T / blockScale (stateCorr β) R) → IsSmear β R N y d →
      ∫ σ, |spinSum d σ| ∂(fieldState β g : Measure (Site → Bool)) ≤ C * N := by
  obtain ⟨C, hC0, hC⟩ := exists_exp_smear_le hβ hmom hplusb T 1 hT zero_le_one
  refine ⟨C, hC0, fun R N y g d hR hN hg hd => ?_⟩
  rcases hN.eq_or_lt with rfl | hN
  · have hd0 : d = fun _ => 0 := funext fun z => by
      have := hd z
      rw [zero_div, zero_mul] at this
      exact abs_nonpos_iff.mp this
    simp [hd0, spinSum]
  · have he : IsSmear β R 1 y fun z => N⁻¹ * d z := fun z => by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hN), inv_mul_le_iff₀ hN]
      refine (hd z).trans_eq ?_
      ring
    have h1 := hC R y g _ hR hg he
    have hcont := continuous_spinSum (hd.summable hR)
    have hcont' := continuous_spinSum (he.summable hR)
    have h2 : ∀ σ, |spinSum d σ| ≤ N * Real.exp |spinSum (fun z => N⁻¹ * d z) σ| := fun σ => by
      rw [spinSum_const_mul, abs_mul, abs_of_pos (inv_pos.mpr hN), ← div_le_iff₀' hN,
        div_eq_inv_mul]
      linarith [Real.add_one_le_exp (N⁻¹ * |spinSum d σ|)]
    refine (integral_mono (integrable_of_continuous (by fun_prop) _)
      (integrable_of_continuous (by fun_prop) _) h2).trans ?_
    rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 hN.le

end IsingMag
