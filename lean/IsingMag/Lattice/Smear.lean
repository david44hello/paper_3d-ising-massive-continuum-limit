-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Moments
public import IsingMag.Lattice.Scale

/-!
# The magnetization at the magnetic scale

At the field `h = 1 / s_R` the mean of a smeared spin is compared with its mean under a field that is
cut off at distance `B R`.  The cut-off mean converges as `R → ∞` because all its zero-field moments
do.  The comparison error is small for large `B`.  So `b_R m(1 / s_R)` converges, and a smaller field
shows that the limit is positive.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset
open scoped SchwartzMap ContDiff

namespace IsingMag

variable {β Δ : ℝ}

/-- The coefficients of `X_R(f)`. -/
noncomputable def smearCoef (β R : ℝ) (f : Space → ℝ) (z : Site) : ℝ :=
  (blockScale (stateCorr β) R)⁻¹ * f (scaled R z)

/-- A cube that contains the support of the coefficients of a function supported in a ball. -/
noncomputable def smearBox (ρ R : ℝ) : Finset Site := cube ⌈ρ * R⌉₊

theorem abs_scaled_apply {R : ℝ} (hR : 0 < R) (z : Site) (i : Fin 3) :
    |(z i : ℝ)| = R * |scaled R z i| := by
  simp only [scaled, abs_div, abs_of_pos hR]
  field_simp

theorem mem_smearBox {ρ R : ℝ} (hR : 0 < R) {z : Site} (h : ‖scaled R z‖ ≤ ρ) :
    z ∈ smearBox ρ R := by
  refine mem_cube.mpr fun i => ?_
  have h1 : |(z i : ℝ)| ≤ ρ * R := by
    rw [abs_scaled_apply hR, mul_comm]
    exact mul_le_mul_of_nonneg_right (((Real.norm_eq_abs _).symm.trans_le
      (PiLp.norm_apply_le (scaled R z) i)).trans h) hR.le
  have h2 : |(z i : ℝ)| ≤ (⌈ρ * R⌉₊ : ℝ) := h1.trans (Nat.le_ceil _)
  exact_mod_cast h2

theorem smearCoef_eq_zero {ρ R : ℝ} (hR : 0 < R) {f : Space → ℝ} (hf : ∀ x, ρ < ‖x‖ → f x = 0)
    {z : Site} (hz : z ∉ smearBox ρ R) : smearCoef β R f z = 0 := by
  have : ρ < ‖scaled R z‖ := lt_of_not_ge fun h => hz (mem_smearBox hR h)
  rw [smearCoef, hf _ this, mul_zero]

theorem smearCoef_nonneg (hβ : 0 ≤ β) {R : ℝ} (hR : 1 ≤ R) {f : Space → ℝ} (hf : ∀ x, 0 ≤ f x)
    (z : Site) : 0 ≤ smearCoef β R f z :=
  mul_nonneg (inv_nonneg.mpr (blockScale_pos hβ hR).le) (hf _)

theorem smearCoef_mono (hβ : 0 ≤ β) {R : ℝ} (hR : 1 ≤ R) {f g : Space → ℝ} (hfg : ∀ x, f x ≤ g x)
    (z : Site) : smearCoef β R f z ≤ smearCoef β R g z :=
  mul_le_mul_of_nonneg_left (hfg _) (inv_nonneg.mpr (blockScale_pos hβ hR).le)

/-- The joint moments of `X_R` on compactly supported functions as finite sums. -/
theorem stateMoment_smear {ρ R : ℝ} (hR : 0 < R) {k : ℕ} (c : Fin k → Space → ℝ)
    (hc : ∀ i x, ρ < ‖x‖ → c i x = 0) :
    stateMoment β (smearBox ρ R) (fun i => smearCoef β R (c i))
      = latticeMoment (stateCorr β) R c := by
  rw [latticeMoment, tsum_eq_sum (s := Fintype.piFinset fun _ : Fin k => smearBox ρ R),
    Finset.mul_sum, stateMoment]
  · refine Finset.sum_congr rfl fun z _ => ?_
    simp only [smearCoef, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    ring
  · intro z hz
    rw [Fintype.mem_piFinset] at hz
    push_neg at hz
    obtain ⟨i, hi⟩ := hz
    have h0 : c i (scaled R (z i)) = 0 :=
      hc i _ (lt_of_not_ge fun h => hi (mem_smearBox hR h))
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul]

theorem selfMoment_smear {ρ R : ℝ} (hR : 0 < R) {φ : Space → ℝ} (hφ : ∀ x, ρ < ‖x‖ → φ x = 0)
    (k : ℕ) : selfMoment β (smearBox ρ R) (smearCoef β R φ) k
      = latticeMoment (stateCorr β) R fun _ : Fin k => φ :=
  stateMoment_smear hR _ fun _ => hφ

theorem crossMoment_smear {ρ R : ℝ} (hR : 0 < R) {f φ : Space → ℝ} (hf : ∀ x, ρ < ‖x‖ → f x = 0)
    (hφ : ∀ x, ρ < ‖x‖ → φ x = 0) (k : ℕ) :
    crossMoment β (smearBox ρ R) (smearCoef β R f) (smearCoef β R φ) k
      = latticeMoment (stateCorr β) R (Fin.cons f fun _ : Fin k => φ : Fin (k + 1) → Space → ℝ) := by
  rw [← stateMoment_smear hR _ fun i x hx => ?_, crossMoment]
  · congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  · refine Fin.cases ?_ (fun j => ?_) i
    · exact hf x hx
    · exact hφ x hx

/-- At a fixed cutoff the tilted means converge as `R → ∞`. -/
theorem tendsto_stateTilted (hβ : 0 ≤ β) (hmom : ZeroFieldMoments (stateCorr β) Δ) {ρ : ℝ}
    (f φ : 𝓢(Space, ℝ)) (hf0 : ∀ x, 0 ≤ f x) (hfφ : ∀ x, f x ≤ φ x)
    (hφ : ∀ x, ρ < ‖x‖ → φ x = 0) :
    ∃ l, Tendsto (fun R => stateTilted β (smearBox ρ R) (smearCoef β R f) (smearCoef β R φ)) atTop
      (𝓝 l) := by
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => (hf0 x).trans (hfφ x)
  have hf : ∀ x, ρ < ‖x‖ → f x = 0 := fun x hx =>
    le_antisymm ((hfφ x).trans_eq (hφ x hx)) (hf0 x)
  choose a ha using fun k : ℕ => hmom.moments k fun _ => φ
  choose d hd using fun k : ℕ => hmom.moments (k + 1) (Fin.cons f fun _ => φ)
  have ha' : ∀ k, Tendsto (fun R => selfMoment β (smearBox ρ R) (smearCoef β R φ) k) atTop
      (𝓝 (a k)) := fun k =>
    (ha k).congr' ((eventually_gt_atTop 0).mono fun R hR => (selfMoment_smear hR hφ k).symm)
  have hd' : ∀ k, Tendsto (fun R => crossMoment β (smearBox ρ R) (smearCoef β R f)
      (smearCoef β R φ) k) atTop (𝓝 (d k)) := fun k => by
    refine (hd k).congr' ((eventually_gt_atTop 0).mono fun R hR => ?_)
    refine Eq.trans ?_ (crossMoment_smear hR hf hφ k).symm
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  set E := Real.exp (8 * (a 2 + 1))
  have hbound : ∀ᶠ R in atTop, 1 ≤ R ∧
      Real.exp (8 * selfMoment β (smearBox ρ R) (smearCoef β R φ) 2) ≤ E := by
    filter_upwards [eventually_ge_atTop 1, (ha' 2).eventually_lt_const (lt_add_one (a 2))]
      with R hR h2
    exact ⟨hR, Real.exp_le_exp.mpr (by linarith)⟩
  have hterms := fun (R : ℝ) (hR : 1 ≤ R) (k : ℕ) => state_terms_le (T := smearBox ρ R) hβ
    (smearCoef_nonneg hβ hR hf0) (smearCoef_mono hβ hR hfφ)
    (fun z hz => smearCoef_eq_zero (zero_lt_one.trans_le hR) hφ hz) k
  have hnum := tendsto_tsum_of_dominated_convergence (summable_half E)
    (fun k => (hd' k).div_const (Nat.factorial k : ℝ)) (hbound.mono fun R hR k => by
      rw [Real.norm_of_nonneg (hterms R hR.1 k).2.1]
      exact (hterms R hR.1 k).2.2.trans (mul_le_mul_of_nonneg_right hR.2 (by positivity)))
  have hden := tendsto_tsum_of_dominated_convergence (summable_half E)
    (fun k => (ha' k).div_const (Nat.factorial k : ℝ)) (hbound.mono fun R hR k => by
      rw [Real.norm_of_nonneg (hterms R hR.1 k).1.1]
      exact (hterms R hR.1 k).1.2.trans (mul_le_mul_of_nonneg_right hR.2 (by positivity)))
  have hone := ge_of_tendsto hden ((eventually_ge_atTop 1).mono fun R hR =>
    one_le_tsum_selfMoment hβ (smearCoef_nonneg hβ hR hφ0)
      (fun z hz => smearCoef_eq_zero (zero_lt_one.trans_le hR) hφ hz))
  exact ⟨_, hnum.div hden (one_pos.trans_le hone).ne'⟩

/-! ### Comparison with the constant field -/

/-- The mean of `X_R(f)` in infinite volume at the constant field `1 / s_R`. -/
noncomputable def smearMean (β ρ R : ℝ) (f : Space → ℝ) : ℝ :=
  ∑ z ∈ smearBox ρ R, smearCoef β R f z * magnetization β (blockScale (stateCorr β) R)⁻¹

theorem abs_smearMean_sub_le (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    {ρ R B : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ B) {f φ : Space → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfφ : ∀ x, f x ≤ φ x) (hφ : ∀ x, ρ < ‖x‖ → φ x = 0)
    (hf1 : ∀ x, (∃ i, 1 < |x i|) → f x = 0) (hφ1 : ∀ x : Space, (∀ i, |x i| ≤ B) → φ x = 1) :
    |smearMean β ρ R f - stateTilted β (smearBox ρ R) (smearCoef β R f) (smearCoef β R φ)|
      ≤ (∑ z ∈ smearBox ρ R, smearCoef β R f z) * (2 * plusMean β ⌊(B - 1) * R⌋₊) := by
  have hR0 : 0 < R := by linarith
  set r := ⌊(B - 1) * R⌋₊
  have hrle : (r : ℝ) ≤ (B - 1) * R := Nat.floor_le (mul_nonneg (by linarith) hR0.le)
  have hlim := ((tendsto_boxTilted (T := smearBox ρ R) hβ (smearCoef_nonneg hβ hR hf0)
    (smearCoef_mono hβ hR hfφ) (fun z hz => smearCoef_eq_zero hR0 hφ hz)).const_sub
      (smearMean β ρ R f)).abs
  obtain ⟨N, hN⟩ := exists_cube_superset ((smearBox ρ R).biUnion fun z => openCube z r)
  refine le_of_tendsto hlim ((eventually_ge_atTop N).mono fun n hn => ?_)
  rw [smearMean, boxTilted, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (smearCoef_nonneg hβ hR hf0 z)]
  by_cases hout : ∃ i, 1 < |scaled R z i|
  · rw [smearCoef, hf1 _ hout]
    simp
  push_neg at hout
  refine mul_le_mul_of_nonneg_left ?_ (smearCoef_nonneg hβ hR hf0 z)
  rw [abs_sub_comm]
  refine abs_boxMean_sub_magnetization_le dingSongSunComparison hβ hplus _ r
    (fun y hy => hN n hn (Finset.mem_biUnion.mpr ⟨z, hz, hy⟩)) _ fun y hy => ?_
  rw [smearCoef, hφ1 _ fun i => ?_, mul_one]
  have h1 : |(z i : ℝ)| ≤ R := by
    rw [abs_scaled_apply hR0]
    exact mul_le_of_le_one_right hR0.le (hout i)
  have h2 : |(y i : ℝ)| ≤ r := by
    obtain ⟨h3, h4⟩ := mem_openCube.mp hy i
    rw [Pi.zero_apply] at h3 h4
    have h5 : |y i| ≤ (r : ℤ) := abs_le.mpr ⟨by linarith, by linarith⟩
    exact_mod_cast h5
  have h3 := abs_scaled_apply hR0 (z + y) i
  have h4 : |(((z + y) i : ℤ) : ℝ)| ≤ |(z i : ℝ)| + |(y i : ℝ)| := by
    rw [Pi.add_apply]
    push_cast
    exact abs_add_le _ _
  rw [h3] at h4
  have h5 : R * |scaled R (z + y) i| ≤ R * B := by linarith
  exact le_of_mul_le_mul_left h5 hR0

/-- The magnetization is the limit of the free box means at every site. -/
theorem tendsto_boxMean_const (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (h : ℝ)
    (z : Site) : Tendsto (fun n => boxMean β (cube n) (fun _ => h) z) atTop
      (𝓝 (magnetization β h)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsmall : ∀ᶠ r in atTop, 2 * plusMean β r < ε :=
    (show Tendsto (fun n => 2 * plusMean β n) atTop (𝓝 0) by
      simpa using hplus.const_mul 2).eventually_lt_const hε
  obtain ⟨r, hr⟩ := hsmall.exists
  obtain ⟨N, hN⟩ := exists_cube_superset (openCube z r)
  exact ⟨N, fun n hn => (abs_boxMean_sub_magnetization_le dingSongSunComparison hβ hplus h r
    (hN n hn) _ fun _ _ => rfl).trans_lt hr⟩

/-- A smaller field gives a lower bound. -/
theorem stateTilted_le_smearMean (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    {ρ R : ℝ} (hR : 1 ≤ R) {f : Space → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hf : ∀ x, ρ < ‖x‖ → f x = 0) :
    stateTilted β (smearBox ρ R) (smearCoef β R f) (smearCoef β R f) ≤ smearMean β ρ R f := by
  have hR0 : 0 < R := by linarith
  have h1 := tendsto_boxTilted (T := smearBox ρ R) hβ (smearCoef_nonneg hβ hR hf0)
    (fun _ => le_rfl) (fun z hz => smearCoef_eq_zero hR0 hf hz)
  have h2 : Tendsto (fun n => ∑ z ∈ smearBox ρ R, smearCoef β R f z
      * boxMean β (cube n) (fun _ => (blockScale (stateCorr β) R)⁻¹) z) atTop
      (𝓝 (smearMean β ρ R f)) :=
    tendsto_finsetSum _ fun z _ => (tendsto_boxMean_const hβ hplus _ z).const_mul _
  obtain ⟨N, hN⟩ := exists_cube_superset (smearBox ρ R)
  refine le_of_tendsto_of_tendsto h1 h2 ((eventually_ge_atTop N).mono fun n hn => ?_)
  refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (smearCoef_nonneg hβ hR hf0 z)
  refine boxMean_mono hβ _ (fun y _ => ?_) (hN n hn hz)
  exact mul_le_of_le_one_right (inv_nonneg.mpr (blockScale_pos hβ hR).le) (hf1 _)

/-- The tilted mean is positive as soon as the second moment is. -/
theorem le_stateTilted_self (hβ : 0 ≤ β) {T : Finset Site} {f : Site → ℝ} (hf0 : ∀ z, 0 ≤ f z)
    (hf : ∀ z, z ∉ T → f z = 0) :
    selfMoment β T f 2 / (2 * Real.exp (8 * selfMoment β T f 2)) ≤ stateTilted β T f f := by
  have hterm := fun k => state_terms_le hβ hf0 (fun _ => le_rfl) hf k
  set E := Real.exp (8 * selfMoment β T f 2)
  have hs1 : Summable fun k : ℕ => crossMoment β T f f k / Nat.factorial k :=
    Summable.of_nonneg_of_le (fun k => (hterm k).2.1) (fun k => (hterm k).2.2) (summable_half _)
  have hs2 : Summable fun k : ℕ => selfMoment β T f k / Nat.factorial k :=
    Summable.of_nonneg_of_le (fun k => (hterm k).1.1) (fun k => (hterm k).1.2) (summable_half _)
  have hnum : selfMoment β T f 2 ≤ ∑' k : ℕ, crossMoment β T f f k / Nat.factorial k := by
    have h := hs1.sum_le_tsum {1} fun k _ => (hterm k).2.1
    have hcons : crossMoment β T f f 1 = selfMoment β T f 2 := by
      rw [crossMoment, selfMoment]
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    simpa [hcons] using h
  have hden : ∑' k : ℕ, selfMoment β T f k / Nat.factorial k ≤ 2 * E := by
    refine (hs2.tsum_le_tsum (fun k => (hterm k).1.2) (summable_half _)).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
    ring
  have hone := one_le_tsum_selfMoment hβ hf0 hf
  have h2 : 0 ≤ selfMoment β T f 2 := by
    have := (hterm 2).1.1
    have hfac : (0 : ℝ) < Nat.factorial 2 := by positivity
    rwa [le_div_iff₀ hfac, zero_mul] at this
  exact div_le_div₀ (h2.trans hnum) hnum (by linarith) hden

end IsingMag
