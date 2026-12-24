-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.State
public import IsingMag.Lattice.Riemann
public import IsingMag.Lattice.Objects

/-!
# The block scale `s_R`

`s_R` is positive, continuous and strictly increasing.  When the zero-field moments converge with
spin dimension `Δ`, it varies regularly with exponent `3 - Δ`.  Then the mean of a central spin with
plus boundary tends to zero, and `b_R p_r` is small when `r` is a large multiple of `R`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

/-! ### The profile on the lattice -/

theorem norm_scaled_sq (R : ℝ) (z : Site) :
    ‖scaled R z‖ ^ 2 = (∑ i, (z i : ℝ) ^ 2) / R ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [scaled, Real.norm_eq_abs, sq_abs, div_pow, Finset.sum_div]

theorem gauss_scaled (R : ℝ) (z : Site) :
    gauss (scaled R z) = Real.exp (-((∑ i, (z i : ℝ) ^ 2) / R ^ 2)) := by
  rw [gauss, norm_scaled_sq]

theorem gauss_scaled_mono {R R' : ℝ} (hR : 0 < R) (h : R ≤ R') (z : Site) :
    gauss (scaled R z) ≤ gauss (scaled R' z) := by
  rw [gauss_scaled, gauss_scaled, Real.exp_le_exp, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    (pow_le_pow_left₀ hR.le h 2)

theorem test_gauss : Test gauss := test_schwartz gaussSchwartz

theorem summable_gauss {R : ℝ} (hR : 1 ≤ R) : Summable fun z : Site => gauss (scaled R z) :=
  (hasSum_scaled test_gauss hR).summable

theorem continuousOn_gauss_scaled (z : Site) :
    ContinuousOn (fun R => gauss (scaled R z)) (Ici 1) := by
  simp only [gauss_scaled]
  refine Real.continuous_exp.comp_continuousOn (ContinuousOn.neg ?_)
  refine ContinuousOn.div continuousOn_const (by fun_prop) fun R hR => ?_
  have : (0 : ℝ) < R := lt_of_lt_of_le one_pos hR
  positivity

/-! ### The pair function -/

variable {β : ℝ}

theorem pair_self (hβ : 0 ≤ β) (x : Site) : stateCorr β 2 ![x, x] = 1 := by
  have hbox : ∀ n, boxCorr β (cube n) ![x, x] = 1 := fun n => by
    have h : ∀ σ : cube n → Bool,
        ∏ i : Fin 2, spin (extend (cube n) σ (![x, x] i)) = 1 := fun σ => by
      rw [Fin.prod_univ_two]
      exact spin_mul_self _
    rw [boxCorr, boxExpect, gibbsMean]
    simp only [h, mul_one]
    exact div_self (partitionFn_pos _ _).ne'
  have hlim := tendsto_boxCorr hβ ![x, x]
  simp only [hbox] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

theorem pair_shift (hβ : 0 ≤ β) (x y : Site) :
    stateCorr β 2 ![x, x + y] = stateCorr β 2 ![0, y] := by
  rw [← stateCorr_translate hβ ![0, y] x]
  congr 1
  funext i
  fin_cases i <;> simp [add_comm]

/-- The double sum `s_R²`. -/
noncomputable def pairSum (β R : ℝ) : ℝ :=
  ∑' z : Site × Site, gauss (scaled R z.1) * gauss (scaled R z.2) * stateCorr β 2 ![z.1, z.2]

theorem pair_term_nonneg (hβ : 0 ≤ β) (R : ℝ) (z : Site × Site) :
    0 ≤ gauss (scaled R z.1) * gauss (scaled R z.2) * stateCorr β 2 ![z.1, z.2] :=
  mul_nonneg (mul_nonneg (gauss_pos _).le (gauss_pos _).le) (stateCorr_nonneg hβ _)

theorem pair_term_le (hβ : 0 ≤ β) (R : ℝ) (z : Site × Site) :
    gauss (scaled R z.1) * gauss (scaled R z.2) * stateCorr β 2 ![z.1, z.2]
      ≤ gauss (scaled R z.1) * gauss (scaled R z.2) :=
  mul_le_of_le_one_right (mul_nonneg (gauss_pos _).le (gauss_pos _).le)
    (abs_le.mp (abs_stateCorr_le_one hβ _)).2

theorem summable_gauss_pair {R : ℝ} (hR : 1 ≤ R) :
    Summable fun z : Site × Site => gauss (scaled R z.1) * gauss (scaled R z.2) :=
  (summable_gauss hR).mul_of_nonneg (summable_gauss hR) (fun _ => (gauss_pos _).le)
    fun _ => (gauss_pos _).le

theorem summable_pair (hβ : 0 ≤ β) {R : ℝ} (hR : 1 ≤ R) :
    Summable fun z : Site × Site =>
      gauss (scaled R z.1) * gauss (scaled R z.2) * stateCorr β 2 ![z.1, z.2] :=
  Summable.of_nonneg_of_le (pair_term_nonneg hβ R) (pair_term_le hβ R) (summable_gauss_pair hR)

theorem one_le_pairSum (hβ : 0 ≤ β) {R : ℝ} (hR : 1 ≤ R) : 1 ≤ pairSum β R := by
  have h := (summable_pair hβ hR).sum_le_tsum {((0 : Site), (0 : Site))}
    fun z _ => pair_term_nonneg hβ R z
  rw [Finset.sum_singleton] at h
  have h0 : gauss (scaled R 0) = 1 := by simp [gauss_scaled]
  simp only [h0, pair_self hβ, one_mul] at h
  exact h

theorem pairSum_lt (hβ : 0 ≤ β) {R R' : ℝ} (hR : 1 ≤ R) (h : R < R') :
    pairSum β R < pairSum β R' := by
  have hR0 : 0 < R := by linarith
  refine Summable.tsum_lt_tsum (i := ((fun _ => 1 : Site), (fun _ => 1 : Site))) (fun z => ?_) ?_
    (summable_pair hβ hR) (summable_pair hβ (hR.trans h.le))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul (gauss_scaled_mono hR0 h.le _)
      (gauss_scaled_mono hR0 h.le _) (gauss_pos _).le (gauss_pos _).le) (stateCorr_nonneg hβ _)
  · have hlt : gauss (scaled R (fun _ => 1)) < gauss (scaled R' (fun _ => 1)) := by
      rw [gauss_scaled, gauss_scaled, Real.exp_lt_exp, neg_lt_neg_iff]
      exact div_lt_div_of_pos_left (by simp) (by positivity) (pow_lt_pow_left₀ h hR0.le two_ne_zero)
    simp only [pair_self hβ, mul_one]
    exact mul_lt_mul'' hlt hlt (gauss_pos _).le (gauss_pos _).le

theorem continuousOn_pairSum (hβ : 0 ≤ β) : ContinuousOn (pairSum β) (Ici 1) := by
  have hbox : ∀ N : ℝ, 1 ≤ N → ContinuousOn (pairSum β) (Icc 1 N) := fun N hN => by
    refine continuousOn_tsum (fun z => ?_) (summable_gauss_pair hN) fun z R hR => ?_
    · exact (((continuousOn_gauss_scaled z.1).mul (continuousOn_gauss_scaled z.2)).mul
        continuousOn_const).mono Icc_subset_Ici_self
    · have hR0 : (0 : ℝ) < R := lt_of_lt_of_le one_pos hR.1
      rw [Real.norm_of_nonneg (pair_term_nonneg hβ R z)]
      exact (pair_term_le hβ R z).trans (mul_le_mul (gauss_scaled_mono hR0 hR.2 _)
        (gauss_scaled_mono hR0 hR.2 _) (gauss_pos _).le (gauss_pos _).le)
  intro R hR
  have hR1 : (1 : ℝ) ≤ R := hR
  refine (hbox (R + 1) (by linarith) R ⟨hR1, by linarith⟩).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.mpr ⟨Iio (R + 1), isOpen_Iio, by simp, fun y hy => ⟨hy.2, le_of_lt hy.1⟩⟩

/-! ### Properties of the scale -/

theorem blockScale_pos (hβ : 0 ≤ β) {R : ℝ} (hR : 1 ≤ R) : 0 < blockScale (stateCorr β) R :=
  Real.sqrt_pos.mpr (one_pos.trans_le (one_le_pairSum hβ hR))

theorem blockScale_sq (hβ : 0 ≤ β) {R : ℝ} (hR : 1 ≤ R) :
    blockScale (stateCorr β) R ^ 2 = pairSum β R :=
  Real.sq_sqrt (zero_le_one.trans (one_le_pairSum hβ hR))

theorem blockScale_strictMono (hβ : 0 ≤ β) : StrictMonoOn (blockScale (stateCorr β)) (Ici 1) :=
  fun _ hR _ _ h => Real.sqrt_lt_sqrt (zero_le_one.trans (one_le_pairSum hβ hR)) (pairSum_lt hβ hR h)

theorem blockScale_continuousOn (hβ : 0 ≤ β) : ContinuousOn (blockScale (stateCorr β)) (Ici 1) :=
  Real.continuous_sqrt.comp_continuousOn (continuousOn_pairSum hβ)

theorem card_cube (n : ℕ) : (cube n).card = (2 * n + 1) ^ 3 := by
  simp only [cube, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  omega

/-- The double sum controls the susceptibility of a cube. -/
theorem cube_sum_le (hβ : 0 ≤ β) {r : ℕ} (hr : 1 ≤ r) :
    8 * (r : ℝ) ^ 3 * Real.exp (-4) * ∑ x ∈ cube r, stateCorr β 2 ![0, x]
      ≤ pairSum β (2 * r) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  let place : Site × Site ↪ Site × Site :=
    ⟨fun p => (p.1, p.1 + p.2), fun p q h => by
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [h1] at h2
      exact Prod.ext h1 (add_left_cancel h2)⟩
  have hsub := (summable_pair hβ (R := 2 * r) (by linarith)).sum_le_tsum
    ((cube r ×ˢ cube r).map place) fun z _ => pair_term_nonneg hβ _ z
  rw [Finset.sum_map] at hsub
  refine le_trans ?_ hsub
  have hterm : ∀ p ∈ cube r ×ˢ cube r, Real.exp (-4) * stateCorr β 2 ![0, p.2]
      ≤ gauss (scaled (2 * r) (place p).1) * gauss (scaled (2 * r) (place p).2)
        * stateCorr β 2 ![(place p).1, (place p).2] := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    change _ ≤ gauss (scaled (2 * r) p.1) * gauss (scaled (2 * r) (p.1 + p.2))
      * stateCorr β 2 ![p.1, p.1 + p.2]
    rw [pair_shift hβ, gauss_scaled, gauss_scaled, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (stateCorr_nonneg hβ _)
    have hb1 : ∀ i, |(p.1 i : ℝ)| ≤ r := fun i => by exact_mod_cast mem_cube.mp h1 i
    have hb2 : ∀ i, |(p.2 i : ℝ)| ≤ r := fun i => by exact_mod_cast mem_cube.mp h2 i
    have hs1 : ∑ i, (p.1 i : ℝ) ^ 2 ≤ 3 * (r : ℝ) ^ 2 := by
      calc ∑ i, (p.1 i : ℝ) ^ 2 ≤ ∑ _i : Fin 3, (r : ℝ) ^ 2 :=
            Finset.sum_le_sum fun i _ => sq_le_sq' (abs_le.mp (hb1 i)).1 (abs_le.mp (hb1 i)).2
        _ = 3 * (r : ℝ) ^ 2 := by simp
    have hs2 : ∑ i, (((p.1 + p.2) i : ℤ) : ℝ) ^ 2 ≤ 3 * (2 * (r : ℝ)) ^ 2 := by
      calc ∑ i, (((p.1 + p.2) i : ℤ) : ℝ) ^ 2 ≤ ∑ _i : Fin 3, (2 * (r : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun i _ => by
              have h1 := abs_le.mp (hb1 i)
              have h2 := abs_le.mp (hb2 i)
              rw [Pi.add_apply]
              push_cast
              exact sq_le_sq' (by linarith [h1.1, h2.1]) (by linarith [h1.2, h2.2])
        _ = 3 * (2 * (r : ℝ)) ^ 2 := by simp
    have hd : (0 : ℝ) < (2 * r) ^ 2 := by positivity
    have e1 : (∑ i, (p.1 i : ℝ) ^ 2) / (2 * (r : ℝ)) ^ 2 ≤ 3 / 4 := by
      rw [div_le_iff₀ hd]; linarith
    have e2 : (∑ i, (((p.1 + p.2) i : ℤ) : ℝ) ^ 2) / (2 * (r : ℝ)) ^ 2 ≤ 3 := by
      rw [div_le_iff₀ hd]; exact hs2
    linarith
  refine le_trans ?_ (Finset.sum_le_sum hterm)
  rw [Finset.sum_product]
  simp only [Finset.sum_const, nsmul_eq_mul, card_cube, ← Finset.mul_sum]
  have hsum0 : 0 ≤ Real.exp (-4) * ∑ x ∈ cube r, stateCorr β 2 ![0, x] :=
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => stateCorr_nonneg hβ _)
  have hcount : 8 * (r : ℝ) ^ 3 ≤ (((2 * r + 1) ^ 3 : ℕ) : ℝ) := by
    push_cast
    nlinarith [pow_pos (zero_lt_one.trans_le hr') 2]
  calc 8 * (r : ℝ) ^ 3 * Real.exp (-4) * ∑ x ∈ cube r, stateCorr β 2 ![0, x]
      = 8 * (r : ℝ) ^ 3 * (Real.exp (-4) * ∑ x ∈ cube r, stateCorr β 2 ![0, x]) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount hsum0

theorem sqrt_cubeAverage_le (hβ : 0 ≤ β) {r : ℕ} (hr : 1 ≤ r) :
    √(cubeAverage (stateCorr β) r)
      ≤ √(Real.exp 4 / 8) * blockScale (stateCorr β) (2 * r) / (r : ℝ) ^ 3 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h := cube_sum_le hβ hr
  have hbound : cubeAverage (stateCorr β) r
      ≤ Real.exp 4 / 8 * pairSum β (2 * r) / ((r : ℝ) ^ 3) ^ 2 := by
    rw [cubeAverage, div_le_div_iff₀ (by positivity) (by positivity)]
    have hexp : Real.exp 4 * Real.exp (-4) = 1 := by rw [← Real.exp_add]; simp
    calc (∑ x ∈ cube r, stateCorr β 2 ![0, x]) * ((r : ℝ) ^ 3) ^ 2
        = (Real.exp 4 * Real.exp (-4)) * (∑ x ∈ cube r, stateCorr β 2 ![0, x])
            * ((r : ℝ) ^ 3) ^ 2 := by rw [hexp, one_mul]
      _ = Real.exp 4 / 8 * (8 * (r : ℝ) ^ 3 * Real.exp (-4)
            * ∑ x ∈ cube r, stateCorr β 2 ![0, x]) * (r : ℝ) ^ 3 := by ring
      _ ≤ Real.exp 4 / 8 * pairSum β (2 * r) * (r : ℝ) ^ 3 := by gcongr
  refine (Real.sqrt_le_sqrt hbound).trans_eq ?_
  rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity),
    Real.sqrt_mul (by positivity)]
  rfl

/-! ### Regular variation -/

theorem latticeMoment_two (corr : (k : ℕ) → (Fin k → Site) → ℝ) (R : ℝ) (f g : Space → ℝ) :
    latticeMoment corr R ![f, g] = (blockScale corr R)⁻¹ ^ 2
      * ∑' z : Site × Site, f (scaled R z.1) * g (scaled R z.2) * corr 2 ![z.1, z.2] := by
  rw [latticeMoment, ← (finTwoArrowEquiv Site).symm.tsum_eq]
  congr 1
  refine tsum_congr fun z => ?_
  simp [Fin.prod_univ_two, finTwoArrowEquiv]

theorem gaussDilate_scaled {a R : ℝ} (ha : a ≠ 0) (hR : R ≠ 0) (z : Site) :
    gaussDilate a ha (scaled R z) = gauss (scaled (a * R) z) := by
  rw [gaussDilate_apply]
  congr 1
  ext i
  simp only [scaled, PiLp.smul_apply, smul_eq_mul]
  field_simp

theorem latticeMoment_dilate (hβ : 0 ≤ β) {a R : ℝ} (ha : 0 < a) (hR : 1 ≤ R) :
    latticeMoment (stateCorr β) R ![⇑(gaussDilate a ha.ne'), ⇑(gaussDilate a ha.ne')]
      = pairSum β (a * R) / pairSum β R := by
  have hR0 : R ≠ 0 := by linarith
  rw [latticeMoment_two, inv_pow, blockScale_sq hβ hR]
  simp only [gaussDilate_scaled ha.ne' hR0]
  rw [inv_mul_eq_div]
  rfl

theorem kernel_integral_dilate (Δ : ℝ) {a : ℝ} (ha : 0 < a) :
    ∫ x : Space × Space, gaussDilate a ha.ne' x.1 * gaussDilate a ha.ne' x.2
        * ‖x.1 - x.2‖ ^ (-(2 * Δ))
      = a ^ (6 - 2 * Δ) * ∫ x : Space × Space, gauss x.1 * gauss x.2
        * ‖x.1 - x.2‖ ^ (-(2 * Δ)) := by
  have hhaar : (volume : Measure (Space × Space)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure Space).prod (volume : Measure Space)).IsAddHaarMeasure
  let whole : Space × Space → ℝ := fun x =>
    gauss x.1 * gauss x.2 * ‖x.1 - x.2‖ ^ (-(2 * Δ))
  have hscale : ∀ x : Space × Space, gaussDilate a ha.ne' x.1 * gaussDilate a ha.ne' x.2
      * ‖x.1 - x.2‖ ^ (-(2 * Δ)) = a ^ (-(2 * Δ)) * whole (a⁻¹ • x) := by
    intro x
    simp only [whole, gaussDilate_apply, Prod.smul_fst, Prod.smul_snd, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    rw [Real.mul_rpow (inv_pos.mpr ha).le (norm_nonneg _), Real.inv_rpow ha.le]
    have : a ^ (-(2 * Δ)) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    field_simp
  have hdim : Module.finrank ℝ (Space × Space) = 6 := by simp
  simp only [hscale, integral_const_mul]
  rw [Measure.integral_comp_smul (volume : Measure (Space × Space)) whole a⁻¹, hdim,
    abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc]
  congr 1
  rw [inv_pow, inv_inv, sub_eq_neg_add, Real.rpow_add ha]
  norm_cast

variable {Δ : ℝ}

theorem tendsto_pairSum_ratio (hβ : 0 ≤ β) (hmom : ZeroFieldMoments (stateCorr β) Δ) {a : ℝ}
    (ha : 0 < a) : Tendsto (fun R => pairSum β (a * R) / pairSum β R) atTop
      (𝓝 (a ^ (6 - 2 * Δ))) := by
  obtain ⟨c, -, hc⟩ := hmom.pair
  have hlim : ∀ b : ℝ, ∀ hb : 0 < b, Tendsto (fun R => pairSum β (b * R) / pairSum β R) atTop
      (𝓝 (b ^ (6 - 2 * Δ) * (c * ∫ x : Space × Space, gauss x.1 * gauss x.2
        * ‖x.1 - x.2‖ ^ (-(2 * Δ))))) := by
    intro b hb
    have h := hc (gaussDilate b hb.ne') (gaussDilate b hb.ne')
    rw [kernel_integral_dilate Δ hb, mul_left_comm] at h
    exact h.congr' ((eventually_ge_atTop 1).mono fun R hR => latticeMoment_dilate hβ hb hR)
  have hone : c * ∫ x : Space × Space, gauss x.1 * gauss x.2 * ‖x.1 - x.2‖ ^ (-(2 * Δ)) = 1 := by
    have h := hlim 1 one_pos
    rw [Real.one_rpow, one_mul] at h
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with R hR
    rw [one_mul, div_self (one_pos.trans_le (one_le_pairSum hβ hR)).ne']
  have h := hlim a ha
  rwa [hone, mul_one] at h

/-- The scale varies regularly with exponent `3 - Δ`. -/
theorem tendsto_blockScale_ratio (hβ : 0 ≤ β) (hmom : ZeroFieldMoments (stateCorr β) Δ) {a : ℝ}
    (ha : 0 < a) : Tendsto (fun R => blockScale (stateCorr β) (a * R) / blockScale (stateCorr β) R)
      atTop (𝓝 (a ^ yh Δ)) := by
  have h := (Real.continuous_sqrt.tendsto _).comp (tendsto_pairSum_ratio hβ hmom ha)
  have hval : √(a ^ (6 - 2 * Δ)) = a ^ yh Δ := by
    rw [show 6 - 2 * Δ = yh Δ * 2 by unfold yh; ring, Real.rpow_mul ha.le, Real.rpow_two,
      Real.sqrt_sq (Real.rpow_pos_of_pos ha _).le]
  rw [hval] at h
  refine h.congr' ((eventually_ge_atTop 1).mono fun R hR => ?_)
  exact Real.sqrt_div' _ (zero_le_one.trans (one_le_pairSum hβ hR))

/-- The scale is unbounded. -/
theorem tendsto_blockScale (hβ : 0 ≤ β) : Tendsto (blockScale (stateCorr β)) atTop atTop := by
  have hlow : ∀ r : ℕ, 1 ≤ r → 8 * Real.exp (-4) * (r : ℝ) ^ 3 ≤ pairSum β (2 * r) := by
    intro r hr
    have h1 : 1 ≤ ∑ x ∈ cube r, stateCorr β 2 ![0, x] := by
      rw [← pair_self hβ 0]
      exact Finset.single_le_sum (f := fun x => stateCorr β 2 ![0, x])
        (fun _ _ => stateCorr_nonneg hβ _) (zero_mem_cube r)
    refine le_trans ?_ (cube_sum_le hβ hr)
    calc 8 * Real.exp (-4) * (r : ℝ) ^ 3 = 8 * (r : ℝ) ^ 3 * Real.exp (-4) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hsum : Tendsto (pairSum β) atTop atTop := by
    have hfloor : Tendsto (fun R : ℝ => 8 * Real.exp (-4) * ((⌊R / 2⌋₊ : ℕ) : ℝ) ^ 3) atTop atTop := by
      refine Tendsto.const_mul_atTop (by positivity) ((tendsto_pow_atTop three_ne_zero).comp ?_)
      exact tendsto_natCast_atTop_atTop.comp
        (tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const two_pos))
    refine tendsto_atTop_mono' _ ?_ hfloor
    filter_upwards [eventually_ge_atTop 2] with R hR
    have hr : 1 ≤ ⌊R / 2⌋₊ := by
      rw [Nat.one_le_floor_iff]
      linarith
    have hle : 2 * ((⌊R / 2⌋₊ : ℕ) : ℝ) ≤ R := by
      have := Nat.floor_le (show 0 ≤ R / 2 by linarith)
      linarith
    have hr' : (1 : ℝ) ≤ (⌊R / 2⌋₊ : ℕ) := by exact_mod_cast hr
    refine (hlow _ hr).trans ?_
    rcases hle.eq_or_lt with h | h
    · rw [h]
    · exact (pairSum_lt hβ (by linarith) h).le
  exact Real.tendsto_sqrt_atTop.comp hsum

/-! ### The mean with plus boundary at the magnetic scale -/

/-- A positive function that grows by a definite factor under doubling is unbounded. -/
theorem tendsto_atTop_of_doubling (b : ℝ → ℝ) (hpos : ∀ R, 1 ≤ R → 0 < b R) {L : ℝ} (hL : 1 < L)
    (hdouble : Tendsto (fun R => b (2 * R) / b R) atTop (𝓝 L))
    (hcomp : ∀ R R', 1 ≤ R → R ≤ R' → R' ≤ 2 * R → b (2 * R) ≤ 8 * b R') :
    Tendsto b atTop atTop := by
  obtain ⟨q, hq1, hqL⟩ := exists_between hL
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hdouble.eventually_const_lt hqL)
  let R₀ := max R₁ 1
  have hR₀ : 1 ≤ R₀ := le_max_right _ _
  have hR₀' : 0 < R₀ := by linarith
  have hstep : ∀ R, R₀ ≤ R → q * b R ≤ b (2 * R) := fun R hR => by
    have h := hR₁ R ((le_max_left _ _).trans hR)
    rw [lt_div_iff₀ (hpos R (hR₀.trans hR))] at h
    exact h.le
  have hpow : ∀ n : ℕ, q ^ n * b R₀ ≤ b (2 ^ n * R₀) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hle : R₀ ≤ 2 ^ n * R₀ := le_mul_of_one_le_left hR₀'.le (one_le_pow₀ one_le_two)
      calc q ^ (n + 1) * b R₀ = q * (q ^ n * b R₀) := by ring
        _ ≤ q * b (2 ^ n * R₀) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ b (2 * (2 ^ n * R₀)) := hstep _ hle
        _ = b (2 ^ (n + 1) * R₀) := by ring_nf
  rw [tendsto_atTop]
  intro K
  obtain ⟨n₀, hn₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq1).atTop_mul_const
    (hpos R₀ hR₀)).eventually_ge_atTop (8 * K) |>.exists
  filter_upwards [eventually_ge_atTop (2 ^ n₀ * R₀)] with R hR
  have hx : 1 ≤ R / R₀ := by
    rw [le_div_iff₀ hR₀', one_mul]
    exact (le_mul_of_one_le_left hR₀'.le (one_le_pow₀ one_le_two)).trans hR
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx one_lt_two
  rw [le_div_iff₀ hR₀'] at hn1
  rw [div_lt_iff₀ hR₀'] at hn2
  have hn : n₀ ≤ n := by
    by_contra hcon
    have : (2 : ℝ) ^ (n + 1) ≤ 2 ^ n₀ := pow_le_pow_right₀ one_le_two (by omega)
    have := mul_le_mul_of_nonneg_right this hR₀'.le
    linarith
  have h1 := hcomp (2 ^ n * R₀) R
    (hR₀.trans (le_mul_of_one_le_left hR₀'.le (one_le_pow₀ one_le_two))) hn1
    (by rw [pow_succ] at hn2; linarith)
  have h2 : q ^ n₀ * b R₀ ≤ q ^ (n + 1) * b R₀ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1.le (by omega)) (hpos R₀ hR₀).le
  have h3 := hpow (n + 1)
  rw [pow_succ' 2 n, mul_assoc] at h3
  linarith

theorem bScale_pos (hβ : 0 ≤ β) {R : ℝ} (hR : 1 ≤ R) :
    0 < bScale (blockScale (stateCorr β)) R :=
  div_pos (pow_pos (by linarith) 3) (blockScale_pos hβ hR)

/-- The scale factor `b_R` of a single spin is unbounded. -/
theorem tendsto_bScale (hβ : 0 ≤ β) (hmom : ZeroFieldMoments (stateCorr β) Δ) :
    Tendsto (bScale (blockScale (stateCorr β))) atTop atTop := by
  have hΔ : 0 < Δ := by linarith [hmom.lower]
  refine tendsto_atTop_of_doubling _ (fun R hR => bScale_pos hβ hR) (L := 2 ^ Δ)
    (Real.one_lt_rpow one_lt_two hΔ) ?_ ?_
  · have h := (tendsto_blockScale_ratio hβ hmom two_pos).inv₀ (Real.rpow_pos_of_pos two_pos _).ne'
    have h8 := h.const_mul 8
    have hval : 8 * ((2 : ℝ) ^ yh Δ)⁻¹ = 2 ^ Δ := by
      rw [← Real.rpow_neg zero_le_two, show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num,
        ← Real.rpow_add two_pos]
      congr 1
      unfold yh; ring
    rw [hval] at h8
    refine h8.congr' ((eventually_ge_atTop 1).mono fun R hR => ?_)
    have h1 := (blockScale_pos hβ hR).ne'
    have h2 := (blockScale_pos hβ (R := 2 * R) (by linarith)).ne'
    have hR0 : R ≠ 0 := by linarith
    simp only [bScale]
    field_simp
    norm_num
  · intro R R' hR h1 h2
    have hR'1 : 1 ≤ R' := hR.trans h1
    have hmono : blockScale (stateCorr β) R' ≤ blockScale (stateCorr β) (2 * R) :=
      (blockScale_strictMono hβ).monotoneOn hR'1 (show (1 : ℝ) ≤ 2 * R by linarith) h2
    have hs' := blockScale_pos hβ hR'1
    calc bScale (blockScale (stateCorr β)) (2 * R)
        = 8 * (R ^ 3 / blockScale (stateCorr β) (2 * R)) := by
          rw [bScale, mul_pow]; ring
      _ ≤ 8 * (R' ^ 3 / blockScale (stateCorr β) R') := by gcongr
      _ = 8 * bScale (blockScale (stateCorr β)) R' := rfl

theorem plusMean_nonneg (hβ : 0 ≤ β) (r : ℕ) : 0 ≤ plusMean β r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [plusMean_zero]; exact zero_le_one
  have h0 : (0 : Site) ∈ openCube 0 r := self_mem_openCube 0 hr
  rw [plusMean, boxMean_of_mem _ _ h0]
  have h := gibbsMean_spinProd_nonneg (fun u v : (openCube 0 r : Finset Site) => coupling β u v)
    (fun u v => coupling_nonneg hβ _ _)
    (fun u => boundaryField β (openCube 0 r) (fun _ => 1) u)
    (fun u => boundaryField_nonneg hβ _ _) (Pi.single ⟨0, h0⟩ 1)
  have heq : spinProd (Pi.single (⟨0, h0⟩ : (openCube 0 r : Finset Site)) 1)
      = fun σ => spin (σ ⟨0, h0⟩) := funext fun σ => spinProd_single _ σ
  rw [heq] at h
  exact h

/-- The mean with plus boundary in terms of the scale. -/
theorem exists_plusMean_le (hβ : 0 ≤ β) (hplus : PlusBoundaryBound (stateCorr β) (plusMean β)) :
    ∃ D, 0 < D ∧ ∀ r : ℕ, 1 ≤ r →
      plusMean β r ≤ D * blockScale (stateCorr β) (2 * r) / (r : ℝ) ^ 3 := by
  obtain ⟨C, hC⟩ := hplus
  refine ⟨(|C| + 1) * √(Real.exp 4 / 8), by positivity, fun r hr => ?_⟩
  calc plusMean β r ≤ C * √(cubeAverage (stateCorr β) r) := hC r hr
    _ ≤ (|C| + 1) * √(cubeAverage (stateCorr β) r) :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (Real.sqrt_nonneg _)
    _ ≤ (|C| + 1) * (√(Real.exp 4 / 8) * blockScale (stateCorr β) (2 * r) / (r : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (sqrt_cubeAverage_le hβ hr) (by positivity)
    _ = _ := by ring

/-- The mean of a central spin with plus boundary tends to zero. -/
theorem tendsto_plusMean (hβ : 0 ≤ β) (hmom : ZeroFieldMoments (stateCorr β) Δ)
    (hplus : PlusBoundaryBound (stateCorr β) (plusMean β)) :
    Tendsto (plusMean β) atTop (𝓝 0) := by
  obtain ⟨D, hD, hbound⟩ := exists_plusMean_le hβ hplus
  have harg : Tendsto (fun r : ℕ => 2 * (r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  have hlim : Tendsto (fun r : ℕ => 8 * D * (bScale (blockScale (stateCorr β)) (2 * r))⁻¹) atTop
      (𝓝 0) := by
    simpa using (((tendsto_bScale hβ hmom).comp harg).inv_tendsto_atTop).const_mul (8 * D)
  refine squeeze_zero' (Eventually.of_forall fun r => plusMean_nonneg hβ r) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with r hr
  refine (hbound r hr).trans_eq ?_
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [bScale, inv_div, mul_pow]
  field_simp
  ring

/-- On the scale `b_R`, the mean with plus boundary at distance `(B - 1) R` is small for
large `B`. -/
theorem exists_bScale_mul_plusMean_le (hβ : 0 ≤ β) (hmom : ZeroFieldMoments (stateCorr β) Δ)
    (hplus : PlusBoundaryBound (stateCorr β) (plusMean β)) :
    ∃ K, 0 < K ∧ ∀ B : ℝ, 2 ≤ B → ∀ᶠ R : ℝ in atTop,
      bScale (blockScale (stateCorr β)) R * plusMean β ⌊(B - 1) * R⌋₊ ≤ K * (B - 1) ^ (-Δ) := by
  obtain ⟨D, hD, hbound⟩ := exists_plusMean_le hβ hplus
  refine ⟨65 * D, by positivity, fun B hB => ?_⟩
  have hB1 : 0 < B - 1 := by linarith
  have hratio := tendsto_blockScale_ratio hβ hmom (a := 2 * (B - 1)) (by linarith)
  have hΔ : 0 < Δ := by linarith [hmom.lower]
  have hval : (2 * (B - 1)) ^ yh Δ ≤ 8 * ((B - 1) ^ 3 * (B - 1) ^ (-Δ)) := by
    have h3 : (B - 1) ^ yh Δ = (B - 1) ^ 3 * (B - 1) ^ (-Δ) := by
      rw [show yh Δ = 3 + -Δ by unfold yh; ring, Real.rpow_add hB1]
      norm_cast
    have h2 : (2 : ℝ) ^ yh Δ ≤ 8 := by
      calc (2 : ℝ) ^ yh Δ ≤ 2 ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by unfold yh; linarith)
        _ = 8 := by norm_num
    rw [Real.mul_rpow zero_le_two hB1.le, h3]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hX : 0 < (B - 1) ^ 3 * (B - 1) ^ (-Δ) := by positivity
  have hev := hratio.eventually_lt_const
    (show (2 * (B - 1)) ^ yh Δ < 65 / 8 * ((B - 1) ^ 3 * (B - 1) ^ (-Δ)) by linarith)
  filter_upwards [hev, eventually_ge_atTop 1] with R hR hR1
  have hR0 : 0 < R := by linarith
  have hx : 1 ≤ (B - 1) * R := by nlinarith
  set r := ⌊(B - 1) * R⌋₊ with hr
  have hr1 : 1 ≤ r := by rw [hr, Nat.one_le_floor_iff]; exact hx
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hrle : (r : ℝ) ≤ (B - 1) * R := Nat.floor_le (by linarith)
  have hrge : (B - 1) * R / 2 ≤ r := by
    have := Nat.lt_floor_add_one ((B - 1) * R)
    rw [← hr] at this
    linarith
  have hs := blockScale_pos hβ hR1
  have hsr : blockScale (stateCorr β) (2 * r) ≤ blockScale (stateCorr β) (2 * (B - 1) * R) :=
    (blockScale_strictMono hβ).monotoneOn (show (1 : ℝ) ≤ 2 * r by linarith)
      (show (1 : ℝ) ≤ 2 * (B - 1) * R by nlinarith) (by linarith)
  have hs2 : 0 < blockScale (stateCorr β) (2 * (B - 1) * R) := blockScale_pos hβ (by nlinarith)
  have hplusR : plusMean β r
      ≤ D * blockScale (stateCorr β) (2 * (B - 1) * R) / ((B - 1) * R / 2) ^ 3 := by
    refine (hbound r hr1).trans ?_
    gcongr
  calc bScale (blockScale (stateCorr β)) R * plusMean β r
      ≤ bScale (blockScale (stateCorr β)) R
          * (D * blockScale (stateCorr β) (2 * (B - 1) * R) / ((B - 1) * R / 2) ^ 3) :=
        mul_le_mul_of_nonneg_left hplusR (bScale_pos hβ hR1).le
    _ = 8 * D / (B - 1) ^ 3
          * (blockScale (stateCorr β) (2 * (B - 1) * R) / blockScale (stateCorr β) R) := by
        rw [bScale]; field_simp; ring_nf
    _ ≤ 8 * D / (B - 1) ^ 3 * (65 / 8 * ((B - 1) ^ 3 * (B - 1) ^ (-Δ))) :=
        mul_le_mul_of_nonneg_left hR.le (by positivity)
    _ = 65 * D * (B - 1) ^ (-Δ) := by field_simp

end IsingMag
