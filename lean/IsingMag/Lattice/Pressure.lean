-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Amplitude

/-!
# The thermodynamic limit of the pressure

The derivative of the pressure of a free cube is the average of its spin means, and this average
tends to the magnetization.  At a large field `H` the pressure is known up to `exp (-2 H)`, uniformly
in the cube.  Together this gives the limit of the pressure at every field.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β : ℝ}

theorem card_cube_pos (n : ℕ) : (0 : ℝ) < (cube n).card := by
  rw [card_cube]; positivity

/-! ### The derivative of the box pressure -/

/-- The average of the spin means of a free cube at the constant field `h`. -/
noncomputable def boxAverage (β : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  (∑ x ∈ cube n, boxMean β (cube n) (fun _ => h) x) / (cube n).card

theorem partitionFn_const (β : ℝ) (n : ℕ) (h : ℝ) :
    partitionFn (boxCoupling β (cube n)) (fun _ => h)
      = partitionFn (boxCoupling β (cube n)) (fun _ => 0)
        * expMoment (boxCoupling β (cube n)) (fun _ => 1) h := by
  have hw : ∀ σ, weight (boxCoupling β (cube n)) (fun _ => h) σ
      = weight (boxCoupling β (cube n)) (fun _ => 0) σ
        * Real.exp (h * linearSpin (fun _ => 1) σ) := fun σ => by
    have := weight_eq_tilt (boxCoupling β (cube n)) (fun _ => 1) h σ
    simpa only [mul_one] using this
  rw [expMoment, gibbsMean, mul_div_cancel₀ _ (partitionFn_pos _ _).ne', partitionFn]
  exact Finset.sum_congr rfl fun σ _ => hw σ

theorem hasDerivAt_pressureBox (β : ℝ) (n : ℕ) (h : ℝ) :
    HasDerivAt (pressureBox β n) (boxAverage β n h) h := by
  let J := boxCoupling β (cube n)
  have hZ := partitionFn_pos J fun _ => 0
  have hE := expMoment_pos J (fun _ => 1) h
  have h1 := ((hasDerivAt_expMoment J (fun _ => 1) h).const_mul (partitionFn J fun _ => 0)).log
    (mul_pos hZ hE).ne'
  have h2 := h1.div_const ((cube n).card : ℝ)
  have hfun : pressureBox β n = fun u =>
      Real.log (partitionFn J (fun _ => 0) * expMoment J (fun _ => 1) u) / (cube n).card := by
    funext u
    rw [pressureBox, ← partitionFn_const]
  rw [hfun]
  convert h2 using 1
  rw [← mul_assoc, mul_div_cancel_left₀ _ (mul_pos hZ hE).ne', tiltMean, gibbsMean_linearSpin,
    boxAverage, ← Finset.sum_coe_sort (cube n)]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [boxMean_of_mem β _ v.2, one_mul]
  simp only [mul_one]
  rfl

theorem abs_boxAverage_le_one (β : ℝ) (n : ℕ) (h : ℝ) : |boxAverage β n h| ≤ 1 := by
  rw [boxAverage, abs_div, abs_of_pos (card_cube_pos n), div_le_one (card_cube_pos n)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ x ∈ cube n, |boxMean β (cube n) (fun _ => h) x| ≤ ∑ _x ∈ cube n, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => abs_boxMean_le_one _ _ _ _
    _ = (cube n).card := by simp

theorem continuous_boxAverage (β : ℝ) (n : ℕ) : Continuous (boxAverage β n) :=
  (continuous_finset_sum _ fun x _ => continuous_boxMean β _ x).div_const _

theorem boxAverage_mono (hβ : 0 ≤ β) (n : ℕ) : Monotone (boxAverage β n) := fun h h' hh => by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx => ?_) (card_cube_pos n).le
  exact boxMean_mono hβ _ (fun _ _ => hh) hx

/-! ### Boundary layers have a vanishing share -/

theorem tendsto_card_ratio (r : ℕ) :
    Tendsto (fun n : ℕ => ((cube (n - r)).card : ℝ) / (cube n).card) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => 1 - 2 * (r : ℝ) / (2 * (n : ℝ) + 1)) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
    exact tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have h2 := h1.pow 3
  rw [sub_zero, one_pow] at h2
  refine h2.congr' ((eventually_ge_atTop r).mono fun n hn => ?_)
  simp only [card_cube]
  push_cast [Nat.cast_sub hn]
  rw [← div_pow]
  congr 1
  field_simp
  ring

theorem openCube_subset_of_mem {r n : ℕ} (hrn : r ≤ n) {x : Site} (hx : x ∈ cube (n - r)) :
    openCube x r ⊆ cube n := fun y hy => mem_cube.mpr fun i => by
  have h1 := mem_openCube.mp hy i
  have h2 := mem_cube.mp hx i
  rw [abs_le] at h2 ⊢
  push_cast [Nat.cast_sub hrn] at h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The average of the spin means tends to the magnetization. -/
theorem tendsto_boxAverage (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (h : ℝ) :
    Tendsto (fun n => boxAverage β n h) atTop (𝓝 (magnetization β h)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall : ∀ᶠ r in atTop, 2 * plusMean β r < ε :=
    (show Tendsto (fun n => 2 * plusMean β n) atTop (𝓝 0) by
      simpa using hplus.const_mul 2).eventually_lt_const hε
  obtain ⟨r, hr⟩ := hsmall.exists
  have hlim : Tendsto (fun n : ℕ => 2 * plusMean β r
      + 2 * (1 - ((cube (n - r)).card : ℝ) / (cube n).card)) atTop (𝓝 (2 * plusMean β r)) := by
    simpa using ((tendsto_card_ratio r).const_sub 1).const_mul 2 |>.const_add (2 * plusMean β r)
  filter_upwards [hlim.eventually_lt_const hr, eventually_ge_atTop r] with n hn hrn
  refine lt_of_le_of_lt ?_ hn
  have hN := card_cube_pos n
  have hsub : cube (n - r) ⊆ cube n := cube_mono (Nat.sub_le n r)
  have hp := plusMean_nonneg hβ r
  have hall : ∀ x, |boxMean β (cube n) (fun _ => h) x - magnetization β h| ≤ 2 := fun x => by
    have := abs_boxMean_sub_magnetization_le dingSongSunComparison hβ hplus h (Λ := cube n) (x := x)
      0 (fun y hy => by simp [mem_openCube] at hy; have := hy 0; omega) (fun _ => h) fun _ _ => rfl
    rwa [plusMean_zero, mul_one] at this
  rw [Real.dist_eq]
  have hdiff : boxAverage β n h - magnetization β h
      = (∑ x ∈ cube n, (boxMean β (cube n) (fun _ => h) x - magnetization β h)) / (cube n).card := by
    rw [boxAverage, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [hdiff, abs_div, abs_of_pos hN, div_le_iff₀ hN]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_sdiff hsub]
  have h1 : ∑ x ∈ cube n \ cube (n - r), |boxMean β (cube n) (fun _ => h) x - magnetization β h|
      ≤ (((cube n).card : ℝ) - (cube (n - r)).card) * 2 := by
    refine (Finset.sum_le_sum fun x _ => hall x).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hsub,
      Nat.cast_sub (Finset.card_le_card hsub)]
  have h2 : ∑ x ∈ cube (n - r), |boxMean β (cube n) (fun _ => h) x - magnetization β h|
      ≤ (cube (n - r)).card * (2 * plusMean β r) := by
    refine (Finset.sum_le_sum fun x hx => abs_boxMean_sub_magnetization_le dingSongSunComparison hβ
      hplus h r (openCube_subset_of_mem hrn hx) _ fun _ _ => rfl).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : ((cube (n - r)).card : ℝ) ≤ (cube n).card := by exact_mod_cast Finset.card_le_card hsub
  have h4 : ((cube (n - r)).card : ℝ) * (2 * plusMean β r)
      ≤ (cube n).card * (2 * plusMean β r) := mul_le_mul_of_nonneg_right h3 (by positivity)
  have h5 : (2 * plusMean β r + 2 * (1 - ((cube (n - r)).card : ℝ) / (cube n).card))
      * (cube n).card = (cube n).card * (2 * plusMean β r)
        + (((cube n).card : ℝ) - (cube (n - r)).card) * 2 := by
    field_simp
  rw [h5]
  linarith

/-! ### The energy per site -/

/-- The interaction energy of the constant configuration of a free cube. -/
noncomputable def fullEnergy (β : ℝ) (n : ℕ) : ℝ :=
  (1 / 2) * ∑ u : cube n, ∑ v : cube n, boxCoupling β (cube n) u v

theorem card_neighbours (u : Site) : (neighbours u).card = 6 := by
  have h0 : (neighbours 0).card = 6 := by decide +kernel
  have hshift : neighbours u = (neighbours 0).image (· + u) := by
    ext y
    simp only [Finset.mem_image, mem_neighbours]
    constructor
    · intro hy
      exact ⟨y - u, by rw [← sub_self u]; exact (adjacent_sub u y u).mpr hy, by simp⟩
    · rintro ⟨w, hw, rfl⟩
      have := (adjacent_sub u (w + u) u).mp (by simpa using hw)
      exact this
  rw [hshift, Finset.card_image_of_injective _ (add_left_injective u), h0]

theorem sum_coupling_eq (β : ℝ) (n : ℕ) (u : cube n) :
    ∑ v : cube n, boxCoupling β (cube n) u v = β * ((cube n) ∩ neighbours u).card := by
  rw [Finset.sum_coe_sort (cube n) (fun v => coupling β u v)]
  have hfilter : (cube n).filter (Adjacent u) = cube n ∩ neighbours u := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_inter, mem_neighbours]
  simp only [coupling]
  rw [← Finset.sum_filter, Finset.sum_const, hfilter, nsmul_eq_mul, mul_comm]

/-- The energy per site of a free cube tends to three times the coupling. -/
theorem tendsto_fullEnergy (hβ : 0 ≤ β) :
    Tendsto (fun n => fullEnergy β n / (cube n).card) atTop (𝓝 (3 * β)) := by
  have hlow : Tendsto (fun n : ℕ => 3 * β * (((cube (n - 1)).card : ℝ) / (cube n).card)) atTop
      (𝓝 (3 * β)) := by
    simpa using (tendsto_card_ratio 1).const_mul (3 * β)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hN := card_cube_pos n
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hN, fullEnergy]
    simp only [sum_coupling_eq]
    rw [Finset.sum_coe_sort (cube n) (fun u => β * ((cube n ∩ neighbours u).card : ℝ))]
    have hsub : cube (n - 1) ⊆ cube n := cube_mono (Nat.sub_le n 1)
    have h1 : ∑ u ∈ cube (n - 1), β * ((cube n ∩ neighbours u).card : ℝ)
        ≤ ∑ u ∈ cube n, β * ((cube n ∩ neighbours u).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have h2 : ∀ u ∈ cube (n - 1), β * ((cube n ∩ neighbours u).card : ℝ) = β * 6 := by
      intro u hu
      have : neighbours u ⊆ cube n := fun y hy => mem_cube.mpr fun i => by
        have h1 := mem_cube.mp hu i
        have h3 : |u i - y i| ≤ 1 := by
          have hadj : ∑ j, |u j - y j| = 1 := mem_neighbours.mp hy
          rw [← hadj]
          exact Finset.single_le_sum (f := fun j => |u j - y j|) (fun j _ => abs_nonneg _)
            (Finset.mem_univ i)
        rw [abs_le] at h1 h3 ⊢
        push_cast [Nat.cast_sub hn] at h1
        constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
      rw [Finset.inter_eq_right.mpr this, card_neighbours]
      norm_num
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  · refine Eventually.of_forall fun n => ?_
    have hN := card_cube_pos n
    rw [div_le_iff₀ hN, fullEnergy]
    simp only [sum_coupling_eq]
    have h1 : ∀ u : cube n, β * ((cube n ∩ neighbours u).card : ℝ) ≤ β * 6 := fun u => by
      refine mul_le_mul_of_nonneg_left ?_ hβ
      have := (Finset.card_le_card (Finset.inter_subset_right (s₁ := cube n)
        (s₂ := neighbours (u : Site)))).trans_eq (card_neighbours u)
      exact_mod_cast this
    have h2 := Finset.sum_le_sum fun u (_ : u ∈ (univ : Finset (cube n))) => h1 u
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe] at h2
    linarith

/-! ### The pressure at a large field -/

theorem interaction_le_full (hβ : 0 ≤ β) (n : ℕ) (h : ℝ) (σ : cube n → Bool) :
    interaction (boxCoupling β (cube n)) (fun _ => h) σ
      ≤ fullEnergy β n + ∑ v, h * spin (σ v) := by
  refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ =>
    Finset.sum_le_sum fun v _ => ?_) (by norm_num)) le_rfl
  refine mul_le_of_le_one_right (coupling_nonneg hβ _ _) ?_
  cases σ u <;> cases σ v <;> norm_num [spin]

theorem abs_pressureBox_sub_le (hβ : 0 ≤ β) (n : ℕ) (H : ℝ) :
    |pressureBox β n H - (fullEnergy β n / (cube n).card + H)| ≤ Real.exp (-(2 * H)) := by
  have hN := card_cube_pos n
  set J := boxCoupling β (cube n)
  have hZ := partitionFn_pos J fun _ => H
  have hlow : Real.exp (fullEnergy β n + (cube n).card * H) ≤ partitionFn J fun _ => H := by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun σ => weight J (fun _ => H) σ)
      (fun σ _ => (weight_pos J _ σ).le) (Finset.mem_univ fun _ => true))
    simp only [weight, interaction, spin, if_true, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul, fullEnergy]
    rfl
  have hhigh : (partitionFn J fun _ => H)
      ≤ Real.exp (fullEnergy β n) * (Real.exp H + Real.exp (-H)) ^ (cube n).card := by
    have hprod : ∑ σ : cube n → Bool, Real.exp (∑ v, H * spin (σ v))
        = (Real.exp H + Real.exp (-H)) ^ (cube n).card := by
      have h1 : ∑ σ : cube n → Bool, ∏ v, Real.exp (H * spin (σ v))
          = ∏ _v : cube n, ∑ b : Bool, Real.exp (H * spin b) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      simp only [Real.exp_sum, h1, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      congr 1
      rw [Fintype.sum_bool]
      simp [spin]
    rw [← hprod, partitionFn, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [weight, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (interaction_le_full hβ n H σ)
  have hlog1 : fullEnergy β n + (cube n).card * H ≤ Real.log (partitionFn J fun _ => H) :=
    (Real.le_log_iff_exp_le hZ).mpr hlow
  have hfactor : Real.exp H + Real.exp (-H) = Real.exp H * (1 + Real.exp (-(2 * H))) := by
    rw [mul_add, mul_one, ← Real.exp_add]
    ring_nf
  have hlog2 : Real.log (partitionFn J fun _ => H)
      ≤ fullEnergy β n + (cube n).card * (H + Real.exp (-(2 * H))) := by
    refine (Real.log_le_log hZ hhigh).trans ?_
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow, hfactor,
      Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-(2 * H)) by positivity)
    have h2 : Real.log (1 + Real.exp (-(2 * H))) ≤ Real.exp (-(2 * H)) := by linarith
    gcongr
  have hval : pressureBox β n H = Real.log (partitionFn J fun _ => H) / (cube n).card := rfl
  rw [hval, abs_le]
  constructor
  · have : fullEnergy β n / (cube n).card + H
        ≤ Real.log (partitionFn J fun _ => H) / (cube n).card := by
      rw [le_div_iff₀ hN, add_mul, div_mul_cancel₀ _ hN.ne']
      linarith
    linarith [Real.exp_pos (-(2 * H))]
  · have : Real.log (partitionFn J fun _ => H) / (cube n).card
        ≤ fullEnergy β n / (cube n).card + H + Real.exp (-(2 * H)) := by
      rw [div_le_iff₀ hN, add_mul, add_mul, div_mul_cancel₀ _ hN.ne']
      linarith
    linarith

/-! ### The limit -/

theorem pressureBox_sub_eq (β : ℝ) (n : ℕ) (h : ℝ) :
    pressureBox β n h - pressureBox β n 0 = ∫ u in (0 : ℝ)..h, boxAverage β n u :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_pressureBox β n u)
    ((continuous_boxAverage β n).intervalIntegrable _ _)).symm

theorem tendsto_pressure_increment (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (h : ℝ) : Tendsto (fun n => ∫ u in (0 : ℝ)..h, boxAverage β n u) atTop
      (𝓝 (∫ u in (0 : ℝ)..h, magnetization β u)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun n => (continuous_boxAverage β n).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun u _ => abs_boxAverage_le_one β n u)
    intervalIntegrable_const (Eventually.of_forall fun u _ => tendsto_boxAverage hβ hplus u)

/-- The pressure of the free cubes converges at every field. -/
theorem exists_pressure (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) :
    ∃ P : ℝ → ℝ, ∀ h, Tendsto (fun n => pressureBox β n h) atTop (𝓝 (P h)) := by
  have hzero : ∃ p, Tendsto (fun n => pressureBox β n 0) atTop (𝓝 p) := by
    refine exists_limit_of_approx _ fun ε hε => ?_
    have hexp : Tendsto (fun H : ℝ => Real.exp (-(2 * H))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
    obtain ⟨H, hH⟩ := (hexp.eventually_lt_const hε).exists
    refine ⟨fun n => fullEnergy β n / (cube n).card + H - ∫ u in (0 : ℝ)..H, boxAverage β n u,
      _, ((tendsto_fullEnergy hβ).add_const H).sub (tendsto_pressure_increment hβ hplus H),
      Eventually.of_forall fun n => ?_⟩
    have h1 := abs_pressureBox_sub_le hβ n H
    have h2 := pressureBox_sub_eq β n H
    have h3 : pressureBox β n 0 - (fullEnergy β n / (cube n).card + H
        - ∫ u in (0 : ℝ)..H, boxAverage β n u)
        = pressureBox β n H - (fullEnergy β n / (cube n).card + H) := by linarith
    rw [h3]
    exact h1.trans hH.le
  obtain ⟨p, hp⟩ := hzero
  refine ⟨fun h => p + ∫ u in (0 : ℝ)..h, magnetization β u, fun h => ?_⟩
  refine (hp.add (tendsto_pressure_increment hβ hplus h)).congr fun n => ?_
  rw [← pressureBox_sub_eq]
  ring

end IsingMag
