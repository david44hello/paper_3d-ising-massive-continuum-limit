-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.GapFamily
public import IsingMag.Lattice.ShiftBound
import IsingMag.Proofs.Sequences

/-!
# The lattice mass of a scaling family and the pair function at short distances

* `ScalingFamily.pair_le`: exponential decay of the pair function at all distances from `R i` on.
* `ScalingFamily.axis_mass`: the inverse correlation length along an axis exists and is at least
  `c / R i`.
* `ScalingFamily.exists_pair_lower`: the pair function is at least a constant times `A_R` at all
  distances up to a small multiple of `R i`.  This comes from the lower bound for the susceptibility.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

/-! ### The mass along the axis for one coupling -/

/-- If the pair function decays exponentially along the axis, then its rate of decay exists and is at
least the given one. -/
theorem gap_axis_limit {β : ℝ} (hβ : 0 < β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (h0 : pairCov β 0 0 = 1) {R c a : ℝ} (hR : 0 < R) (ha : 0 < a)
    (hup : ∀ j : ℕ, pairCov β 0 (axisPoint j) ≤ a * Real.exp (-(c * j / R))) :
    ∃ μ : ℝ, Tendsto (fun j : ℕ => -Real.log (pairCov β 0 (axisPoint j)) / j) atTop (𝓝 μ) ∧
      c / R ≤ μ := by
  have hpos : ∀ j, 0 < pairCov β 0 (axisPoint j) :=
    pairCov_axis_pos hβ hplus (by rw [h0]; exact one_pos)
  have hzero : pairCov β 0 (axisPoint 0) = 1 := by rw [axisPoint_zero, h0]
  set κ : ℝ := neighbourConst β (0 + 6 * β) with hκ
  have hκ0 : 0 < κ := neighbourConst_pos hβ _
  have hstep : ∀ j, κ * pairCov β 0 (axisPoint j) ≤ pairCov β 0 (axisPoint (j + 1)) := fun j =>
    pairCov_axis_succ hβ.le hplus (by rw [abs_zero]) j
  have hlow : ∀ j : ℕ, κ ^ j ≤ pairCov β 0 (axisPoint j) := fun j => by
    induction j with
    | zero => rw [pow_zero, hzero]
    | succ j ih =>
      rw [pow_succ, mul_comm]
      exact (mul_le_mul_of_nonneg_left ih hκ0.le).trans (hstep j)
  obtain ⟨ν, hν, hν1, -⟩ := eq_4_1_lattice_mass_proof
    (fun i => pairCov β 0 (axisPoint (2 * i))) (fun i => hpos _)
    (fun j hj => by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact pairCov_axis_sq_le hβ.le hplus 0 i) R (2 * c) (2 * (R * -Real.log κ)) 1 a hR one_pos ha
    (fun i => by
      constructor
      · refine le_trans (le_of_eq ?_) (hlow (2 * i))
        have h1 : -(2 * (R * -Real.log κ)) * (i : ℝ) / R = ((2 * i : ℕ) : ℝ) * Real.log κ := by
          push_cast
          field_simp
        rw [one_mul, h1, Real.exp_nat_mul, Real.exp_log hκ0]
      · refine (hup (2 * i)).trans (le_of_eq ?_)
        congr 2
        push_cast
        ring)
  refine ⟨ν / 2, tendsto_neg_log_div_of_even hpos hκ0 hstep hν, ?_⟩
  have h2 : 2 * c / R = 2 * (c / R) := by ring
  linarith

/-! ### Comparison along the axis at zero field -/

section Monotone

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (hβc : β ≤ criticalCoupling)

include hβ hplus hβc

/-- The pair function does not increase along the axis from the distance two on. -/
theorem gap_axis_antitone {j k : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) :
    pairCov β 0 (axisPoint k) ≤ pairCov β 0 (axisPoint j) := by
  set F : (Site → Bool) → ℝ := fun σ => spin (σ (axisPoint 1)) with hF
  have hright : OnRight F := fun σ τ h => by
    simp only [hF]
    rw [h (axisPoint 1) (by rw [axisPoint_apply_zero]; norm_num)]
  have hform : ∀ n : ℕ, mirrorForm β 0 F n = pairCov β 0 (axisPoint (n + 2)) := fun n => by
    have h1 : mirror (axisPoint 1) = -axisPoint 1 := by
      have h2 := mirror_add_axis 0 1
      rw [zero_add] at h2
      rw [h2]
      funext i
      simp [mirror]
    have h3 : axisPoint (n + 2) = axisPoint 1 + axisPoint n - -axisPoint 1 := by
      rw [show n + 2 = 1 + n + 1 by omega, axisPoint_add, axisPoint_add, sub_neg_eq_add]
    rw [h3, ← covar_eq_pairCov hβ hplus, gap_covar_spin hβ hβc, ← gap_expect_pair hβ, ← h1]
    rfl
  have h1 := mirrorForm_antitone hβ hplus 0 hright (continuous_spin_apply _)
    (show j - 2 ≤ k - 2 by omega)
  rw [hform, hform, Nat.sub_add_cancel hj, Nat.sub_add_cancel (hj.trans hjk)] at h1
  exact h1

/-- The pair function at a point of maximum norm `n + 1` is at most its value at `n e₁`. -/
theorem gap_pair_le_axis {x : Site} {n : ℕ} (hn : 2 ≤ n) (hx : ‖x‖ = (n + 1 : ℕ)) :
    pairCov β 0 x ≤ pairCov β 0 (axisPoint n) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖x i‖) Finset.univ_nonempty
  have hxj : |x j| = (n + 1 : ℕ) := by
    have h1 : ‖x‖ = ‖x j‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => hj i (Finset.mem_univ i))
      (norm_le_pi_norm x j)
    rw [h1, Int.norm_eq_abs] at hx
    exact_mod_cast hx
  set y : Site := fun i => |x (Equiv.swap 0 j i)| with hy
  have hxy : pairCov β 0 x = pairCov β 0 y := by
    rw [← pairCov_perm hβ hplus 0 (Equiv.swap 0 j) x]
    exact (pairCov_abs hβ hplus 0 _).symm
  have hy0 : y 0 = ((n + 1) / 2 : ℕ) + ((n + 1) - (n + 1) / 2 : ℕ) := by
    simp only [hy, Equiv.swap_apply_left, hxj]
    omega
  have hsq := pairCov_transverse_sq_le hβ hplus 0 hy0
  have hs := gap_axis_antitone hβ hplus hβc hn (show n ≤ 2 * ((n + 1) / 2) by omega)
  have ht := gap_axis_antitone hβ hplus hβc hn (show n ≤ 2 * ((n + 1) - (n + 1) / 2) by omega)
  have h0 := pairCov_nonneg hβ hplus 0 (axisPoint n)
  rw [hxy]
  refine le_of_sq_le_sq (hsq.trans ?_) h0
  rw [sq]
  exact mul_le_mul hs ht (pairCov_nonneg hβ hplus 0 _) h0

/-- The pair function at a point of maximum norm `n + 1` is a lower bound at all points at which the
absolute values of the coordinates have a sum between two and `n`. -/
theorem gap_pair_le_near {x y : Site} {n : ℕ} (hx : ‖x‖ = (n + 1 : ℕ))
    (hy : 2 ≤ ∑ i, (y i).natAbs) (hyn : ∑ i, (y i).natAbs ≤ n) :
    pairCov β 0 x ≤ pairCov β 0 y :=
  (gap_pair_le_axis hβ hplus hβc (hy.trans hyn) hx).trans
    ((gap_axis_antitone hβ hplus hβc hy hyn).trans (pairCov_axis_le hβ hplus 0 y))

end Monotone

/-! ### Scaling families -/

section Family

variable {ι : Type*} {l : Filter ι} {β R : ι → ℝ} {Q : ProbabilityMeasure TemperedField} {Δ : ℝ}

/-- What holds for all late members of the family. -/
theorem ScalingFamily.eventually_state (hF : ScalingFamily l β R Q) (hin : CriticalInputs Δ) :
    ∀ᶠ i in l, 0 < β i ∧ β i ≤ criticalCoupling ∧ Tendsto (plusMean (β i)) atTop (𝓝 0) ∧ 1 ≤ R i := by
  filter_upwards [hF.coupling, hF.scale.eventually_ge_atTop 1] with i hi hR
  exact ⟨hi.1, hi.2, gap_tendsto_plusMean hin hi.1.le hi.2, hR⟩

/-- Exponential decay of the pair function from the distance `R i` on. -/
theorem ScalingFamily.pair_le (hF : ScalingFamily l β R Q) (hin : CriticalInputs Δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ i in l, ∀ x : Site, R i ≤ ‖x‖ →
      pairCov (β i) 0 x ≤ C * avg criticalCoupling ⌊R i⌋₊ * Real.exp (-(c * ‖x‖ / R i)) := by
  have hβc := criticalCoupling_nonneg
  obtain ⟨-, ε, K, hA⟩ := hin.basic
  have hK := hA.K_pos hβc
  obtain ⟨c, C, hc, hC, htail⟩ := hF.tail
  refine ⟨c, max C (K ^ 2 * Real.exp (c * C)), hc, lt_max_of_lt_left hC, ?_⟩
  filter_upwards [htail, hF.eventually_state hin] with i hi hstate x hx
  obtain ⟨hβ, hβi, hplus, hR⟩ := hstate
  have hR0 : 0 < R i := by linarith
  have hN : 1 ≤ ⌊R i⌋₊ := Nat.le_floor (by simpa using hR)
  have ha := avg_pos hβc hN
  have hexp := Real.exp_pos (-(c * ‖x‖ / R i))
  rw [gap_pairCov_eq hβ.le hβi]
  rcases le_or_gt (C * R i) ‖x‖ with hfar | hnear
  · refine (hi x hfar).trans (mul_le_mul_of_nonneg_right ?_ hexp.le)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) ha.le
  · have h1 : thermalPair (β i) x ≤ K ^ 2 * avg criticalCoupling ⌊R i⌋₊ :=
      (gap_thermalPair_le hβ.le hβi x).trans
        (hA.pair_far_le hβc hN ((Nat.floor_le hR0.le).trans hx))
    have h2 : 1 ≤ Real.exp (c * C) * Real.exp (-(c * ‖x‖ / R i)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h3 : c * ‖x‖ / R i ≤ c * C := by
        rw [div_le_iff₀ hR0, mul_assoc]
        exact mul_le_mul_of_nonneg_left hnear.le hc.le
      linarith
    calc thermalPair (β i) x ≤ K ^ 2 * avg criticalCoupling ⌊R i⌋₊ := h1
      _ ≤ K ^ 2 * avg criticalCoupling ⌊R i⌋₊
            * (Real.exp (c * C) * Real.exp (-(c * ‖x‖ / R i))) :=
          le_mul_of_one_le_right (by positivity) h2
      _ = K ^ 2 * Real.exp (c * C) * avg criticalCoupling ⌊R i⌋₊
            * Real.exp (-(c * ‖x‖ / R i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le) hexp.le

/-- **The lattice mass of a scaling family.**  It exists, and it is at least `c / R i`. -/
theorem ScalingFamily.axis_mass (hF : ScalingFamily l β R Q) (hin : CriticalInputs Δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l,
      Tendsto (fun n : ℕ => -Real.log (pairCov (β i) 0 (axisPoint n)) / n) atTop
        (𝓝 (thermalMass (β i))) ∧ c / R i ≤ thermalMass (β i) := by
  have hβc := criticalCoupling_nonneg
  obtain ⟨c, C, hc, hC, hpair⟩ := hF.pair_le hin
  refine ⟨c, hc, ?_⟩
  filter_upwards [hpair, hF.eventually_state hin] with i hi hstate
  obtain ⟨hβ, hβi, hplus, hR⟩ := hstate
  have hR0 : 0 < R i := by linarith
  have ha := avg_pos hβc (Nat.le_floor (by simpa using hR) : 1 ≤ ⌊R i⌋₊)
  have hone : ∀ x, pairCov (β i) 0 x ≤ 1 := fun x => by
    rw [gap_pairCov_eq hβ.le hβi]
    exact (abs_le.mp (abs_stateCorr_le_one hβ.le _)).2
  obtain ⟨μ, hμ, hμ1⟩ := gap_axis_limit hβ hplus
    (by rw [gap_pairCov_eq hβ.le hβi, gap_thermalPair_zero hβ.le]) (R := R i) (c := c)
    (a := C * avg criticalCoupling ⌊R i⌋₊ + Real.exp c) hR0 (by positivity) fun j => by
      have hexp := Real.exp_pos (-(c * j / R i))
      rcases le_or_gt (R i) j with hj | hj
      · have h1 := hi (axisPoint j) (by rwa [norm_axisPoint])
        rw [norm_axisPoint] at h1
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ hexp.le)
        exact le_add_of_nonneg_right (Real.exp_pos c).le
      · refine (hone _).trans ?_
        have h1 : 1 ≤ Real.exp c * Real.exp (-(c * j / R i)) := by
          rw [← Real.exp_add]
          refine Real.one_le_exp ?_
          have h2 : c * j / R i ≤ c := by
            rw [div_le_iff₀ hR0]
            exact mul_le_mul_of_nonneg_left hj.le hc.le
          linarith
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ hexp.le)
        exact le_add_of_nonneg_left (by positivity)
  have hmass : thermalMass (β i) = μ := by
    refine Tendsto.limUnder_eq (hμ.congr fun n => ?_)
    rw [gap_pairCov_eq hβ.le hβi]
  rw [hmass]
  exact ⟨hμ, hμ1⟩

/-! ### The pair function at short distances -/

/-- Exponential decay beats the fourth power. -/
theorem gap_exists_exp_le {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t : ℝ, L ≤ t → Real.exp (-(c * t)) ≤ η * ((1 + 2 * t) ^ 4)⁻¹ := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 c hc).const_mul 81
  rw [mul_zero] at h
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((h.eventually_lt_const hη).and (eventually_ge_atTop 1))
  refine ⟨max L 1, le_max_right _ _, fun t ht => ?_⟩
  obtain ⟨h1, -⟩ := hL t ((le_max_left _ _).trans ht)
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have h2 : t ^ (4 : ℝ) = t ^ 4 := by norm_cast
  rw [h2, neg_mul] at h1
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h3 : (1 + 2 * t) ^ 4 ≤ 81 * t ^ 4 := by
    calc (1 + 2 * t) ^ 4 ≤ (3 * t) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = 81 * t ^ 4 := by ring
  calc Real.exp (-(c * t)) * (1 + 2 * t) ^ 4 ≤ Real.exp (-(c * t)) * (81 * t ^ 4) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = 81 * (t ^ 4 * Real.exp (-(c * t))) := by ring
    _ ≤ η := h1.le

/-- The critical pair function has a small sum over a cube of radius `ε R`. -/
theorem gap_chi_le {ε K : ℝ} (hA : AvgBounds criticalCoupling ε K) {e R : ℝ} (he0 : 0 < e)
    (he1 : e ≤ 1) (heR : 1 ≤ e * R) :
    chi criticalCoupling ⌊e * R⌋₊ ≤ K * e * (R ^ 3 * avg criticalCoupling ⌊R⌋₊) := by
  have hβc := criticalCoupling_nonneg
  have hK := hA.K_pos hβc
  have hR0 : 0 < R := by
    by_contra h
    nlinarith
  set r := ⌊e * R⌋₊ with hr
  set N := ⌊R⌋₊ with hN
  have hr1 : 1 ≤ r := Nat.le_floor (by simpa using heR)
  have hrN : r ≤ N := Nat.floor_mono (by nlinarith)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hr1.trans hrN
  have hrN' : (r : ℝ) ≤ N := by exact_mod_cast hrN
  have hAN := avg_pos hβc (hr1.trans hrN)
  have hrR : (r : ℝ) ≤ e * R := Nat.floor_le (by linarith)
  have hNR : (N : ℝ) ≤ R := Nat.floor_le hR0.le
  have hq : 1 ≤ (N : ℝ) / r := by rw [le_div_iff₀ hr0, one_mul]; exact hrN'
  have hg : ((N : ℝ) / r) ^ (3 / 2 : ℝ) ≤ ((N : ℝ) / r) ^ 2 := by
    calc _ ≤ ((N : ℝ) / r) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
      _ = _ := by norm_cast
  rw [chi_eq _ hr1]
  calc (r : ℝ) ^ 3 * avg criticalCoupling r
      ≤ (r : ℝ) ^ 3 * (K * ((N : ℝ) / r) ^ 2 * avg criticalCoupling N) := by
        refine mul_le_mul_of_nonneg_left ((hA.growth r N hr1 hrN).trans ?_) (by positivity)
        gcongr
    _ = K * r * ((N : ℝ) ^ 2 * avg criticalCoupling N) := by field_simp
    _ ≤ K * (e * R) * (R ^ 2 * avg criticalCoupling N) := by gcongr
    _ = _ := by ring

/-- The sum of the pair function when it is small at intermediate distances. -/
theorem gap_tsum_pair_le {g G : Site → ℝ} (hg : Summable g) {R e L a b D : ℝ} {r N : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hG : ∀ x, 0 ≤ G x) (hgG : ∀ x, g x ≤ G x)
    (hr : ∀ x : Site, ‖x‖ ≤ e * R → x ∈ cube r) (hN : ∀ x : Site, ‖x‖ ≤ L * R → x ∈ cube N)
    (hmid : ∀ x : Site, e * R < ‖x‖ → ‖x‖ ≤ L * R → g x ≤ a)
    (hfar : ∀ x : Site, L * R < ‖x‖ → g x ≤ b * decay (scaled R x))
    (hD : Summable (fun z : Site => decay (scaled R z)) ∧ ∑' z : Site, decay (scaled R z) ≤ D) :
    ∑' x, g x ≤ (∑ x ∈ cube r, G x) + (cube N).card * a + b * D := by
  classical
  have h1 : HasSum (fun x => if x ∈ cube r then G x else 0) (∑ x ∈ cube r, G x) := by
    have h : HasSum (fun x => if x ∈ cube r then G x else 0)
        (∑ x ∈ cube r, if x ∈ cube r then G x else 0) :=
      hasSum_sum_of_ne_finset_zero fun x hx => if_neg hx
    rwa [Finset.sum_congr rfl fun x hx => if_pos hx] at h
  have h2 : HasSum (fun x => if x ∈ cube N then a else 0) ((cube N).card * a) := by
    have h : HasSum (fun x => if x ∈ cube N then a else 0)
        (∑ x ∈ cube N, if x ∈ cube N then a else 0) :=
      hasSum_sum_of_ne_finset_zero fun x hx => if_neg hx
    rwa [Finset.sum_congr rfl fun x hx => if_pos hx, Finset.sum_const, nsmul_eq_mul] at h
  have h3 : HasSum (fun x => b * decay (scaled R x)) (b * ∑' z : Site, decay (scaled R z)) :=
    hD.1.hasSum.mul_left b
  refine (hasSum_le (fun x => ?_) hg.hasSum ((h1.add h2).add h3)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hD.2 hb))
  · have hd := mul_nonneg hb (decay_pos (scaled R x)).le
    have hG' : 0 ≤ if x ∈ cube r then G x else 0 := by split_ifs <;> [exact hG x; exact le_rfl]
    have ha' : 0 ≤ if x ∈ cube N then a else 0 := by split_ifs <;> [exact ha; exact le_rfl]
    rcases le_or_gt ‖x‖ (e * R) with h | h
    · rw [if_pos (hr x h)]
      linarith [hgG x]
    · rcases le_or_gt ‖x‖ (L * R) with h' | h'
      · rw [if_pos (hN x h')]
        linarith [hmid x h h']
      · linarith [hfar x h']

/-- **The pair function at short distances.**  It is at least a constant times `A_R` at all points at
which the absolute values of the coordinates have a sum between two and a small multiple of `R i`. -/
theorem ScalingFamily.exists_pair_lower (hF : ScalingFamily l β R Q) (hin : CriticalInputs Δ) :
    ∃ c e : ℝ, 0 < c ∧ 0 < e ∧ ∀ᶠ i in l, ∀ y : Site, 2 ≤ ∑ j, (y j).natAbs →
      ((∑ j, (y j).natAbs : ℕ) : ℝ) ≤ e * R i →
        c * avg criticalCoupling ⌊R i⌋₊ ≤ pairCov (β i) 0 y := by
  have hβc := criticalCoupling_nonneg
  obtain ⟨-, ε, K, hA⟩ := hin.basic
  have hK := hA.K_pos hβc
  obtain ⟨c₀, hc₀, hchi⟩ := hF.susceptibility
  obtain ⟨c, C, hc, hC, hpair⟩ := hF.pair_le hin
  obtain ⟨D, hD0, hD⟩ := exists_tsum_decay_le
  set e : ℝ := min 1 (c₀ / (8 * K)) with he
  have he0 : 0 < e := lt_min one_pos (by positivity)
  have hKe : K * e ≤ c₀ / 8 := by
    calc K * e ≤ K * (c₀ / (8 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
      _ = c₀ / 8 := by field_simp
  set η : ℝ := c₀ / (8 * (C * D)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨L, hL1, hL⟩ := gap_exists_exp_le hc hη0
  have hL0 : 0 < L := by linarith
  set c₁ : ℝ := c₀ / (8 * (3 * L) ^ 3) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  refine ⟨c₁, e / 2, hc₁0, by positivity, ?_⟩
  filter_upwards [hchi, hpair, hF.eventually_state hin, hF.scale.eventually_ge_atTop (4 / e)]
    with i hi htail hstate hR4 y hy hyR
  obtain ⟨hβ, hβi, hplus, hR⟩ := hstate
  rw [div_le_iff₀ he0, mul_comm] at hR4
  have hR0 : 0 < R i := by linarith
  have ha := avg_pos hβc (Nat.le_floor (by simpa using hR) : 1 ≤ ⌊R i⌋₊)
  have hi' : c₀ * (R i ^ 3 * avg criticalCoupling ⌊R i⌋₊) ≤ thermalChi (β i) := hi
  set A := avg criticalCoupling ⌊R i⌋₊ with hAdef
  have hRA : 0 < R i ^ 3 * A := by positivity
  by_contra hcon
  rw [not_le] at hcon
  have hsum : Summable (thermalPair (β i)) := by
    by_contra h
    rw [thermalChi, tsum_eq_zero_of_not_summable h] at hi'
    exact absurd hi' (not_le.mpr (by positivity))
  have hcube : ∀ (b : ℝ) (x : Site), ‖x‖ ≤ b → x ∈ cube ⌊b⌋₊ := fun b x hx => by
    obtain ⟨n, hn⟩ := exists_norm_eq x
    rw [mem_cube_iff_norm, hn]
    rw [hn] at hx
    exact_mod_cast Nat.le_floor hx
  -- the pair function is small at all larger distances
  have hmid : ∀ x : Site, e * R i < ‖x‖ → thermalPair (β i) x ≤ c₁ * A := fun x hx => by
    obtain ⟨n, hn⟩ := exists_norm_eq x
    rw [hn] at hx
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by
      rintro rfl
      rw [Nat.cast_zero] at hx
      linarith)
    have hle : ∑ j, (y j).natAbs ≤ m := by
      have h1 : ((∑ j, (y j).natAbs : ℕ) : ℝ) ≤ m := by
        push_cast at hx ⊢
        push_cast at hyR
        linarith
      exact_mod_cast h1
    rw [← gap_pairCov_eq hβ.le hβi]
    exact (gap_pair_le_near hβ.le hplus hβi hn hy hle).trans hcon.le
  have hfar : ∀ x : Site, L * R i < ‖x‖ →
      thermalPair (β i) x ≤ C * A * η * decay (scaled (R i) x) := fun x hx => by
    have ht : L ≤ ‖x‖ / R i := by rw [le_div_iff₀ hR0]; exact hx.le
    have h1 := htail x (by nlinarith)
    rw [gap_pairCov_eq hβ.le hβi, mul_div_assoc] at h1
    have h2 : ((1 + 2 * (‖x‖ / R i)) ^ 4)⁻¹ ≤ decay (scaled (R i) x) := by
      rw [decay_eq]
      refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 4)
      linarith [norm_scaled_le hR0 x]
    calc thermalPair (β i) x ≤ C * A * Real.exp (-(c * (‖x‖ / R i))) := h1
      _ ≤ C * A * (η * ((1 + 2 * (‖x‖ / R i)) ^ 4)⁻¹) :=
          mul_le_mul_of_nonneg_left (hL _ ht) (by positivity)
      _ ≤ C * A * (η * decay (scaled (R i) x)) := by gcongr
      _ = _ := by ring
  have hdecay : Summable (fun z : Site => decay (scaled (R i) z)) ∧
      ∑' z : Site, decay (scaled (R i) z) ≤ D * R i ^ 3 := by
    have h := hD (R i) hR 0
    simpa only [sub_zero] using h
  have key := gap_tsum_pair_le (g := thermalPair (β i))
    (G := fun x => stateCorr criticalCoupling 2 ![0, x]) hsum (e := e) (L := L)
    (by positivity : 0 ≤ c₁ * A) (by positivity : 0 ≤ C * A * η) (fun x => stateCorr_nonneg hβc _)
    (gap_thermalPair_le hβ.le hβi) (hcube _) (hcube _) (fun x h1 _ => hmid x h1) hfar hdecay
  have h1 : chi criticalCoupling ⌊e * R i⌋₊ ≤ c₀ / 8 * (R i ^ 3 * A) :=
    (gap_chi_le hA he0 (min_le_left _ _) (by linarith)).trans
      (mul_le_mul_of_nonneg_right hKe hRA.le)
  have h2 : ((cube ⌊L * R i⌋₊).card : ℝ) * (c₁ * A) ≤ c₀ / 8 * (R i ^ 3 * A) := by
    have hN : (⌊L * R i⌋₊ : ℝ) ≤ L * R i := Nat.floor_le (by positivity)
    have hLR : 1 ≤ L * R i := by nlinarith
    have hcard : ((cube ⌊L * R i⌋₊).card : ℝ) ≤ (3 * L) ^ 3 * R i ^ 3 := by
      have h3 : cube ⌊L * R i⌋₊ = closedCube 0 ⌊L * R i⌋₊ := Finset.ext fun x => by
        rw [mem_cube_iff_norm, mem_closedCube, dist_zero_right]
      rw [h3, card_closedCube]
      push_cast
      calc (2 * (⌊L * R i⌋₊ : ℝ) + 1) ^ 3 ≤ (3 * L * R i) ^ 3 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 3
        _ = _ := by ring
    calc _ ≤ (3 * L) ^ 3 * R i ^ 3 * (c₁ * A) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = c₀ / 8 * (R i ^ 3 * A) := by rw [hc₁]; field_simp
  have h3 : C * A * η * (D * R i ^ 3) = c₀ / 8 * (R i ^ 3 * A) := by rw [hη]; field_simp
  change thermalChi (β i) ≤ chi criticalCoupling ⌊e * R i⌋₊ + _ + _ at key
  rw [h3] at key
  nlinarith

end Family

end IsingMag
