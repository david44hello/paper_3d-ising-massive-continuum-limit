-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.ColdFamily
public import IsingMag.Units.ResponseLower
public import IsingMag.Units.PairCovariance

/-!
# Finite readings of the field in a collar

`FiniteReadings` is the cited factorization of the state through finitely many readings of the step field in
a collar.  A reading is a uniformly continuous positive function `p c` of finitely many box integrals of the
step field, and the functions `p c` add up to one.  This file shows that every reading is close in mean
square to a polynomial in smooth smears with tests in the collar, uniformly along families close to the
critical state, and that its mean is bounded below.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

/-! ### A smooth test close to a box -/

/-- The region between the radii 1 and 4 (Euclidean norm). -/
def collarRegion : Set Space := {x | 1 < ‖x‖ ∧ ‖x‖ < 4}

theorem exists_box_test {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i)
    (hbox : ∀ x : Fin 3 → ℝ, (∀ i, a i ≤ x i ∧ x i ≤ b i) → 5 / 4 < ‖x‖ ∧ ‖x‖ < 7 / 4) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 16) : ∃ f : OffTest, (∀ x, 0 ≤ f.1 x ∧ f.1 x ≤ 1) ∧
      (∀ x : Space, (∀ i, a i + δ ≤ x i ∧ x i ≤ b i - δ) → f.1 x = 1) ∧
      (∀ x : Space, (∃ i, x i ≤ a i - δ ∨ b i + δ ≤ x i) → f.1 x = 0) ∧
        tsupport (f.1 : Space → ℝ) ⊆ collarRegion := by
  let F : Space → ℝ := fun x => ∏ i, Real.smoothTransition ((x i - a i + δ) / (2 * δ))
    * Real.smoothTransition ((b i + δ - x i) / (2 * δ))
  have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F := by
    refine contDiff_prod fun i _ => ?_
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Space => x i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact (Real.smoothTransition.contDiff.comp (((h1.sub contDiff_const).add contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub h1).div_const _))
  have h01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1 := fun x => by
    have h : ∀ i, 0 ≤ Real.smoothTransition ((x i - a i + δ) / (2 * δ))
        * Real.smoothTransition ((b i + δ - x i) / (2 * δ)) ∧ Real.smoothTransition ((x i - a i + δ) / (2 * δ))
        * Real.smoothTransition ((b i + δ - x i) / (2 * δ)) ≤ 1 := fun i =>
      ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
        mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.le_one _)⟩
    exact ⟨Finset.prod_nonneg fun i _ => (h i).1, Finset.prod_le_one₀ (fun i _ => (h i).1) fun i _ => (h i).2⟩
  have hzero : ∀ x : Space, (∃ i, x i ≤ a i - δ ∨ b i + δ ≤ x i) → F x = 0 := by
    rintro x ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rcases hi with hi | hi
    · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
        zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (x := (b i + δ - x i) / (2 * δ))
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]
  let D : Set Space := {x | ∀ i, a i - δ ≤ x i ∧ x i ≤ b i + δ}
  have hDc : IsClosed D := by
    have : D = ⋂ i, {x : Space | a i - δ ≤ x i ∧ x i ≤ b i + δ} := by
      ext x
      simp [D]
    rw [this]
    refine isClosed_iInter fun i => ?_
    have h1 : Continuous fun x : Space => x i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact (isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)
  have hDsub : D ⊆ collarRegion := by
    intro x hx
    let x' : Fin 3 → ℝ := fun i => max (a i) (min (x i) (b i))
    have hx' := hbox x' fun i => ⟨le_max_left _ _, max_le (hab i) (min_le_right _ _)⟩
    have hd : ∀ i, |x i - x' i| ≤ δ := fun i => by
      have h1 := hx i
      simp only [x']
      rcases le_total (x i) (b i) with h2 | h2 <;> rcases le_total (a i) (x i) with h3 | h3
      · rw [min_eq_left h2, max_eq_right h3, sub_self, abs_zero]
        exact hδ.le
      · rw [min_eq_left h2, max_eq_left h3, abs_le]
        constructor <;> linarith
      · rw [min_eq_right h2, max_eq_right (hab i), abs_le]
        constructor <;> linarith
      · rw [min_eq_right h2, max_eq_right (hab i), abs_le]
        constructor <;> linarith
    have hup : ∀ i, |x i| < 2 := fun i => by
      have h1 := (norm_le_pi_norm x' i).trans_lt hx'.2
      rw [Real.norm_eq_abs] at h1
      have h2 := abs_le.mp (hd i)
      have h3 := abs_lt.mp h1
      rw [abs_lt]
      constructor <;> linarith
    have hlow : ∃ i, 1 < |x i| := by
      by_contra hno
      push Not at hno
      refine absurd hx'.1 (not_lt.mpr ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_))
      rw [Real.norm_eq_abs]
      have h2 := abs_le.mp (hd i)
      have h3 := abs_le.mp (hno i)
      rw [abs_le]
      constructor <;> linarith
    constructor
    · obtain ⟨i, hi⟩ := hlow
      exact hi.trans_le (EuclideanSpace.norm_eq x ▸ Real.abs_le_sqrt (by
        rw [← sq_abs, ← Real.norm_eq_abs]
        exact Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)))
    · rw [EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num), Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      have h0 := abs_lt.mp (hup 0)
      have h1 := abs_lt.mp (hup 1)
      have h2 := abs_lt.mp (hup 2)
      nlinarith
  have hts : tsupport F ⊆ D := closure_minimal (fun x hx => by
    by_contra hxD
    refine hx (hzero x ?_)
    simp only [D, mem_setOf_eq, not_forall] at hxD
    obtain ⟨i, hi⟩ := hxD
    refine ⟨i, ?_⟩
    by_contra h
    push Not at h
    exact hi ⟨h.1.le, h.2.le⟩) hDc
  have hcomp : HasCompactSupport F := by
    refine (isCompact_closedBall (0 : Space) 4).of_isClosed_subset (isClosed_tsupport _) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hDsub (hts hx)).2.le
  have h0 : (0 : Space) ∉ tsupport F := fun h => by
    have h1 := (hDsub (hts h)).1
    rw [norm_zero] at h1
    linarith
  refine ⟨mkOff F hF hcomp h0, fun x => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [mkOff_apply]
    exact h01 x
  · rw [mkOff_apply]
    refine Finset.prod_eq_one fun i _ => ?_
    have h1 := hx i
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith)), one_mul]
  · rw [mkOff_apply]
    exact hzero x hx
  · rw [tsupport_mkOff]
    exact hts.trans hDsub

/-! ### Sums of spins over few sites -/

theorem isLocal_finsetSum' {κ : Type*} (s : Finset κ) {F : κ → (Site → Bool) → ℝ} (hF : ∀ k ∈ s, IsLocal (F k)) :
    IsLocal fun σ => ∑ k ∈ s, F k σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLocal_const 0
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hF k (Finset.mem_insert_self _ _)).add' (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

variable {Δ E : ℝ}

/-- A sum of spins with coefficients of size `1 / s_n` over the set `S` has second moment at most a constant
times `|S| / n³`. -/
theorem exists_sum_sq_le (hin : CriticalInputs Δ) : ∃ C : ℝ, 0 < C ∧ ∀ J, IsCoupling 0 criticalCoupling J →
    ∀ n : ℕ, 1 ≤ n → ∀ S : Finset Site, S ⊆ closedCube 0 (4 * n) → ∀ d : Site → ℝ, (∀ y, y ∉ S → d y = 0) →
      (∀ y, |d y| ≤ (criticalScale n)⁻¹) →
        IsLocal (spinSum d) ∧ (couplingMean J fun σ => spinSum d σ ^ 2) ≤ C * (S.card / (n : ℝ) ^ 3) := by
  classical
  obtain ⟨ε, K, hA⟩ := exists_avgBounds criticalCoupling_nonneg hin.pair hin.ratio
  obtain ⟨c, hc, hscale⟩ := hA.exists_le_blockScale_sq criticalCoupling_nonneg
  have hK1 := hA.one_le
  have hcsum : ∀ n : ℕ, 1 ≤ n → 0 < cubeSum n := fun n hn => by
    have h1 := avg_pos criticalCoupling_nonneg hn
    have h2 : (0 : ℝ) < n := by exact_mod_cast hn
    exact mul_pos (by positivity) h1
  refine ⟨729 * K * (4 ^ 3 * K) / c, by positivity, fun J hJ n hn S hS d hd0 hd => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 < criticalScale n := criticalScale_pos hn1
  have hbound : SmearBound n 8 1 d := by
    refine ⟨fun z hz => hd0 z fun hzS => ?_, fun z => by rw [one_div]; exact hd z⟩
    have h1 : ‖z‖ ≤ 4 * n := by
      have h2 := hS hzS
      rw [closedCube, Fintype.mem_piFinset] at h2
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      have h3 := Finset.mem_Icc.mp (h2 i)
      simp only [Pi.zero_apply, zero_sub, zero_add] at h3
      rw [Int.norm_eq_abs, abs_le]
      constructor
      · have := h3.1
        have h4 : (-((4 * n : ℕ) : ℤ) : ℝ) ≤ z i := by exact_mod_cast this
        push_cast at h4 ⊢
        linarith
      · have := h3.2
        have h4 : (z i : ℝ) ≤ ((4 * n : ℕ) : ℤ) := by exact_mod_cast this
        push_cast at h4 ⊢
        linarith
    have h2 : ‖scaled n z‖ = ‖scaled 1 z‖ / n := by
      have h3 : scaled n z = (n : ℝ)⁻¹ • scaled 1 z := by
        ext i
        simp [scaled, div_eq_inv_mul]
      rw [h3, norm_smul, norm_inv, Real.norm_of_nonneg hn0.le, div_eq_inv_mul]
    rw [h2, lt_div_iff₀ hn0] at hz
    linarith [norm_scaled_le_two_mul z]
  refine ⟨hbound.isLocal hn0, (hbound.mean_pow_le hn0 hJ 2).trans ?_⟩
  have hexp : ∀ σ, spinSum (fun z => |d z|) σ ^ 2 = ∑ y ∈ S, ∑ y' ∈ S, |d y| * |d y'| * bondSpin y y' σ := by
    intro σ
    rw [spinSum, tsum_eq_sum (s := S) fun z hz => by rw [hd0 z hz, abs_zero, zero_mul], sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    rw [bondSpin]
    ring
  have hloc : ∀ y y', IsLocal fun σ => |d y| * |d y'| * bondSpin y y' σ := fun y y' =>
    (isLocal_bondSpin y y').const_mul' _
  have hmean : (couplingMean (coupling criticalCoupling) fun σ => spinSum (fun z => |d z|) σ ^ 2)
      = ∑ y ∈ S, ∑ y' ∈ S, |d y| * |d y'| * thermalPair criticalCoupling (y' - y) := by
    simp only [hexp]
    refine (couplingMean_sum (coupling criticalCoupling) S (fun y σ => ∑ y' ∈ S, |d y| * |d y'| * bondSpin y y' σ)
      fun y _ => isLocal_finsetSum' _ fun y' _ => hloc y y').trans (Finset.sum_congr rfl fun y _ => ?_)
    refine (couplingMean_sum (coupling criticalCoupling) S (fun y' σ => |d y| * |d y'| * bondSpin y y' σ)
      fun y' _ => hloc y y').trans (Finset.sum_congr rfl fun y' _ => ?_)
    rw [couplingMean_const_mul, unit_coupling_pair_eq criticalCoupling_nonneg]
  rw [hmean]
  have hpair0 : ∀ x, 0 ≤ thermalPair criticalCoupling x := fun x => stateCorr_nonneg criticalCoupling_nonneg _
  have hrow : ∀ y ∈ S, ∑ y' ∈ S, |d y| * |d y'| * thermalPair criticalCoupling (y' - y)
      ≤ (criticalScale n)⁻¹ ^ 2 * (729 * K * (4 ^ 3 * K * cubeSum n)) := by
    intro y hy
    calc ∑ y' ∈ S, |d y| * |d y'| * thermalPair criticalCoupling (y' - y)
        ≤ ∑ y' ∈ S, (criticalScale n)⁻¹ ^ 2 * thermalPair criticalCoupling (y' - y) := by
          refine Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_right ?_ (hpair0 _)
          rw [sq]
          exact mul_le_mul (hd y) (hd y') (abs_nonneg _) (by positivity)
      _ = (criticalScale n)⁻¹ ^ 2 * ∑ y' ∈ S, thermalPair criticalCoupling (y' - y) := (Finset.mul_sum _ _ _).symm
      _ ≤ (criticalScale n)⁻¹ ^ 2 * ∑ y' ∈ closedCube 0 (8 * (4 * n)), thermalPair criticalCoupling (y' - y) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
            fun _ _ _ => hpair0 _) (by positivity)
          have h1 := hS hz
          rw [closedCube, Fintype.mem_piFinset] at h1 ⊢
          intro i
          have h2 := Finset.mem_Icc.mp (h1 i)
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩ <;> push_cast at h2 ⊢ <;> linarith [h2.1, h2.2]
      _ ≤ (criticalScale n)⁻¹ ^ 2 * (729 * K * cubeSum (4 * n)) := by
          refine mul_le_mul_of_nonneg_left (unit71_near_sum_le hA criticalCoupling_nonneg le_rfl (by omega)
            (hS hy)) (by positivity)
      _ ≤ _ := by
          have := unit71_cubeSum_mul_le hA hn (show 1 ≤ 4 by norm_num)
          push_cast at this
          gcongr
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h1 := hscale n hn1
  rw [Nat.floor_natCast] at h1
  have h2 : c * ((n : ℝ) ^ 3 * cubeSum n) ≤ criticalScale n ^ 2 := by
    refine le_of_eq_of_le ?_ h1
    rw [cubeSum]
    change _ = c * ((n : ℝ) ^ 6 * cubeAverage criticalCorr n)
    ring
  have h3 := hcsum n hn
  have h4 : (criticalScale n)⁻¹ ^ 2 ≤ (c * ((n : ℝ) ^ 3 * cubeSum n))⁻¹ := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) h2
  calc (S.card : ℝ) * ((criticalScale n)⁻¹ ^ 2 * (729 * K * (4 ^ 3 * K * cubeSum n)))
      ≤ S.card * ((c * ((n : ℝ) ^ 3 * cubeSum n))⁻¹ * (729 * K * (4 ^ 3 * K * cubeSum n))) := by gcongr
    _ = _ := by field_simp

/-! ### The box integrals are close to smooth smears -/

theorem cellWeight_factor_mem (a b r : ℝ) (y : ℤ) :
    0 ≤ max 0 (min ((y : ℝ) + 1) (r * b) - max (y : ℝ) (r * a)) ∧
      max 0 (min ((y : ℝ) + 1) (r * b) - max (y : ℝ) (r * a)) ≤ 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  have h1 := min_le_left ((y : ℝ) + 1) (r * b)
  have h2 := le_max_left (y : ℝ) (r * a)
  linarith

theorem cellWeight_mem (a b : Fin 3 → ℝ) (r : ℝ) (y : Site) : 0 ≤ cellWeight a b r y ∧ cellWeight a b r y ≤ 1 :=
  ⟨Finset.prod_nonneg fun i _ => (cellWeight_factor_mem _ _ _ _).1,
    Finset.prod_le_one₀ (fun i _ => (cellWeight_factor_mem _ _ _ _).1) fun i _ => (cellWeight_factor_mem _ _ _ _).2⟩

/-- A slab of width `2 w` in the cube of radius `N` contains at most `(2 w + 1) (2 N + 1)²` sites. -/
theorem card_slab_le (N : ℕ) (k : Fin 3) (c w : ℝ) (hw : 0 ≤ w) :
    (((closedCube 0 N).filter fun y : Site => |(y k : ℝ) - c| ≤ w).card : ℝ)
      ≤ (2 * w + 1) * (2 * N + 1) ^ 2 := by
  classical
  let T : Fin 3 → Finset ℤ := fun j => if j = k then Finset.Icc ⌈c - w⌉ ⌊c + w⌋ else Finset.Icc (-(N : ℤ)) N
  have hsub : ((closedCube 0 N).filter fun y : Site => |(y k : ℝ) - c| ≤ w) ⊆ Fintype.piFinset T := by
    intro y hy
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
    rw [closedCube, Fintype.mem_piFinset] at h1
    refine Fintype.mem_piFinset.mpr fun j => ?_
    by_cases hj : j = k
    · subst hj
      simp only [T, if_pos rfl, Finset.mem_Icc]
      have h3 := abs_le.mp h2
      exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
    · simp only [T, if_neg hj]
      simpa using h1 j
  have h1 : ((Finset.Icc ⌈c - w⌉ ⌊c + w⌋).card : ℝ) ≤ 2 * w + 1 := by
    rw [Int.card_Icc]
    have h2 : ((⌊c + w⌋ + 1 - ⌈c - w⌉ : ℤ) : ℝ) ≤ 2 * w + 1 := by
      push_cast
      linarith [Int.floor_le (c + w), Int.le_ceil (c - w)]
    rcases le_total 0 (⌊c + w⌋ + 1 - ⌈c - w⌉) with h | h
    · have h3 : (((⌊c + w⌋ + 1 - ⌈c - w⌉).toNat : ℤ) : ℝ) = ((⌊c + w⌋ + 1 - ⌈c - w⌉ : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg h]
      have h4 : (((⌊c + w⌋ + 1 - ⌈c - w⌉).toNat : ℕ) : ℝ) = (((⌊c + w⌋ + 1 - ⌈c - w⌉).toNat : ℤ) : ℝ) := by
        norm_cast
      rw [h4, h3]
      exact h2
    · rw [Int.toNat_of_nonpos h, Nat.cast_zero]
      linarith
  have h2 : ((Finset.Icc (-(N : ℤ)) N).card : ℝ) = 2 * N + 1 := by
    rw [Int.card_Icc]
    have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [this]
    push_cast
    ring
  have h3 : ((Fintype.piFinset T).card : ℝ) = (Finset.Icc ⌈c - w⌉ ⌊c + w⌋).card * (2 * (N : ℝ) + 1) ^ 2 := by
    rw [Fintype.card_piFinset, ← h2]
    push_cast
    fin_cases k <;> simp [T, Fin.prod_univ_three] <;> ring
  calc (((closedCube 0 N).filter fun y : Site => |(y k : ℝ) - c| ≤ w).card : ℝ)
      ≤ (Fintype.piFinset T).card := by exact_mod_cast Finset.card_le_card hsub
    _ = (Finset.Icc ⌈c - w⌉ ⌊c + w⌋).card * (2 * (N : ℝ) + 1) ^ 2 := h3
    _ ≤ _ := by gcongr

/-- The integral over a box is close in mean square to a smooth smear with a test in the collar. -/
theorem exists_test_near_box (hin : CriticalInputs Δ) {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i)
    (hbox : ∀ x : Fin 3 → ℝ, (∀ i, a i ≤ x i ∧ x i ≤ b i) → 5 / 4 < ‖x‖ ∧ ‖x‖ < 7 / 4) {η : ℝ} (hη : 0 < η) :
    ∃ f : OffTest, tsupport (f.1 : Space → ℝ) ⊆ collarRegion ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ J, IsCoupling 0 criticalCoupling J → IsLocal (boxReading a b n 0) ∧
        (couplingMean J fun σ => (boxReading a b n 0 σ - smearAt n 0 f.1 σ) ^ 2) ≤ η := by
  classical
  obtain ⟨C, hC, hsq⟩ := exists_sum_sq_le hin
  let δ : ℝ := min (1 / 16) (η / (C * 2430))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 16 := min_le_left _ _
  have hδ2 : C * (2430 * δ) ≤ η := by
    have h1 := min_le_right (1 / 16 : ℝ) (η / (C * 2430))
    rw [le_div_iff₀ (by positivity)] at h1
    change δ * (C * 2430) ≤ η at h1
    linarith
  obtain ⟨f, h01, hone, hzero, hsupp⟩ := exists_box_test hab hbox hδ hδ1
  have hbounds : ∀ i, |a i| < 7 / 4 ∧ |b i| < 7 / 4 := fun i => by
    have h1 := (hbox a fun i => ⟨le_rfl, hab i⟩).2
    have h2 := (hbox b fun i => ⟨hab i, le_rfl⟩).2
    exact ⟨by simpa [Real.norm_eq_abs] using (norm_le_pi_norm a i).trans_lt h1,
      by simpa [Real.norm_eq_abs] using (norm_le_pi_norm b i).trans_lt h2⟩
  refine ⟨f, hsupp, ⌈1 / δ⌉₊ + 1, fun n hn J hJ => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hδn : 1 ≤ δ * n := by
    have h1 : 1 / δ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / δ⌉₊ ≤ n))
    rwa [div_le_iff₀ hδ, mul_comm] at h1
  have hs0 : 0 < criticalScale n := criticalScale_pos hn1'
  let w : Site → ℝ := cellWeight a b n
  let u : Site → ℝ := fun y => f.1 (scaled n y)
  -- the box weight agrees with the smooth test away from the faces
  have hfar : ∀ y : Site, (∃ k, |(y k : ℝ)| > 4 * n) → w y = 0 ∧ u y = 0 := by
    rintro y ⟨k, hk⟩
    have ha := abs_lt.mp (hbounds k).1
    have hb := abs_lt.mp (hbounds k).2
    have hx : (scaled n y) k = (y k : ℝ) / n := rfl
    rcases lt_abs.mp hk with hk | hk
    · constructor
      · refine Finset.prod_eq_zero (Finset.mem_univ k) (max_eq_left ?_)
        have h1 := min_le_right ((y k : ℝ) + 1) (n * b k)
        have h2 := le_max_left (y k : ℝ) (n * a k)
        nlinarith
      · refine hzero _ ⟨k, Or.inr ?_⟩
        rw [hx, le_div_iff₀ hn0]
        nlinarith
    · constructor
      · refine Finset.prod_eq_zero (Finset.mem_univ k) (max_eq_left ?_)
        have h1 := min_le_left ((y k : ℝ) + 1) (n * b k)
        have h2 := le_max_right (y k : ℝ) (n * a k)
        nlinarith
      · refine hzero _ ⟨k, Or.inl ?_⟩
        rw [hx, div_le_iff₀ hn0]
        nlinarith
  let S : Finset Site := (Finset.univ : Finset (Fin 3)).biUnion fun k =>
    ((closedCube 0 (4 * n)).filter fun y : Site => |(y k : ℝ) - n * a k| ≤ 2 * δ * n)
      ∪ (closedCube 0 (4 * n)).filter fun y : Site => |(y k : ℝ) - n * b k| ≤ 2 * δ * n
  have hSsub : S ⊆ closedCube 0 (4 * n) := by
    intro y hy
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp hy
    rcases Finset.mem_union.mp hk with h | h <;> exact (Finset.mem_filter.mp h).1
  have hagree : ∀ y, y ∉ S → w y = u y := by
    intro y hy
    by_cases hcube : y ∈ closedCube 0 (4 * n)
    · have hoff : ∀ k, 2 * δ * n < |(y k : ℝ) - n * a k| ∧ 2 * δ * n < |(y k : ℝ) - n * b k| := by
        intro k
        constructor <;> · by_contra h
                          refine hy (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_union.mpr ?_⟩)
                          first
                            | exact Or.inl (Finset.mem_filter.mpr ⟨hcube, not_lt.mp h⟩)
                            | exact Or.inr (Finset.mem_filter.mpr ⟨hcube, not_lt.mp h⟩)
      by_cases hins : ∀ k, n * a k + 2 * δ * n < y k ∧ (y k : ℝ) < n * b k - 2 * δ * n
      · have h1 : w y = 1 := by
          refine Finset.prod_eq_one fun k _ => ?_
          obtain ⟨h2, h3⟩ := hins k
          rw [min_eq_left (by nlinarith), max_eq_left (a := (y k : ℝ)) (b := n * a k) (by nlinarith), add_sub_cancel_left]
          exact max_eq_right zero_le_one
        have h2 : u y = 1 := by
          refine hone _ fun k => ?_
          obtain ⟨h2, h3⟩ := hins k
          change _ ≤ (y k : ℝ) / n ∧ (y k : ℝ) / n ≤ _
          rw [le_div_iff₀ hn0, div_le_iff₀ hn0]
          constructor <;> nlinarith
        rw [h1, h2]
      · simp only [not_forall, not_and_or, not_lt] at hins
        obtain ⟨k, hk⟩ := hins
        have h1 := hoff k
        have hab' : (n : ℝ) * a k ≤ n * b k := mul_le_mul_of_nonneg_left (hab k) hn0.le
        have hside : (y k : ℝ) < n * a k - 2 * δ * n ∨ n * b k + 2 * δ * n < y k := by
          rcases hk with hk | hk
          · left
            rcases lt_abs.mp h1.1 with h2 | h2 <;> linarith
          · right
            rcases lt_abs.mp h1.2 with h2 | h2 <;> linarith
        have hw0 : w y = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ k) (max_eq_left ?_)
          rcases hside with h2 | h2
          · have h3 := min_le_left ((y k : ℝ) + 1) (n * b k)
            have h4 := le_max_right (y k : ℝ) (n * a k)
            nlinarith
          · have h3 := min_le_right ((y k : ℝ) + 1) (n * b k)
            have h4 := le_max_left (y k : ℝ) (n * a k)
            nlinarith
        have hu0 : u y = 0 := by
          refine hzero _ ⟨k, ?_⟩
          change (y k : ℝ) / n ≤ _ ∨ _ ≤ (y k : ℝ) / n
          rw [div_le_iff₀ hn0, le_div_iff₀ hn0]
          rcases hside with h2 | h2
          · left; nlinarith
          · right; nlinarith
        rw [hw0, hu0]
    · have h1 : ∃ k, |(y k : ℝ)| > 4 * n := by
        by_contra hno
        push Not at hno
        refine hcube ?_
        rw [closedCube, Fintype.mem_piFinset]
        intro k
        have h2 := abs_le.mp (hno k)
        simp only [Pi.zero_apply, zero_sub, zero_add, Finset.mem_Icc]
        constructor
        · have : ((-((4 * n : ℕ) : ℤ) : ℤ) : ℝ) ≤ (y k : ℝ) := by push_cast; linarith [h2.1]
          exact_mod_cast this
        · have : (y k : ℝ) ≤ (((4 * n : ℕ) : ℤ) : ℝ) := by push_cast; linarith [h2.2]
          exact_mod_cast this
      rw [(hfar y h1).1, (hfar y h1).2]
  have hcard : (S.card : ℝ) ≤ 2430 * δ * n ^ 3 := by
    have h1 : ∀ k : Fin 3, ((((closedCube 0 (4 * n)).filter fun y : Site => |(y k : ℝ) - n * a k| ≤ 2 * δ * n)
        ∪ (closedCube 0 (4 * n)).filter fun y : Site => |(y k : ℝ) - n * b k| ≤ 2 * δ * n).card : ℝ)
          ≤ 2 * ((2 * (2 * δ * n) + 1) * (2 * ((4 * n : ℕ) : ℝ) + 1) ^ 2) := fun k => by
      have h2 := card_slab_le (4 * n) k (n * a k) (2 * δ * n) (by positivity)
      have h3 := card_slab_le (4 * n) k (n * b k) (2 * δ * n) (by positivity)
      have h4 : ((((closedCube 0 (4 * n)).filter fun y : Site => |(y k : ℝ) - n * a k| ≤ 2 * δ * n)
        ∪ (closedCube 0 (4 * n)).filter fun y : Site => |(y k : ℝ) - n * b k| ≤ 2 * δ * n).card : ℝ)
          ≤ ((closedCube 0 (4 * n)).filter fun y : Site => |(y k : ℝ) - n * a k| ≤ 2 * δ * n).card
            + ((closedCube 0 (4 * n)).filter fun y : Site => |(y k : ℝ) - n * b k| ≤ 2 * δ * n).card := by
        exact_mod_cast Finset.card_union_le _ _
      linarith
    have h2 : (S.card : ℝ) ≤ ∑ _k : Fin 3, 2 * ((2 * (2 * δ * n) + 1) * (2 * ((4 * n : ℕ) : ℝ) + 1) ^ 2) := by
      refine le_trans ?_ (Finset.sum_le_sum fun k _ => h1 k)
      exact_mod_cast Finset.card_biUnion_le
    refine h2.trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have h3 : 2 * (2 * δ * n) + 1 ≤ 5 * (δ * n) := by linarith
    have h4 : (2 * (4 * (n : ℝ)) + 1) ^ 2 ≤ 81 * n ^ 2 := by nlinarith
    calc (3 : ℝ) * (2 * ((2 * (2 * δ * n) + 1) * (2 * (4 * (n : ℝ)) + 1) ^ 2))
        ≤ 3 * (2 * (5 * (δ * n) * (81 * n ^ 2))) := by gcongr
      _ = 2430 * δ * n ^ 3 := by ring
  -- all sums are finite
  have hw0 : ∀ y, y ∉ closedCube 0 (4 * n) → (criticalScale n)⁻¹ * w y = 0 := fun y hy => by
    by_cases h : ∃ k, |(y k : ℝ)| > 4 * n
    · rw [(hfar y h).1, mul_zero]
    · push Not at h
      refine absurd ?_ hy
      rw [closedCube, Fintype.mem_piFinset]
      intro k
      have h2 := abs_le.mp (h k)
      simp only [Pi.zero_apply, zero_sub, zero_add, Finset.mem_Icc]
      constructor
      · have : ((-((4 * n : ℕ) : ℤ) : ℤ) : ℝ) ≤ (y k : ℝ) := by push_cast; linarith [h2.1]
        exact_mod_cast this
      · have : (y k : ℝ) ≤ (((4 * n : ℕ) : ℤ) : ℝ) := by push_cast; linarith [h2.2]
        exact_mod_cast this
  have hread : boxReading a b n 0 = spinSum fun y => (criticalScale n)⁻¹ * w y := by
    funext σ
    simp only [boxReading, sub_zero, w]
  have hsmear : smearAt n 0 f.1 = spinSum fun y => (criticalScale n)⁻¹ * u y := by
    rw [smearAt_eq_spinSum]
    simp only [sub_zero, u]
  have hwle : ∀ y, |(criticalScale n)⁻¹ * w y| ≤ (criticalScale n)⁻¹ := fun y => by
    have h1 := cellWeight_mem a b n y
    rw [abs_of_nonneg (mul_nonneg (by positivity) h1.1)]
    exact mul_le_of_le_one_right (by positivity) h1.2
  refine ⟨?_, ?_⟩
  · rw [hread]
    exact (hsq J hJ n hn1 (closedCube 0 (4 * n)) subset_rfl _ hw0 hwle).1
  · have hdiff : ∀ σ, boxReading a b n 0 σ - smearAt n 0 f.1 σ
        = spinSum (fun y => (criticalScale n)⁻¹ * (w y - u y)) σ := fun σ => by
      have h1 : Summable fun y => (criticalScale n)⁻¹ * w y * spin (σ y) :=
        summable_of_ne_finset_zero (s := closedCube 0 (4 * n)) fun y hy => by rw [hw0 y hy, zero_mul]
      have h2 : Summable fun y => (criticalScale n)⁻¹ * u y * spin (σ y) := by
        have h3 := (summable_ctest hn0 0 (OffTest.toC f) σ).mul_left (criticalScale n)⁻¹
        refine h3.congr fun y => ?_
        simp only [sub_zero, u, OffTest.toC, mul_assoc]
      rw [hread, hsmear, spinSum, spinSum, spinSum, ← h1.tsum_sub h2]
      refine tsum_congr fun y => ?_
      ring
    simp only [hdiff]
    refine ((hsq J hJ n hn1 S hSsub _ (fun y hy => by rw [hagree y hy, sub_self, mul_zero]) fun y => ?_).2).trans ?_
    · rw [abs_mul, abs_of_pos (inv_pos.mpr hs0)]
      refine mul_le_of_le_one_right (by positivity) ?_
      have h1 := cellWeight_mem a b n y
      have h2 := h01 (scaled n y)
      rw [abs_le]
      constructor <;> simp only [w, u] <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · refine le_trans ?_ hδ2
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      rw [div_le_iff₀ (by positivity)]
      exact hcard

end IsingMag
