-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.CondMean
public import IsingMag.Lattice.EquationOfState

/-!
# The conditional odds bounds in infinite volume and their consequences

All bounds are uniform in the couplings between zero and the critical coupling.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

/-- `θ` bounds the logarithm of the odds between the assignments of `B` and of `S`. -/
def OddsLe (J : Site → Site → ℝ) (B S : Finset Site) (θ : ℝ) : Prop :=
  ∀ τ : Site → Bool, |logOdds (couplingState J : Measure (Site → Bool)) B S τ| ≤ θ

variable {J J' : Site → Site → ℝ} {B S I : Finset Site} {θ : ℝ} {f : (Site → Bool) → ℝ}

/-! ### Passage to infinite volume -/

theorem assignmentMass_eq_integral (μ : Measure (Site → Bool)) (T : Finset Site) (τ : Site → Bool) :
    assignmentMass μ T τ = ∫ σ, agreeOn (T : Set Site) τ σ ∂μ := by
  have hset : MeasurableSet {σ : Site → Bool | ∀ x ∈ T, σ x = τ x} := by
    have : {σ : Site → Bool | ∀ x ∈ T, σ x = τ x} = ⋂ x ∈ T, {σ | σ x = τ x} := by
      ext σ; simp
    rw [this]
    exact Finset.measurableSet_biInter T fun x _ => measurableSet_eq_fun (measurable_pi_apply x)
      measurable_const
  have h : agreeOn (T : Set Site) τ = {σ : Site → Bool | ∀ x ∈ T, σ x = τ x}.indicator 1 := by
    funext σ
    by_cases hs : ∀ x ∈ (T : Set Site), σ x = τ x
    · rw [agreeOn_of_agree hs, Set.indicator_of_mem (show σ ∈ {σ | ∀ x ∈ T, σ x = τ x} from hs)]
      rfl
    · rw [agreeOn_of_not hs, Set.indicator_of_notMem (show σ ∉ {σ | ∀ x ∈ T, σ x = τ x} from hs)]
  rw [assignmentMass, h, integral_indicator_one hset]

theorem tendsto_logOdds (hJ : IsCoupling 0 criticalCoupling J) (B S : Finset Site)
    (τ : Site → Bool) :
    Tendsto (fun n => logOdds (couplingLaw J (cube n) 0 : Measure (Site → Bool)) B S τ) atTop
      (𝓝 (logOdds (couplingState J : Measure (Site → Bool)) B S τ)) := by
  have hmass : ∀ T : Finset Site,
      Tendsto (fun n => assignmentMass (couplingLaw J (cube n) 0 : Measure (Site → Bool)) T τ) atTop
        (𝓝 (assignmentMass (couplingState J : Measure (Site → Bool)) T τ)) := fun T => by
    simp only [assignmentMass_eq_integral]
    exact tendsto_couplingLaw hJ (isLocal_agreeOn T τ)
  have hpos : ∀ T : Finset Site, 0 < assignmentMass (couplingState J : Measure (Site → Bool)) T τ :=
    fun T => by
      rw [assignmentMass_eq_integral]
      exact couplingMean_agreeOn_pos hJ T τ
  exact ((hmass _).div ((hmass _).mul (hmass _)) (mul_pos (hpos _) (hpos _)).ne').log
    (div_pos (hpos _) (mul_pos (hpos _) (hpos _))).ne'

theorem exists_subset_cube (T : Finset Site) : ∃ N : ℕ, ∀ n, N ≤ n → T ⊆ cube n := by
  obtain ⟨N, hN⟩ := exists_cube fun i : Fin T.card => (T.equivFin.symm i : Site)
  refine ⟨N, fun n hn y hy => ?_⟩
  have := hN n hn (T.equivFin ⟨y, hy⟩)
  simpa using this

theorem exists_oddsLe_exterior (hodds : WeakOdds) : ∃ K C : ℝ,
    ∀ J, IsCoupling 0 criticalCoupling J → ∀ B S : Finset Site, Disjoint B S →
      ∀ (x : Site) (u l : ℕ), 1 ≤ u → K * u < l → (∀ b ∈ B, dist b x ≤ u) →
        (∀ d ∈ S, (l : ℝ) ≤ dist d x) →
          OddsLe J B S (C * √(cubeAverage criticalCorr l / cubeAverage criticalCorr u)) := by
  obtain ⟨K, C, h⟩ := hodds.exterior
  refine ⟨K, C, fun J hJ B S hBS x u l hu hl hB hS τ => ?_⟩
  obtain ⟨N, hN⟩ := exists_subset_cube (B ∪ S)
  exact le_of_tendsto (tendsto_logOdds hJ B S τ).abs ((eventually_ge_atTop N).mono fun n hn =>
    h J hJ (cube n) B S 0 τ (Finset.union_subset_left (hN n hn)) (Finset.union_subset_right (hN n hn))
      hBS x u l hu hl hB hS)

theorem exists_oddsLe_bounded (hodds : WeakOdds) {c₁ C₁ : ℝ} (hc : 0 < c₁) (hC : 0 < C₁) : ∃ C : ℝ,
    ∀ J, IsCoupling 0 criticalCoupling J → ∀ B S : Finset Site, Disjoint B S → ∀ l : ℕ, 1 ≤ l →
      (∀ b ∈ B, ∀ b' ∈ B, dist b b' ≤ C₁ * l) → (∀ b ∈ B, ∀ d ∈ S, c₁ * l ≤ dist b d) →
        OddsLe J B S C := by
  obtain ⟨C, h⟩ := hodds.bounded_ratio c₁ C₁ hc hC
  refine ⟨C, fun J hJ B S hBS l hl hB hS τ => ?_⟩
  obtain ⟨N, hN⟩ := exists_subset_cube (B ∪ S)
  exact le_of_tendsto (tendsto_logOdds hJ B S τ).abs ((eventually_ge_atTop N).mono fun n hn =>
    h J hJ (cube n) B S 0 τ (Finset.union_subset_left (hN n hn)) (Finset.union_subset_right (hN n hn))
      hBS l hl hB hS)

/-! ### Conditional means from the odds -/

/-- The joint probability of two assignments against the product of the probabilities. -/
theorem joint_bounds (hJ : IsCoupling 0 criticalCoupling J) (hBS : Disjoint B S) (h : OddsLe J B S θ)
    (s τ : Site → Bool) :
    Real.exp (-θ) * (couplingMean J (agreeOn (B : Set Site) s) * couplingMean J (agreeOn (S : Set Site) τ))
        ≤ (couplingMean J fun σ => agreeOn (B : Set Site) s σ * agreeOn (S : Set Site) τ σ) ∧
      (couplingMean J fun σ => agreeOn (B : Set Site) s σ * agreeOn (S : Set Site) τ σ)
        ≤ Real.exp θ
          * (couplingMean J (agreeOn (B : Set Site) s) * couplingMean J (agreeOn (S : Set Site) τ)) := by
  classical
  let ρ : Site → Bool := fun x => if x ∈ B then s x else τ x
  have h1 : agreeOn (B : Set Site) ρ = agreeOn (B : Set Site) s := agreeOn_congr fun x hx => by
    simp only [ρ, if_pos (Finset.mem_coe.mp hx)]
  have h2 : agreeOn (S : Set Site) ρ = agreeOn (S : Set Site) τ := agreeOn_congr fun x hx => by
    simp only [ρ, if_neg (Finset.disjoint_right.mp hBS (Finset.mem_coe.mp hx))]
  have h3 : agreeOn ((B ∪ S : Finset Site) : Set Site) ρ
      = fun σ => agreeOn (B : Set Site) s σ * agreeOn (S : Set Site) τ σ := funext fun σ => by
    rw [Finset.coe_union, agreeOn_union, h1, h2]
  have hB := couplingMean_agreeOn_pos hJ B ρ
  have hS := couplingMean_agreeOn_pos hJ S ρ
  have hU := couplingMean_agreeOn_pos hJ (B ∪ S) ρ
  have hodd := abs_le.mp (h ρ)
  rw [logOdds, assignmentMass_eq_integral, assignmentMass_eq_integral, assignmentMass_eq_integral] at hodd
  change -θ ≤ Real.log (couplingMean J _ / (couplingMean J _ * couplingMean J _))
    ∧ Real.log (couplingMean J _ / (couplingMean J _ * couplingMean J _)) ≤ θ at hodd
  have hprod := mul_pos hB hS
  have hq := div_pos hU hprod
  rw [Real.le_log_iff_exp_le hq, Real.log_le_iff_le_exp hq, le_div_iff₀ hprod, div_le_iff₀ hprod] at hodd
  rw [h1, h2, h3] at hodd
  exact hodd

/-- The conditional mean of a function of the spins in `B` as a sum. -/
theorem predict_eq_sum (hf : DependsOn f (B : Set Site)) (τ : Site → Bool) :
    predict J S f τ = ∑ s : B → Bool, f (extend B s)
      * ((couplingMean J fun σ => agreeOn (B : Set Site) (extend B s) σ * agreeOn (S : Set Site) τ σ)
        / couplingMean J (agreeOn (S : Set Site) τ)) := by
  have hfl : IsLocal f := isLocal_of_dependsOn hf
  rw [predict_eq, couplingMean_eq_sum J B ((isLocal_agreeOn S τ).mul' hfl), Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_div_assoc, ← couplingMean_const_mul]
  congr 2
  funext σ
  have := agreeOn_mul_of_dependsOn hf (extend B s) σ
  linear_combination agreeOn (S : Set Site) τ σ * this

theorem couplingMean_eq_sum_mass (hf : DependsOn f (B : Set Site)) :
    couplingMean J f = ∑ s : B → Bool, f (extend B s)
      * couplingMean J (agreeOn (B : Set Site) (extend B s)) := by
  rw [couplingMean_eq_sum J B (isLocal_of_dependsOn hf)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← couplingMean_const_mul]
  congr 1
  funext σ
  rw [agreeOn_mul_of_dependsOn hf, mul_comm]

theorem dependsOn_abs {T : Set Site} (hf : DependsOn f T) : DependsOn (fun σ => |f σ|) T :=
  fun _ _ h => congrArg abs (hf h)

theorem ratio_bounds (hJ : IsCoupling 0 criticalCoupling J) (hBS : Disjoint B S) (h : OddsLe J B S θ)
    (s τ : Site → Bool) :
    Real.exp (-θ) * couplingMean J (agreeOn (B : Set Site) s)
        ≤ (couplingMean J fun σ => agreeOn (B : Set Site) s σ * agreeOn (S : Set Site) τ σ)
          / couplingMean J (agreeOn (S : Set Site) τ) ∧
      (couplingMean J fun σ => agreeOn (B : Set Site) s σ * agreeOn (S : Set Site) τ σ)
          / couplingMean J (agreeOn (S : Set Site) τ)
        ≤ Real.exp θ * couplingMean J (agreeOn (B : Set Site) s) := by
  have hS := couplingMean_agreeOn_pos hJ S τ
  obtain ⟨h1, h2⟩ := joint_bounds hJ hBS h s τ
  rw [le_div_iff₀ hS, div_le_iff₀ hS]
  exact ⟨by linarith, by linarith⟩

theorem abs_predict_le_of_oddsLe (hJ : IsCoupling 0 criticalCoupling J) (hBS : Disjoint B S)
    (h : OddsLe J B S θ) (hf : DependsOn f (B : Set Site)) (τ : Site → Bool) :
    |predict J S f τ| ≤ Real.exp θ * couplingMean J fun σ => |f σ| := by
  rw [predict_eq_sum hf, couplingMean_eq_sum_mass (dependsOn_abs hf), Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  have hr := ratio_bounds hJ hBS h (extend B s) τ
  have h0 : 0 ≤ Real.exp (-θ) * couplingMean J (agreeOn (B : Set Site) (extend B s)) :=
    mul_nonneg (Real.exp_pos _).le (couplingMean_agreeOn_pos hJ B _).le
  rw [abs_mul, abs_of_nonneg (h0.trans hr.1)]
  calc |f (extend B s)| * _ ≤ |f (extend B s)|
        * (Real.exp θ * couplingMean J (agreeOn (B : Set Site) (extend B s))) :=
          mul_le_mul_of_nonneg_left hr.2 (abs_nonneg _)
    _ = _ := by ring

/-- For a nonnegative function the conditional mean is also bounded from below. -/
theorem le_predict_of_oddsLe (hJ : IsCoupling 0 criticalCoupling J) (hBS : Disjoint B S)
    (h : OddsLe J B S θ) (hf : DependsOn f (B : Set Site)) (h0 : ∀ σ, 0 ≤ f σ) (τ : Site → Bool) :
    Real.exp (-θ) * couplingMean J f ≤ predict J S f τ := by
  rw [predict_eq_sum hf, couplingMean_eq_sum_mass hf, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  calc Real.exp (-θ) * (f (extend B s) * couplingMean J (agreeOn (B : Set Site) (extend B s)))
      = f (extend B s) * (Real.exp (-θ) * couplingMean J (agreeOn (B : Set Site) (extend B s))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ratio_bounds hJ hBS h (extend B s) τ).1 (h0 _)

theorem abs_predict_sub_le_of_oddsLe (hJ : IsCoupling 0 criticalCoupling J) (hBS : Disjoint B S)
    (h : OddsLe J B S θ) (hf : DependsOn f (B : Set Site)) (τ : Site → Bool) :
    |predict J S f τ - couplingMean J f| ≤ (Real.exp θ - 1) * couplingMean J fun σ => |f σ| := by
  rw [predict_eq_sum hf, couplingMean_eq_sum_mass hf, couplingMean_eq_sum_mass (dependsOn_abs hf),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  have hr := ratio_bounds hJ hBS h (extend B s) τ
  have hB := couplingMean_agreeOn_pos hJ B (extend B s)
  set m := couplingMean J (agreeOn (B : Set Site) (extend B s)) with hm
  have hexp : 2 ≤ Real.exp θ + Real.exp (-θ) := by
    have h1 := Real.add_one_le_exp θ
    have h2 := Real.add_one_le_exp (-θ)
    linarith
  rw [← mul_sub, abs_mul]
  calc |f (extend B s)| * _ ≤ |f (extend B s)| * ((Real.exp θ - 1) * m) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_le]
        constructor
        · nlinarith [hr.1]
        · linarith [hr.2]
    _ = _ := by ring

/-! ### The bounds with constants -/

theorem OddsLe.mono {θ' : ℝ} (h : OddsLe J B S θ) (hθ : θ ≤ θ') : OddsLe J B S θ' :=
  fun τ => (h τ).trans hθ

/-- The conditional mean of a centred function of the spins in a cube of radius `u`, for every
assignment of a finite set at distance at least `l`. -/
theorem exists_predict_le_exterior {Δ : ℝ} (hin : CriticalInputs Δ) (hodds : WeakOdds) :
    ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ J, IsCoupling 0 criticalCoupling J →
      ∀ (x : Site) (u l : ℕ), 1 ≤ u → K₀ * u < l → ∀ f : (Site → Bool) → ℝ,
        DependsOn f (closedCube x u : Set Site) → couplingMean J f = 0 →
          ∀ S : Finset Site, (∀ y ∈ S, (l : ℝ) ≤ dist y x) → ∀ τ,
            |predict J S f τ| ≤ C * √(cubeAverage criticalCorr l / cubeAverage criticalCorr u)
              * couplingMean J fun σ => |f σ| := by
  obtain ⟨ε, K, hA⟩ := exists_avgBounds criticalCoupling_nonneg hin.pair hin.ratio
  obtain ⟨K₁, C₁, hC₁⟩ := exists_oddsLe_exterior hodds
  have hK := hA.one_le
  set M := |C₁| * √K with hM
  refine ⟨max 2 ⌈K₁⌉₊, le_max_left _ _, (|C₁| + 1) * Real.exp M, by positivity,
    fun J hJ x u l hu hl f hf h0 S hS τ => ?_⟩
  have hul : u ≤ l := by nlinarith [le_max_left 2 ⌈K₁⌉₊]
  have hu0 : 0 ≤ cubeAverage criticalCorr u := (avg_pos criticalCoupling_nonneg hu).le
  have hratio : cubeAverage criticalCorr l / cubeAverage criticalCorr u ≤ K :=
    div_le_of_le_mul₀ hu0 (by linarith) (hA.avg_le criticalCoupling_nonneg hu hul)
  have hdisj : Disjoint (closedCube x u) S := Finset.disjoint_left.mpr fun y hy hy' => by
    have h1 := mem_closedCube.mp hy
    have h2 := hS y hy'
    have h3 : (l : ℝ) ≤ u := h2.trans h1
    have h4 : l ≤ u := by exact_mod_cast h3
    nlinarith [le_max_left 2 ⌈K₁⌉₊]
  have hK₁ : K₁ * u < l := by
    have h1 : K₁ ≤ (max 2 ⌈K₁⌉₊ : ℕ) := (Nat.le_ceil K₁).trans (by exact_mod_cast le_max_right _ _)
    have h2 : (((max 2 ⌈K₁⌉₊ : ℕ) : ℝ)) * u < l := by exact_mod_cast hl
    nlinarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)]
  set q := √(cubeAverage criticalCorr l / cubeAverage criticalCorr u) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqK : q ≤ √K := Real.sqrt_le_sqrt hratio
  have hθ : OddsLe J (closedCube x u) S (|C₁| * q) :=
    (hC₁ J hJ (closedCube x u) S hdisj x u l hu hK₁ (fun b hb => mem_closedCube.mp hb) hS).mono
      (mul_le_mul_of_nonneg_right (le_abs_self _) hq0)
  have hmain := abs_predict_sub_le_of_oddsLe hJ hdisj hθ hf τ
  rw [h0, sub_zero] at hmain
  have hE : 0 ≤ couplingMean J fun σ => |f σ| := couplingMean_nonneg J fun _ => abs_nonneg _
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ hE)
  have hθM : |C₁| * q ≤ M := mul_le_mul_of_nonneg_left hqK (abs_nonneg _)
  have h1 : Real.exp (|C₁| * q) - 1 ≤ |C₁| * q * Real.exp (|C₁| * q) := by
    have h2 := Real.add_one_le_exp (-(|C₁| * q))
    have h3 : Real.exp (-(|C₁| * q)) * Real.exp (|C₁| * q) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (|C₁| * q)]
  calc Real.exp (|C₁| * q) - 1 ≤ |C₁| * q * Real.exp (|C₁| * q) := h1
    _ ≤ (|C₁| + 1) * q * Real.exp M := by
        have h2 : |C₁| * q ≤ (|C₁| + 1) * q := by nlinarith
        exact mul_le_mul h2 (Real.exp_le_exp.mpr hθM) (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

theorem exists_predict_le_bounded (hodds : WeakOdds) {c₁ C₁ : ℝ} (hc : 0 < c₁) (hC : 0 < C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ J, IsCoupling 0 criticalCoupling J → ∀ B S : Finset Site, ∀ l : ℕ, 1 ≤ l →
      (∀ b ∈ B, ∀ b' ∈ B, dist b b' ≤ C₁ * l) → (∀ b ∈ B, ∀ d ∈ S, c₁ * l ≤ dist b d) →
        ∀ f : (Site → Bool) → ℝ, DependsOn f (B : Set Site) → ∀ τ,
          |predict J S f τ| ≤ C * couplingMean J fun σ => |f σ| := by
  obtain ⟨C, h⟩ := exists_oddsLe_bounded hodds hc hC
  refine ⟨Real.exp C, Real.exp_pos C, fun J hJ B S l hl hB hS f hf τ => ?_⟩
  have hdisj : Disjoint B S := Finset.disjoint_left.mpr fun y hy hy' => by
    have h1 := hS y hy y hy'
    rw [dist_self] at h1
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl
    nlinarith
  exact abs_predict_le_of_oddsLe hJ hdisj (h J hJ B S hdisj l hl hB hS) hf τ

theorem couplingMean_spin (hJ : IsCoupling 0 criticalCoupling J) (x : Site) :
    (couplingMean J fun σ => spin (σ x)) = 0 := by
  have hl : IsLocal fun σ : Site → Bool => spin (σ x) :=
    isLocal_of_dependsOn (A := {x}) fun σ τ h => by simp only [h x (by simp)]
  have h := couplingMean_flip hJ hl
  have h1 : (fun σ : Site → Bool => spin (!σ x)) = fun σ => (-1) * spin (σ x) := funext fun σ => by
    cases σ x <;> norm_num [spin]
  rw [h1, couplingMean_const_mul] at h
  linarith

/-- The conditional mean of one spin. -/
theorem exists_predict_spin_le {Δ : ℝ} (hin : CriticalInputs Δ) (hodds : WeakOdds) :
    ∃ C : ℝ, 0 < C ∧ ∀ J, IsCoupling 0 criticalCoupling J → ∀ (x : Site) (l : ℕ), 1 ≤ l →
      ∀ S : Finset Site, (∀ y ∈ S, (l : ℝ) ≤ dist y x) → ∀ τ,
        |predict J S (fun σ => spin (σ x)) τ| ≤ C * √(cubeAverage criticalCorr l) := by
  obtain ⟨ε, K, hA⟩ := exists_avgBounds criticalCoupling_nonneg hin.pair hin.ratio
  obtain ⟨K₀, hK₀, C, hC, h⟩ := exists_predict_le_exterior hin hodds
  have hK := hA.one_le
  set A₁ := cubeAverage criticalCorr 1 with hA₁
  have hA₁pos : 0 < A₁ := avg_pos criticalCoupling_nonneg le_rfl
  set D := K * (K₀ : ℝ) ^ (3 / 2 : ℝ) / A₁ with hD
  have hD0 : 0 < D := by
    have : (0 : ℝ) < K₀ := by exact_mod_cast (by omega : 0 < K₀)
    positivity
  refine ⟨C / √A₁ + √D, by positivity, fun J hJ x l hl S hS τ => ?_⟩
  have hloc : IsLocal fun σ : Site → Bool => spin (σ x) :=
    isLocal_of_dependsOn (A := {x}) fun σ τ h => by simp only [h x (by simp)]
  have hAl : 0 < cubeAverage criticalCorr l := avg_pos criticalCoupling_nonneg hl
  by_cases hlK : K₀ * 1 < l
  · have hdep : DependsOn (fun σ : Site → Bool => spin (σ x)) (closedCube x 1 : Set Site) :=
      fun σ σ' hs => by
        simp only
        rw [hs x (Finset.mem_coe.mpr (mem_closedCube.mpr (by simp)))]
    have hmain := h J hJ x 1 l le_rfl hlK _ hdep (couplingMean_spin hJ x) S hS τ
    simp only [abs_spin, couplingMean_const, mul_one] at hmain
    rw [Real.sqrt_div hAl.le] at hmain
    refine hmain.trans ?_
    have h1 : C * (√(cubeAverage criticalCorr l) / √(cubeAverage criticalCorr 1))
        = C / √A₁ * √(cubeAverage criticalCorr l) := by rw [hA₁]; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg D]) (Real.sqrt_nonneg _)
  · have h1 : |predict J S (fun σ => spin (σ x)) τ| ≤ 1 :=
      abs_predict_le hJ S hloc (fun σ => (abs_spin _).le) τ
    refine h1.trans ?_
    have hgrow : A₁ ≤ K * ((l : ℝ) / (1 : ℕ)) ^ (3 / 2 : ℝ) * cubeAverage criticalCorr l :=
      hA.growth 1 l le_rfl hl
    have hlK' : (l : ℝ) / (1 : ℕ) ≤ K₀ := by
      rw [Nat.cast_one, div_one]
      exact_mod_cast (by omega : l ≤ K₀)
    have hpow : ((l : ℝ) / (1 : ℕ)) ^ (3 / 2 : ℝ) ≤ (K₀ : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hlK' (by norm_num)
    have h2 : 1 ≤ D * cubeAverage criticalCorr l := by
      rw [hD, div_mul_eq_mul_div, le_div_iff₀ hA₁pos, one_mul]
      refine hgrow.trans (mul_le_mul_of_nonneg_right ?_ hAl.le)
      exact mul_le_mul_of_nonneg_left hpow (by linarith)
    have h3 : 1 ≤ √D * √(cubeAverage criticalCorr l) := by
      rw [← Real.sqrt_mul hD0.le]
      exact Real.one_le_sqrt.mpr h2
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have : 0 ≤ C / √A₁ := by positivity
    linarith

/-! ### Two laws whose couplings agree on `I` -/

theorem couplingMean_le_of_agree (hJ : IsCoupling 0 criticalCoupling J)
    (hJ' : IsCoupling 0 criticalCoupling J') (h : ∀ u ∈ I, ∀ v, J u v = J' u v) (hS : Encloses S I)
    (hB : B ⊆ I) (hθ : OddsLe J B S θ) (hθ' : OddsLe J' B S θ) (hf : DependsOn f (B : Set Site))
    (h0 : ∀ σ, 0 ≤ f σ) : couplingMean J f ≤ Real.exp (2 * θ) * couplingMean J' f := by
  have hBS : Disjoint B S := Finset.disjoint_of_subset_left hB hS.disjoint
  let τ : Site → Bool := fun _ => true
  have h1 := le_predict_of_oddsLe hJ hBS hθ hf h0 τ
  have h2 := (le_abs_self _).trans (abs_predict_le_of_oddsLe hJ' hBS hθ' hf τ)
  simp only [abs_of_nonneg (h0 _)] at h2
  have hf' : DependsOn f ((I ∪ S : Finset Site) : Set Site) :=
    dependsOn_mono_set (Finset.coe_subset.mpr (hB.trans Finset.subset_union_left)) hf
  rw [predict_congr_coupling hJ hJ' h hS hf'] at h1
  have h3 := h1.trans h2
  have h4 : Real.exp θ * Real.exp (-θ) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h5 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos θ).le
  rw [← mul_assoc, h4, one_mul, ← mul_assoc, ← Real.exp_add, ← two_mul] at h5
  exact h5

theorem abs_couplingMean_sub_le_of_agree (hJ : IsCoupling 0 criticalCoupling J)
    (hJ' : IsCoupling 0 criticalCoupling J') (h : ∀ u ∈ I, ∀ v, J u v = J' u v) (hS : Encloses S I)
    (hB : B ⊆ I) (hθ : OddsLe J B S θ) (hθ' : OddsLe J' B S θ) (hf : DependsOn f (B : Set Site)) :
    |couplingMean J f - couplingMean J' f|
      ≤ (Real.exp (2 * θ) - 1) * couplingMean J' fun σ => |f σ| := by
  rw [couplingMean_eq_sum_mass hf, couplingMean_eq_sum_mass hf, couplingMean_eq_sum_mass (dependsOn_abs hf),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  have h1 := couplingMean_le_of_agree hJ hJ' h hS hB hθ hθ' (dependsOn_agreeOn (B : Set Site) (extend B s))
    fun _ => agreeOn_nonneg _ _ _
  have h2 := couplingMean_le_of_agree hJ' hJ (fun u hu v => (h u hu v).symm) hS hB hθ' hθ
    (dependsOn_agreeOn (B : Set Site) (extend B s)) fun _ => agreeOn_nonneg _ _ _
  have hp' := couplingMean_agreeOn_pos hJ' B (extend B s)
  set m := couplingMean J (agreeOn (B : Set Site) (extend B s)) with hm
  set m' := couplingMean J' (agreeOn (B : Set Site) (extend B s)) with hm'
  have hexp : 2 ≤ Real.exp (2 * θ) + Real.exp (-(2 * θ)) := by
    have h1 := Real.add_one_le_exp (2 * θ)
    have h2 := Real.add_one_le_exp (-(2 * θ))
    linarith
  have h3 : Real.exp (-(2 * θ)) * m' ≤ m := by
    have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(2 * θ))).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h4
  rw [← mul_sub, abs_mul]
  calc |f (extend B s)| * |m - m'| ≤ |f (extend B s)| * ((Real.exp (2 * θ) - 1) * m') := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_le]
        constructor
        · nlinarith
        · linarith
    _ = _ := by ring

/-! ### The prediction of a bond under a change of far couplings -/

theorem norm_scaled_le_two_mul (y : Site) : ‖scaled 1 y‖ ≤ 2 * ‖y‖ := by
  have hi : ∀ i, |(y i : ℝ)| ≤ ‖y‖ := fun i => by
    have := norm_le_pi_norm y i
    rwa [Int.norm_eq_abs] at this
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [Fin.sum_univ_three]
  have h : ∀ i, ‖scaled 1 y i‖ ^ 2 ≤ ‖y‖ ^ 2 := fun i => by
    have h1 : ‖scaled 1 y i‖ = |(y i : ℝ)| := by simp [scaled, Real.norm_eq_abs]
    rw [h1]
    exact pow_le_pow_left₀ (abs_nonneg _) (hi i) 2
  nlinarith [h 0, h 1, h 2, sq_nonneg ‖y‖]

theorem predict_centred (hJ : IsCoupling 0 criticalCoupling J) (S : Finset Site) (hf : IsLocal f)
    (σ : Site → Bool) : predict J S (centred J f) σ = predict J S f σ - couplingMean J f := by
  have h1 : centred J f = fun σ => f σ + (-couplingMean J f) := funext fun σ => by
    rw [centred, sub_eq_add_neg]
  rw [h1, predict_add J S hf (isLocal_const _),
    predict_of_dependsOn hJ (f := fun _ => -couplingMean J f) (fun _ _ _ => rfl), sub_eq_add_neg]

/-- The prediction of a bond at the radius `ρ` depends on the couplings outside the ball of radius
`2 ρ` only up to a constant. -/
theorem exists_predNorm_le_of_agree (hodds : WeakOdds) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ J J', IsCoupling 0 criticalCoupling J → IsCoupling 0 criticalCoupling J' →
      ∀ x x', Adjacent x x' → ∀ ρ : ℝ, 4 ≤ ρ → (∀ u ∈ eBall x (2 * ρ), ∀ v, J u v = J' u v) →
        predNorm J x x' ρ ≤ C * predNorm J' x x' ρ := by
  obtain ⟨θ, hθ⟩ := exists_oddsLe_bounded hodds (c₁ := 1 / 4) (C₁ := 4) (by norm_num) (by norm_num)
  refine ⟨Real.exp |θ|, Real.one_le_exp (abs_nonneg _), fun J J' hJ hJ' x x' hx ρ hρ h => ?_⟩
  set B := eRim x ρ with hB
  set S := eRim x (2 * ρ) with hS
  set I := eBall x (2 * ρ) with hI
  have hl : 4 ≤ ⌊ρ⌋₊ := Nat.le_floor (by exact_mod_cast hρ)
  have hl1 : (⌊ρ⌋₊ : ℝ) ≤ ρ := Nat.floor_le (by linarith)
  have hl2 : ρ < ⌊ρ⌋₊ + 1 := Nat.lt_floor_add_one ρ
  have hl' : (4 : ℝ) ≤ ⌊ρ⌋₊ := by exact_mod_cast hl
  have hBI : B ⊆ I := fun y hy => mem_eBall.mpr (by linarith [(mem_eRim.mp hy).2])
  have hBS : Disjoint B S := Finset.disjoint_of_subset_left hBI (encloses_eRim x (by linarith)).disjoint
  have hdiam : ∀ b ∈ B, ∀ b' ∈ B, dist b b' ≤ 4 * (⌊ρ⌋₊ : ℝ) := by
    intro b hb b' hb'
    have h1 := dist_le_norm_scaled b' b
    have h2 := norm_scaled_sub_le b' b x
    have h3 : ‖scaled 1 (x - b')‖ = ‖scaled 1 (b' - x)‖ := by
      have : scaled 1 (x - b') = -scaled 1 (b' - x) := by
        ext i
        simp only [scaled, Pi.sub_apply, PiLp.neg_apply, div_one]
        push_cast
        ring
      rw [this, norm_neg]
    have h4 := (mem_eRim.mp hb).2
    have h5 := (mem_eRim.mp hb').2
    linarith
  have hfar : ∀ b ∈ B, ∀ d ∈ S, 1 / 4 * (⌊ρ⌋₊ : ℝ) ≤ dist b d := by
    intro b hb d hd
    have h1 := norm_scaled_sub_le x d b
    have h2 := (mem_eRim.mp hb).2
    have h3 := (mem_eRim.mp hd).1
    have h4 := norm_scaled_le_two_mul (d - b)
    rw [← dist_eq_norm, dist_comm] at h4
    linarith
  have hodd : OddsLe J B S |θ| := (hθ J hJ B S hBS _ (by omega) hdiam hfar).mono (le_abs_self _)
  have hodd' : OddsLe J' B S |θ| := (hθ J' hJ' B S hBS _ (by omega) hdiam hfar).mono (le_abs_self _)
  -- the prediction is the same function for both laws
  have hX : predict J B (bondSpin x x') = predict J' B (bondSpin x x') := by
    refine predict_congr_coupling hJ hJ' (I := eBall x ρ) (fun u hu v => h u ?_ v)
      (encloses_eRim x (by linarith)) ?_
    · exact mem_eBall.mpr (by linarith [mem_eBall.mp hu])
    · have h1 := dependsOn_bond_ball (J := J) hx (r := ρ) (by linarith) B
      intro σ τ hs
      have h2 := h1 hs
      simp only [centred] at h2
      linarith
  set X := predict J' B (bondSpin x x') with hXdef
  have hXl : IsLocal X := isLocal_predict J' B _
  set m := couplingMean J (bondSpin x x') with hm
  set m' := couplingMean J' (bondSpin x x') with hm'
  have hEX : couplingMean J X = m := by
    rw [← hX]; exact couplingMean_predict hJ B (isLocal_bondSpin x x')
  have hD : predNorm J x x' ρ ^ 2 = couplingMean J fun σ => (X σ - m) ^ 2 := by
    rw [predNorm, max_eq_left hρ, couplingNorm_sq]
    congr 1
    funext σ
    rw [predict_centred hJ _ (isLocal_bondSpin x x'), ← hB, hX]
  have hD' : predNorm J' x x' ρ ^ 2 = couplingMean J' fun σ => (X σ - m') ^ 2 := by
    rw [predNorm, max_eq_left hρ, couplingNorm_sq]
    congr 1
    funext σ
    rw [predict_centred hJ' _ (isLocal_bondSpin x x')]
  have hloc : ∀ c : ℝ, IsLocal fun σ => (X σ - c) ^ 2 := fun c => by
    simpa only [sub_eq_add_neg] using isLocal_sq (hXl.add' (isLocal_const (-c)))
  have hvar : (couplingMean J fun σ => (X σ - m) ^ 2) ≤ couplingMean J fun σ => (X σ - m') ^ 2 := by
    have h1 : (fun σ => (X σ - m') ^ 2)
        = fun σ => (X σ - m) ^ 2 + ((2 * (m - m')) * X σ + (m' ^ 2 - m ^ 2)) := funext fun σ => by ring
    rw [h1, couplingMean_add J (hloc m) ((hXl.const_mul' _).add' (isLocal_const _)),
      couplingMean_add J (hXl.const_mul' _) (isLocal_const _), couplingMean_const_mul, couplingMean_const,
      hEX]
    nlinarith [sq_nonneg (m - m')]
  have hcomp := couplingMean_le_of_agree hJ hJ' h (encloses_eRim x (by linarith)) hBI hodd hodd'
    (f := fun σ => (X σ - m') ^ 2) (fun σ τ hs => by
      have h1 : X σ = X τ := dependsOn_predict J' B (bondSpin x x') hs
      simp only [h1]) fun _ => sq_nonneg _
  rw [← hD'] at hcomp
  have hsq : predNorm J x x' ρ ^ 2 ≤ (Real.exp |θ| * predNorm J' x x' ρ) ^ 2 := by
    rw [hD, mul_pow, ← Real.exp_nat_mul]
    exact hvar.trans hcomp
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.exp_pos _).le (predNorm_nonneg _ _ _ _))

end IsingMag
