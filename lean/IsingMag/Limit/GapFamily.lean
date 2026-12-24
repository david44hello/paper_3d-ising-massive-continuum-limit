-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Objects
public import IsingMag.Lattice.MassUpper
public import IsingMag.Lattice.BlockMajorant
public import IsingMag.Lattice.BlockSteps
public import IsingMag.Lattice.LimitCovariance
public import IsingMag.Lattice.LimitLaw
public import IsingMag.Lattice.UniformMixing
public import IsingMag.Lattice.PinnedBlocks
public import IsingMag.Lattice.TwoShells
public import IsingMag.Lattice.PairBounds
public import IsingMag.Lattice.GapTransport
public import IsingMag.Thermal.OddsBounds

/-!
# Families of zero-field states with a massive scaling limit

* `zeroFieldLaw β R`: the law of `X_R`, with the scale `s_R` of the critical model, in the zero-field
  state at the coupling `β`.
* `ScalingFamily l β R Q`: the hypotheses on a family of couplings `β i ≤ β_c` and of scales
  `R i → ∞` under which the gap of the limit law `Q` is the limit of `R i` times the lattice mass.
* Facts that hold uniformly for all couplings between zero and the critical one: the plus means tend
  to zero, the pair function is at most the critical one, and the odds bounds.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

/-- The law of `X_R(f) = s_R⁻¹ ∑ f(z / R) σ_z`, for `R ≥ 1`, in the zero-field state at the coupling
`β`.  The scale `s_R` is that of the critical model. -/
noncomputable def zeroFieldLaw (β R : ℝ) : ProbabilityMeasure TemperedField :=
  (fieldState β 0).map (blockField (criticalScale R) R)

/-- A family of zero-field states at couplings `β i ≤ β_c`, seen at the scales `R i → ∞`, whose fields
converge to the law `Q`.  All constants are the same for all `i`, and `A_r` is the average of the
critical pair function. -/
structure ScalingFamily {ι : Type*} (l : Filter ι) (β R : ι → ℝ) (Q : ProbabilityMeasure TemperedField) :
    Prop where
  /-- The couplings are positive and at most critical. -/
  coupling : ∀ᶠ i in l, 0 < β i ∧ β i ≤ criticalCoupling
  /-- The scales tend to infinity. -/
  scale : Tendsto R l atTop
  /-- The oscillation bound for blocks of radius at most a small multiple of `R i`. -/
  oscillation : ∃ H : ℕ, 2 ≤ H ∧ ∀ δ : ℝ, 0 < δ → ∃ M lam : ℝ, 0 < lam ∧ ∀ᶠ i in l,
    ∀ (z : Site) (d : ℕ), 1 ≤ d → (H * d : ℝ) ≤ lam * R i →
    ∀ F : (Site → Bool) → ℝ, Monotone F →
      (∃ T : Finset Site, DependsOn F T ∧ Disjoint T (closedCube z (H * d))) →
      pinnedRange (fieldState (β i) 0) F (closedCube z d)
        ≤ δ * pinnedRange (fieldState (β i) 0) F (closedCube z (H * d))
          + M * ProbabilityTheory.covariance F
              (blockSpin (closedCube z d) (cubeAverage criticalCorr d))
              (fieldState (β i) 0 : Measure (Site → Bool))
  /-- Exponential decay of the pair function beyond the scale `R i`, in the maximum norm. -/
  tail : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ i in l, ∀ x : Site, C * R i ≤ ‖x‖ →
    thermalPair (β i) x
      ≤ C * cubeAverage criticalCorr ⌊R i⌋₊ * Real.exp (-(c * ‖x‖ / R i))
  /-- The susceptibility is not small against `R³ A_R`. -/
  susceptibility : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l,
    c * (R i ^ 3 * cubeAverage criticalCorr ⌊R i⌋₊) ≤ thermalChi (β i)
  /-- Convergence in law. -/
  law : Tendsto (fun i => zeroFieldLaw (β i) (R i)) l (𝓝 Q)
  /-- Convergence of the second moments. -/
  moment : ∀ f g : 𝓢(Space, ℝ), HasCompactSupport f → HasCompactSupport g →
    Integrable (fun T : TemperedField => T f * T g) (Q : Measure TemperedField) ∧
    Tendsto (fun i => ∫ T : TemperedField, T f * T g ∂(zeroFieldLaw (β i) (R i) : Measure TemperedField))
      l (𝓝 (∫ T : TemperedField, T f * T g ∂(Q : Measure TemperedField)))
  /-- Euclidean invariance of the limit law. -/
  euclidean : ∀ g : Space ≃ᵃⁱ[ℝ] Space, (Q : Measure TemperedField).map (pullField g) = Q

/-! ### Comparison with the critical model -/

section Compare

variable {β : ℝ}

theorem gap_isCoupling (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) :
    IsCoupling 0 criticalCoupling (coupling β) := isCoupling_coupling hβ hβc

theorem gap_coupling_mono {β' : ℝ} (h : β ≤ β') (u v : Site) : coupling β u v ≤ coupling β' u v := by
  unfold coupling
  split_ifs
  · exact h
  · exact le_rfl

/-- Correlations increase with the coupling. -/
theorem gap_stateCorr_le (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) {k : ℕ} (z : Fin k → Site) :
    stateCorr β k z ≤ stateCorr criticalCoupling k z := by
  rw [← couplingMean_coupling_prod hβ z, ← couplingMean_coupling_prod criticalCoupling_nonneg z]
  exact couplingMean_prod_mono (isCoupling_coupling hβ le_rfl)
    (isCoupling_coupling criticalCoupling_nonneg le_rfl) (gap_coupling_mono hβc) z

/-- The mean with plus boundary increases with the coupling. -/
theorem gap_plusMean_le (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) (r : ℕ) :
    plusMean β r ≤ plusMean criticalCoupling r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [plusMean_zero, plusMean_zero]
  have h0 : (0 : Site) ∈ openCube 0 r := self_mem_openCube 0 hr
  have hfield : ∀ v : Site, boundaryField β (openCube 0 r) (fun _ => 1) v
      ≤ boundaryField criticalCoupling (openCube 0 r) (fun _ => 1) v := fun v =>
    mul_le_mul_of_nonneg_right hβc (Finset.sum_nonneg fun _ _ => zero_le_one)
  have key := gibbsMean_spinProd_mono (V := (openCube 0 r : Finset Site))
    (fun u v => coupling β u v) (fun u v => coupling criticalCoupling u v)
    (fun u v => coupling_nonneg hβ _ _) (fun u v => gap_coupling_mono hβc _ _)
    (fun v => boundaryField β (openCube 0 r) (fun _ => 1) v)
    (fun v => boundaryField criticalCoupling (openCube 0 r) (fun _ => 1) v)
    (fun v => boundaryField_nonneg hβ _ _) (fun v => hfield v) (Pi.single ⟨0, h0⟩ 1)
  have hspin : spinProd (Pi.single (⟨0, h0⟩ : (openCube 0 r : Finset Site)) 1)
      = fun σ => spin (σ ⟨0, h0⟩) := funext fun σ => spinProd_single _ σ
  rw [hspin] at key
  rw [plusMean, plusMean, boxMean_of_mem _ _ h0, boxMean_of_mem _ _ h0]
  exact key

/-- The plus means tend to zero at every coupling up to the critical one. -/
theorem gap_tendsto_plusMean {Δ : ℝ} (hin : CriticalInputs Δ) (hβ : 0 ≤ β)
    (hβc : β ≤ criticalCoupling) : Tendsto (plusMean β) atTop (𝓝 0) :=
  squeeze_zero (fun r => plusMean_nonneg hβ r) (fun r => gap_plusMean_le hβ hβc r) hin.tendsto_plus

/-- Means in the zero-field state as means of the state with couplings. -/
theorem gap_stateExpect_eq (F : (Site → Bool) → ℝ) :
    stateExpect β (constField 0) F = couplingMean (coupling β) F := by
  rw [couplingMean, couplingState_coupling]
  rfl

theorem gap_expect_spin (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) (x : Site) :
    stateExpect β (constField 0) (fun σ => spin (σ x)) = 0 := by
  rw [gap_stateExpect_eq]
  exact couplingMean_spin (gap_isCoupling hβ hβc) x

theorem gap_expect_pair (hβ : 0 ≤ β) (x y : Site) :
    stateExpect β (constField 0) (fun σ => spin (σ x) * spin (σ y)) = stateCorr β 2 ![x, y] := by
  rw [gap_stateExpect_eq, ← couplingMean_coupling_prod hβ ![x, y]]
  refine congrArg _ (funext fun σ => ?_)
  rw [Fin.prod_univ_two]
  rfl

/-- At zero field the covariance of two spins is their correlation. -/
theorem gap_covar_spin (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) (x y : Site) :
    covar β (constField 0) (fun σ => spin (σ x)) (fun σ => spin (σ y)) = stateCorr β 2 ![x, y] := by
  rw [covar_eq β _ (continuous_spin_apply x) (continuous_spin_apply y), gap_expect_spin hβ hβc,
    zero_mul, sub_zero, gap_expect_pair hβ]

theorem gap_pairCov_eq (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) (x : Site) :
    pairCov β 0 x = thermalPair β x := gap_covar_spin hβ hβc 0 x

theorem gap_thermalPair_nonneg (hβ : 0 ≤ β) (x : Site) : 0 ≤ thermalPair β x := stateCorr_nonneg hβ _

theorem gap_thermalPair_le (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) (x : Site) :
    thermalPair β x ≤ stateCorr criticalCoupling 2 ![0, x] := gap_stateCorr_le hβ hβc _

theorem gap_thermalPair_zero (hβ : 0 ≤ β) : thermalPair β 0 = 1 := pair_self hβ 0

/-- A block spin as a linear combination of spins. -/
theorem gap_blockSpin_eq (B : Finset Site) (a : ℝ) :
    blockSpin B a = linearSum B fun _ => (B.card * √a)⁻¹ := by
  funext σ
  rw [blockSpin, linearSum, div_eq_inv_mul, Finset.mul_sum]

end Compare

/-! ### Odds, uniformly in the coupling -/

/-- Bounded odds between a set and a set at comparable distance, for all couplings up to the critical
one. -/
theorem gap_exists_oddsBound (hodds : WeakOdds) {c₁ C₁ : ℝ} (hc : 0 < c₁) (hC : 0 < C₁) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ β : ℝ, 0 ≤ β → β ≤ criticalCoupling → ∀ (B D : Finset Site) (L : ℕ), 1 ≤ L →
      (∀ b ∈ B, ∀ b' ∈ B, dist b b' ≤ C₁ * L) → (∀ b ∈ B, ∀ d ∈ D, c₁ * L ≤ dist b d) →
        OddsBound β B D c := by
  obtain ⟨C, h⟩ := hodds.bounded_ratio c₁ C₁ hc hC
  refine ⟨max C 0, le_max_right _ _, fun β hβ hβc B D L hL hB hD Λ D' g τ hD' hBΛ hDΛ => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  rw [← couplingLaw_coupling]
  refine (h (coupling β) (gap_isCoupling hβ hβc) Λ B D' g τ hBΛ hDΛ
    (Finset.disjoint_left.mpr fun x hx hx' => ?_) L hL hB fun b hb d hd => hD b hb d (hD' hd)).trans
    (le_max_left _ _)
  have h1 := hD x hx x (hD' hx')
  rw [dist_self] at h1
  exact absurd h1 (not_le.mpr (mul_pos hc hL0))

/-- Bounded odds between a set in a cube of radius `L` and a set outside radius `3 L`. -/
theorem gap_exists_farOdds (hodds : WeakOdds) : ∃ c : ℝ, 0 ≤ c ∧ ∀ β : ℝ, 0 ≤ β →
    β ≤ criticalCoupling → FarOdds β c := by
  obtain ⟨c, hc, h⟩ := gap_exists_oddsBound hodds two_pos two_pos
  refine ⟨c, hc, fun β hβ hβc x L B S hL hB hS => h β hβ hβc B S L hL (fun b hb b' hb' => ?_)
    fun b hb y hy => ?_⟩
  · have h1 := dist_triangle_right b b' x
    linarith [mem_closedCube.mp (hB hb), mem_closedCube.mp (hB hb')]
  · have h1 := dist_triangle_left y x b
    linarith [mem_closedCube.mp (hB hb), hS y hy]

/-- The odds of two blocks of radius `a` whose centres have distance at least `3 a`. -/
theorem gap_exists_blockOdds (hodds : WeakOdds) : ∃ c : ℝ, 0 ≤ c ∧ ∀ β : ℝ, 0 ≤ β →
    β ≤ criticalCoupling → ∀ (y z : Site) (a : ℕ), 1 ≤ a → 3 * (a : ℝ) ≤ dist y z →
      OddsBound β (closedCube y a) (closedCube z a) c := by
  obtain ⟨c, hc, h⟩ := gap_exists_oddsBound hodds one_pos two_pos
  refine ⟨c, hc, fun β hβ hβc y z a ha hyz => h β hβ hβc _ _ a ha (fun b hb b' hb' => ?_)
    fun b hb d hd => ?_⟩
  · have h1 := dist_triangle_right b b' y
    linarith [mem_closedCube.mp hb, mem_closedCube.mp hb']
  · have h1 := dist_triangle4 y b d z
    rw [dist_comm y b] at h1
    linarith [mem_closedCube.mp hb, mem_closedCube.mp hd]

/-- Bounded odds between a ball and the outer shell. -/
theorem gap_exists_shellOdds (hodds : WeakOdds) {ρ : ℝ} (hρ : 0 < ρ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ β : ℝ,
    0 ≤ β → β ≤ criticalCoupling → ∀ (w : Site) (T : ℝ), 1 ≤ T → 2 ≤ ρ * T →
      OddsBound β (euclidBall w (T + 1)) (euclidShell w ((1 + ρ) * T)) c := by
  obtain ⟨c, hc, h⟩ := gap_exists_oddsBound hodds (show 0 < ρ / 4 by positivity)
    (show (0 : ℝ) < 6 by norm_num)
  refine ⟨c, hc, fun β hβ hβc w T hT hρT => ?_⟩
  have hL1 : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by exact_mod_cast hT)
  have hL1' : (1 : ℝ) ≤ ⌊T⌋₊ := by exact_mod_cast hL1
  have hLT : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hTL : T < ⌊T⌋₊ + 1 := Nat.lt_floor_add_one T
  refine h β hβ hβc _ _ ⌊T⌋₊ hL1 (fun b hb b' hb' => ?_) fun b hb d hd => ?_
  · have h1 := (dist_le_siteNorm b w).trans (mem_euclidBall.mp hb).le
    have h2 := (dist_le_siteNorm b' w).trans (mem_euclidBall.mp hb').le
    have h3 := dist_triangle_right b b' w
    linarith
  · have h1 := mem_euclidBall.mp hb
    have h2 := (mem_euclidShell.mp hd).1
    have h3 := siteNorm_triangle d b w
    have h4 := siteNorm_le_dist d b
    rw [dist_comm] at h4
    have h5 : ρ * ⌊T⌋₊ ≤ ρ * T := mul_le_mul_of_nonneg_left hLT hρ.le
    have h6 : (1 + ρ) * T = T + ρ * T := by ring
    linarith

end IsingMag
