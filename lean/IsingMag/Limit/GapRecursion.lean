-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.GapPinned

/-!
# The recursion over the distance for a scaling family

* `gap_exists_block_bounds`: ranges between two separated blocks are bounded, uniformly in the
  coupling.
* `ScalingFamily.exists_familyConstants`: the constants of the recursion.
* `ScalingFamily.exists_pinned_decay`: the decay of the block covariances gives the same decay of the
  ranges between constant assignments of two blocks.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

/-- The variance of a combination of spins at zero field increases with the coupling. -/
theorem gap_quadForm_le {β : ℝ} (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) (S : Finset Site)
    {d : Site → ℝ} (hd : ∀ x ∈ S, 0 ≤ d x) : quadForm β S d ≤ quadForm criticalCoupling S d :=
  Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
    mul_le_mul_of_nonneg_left (gap_stateCorr_le hβ hβc _) (mul_nonneg (hd x hx) (hd y hy))

/-- Ranges between two separated blocks are bounded. -/
theorem gap_exists_block_bounds {Δ : ℝ} (hin : CriticalInputs Δ) (hodds : WeakOdds) :
    ∃ B : ℝ, 0 < B ∧ ∀ β : ℝ, 0 ≤ β → β ≤ criticalCoupling → ∀ (y z : Site) (a : ℕ), 1 ≤ a →
      3 * (a : ℝ) ≤ dist y z →
      (∀ e : Bool, stateRange β (constField 0) (closedCube z a) (signedAgree (closedCube y a) e)
        ≤ B * stateExpect β (constField 0) (agreeOn (closedCube y a : Finset Site) fun _ => e)) ∧
      stateRange β (constField 0) (closedCube z a)
        (blockSpin (closedCube y a) (avg criticalCoupling a)) ≤ B := by
  have hβc := criticalCoupling_nonneg
  obtain ⟨-, ε, K, hA⟩ := hin.basic
  obtain ⟨c, hc, hblock⟩ := gap_exists_blockOdds hodds
  have hK := hA.K_pos hβc
  have hK1 := hA.one_le
  set B₁ : ℝ := 2 * (Real.exp c * (Real.exp c - 1)) with hB₁
  have hB₁0 : 0 ≤ B₁ := by
    have : 0 ≤ Real.exp c - 1 := by linarith [Real.add_one_le_exp c]
    positivity
  refine ⟨B₁ * (4 * K) + B₁ + 1, by positivity, fun β hβ hβi y z a ha hyz => ?_⟩
  have hplus := gap_tendsto_plusMean hin hβ hβi
  set g : Site → ℝ := constField 0 with hg
  have hdisj : ∀ y z : Site, 3 * (a : ℝ) ≤ dist y z → Disjoint (closedCube y a) (closedCube z a) := by
    intro y z hyz
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    have h1 := mem_closedCube.mp hx
    have h2 := mem_closedCube.mp hx'
    have h3 := dist_triangle_left y z x
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    linarith
  have hV : ∀ (y z : Site), 3 * (a : ℝ) ≤ dist y z → ∀ e : Bool,
      stateRange β g (closedCube z a) (signedAgree (closedCube y a) e)
        ≤ B₁ * stateExpect β g (agreeOn (closedCube y a : Finset Site) fun _ => e) :=
    fun y z hyz e => stateRange_signedAgree_le hβ hplus g (hdisj y z hyz)
      (hblock β hβ hβi y z a ha hyz) e
  refine ⟨fun e => (hV y z hyz e).trans (mul_le_mul_of_nonneg_right ?_
    (stateExpect_agreeOn_pos' hβ hplus g _ e).le), ?_⟩
  · have : 0 ≤ B₁ * (4 * K) := by positivity
    linarith
  · have hd0 : ∀ x ∈ closedCube y a,
        (0 : ℝ) ≤ ((closedCube y a).card * √(avg criticalCoupling a))⁻¹ := fun x _ => by positivity
    have hvar : covar β g (blockSpin (closedCube y a) (avg criticalCoupling a))
        (blockSpin (closedCube y a) (avg criticalCoupling a)) ≤ 4 * K := by
      rw [gap_blockSpin_eq]
      exact (covar_linearSum_self_le hβ hplus g _ hd0).trans
        ((gap_quadForm_le hβ hβi _ hd0).trans (hA.quadForm_blockSpin_le hβc y ha))
    have hsqrt : √(covar β g (blockSpin (closedCube y a) (avg criticalCoupling a))
        (blockSpin (closedCube y a) (avg criticalCoupling a))) ≤ 2 * K := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, hvar.trans ?_⟩
      nlinarith
    have hblockdep : DependsOn (blockSpin (closedCube y a) (avg criticalCoupling a))
        (closedCube y a : Set Site) := by
      rw [gap_blockSpin_eq]; exact dependsOn_linearSum _ _
    have hcont := (isLocal_of_dependsOn hblockdep).continuous
    have hzy : 3 * (a : ℝ) ≤ dist z y := by rw [dist_comm]; exact hyz
    have hterm : ∀ e : Bool, covar β g (signedAgree (closedCube z a) e)
        (blockSpin (closedCube y a) (avg criticalCoupling a))
          / stateExpect β g (agreeOn (closedCube z a : Finset Site) fun _ => e) ≤ B₁ * (2 * K) := by
      intro e
      have hP := stateExpect_agreeOn_pos' hβ hplus g (closedCube z a) e
      rw [div_le_iff₀ hP]
      have h1 := abs_covar_le_range_mul hβ hplus g (closedCube y a)
        (isLocal_of_dependsOn (dependsOn_signedAgree (closedCube z a) e)).continuous
        (signedAgree_mono _ e) hblockdep
      refine (le_abs_self _).trans (h1.trans ?_)
      calc _ ≤ B₁ * stateExpect β g (agreeOn (closedCube z a : Finset Site) fun _ => e) * (2 * K) :=
            mul_le_mul (hV z y hzy e) hsqrt (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by ring
    rw [stateRange_eq_covar hβ hplus g _ hcont]
    have h2 := hterm true
    have h3 := hterm false
    linarith

/-- A function of finitely many spins that depends only on the spins outside `S` is a function of
finitely many spins outside `S`. -/
theorem gap_exists_dependsOn {F : (Site → Bool) → ℝ} (hF : IsLocal F) {S : Finset Site}
    (hdep : DependsOn F (S : Set Site)ᶜ) : ∃ T : Finset Site, DependsOn F T ∧ Disjoint T S := by
  classical
  obtain ⟨m, hm⟩ := hF
  refine ⟨cube m \ S, fun σ τ hστ => ?_, Finset.sdiff_disjoint⟩
  -- change `σ` to `τ` first on the cube, then on `S`
  let ρ : Site → Bool := fun x => if x ∈ S then σ x else τ x
  have h1 : F σ = F ρ := hm fun x hx => by
    by_cases hxS : x ∈ S
    · simp only [ρ, if_pos hxS]
    · simp only [ρ, if_neg hxS]
      exact hστ x (Finset.mem_coe.mpr (mem_sdiff.mpr ⟨Finset.mem_coe.mp hx, hxS⟩))
  have h2 : F ρ = F τ := hdep fun x hx => by
    have hxS : x ∉ S := hx
    simp only [ρ, if_neg hxS]
  exact h1.trans h2

section Family

variable {ι : Type*} {l : Filter ι} {β R : ι → ℝ} {Q : ProbabilityMeasure TemperedField} {Δ : ℝ}

/-- The constants of the recursion: `H`, `δ`, `M` from the oscillation bound, `c` from the odds, the
ratio `lam` of the block radius to `R`, and a bound `B` for all ranges between separated blocks. -/
structure FamilyConstants (l : Filter ι) (β R : ι → ℝ) (m : ℝ) (H : ℕ) (δ M c lam B : ℝ) :
    Prop where
  two_le : 2 ≤ H
  delta_nonneg : 0 ≤ δ
  one_le : 1 ≤ M
  c_nonneg : 0 ≤ c
  small : δ * ((12 * (H : ℝ)) ^ 3 * (2 * (Real.exp c * (Real.exp c - 1)))) ≤ 1 / 4
  lam_pos : 0 < lam
  lam_le : 2 * (4 * (H : ℝ) + 1) * lam < 1
  exp_le : Real.exp (m * (6 * H * lam)) < 3 / 2
  bound_pos : 0 < B
  good : ∀ᶠ i in l, 0 ≤ β i ∧ Tendsto (plusMean (β i)) atTop (𝓝 0) ∧ 1 ≤ R i ∧
    1 ≤ blockRadius lam (R i) ∧ OscillatesBelow (β i) H δ M (H * blockRadius lam (R i)) ∧
    FarOdds (β i) c ∧ ∀ y z : Site, 3 * (blockRadius lam (R i) : ℝ) ≤ dist y z →
      (∀ e : Bool, stateRange (β i) (constField 0) (closedCube z (blockRadius lam (R i)))
          (signedAgree (closedCube y (blockRadius lam (R i))) e)
        ≤ B * stateExpect (β i) (constField 0)
          (agreeOn (closedCube y (blockRadius lam (R i)) : Finset Site) fun _ => e)) ∧
      4 * M * stateRange (β i) (constField 0) (closedCube z (blockRadius lam (R i)))
        (blockSpin (closedCube y (blockRadius lam (R i)))
          (avg criticalCoupling (blockRadius lam (R i)))) ≤ B

theorem ScalingFamily.exists_familyConstants (hF : ScalingFamily l β R Q) (hin : CriticalInputs Δ)
    (hodds : WeakOdds) (m : ℝ) :
    ∃ (H : ℕ) (δ M c lam B : ℝ), FamilyConstants l β R m H δ M c lam B := by
  obtain ⟨c, hc, hfar⟩ := gap_exists_farOdds hodds
  obtain ⟨B₀, hB₀, hbase⟩ := gap_exists_block_bounds hin hodds
  obtain ⟨H, hH, hoscH⟩ := hF.oscillation
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  set Cc := (12 * (H : ℝ)) ^ 3 * (2 * (Real.exp c * (Real.exp c - 1))) with hCc
  have hCc0 : 0 ≤ Cc := by
    have : 0 ≤ Real.exp c - 1 := by linarith [Real.add_one_le_exp c]
    positivity
  set δ : ℝ := 1 / (4 * (Cc + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδc : δ * Cc ≤ 1 / 4 := by
    rw [hδ, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨M₀, lam₀, hlam₀, hosc₀⟩ := hoscH δ hδ0
  set M := max M₀ 1 with hMdef
  have hM : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := by linarith
  -- the size of the blocks
  obtain ⟨lam, hlam0, hlam1, hlam2, hlam3⟩ : ∃ lam : ℝ, 0 < lam ∧ 2 * (4 * (H : ℝ) + 1) * lam < 1 ∧
      Real.exp (m * (6 * H * lam)) < 3 / 2 ∧ H * lam < lam₀ := by
    have h1 : ∀ᶠ lam : ℝ in 𝓝[>] 0, 2 * (4 * (H : ℝ) + 1) * lam < 1 := by
      refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_)
      simp
    have h2 : ∀ᶠ lam : ℝ in 𝓝[>] 0, Real.exp (m * (6 * H * lam)) < 3 / 2 := by
      refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_)
      norm_num
    have h3 : ∀ᶠ lam : ℝ in 𝓝[>] 0, H * lam < lam₀ := by
      refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_)
      simpa using hlam₀
    obtain ⟨lam, h4, h5, h6, h7⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ))
      (s := Set.Ioi 0)).and (h1.and (h2.and h3))).exists
    exact ⟨lam, h4, h5, h6, h7⟩
  have hBB : B₀ ≤ B₀ * (4 * M) := by nlinarith
  refine ⟨H, δ, M, c, lam, B₀ * (4 * M), ⟨hH, hδ0.le, hM, hc, hδc, hlam0, hlam1, hlam2,
    by positivity, ?_⟩⟩
  filter_upwards [hF.eventually_state hin, hF.scale.eventually_ge_atTop (1 / lam), hosc₀]
    with i hstate hRl hosc
  obtain ⟨hβ, hβi, hplus, hR⟩ := hstate
  have hlR : 1 ≤ lam * R i := by rwa [div_le_iff₀ hlam0, mul_comm] at hRl
  have ha1 : 1 ≤ blockRadius lam (R i) := Nat.le_floor (by simpa using hlR)
  have hale : (blockRadius lam (R i) : ℝ) ≤ lam * R i := Nat.floor_le (by linarith)
  refine ⟨hβ.le, hplus, hR, ha1, fun z d hd hs F hFl hmono hdep => ?_, hfar _ hβ.le hβi,
    fun y z hyz => ⟨fun e => ((hbase _ hβ.le hβi y z _ ha1 hyz).1 e).trans
      (mul_le_mul_of_nonneg_right hBB (stateExpect_agreeOn_pos' hβ.le hplus _ _ e).le),
      (mul_le_mul_of_nonneg_left (hbase _ hβ.le hβi y z _ ha1 hyz).2 (by positivity)).trans
        (le_of_eq (mul_comm _ _))⟩⟩
  refine (hosc z d hd (hs.trans ?_) F hmono (gap_exists_dependsOn hFl hdep)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_))
  · calc (H : ℝ) * blockRadius lam (R i) ≤ H * (lam * R i) := by gcongr
      _ = H * lam * R i := by ring
      _ ≤ lam₀ * R i := mul_le_mul_of_nonneg_right hlam3.le (by linarith)
  · change 0 ≤ covar (β i) (constField 0) F
      (blockSpin (closedCube z d) (avg criticalCoupling d))
    rw [gap_blockSpin_eq]
    exact covar_nonneg hβ.le hplus _ hFl.continuous
      (isLocal_of_dependsOn (dependsOn_linearSum _ _)).continuous hmono
      (linearSum_mono _ fun x _ => by positivity)

/-- The recursion over the distance. -/
theorem FamilyConstants.claim {m : ℝ} {H : ℕ} {δ M c lam B C : ℝ}
    (hk : FamilyConstants l β R m H δ M c lam B) (hC : 0 < C)
    (hJ : ∀ r : ℝ, 1 ≤ r → ∀ᶠ i in l, ∀ z : Site, r * R i ≤ siteNorm z →
      covar (β i) (constField 0)
          (blockSpin (closedCube 0 (blockRadius lam (R i)))
            (avg criticalCoupling (blockRadius lam (R i))))
          (blockSpin (closedCube z (blockRadius lam (R i)))
            (avg criticalCoupling (blockRadius lam (R i))))
        ≤ C * Real.exp (-(m * r)))
    (n : ℕ) (r : ℝ) (hr : 1 + n * (6 * H * lam) ≤ r) : ∀ᶠ i in l,
      GapRangeBound (β i) M (blockRadius lam (R i)) (r * R i)
        ((1 / 2) ^ n * B + 16 * M ^ 2 * C * Real.exp (-(m * r))) := by
  obtain ⟨hH, hδ0, hM, hc, hδc, hlam0, hlam1, hlam2, hB0, hgood⟩ := hk
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hM0 : 0 < M := by linarith
  set b : ℝ := 6 * H * lam with hb
  have hb0 : 0 < b := by positivity
  -- distances of the blocks
  have hdist : ∀ R : ℝ, 1 ≤ R → ∀ r : ℝ, 1 ≤ r →
      2 * (4 * (H : ℝ) + 1) * blockRadius lam R < r * R := by
    intro R hR r hr
    have hale : (blockRadius lam R : ℝ) ≤ lam * R := Nat.floor_le (by positivity)
    calc 2 * (4 * (H : ℝ) + 1) * blockRadius lam R ≤ 2 * (4 * (H : ℝ) + 1) * (lam * R) := by gcongr
      _ = 2 * (4 * (H : ℝ) + 1) * lam * R := by ring
      _ < 1 * R := by gcongr
      _ ≤ r * R := by gcongr
  -- the recursion
  induction n generalizing r with
  | zero =>
    filter_upwards [hgood] with i hR z hz
    obtain ⟨hβ, hplus, hR1, ha1, -, -, hbase⟩ := hR
    set R := R i with hRdef
    have hr1 : 1 ≤ r := by simpa using hr
    have h1 := hdist R hR1 r hr1
    have h2 := siteNorm_le_two_mul z
    have ha0 : (0 : ℝ) < blockRadius lam R := by exact_mod_cast ha1
    have h3 : 3 * (blockRadius lam R : ℝ) ≤ dist 0 z := by
      rw [dist_zero_left]
      have hH2 : (2 : ℝ) ≤ H := by exact_mod_cast hH
      have h4 : 3 * (blockRadius lam R : ℝ) ≤ (4 * (H : ℝ) + 1) * blockRadius lam R :=
        mul_le_mul_of_nonneg_right (by linarith) ha0.le
      linarith
    obtain ⟨h4, h5⟩ := hbase 0 z h3
    have hE : 0 ≤ 16 * M ^ 2 * C * Real.exp (-(m * r)) := by positivity
    rw [pow_zero, one_mul]
    refine ⟨?_, fun e => (h4 e).trans (mul_le_mul_of_nonneg_right (by linarith)
      (stateExpect_agreeOn_pos' hβ hplus _ _ e).le)⟩
    exact h5.trans (by linarith)
  | succ n ih =>
    push_cast at hr
    have hn0 : (0 : ℝ) ≤ n * b := by positivity
    have hr1 : 1 ≤ r := by nlinarith
    filter_upwards [hgood, ih (r - b) (by linarith), hJ r hr1] with i hR hprev hcov
    obtain ⟨hβ, hplus, hR1, ha1, hosc, hfar, -⟩ := hR
    set R := R i with hRdef
    have hR0 : (0 : ℝ) < R := by linarith
    have hale : (blockRadius lam R : ℝ) ≤ lam * R := Nat.floor_le (by positivity)
    set Y := (1 / 2 : ℝ) ^ n * B + 16 * M ^ 2 * C * Real.exp (-(m * (r - b))) with hYdef
    have hY0 : 0 ≤ Y := by positivity
    have hprev' : GapRangeBound (β i) M (blockRadius lam R)
        (r * R - 6 * H * blockRadius lam R) Y := by
      intro z hz
      refine hprev z (le_trans ?_ hz)
      have : 6 * (H : ℝ) * blockRadius lam R ≤ b * R := by
        rw [hb]
        calc 6 * (H : ℝ) * blockRadius lam R ≤ 6 * H * (lam * R) := by gcongr
          _ = _ := by ring
      nlinarith
    have hstep := gap_blockRangeBound_step hβ hplus hH hδ0 hM hosc hc hfar hδc
      ha1 le_rfl (hdist R hR1 r hr1) hY0 hprev' hcov
    intro z hz
    have hexp : Real.exp (-(m * (r - b))) ≤ 3 / 2 * Real.exp (-(m * r)) := by
      have : Real.exp (-(m * (r - b))) = Real.exp (m * b) * Real.exp (-(m * r)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hlam2.le (Real.exp_pos _).le
    have hle : Y / 2 + 4 * M ^ 2 * (C * Real.exp (-(m * r)))
        ≤ (1 / 2) ^ (n + 1) * B + 16 * M ^ 2 * C * Real.exp (-(m * r)) := by
      have h1 : 16 * M ^ 2 * C * Real.exp (-(m * (r - b)))
          ≤ 16 * M ^ 2 * C * (3 / 2 * Real.exp (-(m * r))) := by gcongr
      rw [hYdef, pow_succ (1 / 2 : ℝ) n]
      linarith
    obtain ⟨h1, h2⟩ := hstep z hz
    exact ⟨h1.trans hle, fun e => (h2 e).trans (mul_le_mul_of_nonneg_right hle
      (stateExpect_agreeOn_pos' hβ hplus _ _ e).le)⟩

/-- **The decay of the ranges of constant assignments**, from the decay of the block covariances. -/
theorem ScalingFamily.exists_pinned_decay (hF : ScalingFamily l β R Q) (hin : CriticalInputs Δ)
    (hodds : WeakOdds) {m : ℝ} (hm : 0 < m)
    (hblock : ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 4 → FamilyBlockDecay l β R m lam) :
    ∃ lam : ℝ, 0 < lam ∧ FamilyPinnedDecay l β R m lam := by
  obtain ⟨H, δ, M, c, lam, B, hk⟩ := hF.exists_familyConstants hin hodds m
  have hlam0 := hk.lam_pos
  have hB0 := hk.bound_pos
  have hlam2 := hk.exp_le
  have hM0 : 0 < M := by linarith [hk.one_le]
  have hH2 : (2 : ℝ) ≤ H := by exact_mod_cast hk.two_le
  refine ⟨lam, hlam0, ?_⟩
  obtain ⟨C, hC, hJ⟩ := hblock lam hlam0 (by have := hk.lam_le; nlinarith)
  set b : ℝ := 6 * H * lam with hb
  have hb0 : 0 < b := by positivity
  -- the number of steps for a given `r`
  refine ⟨2 * Real.exp m * B + 16 * M ^ 2 * C, by positivity, fun r hr => ?_⟩
  set n := ⌊(r - 1) / b⌋₊ with hn
  have hq0 : 0 ≤ (r - 1) / b := div_nonneg (by linarith) hb0.le
  have hn1 : (n : ℝ) ≤ (r - 1) / b := Nat.floor_le hq0
  have hn2 : (r - 1) / b < n + 1 := Nat.lt_floor_add_one _
  have hnr : 1 + n * b ≤ r := by
    rw [le_div_iff₀ hb0] at hn1; linarith
  have hhalf : ((1 : ℝ) / 2) ^ n ≤ 2 * Real.exp m * Real.exp (-(m * r)) := by
    -- `exp (m b) ≤ 2`, so `2 ^ (-(n + 1)) ≤ exp (-m b (n + 1)) ≤ exp (-m (r - 1))`
    have h1 : ((1 : ℝ) / 2) ^ (n + 1) ≤ Real.exp (-(m * b)) ^ (n + 1) := by
      refine pow_le_pow_left₀ (by norm_num) ?_ _
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) (by linarith)
    have h2 : Real.exp (-(m * b)) ^ (n + 1) ≤ Real.exp m * Real.exp (-(m * r)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [div_lt_iff₀ hb0] at hn2
      push_cast
      nlinarith
    rw [pow_succ] at h1
    linarith
  filter_upwards [hk.claim hC hJ n r hnr, hF.eventually_state hin] with i hR hstate z hz e
  obtain ⟨hβ, -, hplus, -⟩ := hstate
  refine ((hR z hz).2 e).trans (mul_le_mul_of_nonneg_right ?_
    (stateExpect_agreeOn_pos' hβ.le hplus _ _ e).le)
  calc (1 / 2 : ℝ) ^ n * B + 16 * M ^ 2 * C * Real.exp (-(m * r))
      ≤ 2 * Real.exp m * Real.exp (-(m * r)) * B + 16 * M ^ 2 * C * Real.exp (-(m * r)) := by gcongr
    _ = _ := by ring

end Family

end IsingMag
