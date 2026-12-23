-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.MomentAlgebra
public import IsingMag.Lattice.SmearBounds
public import IsingMag.Lattice.LimitLaw
public import IsingMag.Lattice.BlockMajorant

/-!
# Smeared spins at comparable scales

`smearAt r x f` is the smear of the test `f` at the scale `r` about the site `x`.  Smears with bounded tests
in a bounded region have moments that are bounded uniformly in the scale and in all couplings up to the
critical one (`exists_smear_moment_le`).  So a change of the scale by a convergent factor and of the centre
by a convergent multiple of the scale gives a near family (`near_smearAt_move`).
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped SchwartzMap

namespace IsingMag

variable {Δ : ℝ}

/-- The smear of `f` at the scale `r` about `x`, in the units of the critical field. -/
noncomputable def smearAt (r : ℝ) (x : Site) (f : Space → ℝ) (σ : Site → Bool) : ℝ :=
  (criticalScale r)⁻¹ * ∑' y : Site, f (scaled r (y - x)) * spin (σ y)

/-- The coefficients `d` vanish at distance more than `L R` and are at most `N / s_R`. -/
structure SmearBound (R L N : ℝ) (d : Site → ℝ) : Prop where
  zero : ∀ z, L < ‖scaled R z‖ → d z = 0
  le : ∀ z, |d z| ≤ N / criticalScale R

theorem criticalScale_pos {R : ℝ} (hR : 1 ≤ R) : 0 < criticalScale R := blockScale_pos criticalCoupling_nonneg hR

theorem smearAt_eq_spinSum (r : ℝ) (x : Site) (f : Space → ℝ) :
    smearAt r x f = spinSum fun y => (criticalScale r)⁻¹ * f (scaled r (y - x)) := funext fun σ => by
  rw [smearAt, spinSum, ← tsum_mul_left]
  exact tsum_congr fun y => (mul_assoc _ _ _).symm

section Moments

variable {R L N : ℝ} {d : Site → ℝ}

theorem SmearBound.off (h : SmearBound R L N d) (hR : 0 < R) {z : Site} (hz : z ∉ smearBox L R) : d z = 0 :=
  h.zero z (not_le.mp fun hh => hz (mem_smearBox hR hh))

theorem SmearBound.spinSum_eq (h : SmearBound R L N d) (hR : 0 < R) (σ : Site → Bool) :
    spinSum d σ = ∑ z : smearBox L R, d z * spin (σ z) := by
  rw [spinSum, tsum_eq_sum (s := smearBox L R) fun z hz => by rw [h.off hR hz, zero_mul]]
  exact (Finset.sum_coe_sort (smearBox L R) fun z => d z * spin (σ z)).symm

theorem SmearBound.isLocal (h : SmearBound R L N d) (hR : 0 < R) : IsLocal (spinSum d) := by
  refine isLocal_of_dependsOn (A := smearBox L R) fun σ τ hs => ?_
  rw [h.spinSum_eq hR, h.spinSum_eq hR]
  exact Finset.sum_congr rfl fun z _ => by rw [hs z z.2]

theorem SmearBound.abs (h : SmearBound R L N d) : SmearBound R L N fun z => |d z| :=
  ⟨fun z hz => by rw [h.zero z hz, abs_zero], fun z => by rw [abs_abs]; exact h.le z⟩

/-- Moments grow with the couplings and with the coefficients. -/
theorem SmearBound.mean_pow_le (h : SmearBound R L N d) (hR : 0 < R) {J : Site → Site → ℝ}
    (hJ : IsCoupling 0 criticalCoupling J) (n : ℕ) : (couplingMean J fun σ => spinSum d σ ^ n)
      ≤ couplingMean (coupling criticalCoupling) fun σ => spinSum (fun z => |d z|) σ ^ n := by
  have hexp : ∀ e : Site → ℝ, SmearBound R L N e → ∀ K : Site → Site → ℝ,
      (couplingMean K fun σ => spinSum e σ ^ n)
        = ∑ w : Fin n → smearBox L R, (∏ i, e (w i)) * couplingMean K fun σ => ∏ i, spin (σ (w i)) := by
    intro e he K
    have h1 : (fun σ => spinSum e σ ^ n) = fun σ => ∑ w : Fin n → smearBox L R,
        (∏ i, e (w i)) * ∏ i, spin (σ (w i)) := funext fun σ => by
      rw [he.spinSum_eq hR, Fintype.sum_pow]
      exact Finset.sum_congr rfl fun w _ => Finset.prod_mul_distrib
    rw [h1, couplingMean_sum K _ _ fun w _ => (isLocal_spin_prod fun i => (w i : Site)).const_mul' _]
    exact Finset.sum_congr rfl fun w _ => couplingMean_const_mul K _ _
  rw [hexp d h J, hexp _ h.abs _]
  refine Finset.sum_le_sum fun w _ => ?_
  have h1 := couplingMean_prod_nonneg hJ fun i => (w i : Site)
  have h2 := couplingMean_prod_mono hJ isCoupling_critical' (fun u v => by
    by_cases huv : Adjacent u v
    · rw [coupling, if_pos huv]; exact (hJ.mem u v huv).2
    · rw [coupling, if_neg huv]; exact (hJ.zero u v huv).le) fun i => (w i : Site)
  calc (∏ i, d (w i)) * _ ≤ (∏ i, |d (w i)|) * couplingMean J fun σ => ∏ i, spin (σ (w i)) := by
        refine mul_le_mul_of_nonneg_right ?_ h1
        rw [← Finset.abs_prod]; exact le_abs_self _
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _)

theorem abs_pow_le_one_add (x : ℝ) (p : ℕ) : |x| ^ p ≤ 1 + x ^ (2 * p) := by
  rw [pow_mul, ← sq_abs x, ← pow_mul, mul_comm 2 p, pow_mul]
  nlinarith [sq_nonneg (|x| ^ p - 1 / 2)]

/-- The moments of a smear with bounded coefficients in a bounded region, uniformly in the scale and in the
couplings. -/
theorem exists_smear_moment_le (hin : CriticalInputs Δ) (L : ℝ) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ J, IsCoupling 0 criticalCoupling J → ∀ (R N : ℝ) (d : Site → ℝ), 1 ≤ R → 0 < N →
      SmearBound R L N d → (couplingMean J fun σ => |spinSum d σ| ^ p) ≤ C * N ^ p := by
  set M : ℝ := (1 + max L 0) ^ 4 with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨C, hC, hexp⟩ := exists_exp_smear_le criticalCoupling_nonneg hin.limit.toZeroFieldMoments hin.plus 0 M
    le_rfl hM0.le
  refine ⟨1 + (2 * p).factorial * C, by positivity, fun J hJ R N d hR hN hd => ?_⟩
  have hR0 : 0 < R := by linarith
  have hs := criticalScale_pos hR
  -- the case `N = 1`
  have hone : ∀ e : Site → ℝ, SmearBound R L 1 e →
      (couplingMean J fun σ => |spinSum e σ| ^ p) ≤ 1 + (2 * p).factorial * C := by
    intro e he
    have hloc := he.isLocal hR0
    have hsm : IsSmear criticalCoupling R M 0 fun z => |e z| := fun z => by
      rw [abs_abs, sub_zero]
      by_cases hz : L < ‖scaled R z‖
      · rw [he.zero z hz, abs_zero]
        exact mul_nonneg (div_nonneg hM0.le hs.le) (decay_pos _).le
      · refine (he.le z).trans ?_
        have h1 : (1 + ‖scaled R z‖) ^ 4 ≤ M := by
          rw [hM]
          gcongr
          exact (not_lt.mp hz).trans (le_max_left _ _)
        have h2 : 1 ≤ M * decay (scaled R z) := by
          rw [decay_eq, ← div_eq_mul_inv, one_le_div (by positivity)]
          exact h1
        calc 1 / criticalScale R ≤ (M * decay (scaled R z)) / criticalScale R := by gcongr
          _ = _ := by rw [mul_div_right_comm]; rfl
    have h1 := hexp R 0 (fun _ => 0) _ hR (fun z => by simp) hsm
    have hloc' := he.abs.isLocal hR0
    have h2 : (couplingMean (coupling criticalCoupling) fun σ => spinSum (fun z => |e z|) σ ^ (2 * p))
        ≤ (2 * p).factorial * C := by
      have h3 : (couplingMean (coupling criticalCoupling) fun σ => Real.exp |spinSum (fun z => |e z|) σ|) ≤ C := h1
      calc _ ≤ couplingMean (coupling criticalCoupling) fun σ =>
            ((2 * p).factorial : ℝ) * Real.exp |spinSum (fun z => |e z|) σ| := by
            refine couplingMean_mono _ (hloc'.comp_real fun x => x ^ (2 * p))
              ((hloc'.comp_real fun x => Real.exp |x|).const_mul' _) fun σ => ?_
            have h4 := Real.pow_div_factorial_le_exp |spinSum (fun z => |e z|) σ| (abs_nonneg _) (2 * p)
            rw [div_le_iff₀ (by positivity), pow_mul, sq_abs, ← pow_mul] at h4
            linarith
        _ ≤ _ := by rw [couplingMean_const_mul]; gcongr
    calc _ ≤ couplingMean J fun σ => 1 + spinSum e σ ^ (2 * p) :=
          couplingMean_mono J (isLocal_abs_pow hloc p) (hloc.comp_real fun x => 1 + x ^ (2 * p))
            fun σ => abs_pow_le_one_add _ p
      _ = 1 + couplingMean J fun σ => spinSum e σ ^ (2 * p) := by
          rw [couplingMean_add J (isLocal_const 1) (hloc.comp_real fun x => x ^ (2 * p)), couplingMean_const]
      _ ≤ _ := by linarith [he.mean_pow_le hR0 hJ (2 * p)]
  -- scaling
  have he : SmearBound R L 1 fun z => N⁻¹ * d z := by
    refine ⟨fun z hz => by rw [hd.zero z hz, mul_zero], fun z => ?_⟩
    rw [abs_mul, abs_of_pos (inv_pos.mpr hN), inv_mul_le_iff₀ hN]
    calc |d z| ≤ N / criticalScale R := hd.le z
      _ = _ := by ring
  have h1 := hone _ he
  have h2 : (fun σ => |spinSum (fun z => N⁻¹ * d z) σ| ^ p) = fun σ => (N ^ p)⁻¹ * |spinSum d σ| ^ p := by
    funext σ
    have h3 : spinSum (fun z => N⁻¹ * d z) σ = N⁻¹ * spinSum d σ := by
      rw [spinSum, spinSum, ← tsum_mul_left]
      exact tsum_congr fun z => mul_assoc _ _ _
    rw [h3, abs_mul, abs_of_pos (inv_pos.mpr hN), mul_pow, inv_pow]
  rw [h2, couplingMean_const_mul, inv_mul_le_iff₀ (by positivity)] at h1
  linarith

end Moments

/-! ### Families of smears -/

variable {ι : Type*} {l : Filter ι} {J : ι → Site → Site → ℝ} {R : ι → ℝ}

/-- A family of couplings up to the critical one, with scales that tend to infinity. -/
structure ScaledFamily (l : Filter ι) (J : ι → Site → Site → ℝ) (R : ι → ℝ) : Prop where
  coupling : ∀ᶠ i in l, IsCoupling 0 criticalCoupling (J i)
  scale : Tendsto R l atTop

theorem ScaledFamily.one_le (h : ScaledFamily l J R) : ∀ᶠ i in l, 1 ≤ R i := h.scale.eventually_ge_atTop 1

theorem ScaledFamily.tame_spinSum (h : ScaledFamily l J R) (hin : CriticalInputs Δ) {L N : ℝ} (hN : 0 < N)
    {d : ι → Site → ℝ} (hd : ∀ᶠ i in l, SmearBound (R i) L N (d i)) : Tame l J fun i => spinSum (d i) := by
  refine ⟨?_, fun p => ?_⟩
  · filter_upwards [hd, h.one_le] with i h1 h2 using h1.isLocal (by linarith)
  · obtain ⟨C, -, hC⟩ := exists_smear_moment_le hin L p
    refine ⟨C * N ^ p, ?_⟩
    filter_upwards [hd, h.one_le, h.coupling] with i h1 h2 h3 using hC _ h3 _ _ _ h2 hN h1

theorem ScaledFamily.vanishing_spinSum (h : ScaledFamily l J R) (hin : CriticalInputs Δ) {L : ℝ}
    {d : ι → Site → ℝ} (hd : ∀ ε > 0, ∀ᶠ i in l, SmearBound (R i) L ε (d i)) :
    Vanishing l J fun i => spinSum (d i) := by
  refine ⟨?_, fun p hp => ?_⟩
  · filter_upwards [hd 1 one_pos, h.one_le] with i h1 h2 using h1.isLocal (by linarith)
  · obtain ⟨C, hC0, hC⟩ := exists_smear_moment_le hin L p
    rw [Metric.tendsto_nhds]
    intro ε hε
    set η : ℝ := min 1 (ε / (2 * C)) with hη
    have hη0 : 0 < η := by positivity
    filter_upwards [hd η hη0, h.one_le, h.coupling] with i h1 h2 h3
    rw [Real.dist_0_eq_abs, abs_of_nonneg (abs_pow_mean_nonneg _ _ _)]
    calc _ ≤ C * η ^ p := hC _ h3 _ _ _ h2 hη0 h1
      _ ≤ C * η := by
          gcongr
          exact pow_le_of_le_one hη0.le (min_le_left _ _) (by omega)
      _ ≤ C * (ε / (2 * C)) := by gcongr; exact min_le_right _ _
      _ = ε / 2 := by field_simp
      _ < ε := by linarith

/-- The scale at a radius that is asymptotically a multiple of `R`. -/
theorem tendsto_criticalScale_ratio (hin : CriticalInputs Δ) (hR : Tendsto R l atTop) {ρ : ι → ℝ} {a : ℝ}
    (ha : 0 < a) (hρ : Tendsto (fun i => ρ i / R i) l (𝓝 a)) :
    Tendsto (fun i => criticalScale (ρ i) / criticalScale (R i)) l (𝓝 (a ^ yh Δ)) := by
  have hmom := hin.limit.toZeroFieldMoments
  have hratio : ∀ b : ℝ, 0 < b → Tendsto (fun i => criticalScale (b * R i) / criticalScale (R i)) l (𝓝 (b ^ yh Δ)) :=
    fun b hb => (tendsto_blockScale_ratio criticalCoupling_nonneg hmom hb).comp hR
  have hcont : ContinuousAt (fun b : ℝ => b ^ yh Δ) a := Real.continuousAt_rpow_const _ _ (Or.inl ha.ne')
  rw [tendsto_order]
  have hmono := (blockScale_strictMono criticalCoupling_nonneg).monotoneOn
  constructor
  · intro y hy
    obtain ⟨b, hb, hba, hby⟩ : ∃ b, 0 < b ∧ b < a ∧ y < b ^ yh Δ := by
      have h1 := (hcont.eventually_const_lt hy).filter_mono (nhdsWithin_le_nhds (s := Set.Iio a))
      have h2 : ∀ᶠ b in 𝓝[<] a, 0 < b := (Ioi_mem_nhds ha : Set.Ioi 0 ∈ 𝓝 a) |> fun h => nhdsWithin_le_nhds h
      obtain ⟨b, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
      exact ⟨b, h4, h5, h3⟩
    filter_upwards [(hratio b hb).eventually_const_lt hby, hρ.eventually_const_lt hba,
      hR.eventually_ge_atTop (max 1 b⁻¹)] with i h1 h2 h3
    have hR1 : 1 ≤ R i := (le_max_left _ _).trans h3
    have hRb : 1 ≤ b * R i := by
      calc (1 : ℝ) = b * b⁻¹ := (mul_inv_cancel₀ hb.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans h3) hb.le
    have h4 : b * R i ≤ ρ i := ((lt_div_iff₀ (by linarith)).mp h2).le
    refine h1.trans_le ?_
    have h5 := criticalScale_pos hR1
    gcongr
    exact hmono hRb (hRb.trans h4) h4
  · intro y hy
    obtain ⟨b, hba, hby⟩ : ∃ b, a < b ∧ b ^ yh Δ < y := by
      have h1 := (hcont.eventually_lt_const hy).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi a))
      obtain ⟨b, h3, h5⟩ := (h1.and self_mem_nhdsWithin).exists
      exact ⟨b, h5, h3⟩
    filter_upwards [(hratio b (ha.trans hba)).eventually_lt_const hby, hρ.eventually_lt_const hba,
      hρ.eventually_const_lt (half_lt_self ha), hR.eventually_ge_atTop (max 1 (a / 2)⁻¹)] with i h1 h2 h6 h3
    have hR1 : 1 ≤ R i := (le_max_left _ _).trans h3
    have h4 : ρ i ≤ b * R i := ((div_lt_iff₀ (by linarith)).mp h2).le
    have h7 : 1 ≤ ρ i := by
      have h8 := (lt_div_iff₀ (by linarith)).mp h6
      calc (1 : ℝ) = a / 2 * (a / 2)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
        _ ≤ a / 2 * R i := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans h3) (by positivity)
        _ ≤ _ := h8.le
    refine lt_of_le_of_lt ?_ h1
    have h5 := criticalScale_pos hR1
    gcongr
    exact hmono h7 (h7.trans h4) h4

/-- The tests with compact support. -/
abbrev CTest := {f : 𝓢(Space, ℝ) // HasCompactSupport f}

theorem CTest.exists_bound (f : CTest) : ∃ L N : ℝ, 0 < L ∧ 0 < N ∧ (∀ x, L < ‖x‖ → f.1 x = 0) ∧ ∀ x, |f.1 x| ≤ N := by
  obtain ⟨L, hL⟩ := f.2.isCompact.isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := f.2.isCompact.exists_bound_of_continuousOn f.1.continuous.continuousOn
  refine ⟨max L 1, max N 1, by positivity, by positivity, fun x hx => ?_, fun x => ?_⟩
  · by_contra h
    have h1 := hL (subset_tsupport _ h)
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    linarith [le_max_left L 1]
  · by_cases h : f.1 x = 0
    · rw [h, abs_zero]; positivity
    · exact (hN x (subset_tsupport _ h)).trans (le_max_left _ _)

/-- The test `a ^ (Δ - 3) f ((x - y) / a)`. -/
theorem exists_moveTest (Δ : ℝ) {a : ℝ} (ha : 0 < a) (y : Space) (f : CTest) :
    ∃ g : CTest, ∀ x, g.1 x = a ^ (-yh Δ) * f.1 (a⁻¹ • (x - y)) := by
  set e : Space ≃ₜ Space := (Homeomorph.addRight (-y)).trans (Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne'))
  have he : ∀ x, e x = a⁻¹ • (x - y) := fun x => by simp [e, sub_eq_add_neg]
  have h1 : HasCompactSupport fun x => a ^ (-yh Δ) * f.1 (a⁻¹ • (x - y)) := by
    have h2 : HasCompactSupport fun x => f.1 (e x) := f.2.comp_homeomorph e
    simp only [he] at h2
    exact h2.mul_left
  have h3 : ContDiff ℝ (⊤ : ℕ∞) fun x => a ^ (-yh Δ) * f.1 (a⁻¹ • (x - y)) :=
    contDiff_const.mul (f.1.smooth'.comp ((contDiff_id.sub contDiff_const).const_smul a⁻¹))
  exact ⟨⟨h1.toSchwartzMap h3, h1⟩, fun x => rfl⟩

/-- The test `f` scaled by `a` and moved to `y`. -/
noncomputable def moveTest (Δ a : ℝ) (y : Space) (f : CTest) : CTest :=
  if h : 0 < a then (exists_moveTest Δ h y f).choose else f

theorem moveTest_apply (Δ : ℝ) {a : ℝ} (ha : 0 < a) (y : Space) (f : CTest) (x : Space) :
    (moveTest Δ a y f).1 x = a ^ (-yh Δ) * f.1 (a⁻¹ • (x - y)) := by
  rw [moveTest, dif_pos ha]
  exact (exists_moveTest Δ ha y f).choose_spec x

theorem ScaledFamily.tame_smearAt (h : ScaledFamily l J R) (hin : CriticalInputs Δ) (f : CTest) :
    Tame l J fun i => smearAt (R i) 0 f.1 := by
  obtain ⟨L, N, hL, hN, hf0, hfN⟩ := f.exists_bound
  simp only [smearAt_eq_spinSum]
  refine h.tame_spinSum hin (L := L) hN ?_
  filter_upwards [h.one_le] with i hi
  have hs := criticalScale_pos hi
  refine ⟨fun z hz => by rw [sub_zero, hf0 _ hz, mul_zero], fun z => ?_⟩
  rw [abs_mul, abs_of_pos (inv_pos.mpr hs), inv_mul_eq_div]
  gcongr
  exact hfN _

theorem summable_ctest {ρ : ℝ} (hρ : 0 < ρ) (x : Site) (f : CTest) (σ : Site → Bool) :
    Summable fun z => f.1 (scaled ρ (z - x)) * spin (σ z) := by
  obtain ⟨L, N, hL, hN, hf0, hfN⟩ := f.exists_bound
  refine summable_of_ne_finset_zero (s := (smearBox L ρ).image fun z => z + x) fun z hz => ?_
  rw [hf0, zero_mul]
  by_contra h
  exact hz (Finset.mem_image.mpr ⟨z - x, mem_smearBox hρ (not_lt.mp h), sub_add_cancel z x⟩)

theorem smearAt_eq_sum {ρ : ℝ} (hρ : 0 < ρ) (x : Site) (f : CTest) : IsLocal (smearAt ρ x f.1) := by
  obtain ⟨L, N, hL, hN, hf0, hfN⟩ := f.exists_bound
  have h0 : ∀ z ∉ (smearBox L ρ).image fun z => z + x, f.1 (scaled ρ (z - x)) = 0 := fun z hz => by
    refine hf0 _ ?_
    by_contra h
    exact hz (Finset.mem_image.mpr ⟨z - x, mem_smearBox hρ (not_lt.mp h), sub_add_cancel z x⟩)
  refine isLocal_of_dependsOn (A := (smearBox L ρ).image fun z => z + x) fun σ τ hs => ?_
  rw [smearAt, smearAt]
  congr 1
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ (smearBox L ρ).image fun z => z + x
  · rw [hs z hz]
  · rw [h0 z hz, zero_mul, zero_mul]

/-- The coefficients of the difference of a smear and of its moved version. -/
noncomputable def smearDiff (Δ a : ℝ) (y : Space) (f : CTest) (ρ R : ℝ) (x z : Site) : ℝ :=
  (criticalScale ρ)⁻¹ * f.1 (scaled ρ (z - x)) - (criticalScale R)⁻¹ * (moveTest Δ a y f).1 (scaled R (z - 0))

theorem spinSum_smearDiff (Δ a : ℝ) (y : Space) (f : CTest) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (x : Site)
    (σ : Site → Bool) : spinSum (smearDiff Δ a y f ρ R x) σ
      = smearAt ρ x f.1 σ - smearAt R 0 (moveTest Δ a y f).1 σ := by
  rw [smearAt, smearAt, spinSum, ← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_sub ((summable_ctest hρ x f σ).mul_left (criticalScale ρ)⁻¹)
      ((summable_ctest hR 0 (moveTest Δ a y f) σ).mul_left (criticalScale R)⁻¹)]
  exact tsum_congr fun z => by rw [smearDiff]; ring

/-- A smear at a comparable scale about a site at a comparable distance is near a fixed smear. -/
theorem ScaledFamily.near_smearAt_move (h : ScaledFamily l J R) (hin : CriticalInputs Δ) {ρ : ι → ℝ} {x : ι → Site}
    {a : ℝ} (ha : 0 < a) (hρ : Tendsto (fun i => ρ i / R i) l (𝓝 a)) {y : Space}
    (hx : Tendsto (fun i => scaled (R i) (x i)) l (𝓝 y)) (f : CTest) :
    IsNear l J (fun i => smearAt (ρ i) (x i) f.1) fun i => smearAt (R i) 0 (moveTest Δ a y f).1 := by
  obtain ⟨L, N, hL, hN, hf0, hfN⟩ := f.exists_bound
  set b : ℝ := a ^ (-yh Δ) with hb
  have hb0 : 0 < b := Real.rpow_pos_of_pos ha _
  set M : ℝ := (a + 1) * L + ‖y‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  -- the two scales
  have hκ : Tendsto (fun i => criticalScale (R i) / criticalScale (ρ i)) l (𝓝 b) := by
    have h1 := (tendsto_criticalScale_ratio hin h.scale ha hρ).inv₀ (Real.rpow_pos_of_pos ha _).ne'
    rw [← Real.rpow_neg ha.le] at h1
    simpa only [inv_div] using h1
  have hinv : Tendsto (fun i => R i / ρ i) l (𝓝 a⁻¹) := by simpa only [inv_div] using hρ.inv₀ ha.ne'
  -- the coefficients of the difference
  let d : ι → Site → ℝ := fun i => smearDiff Δ a y f (ρ i) (R i) (x i)
  have hkey : ∀ ε > 0, ∀ᶠ i in l, SmearBound (R i) M ε (d i) := by
    intro ε hε
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
      (f.2.uniformContinuous_of_continuous f.1.continuous) (ε / (4 * b)) (by positivity)
    have h1 : ∀ᶠ i in l, |criticalScale (R i) / criticalScale (ρ i) - b| < min b (ε / (4 * N)) :=
      (Metric.tendsto_nhds.mp hκ (min b (ε / (4 * N))) (by positivity)).mono fun i hi => by rwa [Real.dist_eq] at hi
    have h2 : ∀ᶠ i in l, |R i / ρ i - a⁻¹| < δ / (4 * (M + ‖y‖ + 1)) :=
      (Metric.tendsto_nhds.mp hinv (δ / (4 * (M + ‖y‖ + 1))) (by positivity)).mono fun i hi => by rwa [Real.dist_eq] at hi
    have h3 : ∀ᶠ i in l, ‖scaled (R i) (x i) - y‖ < min 1 (a * δ / 4) :=
      (Metric.tendsto_nhds.mp hx (min 1 (a * δ / 4)) (by positivity)).mono fun i hi => by rwa [dist_eq_norm] at hi
    filter_upwards [h1, h2, h3, h.one_le, hρ.eventually_lt_const (show a < a + 1 by linarith),
      hρ.eventually_const_lt ha] with i e1 e2 e3 hR1 e5 e6
    have hR0 : 0 < R i := by linarith
    have hsR := criticalScale_pos hR1
    have hρ0 : 0 < ρ i := by
      have := (lt_div_iff₀ hR0).mp e6; linarith
    have hρa : ρ i < (a + 1) * R i := (div_lt_iff₀ hR0).mp e5
    have hx1 : ‖scaled (R i) (x i)‖ ≤ ‖y‖ + 1 := by
      have h4 := norm_sub_norm_le (scaled (R i) (x i)) y
      linarith [e3.trans_le (min_le_left _ _)]
    -- the two arguments
    have hu : ∀ z, scaled (ρ i) (z - x i) = (R i / ρ i) • (scaled (R i) z - scaled (R i) (x i)) := fun z => by
      rw [← scaled_sub, scaled_eq_smul (ρ i), scaled_eq_smul (R i), smul_smul]
      congr 1
      field_simp
    refine ⟨fun z hz => ?_, fun z => ?_⟩
    · have hz1 : f.1 (scaled (ρ i) (z - x i)) = 0 := by
        refine hf0 _ ?_
        rw [hu, norm_smul, Real.norm_of_nonneg (by positivity)]
        have h5 : (a + 1) * L < ‖scaled (R i) z - scaled (R i) (x i)‖ := by
          have := norm_sub_norm_le (scaled (R i) z) (scaled (R i) (x i))
          linarith
        have h6 : 1 < (a + 1) * (R i / ρ i) := by rw [← mul_div_assoc, one_lt_div hρ0]; exact hρa
        calc L < (a + 1) * (R i / ρ i) * L := lt_mul_of_one_lt_left hL h6
          _ = R i / ρ i * ((a + 1) * L) := by ring
          _ ≤ _ := by gcongr
      have hz2 : (moveTest Δ a y f).1 (scaled (R i) (z - 0)) = 0 := by
        rw [moveTest_apply Δ ha, sub_zero, hf0, mul_zero]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), lt_inv_mul_iff₀ ha]
        have := norm_sub_norm_le (scaled (R i) z) y
        nlinarith
      change smearDiff Δ a y f (ρ i) (R i) (x i) z = 0
      rw [smearDiff, hz1, hz2, mul_zero, mul_zero, sub_zero]
    · set u := a⁻¹ • (scaled (R i) z - y) with hudef
      set u' := scaled (ρ i) (z - x i) with hu'def
      have e : criticalScale (R i) * d i z
          = (criticalScale (R i) / criticalScale (ρ i) - b) * f.1 u' + b * (f.1 u' - f.1 u) := by
        simp only [d, smearDiff]
        rw [moveTest_apply Δ ha, sub_zero, mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hsR.ne', one_mul,
          ← div_eq_mul_inv]
        ring
      have hbound : |criticalScale (R i) * d i z| ≤ ε := by
        rw [e]
        by_cases hz : M < ‖scaled (R i) z‖
        · -- both values vanish
          have hz1 : f.1 u' = 0 := by
            refine hf0 _ ?_
            rw [hu'def, hu, norm_smul, Real.norm_of_nonneg (by positivity)]
            have h5 : (a + 1) * L < ‖scaled (R i) z - scaled (R i) (x i)‖ := by
              have := norm_sub_norm_le (scaled (R i) z) (scaled (R i) (x i))
              linarith
            have h6 : 1 < (a + 1) * (R i / ρ i) := by rw [← mul_div_assoc, one_lt_div hρ0]; exact hρa
            calc L < (a + 1) * (R i / ρ i) * L := lt_mul_of_one_lt_left hL h6
              _ = R i / ρ i * ((a + 1) * L) := by ring
              _ ≤ _ := by gcongr
          have hz2 : f.1 u = 0 := by
            refine hf0 _ ?_
            rw [hudef, norm_smul, Real.norm_of_nonneg (by positivity), lt_inv_mul_iff₀ ha]
            have := norm_sub_norm_le (scaled (R i) z) y
            nlinarith
          rw [hz1, hz2]
          simpa using hε.le
        · have hzM := not_lt.mp hz
          have h7 : dist u' u < δ := by
            rw [dist_eq_norm, hu'def, hu, hudef]
            have h8 : (R i / ρ i) • (scaled (R i) z - scaled (R i) (x i)) - a⁻¹ • (scaled (R i) z - y)
                = (R i / ρ i - a⁻¹) • (scaled (R i) z - scaled (R i) (x i)) - a⁻¹ • (scaled (R i) (x i) - y) := by
              module
            rw [h8]
            have h9 : ‖scaled (R i) z - scaled (R i) (x i)‖ ≤ M + ‖y‖ + 1 := (norm_sub_le _ _).trans (by linarith)
            calc _ ≤ ‖(R i / ρ i - a⁻¹) • (scaled (R i) z - scaled (R i) (x i))‖ + ‖a⁻¹ • (scaled (R i) (x i) - y)‖ :=
                  norm_sub_le _ _
              _ = |R i / ρ i - a⁻¹| * ‖scaled (R i) z - scaled (R i) (x i)‖ + a⁻¹ * ‖scaled (R i) (x i) - y‖ := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (inv_pos.mpr ha).le]
              _ ≤ δ / (4 * (M + ‖y‖ + 1)) * (M + ‖y‖ + 1) + a⁻¹ * (a * δ / 4) := by
                  gcongr
                  exact e3.le.trans (min_le_right _ _)
              _ = δ / 2 := by field_simp; ring
              _ < δ := by linarith
          have h10 := huc h7
          rw [Real.dist_eq] at h10
          calc _ ≤ |(criticalScale (R i) / criticalScale (ρ i) - b) * f.1 u'| + |b * (f.1 u' - f.1 u)| := abs_add_le _ _
            _ = |criticalScale (R i) / criticalScale (ρ i) - b| * |f.1 u'| + b * |f.1 u' - f.1 u| := by
                rw [abs_mul, abs_mul, abs_of_pos hb0]
            _ ≤ ε / (4 * N) * N + b * (ε / (4 * b)) := by
                gcongr
                · exact e1.le.trans (min_le_right _ _)
                · exact hfN _
            _ ≤ ε := by
                have h11 : ε / (4 * N) * N = ε / 4 := by field_simp
                have h12 : b * (ε / (4 * b)) = ε / 4 := by field_simp
                rw [h11, h12]; linarith
      rw [abs_mul, abs_of_pos hsR] at hbound
      rw [le_div_iff₀ hsR, mul_comm]
      exact hbound
  have hvan := h.vanishing_spinSum hin hkey
  have heq : ∀ᶠ i in l, spinSum (d i) = fun σ => smearAt (ρ i) (x i) f.1 σ - smearAt (R i) 0 (moveTest Δ a y f).1 σ := by
    filter_upwards [h.one_le, hρ.eventually_const_lt ha] with i h2 h3
    have hR0 : 0 < R i := by linarith
    have hρ0 : 0 < ρ i := by have := (lt_div_iff₀ hR0).mp h3; linarith
    exact funext fun σ => spinSum_smearDiff Δ a y f hρ0 hR0 (x i) σ
  refine ⟨?_, fun p hp => ?_⟩
  · filter_upwards [hvan.loc, heq] with i h1 h2
    rwa [h2] at h1
  · refine (hvan.lim p hp).congr' ?_
    filter_upwards [heq] with i h2
    rw [h2]

end IsingMag
