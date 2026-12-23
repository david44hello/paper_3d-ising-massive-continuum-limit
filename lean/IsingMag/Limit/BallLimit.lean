-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.TiltDerivative

/-!
# The moments with the coupling lowered on a ball, and the outside of the ball

* `BondRule.exists_ball_limit`: the means of products of smears in the state with the coupling lowered by
  `s / V(r)` on the ball of radius `K r` converge, uniformly for `s` in a compact interval.
* `exists_ball_outside_bound`: replacing this state by the one with the constant coupling `β_c - s / V(r)`
  changes the means by a factor that tends to zero as `K → ∞`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E : ℝ} {k p : ℕ} {b c C : ℝ} {φ : CTest} {D : ℝ → ℝ}

/-- The mean of the product of the smears. -/
noncomputable def momentAt (J : Site → Site → ℝ) (f : Fin p → CTest) (r : ℝ) : ℝ :=
  couplingMean J fun σ => ∏ i, smearAt r 0 (f i).1 σ

theorem tests_turn_back (g : Space ≃ₗᵢ[ℝ] Space) (f : Fin p → CTest) : turnTests (LinearIsometryEquiv.refl ℝ Space) f = f := by
  funext i
  apply Subtype.ext
  ext x
  rfl

/-- **The moments converge if the coupling is lowered on a ball**, to the same limit for all rotated tests. -/
theorem BondRule.exists_ball_limit (h : BondRule b φ D c C) (hin : ThermalInputs Δ E) {K S : ℝ} (hK : 0 < K) (hS : 0 < S)
    (f : Fin p → CTest) : ∃ M : ℝ → ℝ, ContinuousOn M (Icc 0 S) ∧ ∀ g : Space ≃ₗᵢ[ℝ] Space,
      TendstoUniformlyOn (fun r s => momentAt (tilted D K r s) (turnTests g f) r) M atTop (Icc 0 S) := by
  have hVtop := h.tendsto_unit hin
  have hβ : 0 < criticalCoupling := by
    obtain ⟨δ₀, t₁, R₁, C₁, hrb⟩ := exists_responseBounds hin
    linarith [hrb.time_pos, hrb.time_le]
  have hgood : ∀ᶠ r : ℝ in atTop, 0 < r ∧ 0 < bondUnit D r ∧ S / bondUnit D r ≤ criticalCoupling := by
    filter_upwards [eventually_gt_atTop 0, h.unit_compare, hVtop.eventually_ge_atTop (S / criticalCoupling)] with r h1 h2 h3
    refine ⟨h1, h2.1, ?_⟩
    rw [div_le_iff₀ hβ] at h3
    rw [div_le_iff₀ h2.1]
    linarith
  let F : (Space ≃ₗᵢ[ℝ] Space) → ℝ → ℕ → ℝ → ℝ := fun g r k s => (-1) ^ k * bondSum (tilted D K r s) D K (turnTests g f) k r
  have hder : ∀ g, ∀ᶠ r : ℝ in atTop, ∀ k, ∀ s ∈ Icc 0 S,
      HasDerivWithinAt (F g r k) (F g r (k + 1) s) (Icc 0 S) s := fun g => by
    filter_upwards [hgood] with r hr k s hs
    exact hasDerivWithinAt_bondSum hK hr.1 hr.2.1 hS hr.2.2 (turnTests g f) k hs
  have hbound : ∀ g, ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ r : ℝ in atTop, ∀ k, ∀ s ∈ Icc 0 S, |F g r k s| ≤ A ^ (k + 1) * k.factorial :=
    fun g => by
      obtain ⟨A, hA, hb⟩ := h.exists_bondSum_bound hin K hS.le (turnTests g f)
      refine ⟨A, hA, ?_⟩
      filter_upwards [hb, hgood] with r h1 h2 k s hs
      have h3 := h1 _ (isCoupling_tilted (K := K) h2.2.1 hs.1 hs.2) k
      change |(-1) ^ k * _| ≤ _
      rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  choose I hI using fun k => h.exists_bondSum_limit hin hK f k
  have hzero : ∀ g k, Tendsto (fun r => F g r k 0) atTop (𝓝 ((-1) ^ k * I k)) := fun g k => by
    have h1 := (hI k g).const_mul ((-1 : ℝ) ^ k)
    refine h1.congr fun r => ?_
    change _ = (-1) ^ k * bondSum (tilted D K r 0) D K (turnTests g f) k r
    rw [tilted_zero]
  have hF0 : ∀ g r s, F g r 0 s = momentAt (tilted D K r s) (turnTests g f) r := fun g r s => by
    change (-1) ^ 0 * bondSum (tilted D K r s) D K (turnTests g f) 0 r = _
    rw [pow_zero, one_mul, bondSum_zero]
    rfl
  obtain ⟨A₀, hA₀, hb₀⟩ := hbound (LinearIsometryEquiv.refl ℝ Space)
  obtain ⟨M, hM1, -, hM3⟩ := tendstoUniformlyOn_of_derivatives hS hA₀ (hder (LinearIsometryEquiv.refl ℝ Space)) hb₀
    (a := fun k => (-1) ^ k * I k) (hzero _)
  refine ⟨M 0, hM1 0, fun g => ?_⟩
  obtain ⟨A₁, hA₁, hb₁⟩ := hbound g
  obtain ⟨M', hM1', -, hM3'⟩ := tendstoUniformlyOn_of_derivatives hS hA₁ (hder g) hb₁
    (a := fun k => (-1) ^ k * I k) (hzero _)
  -- the two limits agree
  have hmax : 1 ≤ max A₀ A₁ := hA₀.trans (le_max_left _ _)
  have hb₀' : ∀ᶠ r : ℝ in atTop, ∀ k, ∀ s ∈ Icc 0 S,
      |F (LinearIsometryEquiv.refl ℝ Space) r k s| ≤ max A₀ A₁ ^ (k + 1) * k.factorial := by
    filter_upwards [hb₀] with r hr k s hs
    refine (hr k s hs).trans ?_
    gcongr
    exact le_max_left _ _
  have hb₁' : ∀ᶠ r : ℝ in atTop, ∀ k, ∀ s ∈ Icc 0 S, |F g r k s| ≤ max A₀ A₁ ^ (k + 1) * k.factorial := by
    filter_upwards [hb₁] with r hr k s hs
    refine (hr k s hs).trans ?_
    gcongr
    exact le_max_right _ _
  have hsub := tendsto_sub_of_derivatives hS hmax (hder g) (hder (LinearIsometryEquiv.refl ℝ Space)) hb₁' hb₀' (fun k => by
    have h1 := (hzero g k).sub (hzero (LinearIsometryEquiv.refl ℝ Space) k)
    rwa [sub_self] at h1) 0
  have heq : ∀ s ∈ Icc 0 S, M' 0 s = M 0 s := fun s hs => by
    have h1 := (hM3' 0).tendsto_at hs
    have h2 := (hM3 0).tendsto_at hs
    have h3 := tendsto_nhds_unique (hsub s hs) (h1.sub h2)
    linarith
  have h4 := (hM3' 0).congr_right heq
  refine h4.congr (Eventually.of_forall fun r s _ => ?_)
  exact hF0 g r s

/-! ### Uniform bounds -/

theorem smearBound_test {L N r : ℝ} {f : CTest} (hf0 : ∀ x, L < ‖x‖ → f.1 x = 0) (hfN : ∀ x, |f.1 x| ≤ N) (hr : 1 ≤ r) :
    SmearBound r L N fun z => (criticalScale r)⁻¹ * f.1 (scaled r (z - 0)) := by
  have hs := criticalScale_pos hr
  refine ⟨fun z hz => ?_, fun z => ?_⟩
  · rw [sub_zero, hf0 _ hz, mul_zero]
  · rw [abs_mul, abs_of_pos (inv_pos.mpr hs), inv_mul_eq_div]
    gcongr
    exact hfN _

theorem exists_smearProd_bound (hin : CriticalInputs Δ) (f : Fin p → CTest) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℝ in atTop,
    ∀ J, IsCoupling 0 criticalCoupling J → ∀ g : Space ≃ₗᵢ[ℝ] Space,
      (couplingMean J fun σ => |∏ i, smearAt r 0 (turnTests g f i).1 σ|) ≤ B := by
  let Y := {J : Site → Site → ℝ // IsCoupling 0 criticalCoupling J} × (Space ≃ₗᵢ[ℝ] Space)
  let l : Filter (ℝ × Y) := (atTop : Filter ℝ) ×ˢ (⊤ : Filter Y)
  obtain ⟨L, N, hN1, hf0, hfN⟩ := exists_common_bounds f
  have hS : ScaledFamily l (fun i => i.2.1.1) fun i => i.1 := ⟨Eventually.of_forall fun i => i.2.1.2, tendsto_fst⟩
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin p)), Tame l (fun i => i.2.1.1)
      fun i => smearAt i.1 0 (turnTests i.2.2 f j).1 := fun j _ => by
    have h2 := hS.tame_spinSum hin (show 0 < N by linarith) (L := L)
      (d := fun i z => (criticalScale i.1)⁻¹ * (turnTests i.2.2 f j).1 (scaled i.1 (z - 0)))
      (by
        filter_upwards [hS.one_le] with i hi
        obtain ⟨h3, h4⟩ := turnTests_bounds hf0 hfN i.2.2
        exact smearBound_test (h3 j) (h4 j) hi)
    simpa only [← smearAt_eq_spinSum] using h2
  have h2 := (near_prod Finset.univ (fun j hj => near_refl (h1 j hj).loc) h1).2
  obtain ⟨B, hB, h3⟩ := h2.exists_bound 1
  refine ⟨B, hB, ?_⟩
  obtain ⟨pa, ha, pb, hb, hab⟩ := Filter.eventually_prod_iff.mp h3
  rw [Filter.eventually_top] at hb
  filter_upwards [ha] with r hr J hJ g
  have h4 := hab hr (hb (⟨J, hJ⟩, g))
  simpa only [pow_one] using h4

/-! ### The outside of the ball -/

theorem tilted_eq_coupling {K r s : ℝ} (hK : 0 < K) (hr : 0 < r) {ρ : ℝ} (hρ : ρ + 1 ≤ K * r) {u : Site} (hu : u ∈ eBall 0 ρ)
    (v : Site) : tilted D K r s u v = coupling (criticalCoupling - s / bondUnit D r) u v := by
  by_cases h : Adjacent u v
  · have hu' : ‖scaled 1 u‖ < ρ := by
      have h1 := mem_eBall.mp hu
      rwa [sub_zero] at h1
    have hv' : ‖scaled 1 v‖ < ρ + 1 := by
      have h1 := norm_scaled_sub_le 0 v u
      rw [sub_zero, sub_zero, norm_scaled_sub_of_adjacent h] at h1
      linarith
    have hone : ∀ w : Site, ‖scaled 1 w‖ ≤ K * r → ballWeight K (scaled r w) = 1 := fun w hw => by
      refine ballWeight_one hK ?_
      rw [norm_scaled hr, div_le_iff₀ hr]
      exact hw
    have ht : tiltWeight K r u v = 1 := by
      rcases adjacent_cases h with ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [hi, tiltWeight_step]
        exact hone u (by linarith)
      · rw [tiltWeight_symm, hi, tiltWeight_step]
        exact hone v (by linarith)
    rw [tilted, ht, coupling, coupling, if_pos h, if_pos h, mul_one, div_eq_mul_inv]
  · rw [tilted, tiltWeight_zero K r h, coupling, coupling, if_neg h, if_neg h, mul_zero, mul_zero, sub_zero]

/-- **The outside does not matter.** -/
theorem exists_ball_outside_bound (hin : ThermalInputs Δ E) (f : Fin p → CTest) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℝ in atTop, ∀ (g : Space ≃ₗᵢ[ℝ] Space) (s : ℝ), 0 ≤ s → 0 < bondUnit D r →
      s / bondUnit D r ≤ criticalCoupling →
        |momentAt (coupling (criticalCoupling - s / bondUnit D r)) (turnTests g f) r
          - momentAt (tilted D K r s) (turnTests g f) r| ≤ ε := by
  obtain ⟨L₀, N, -, hf0', hfN'⟩ := exists_common_bounds f
  set L : ℝ := max L₀ 1 with hL
  have hL1 : 1 ≤ L := le_max_right _ _
  obtain ⟨B, hB, hmean⟩ := exists_smearProd_bound hin.critical f
  obtain ⟨Kod, Cod, hodds⟩ := exists_oddsLe_exterior hin.odds
  obtain ⟨ε₀, KA, hA⟩ := exists_avgBounds criticalCoupling_nonneg hin.critical.pair hin.critical.ratio
  have hKA := hA.one_le
  -- the odds that suffice
  obtain ⟨θ, hθ0, hθ⟩ : ∃ θ : ℝ, 0 < θ ∧ (Real.exp (2 * θ) - 1) * B ≤ ε := by
    have h1 : Tendsto (fun θ : ℝ => (Real.exp (2 * θ) - 1) * B) (𝓝 0) (𝓝 ((Real.exp (2 * 0) - 1) * B)) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const |>.mul continuous_const).tendsto 0
    rw [mul_zero, Real.exp_zero, sub_self, zero_mul] at h1
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.mp (h1.eventually_lt_const hε)
    exact ⟨δ / 2, by positivity, (h2 (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)).le⟩
  -- the ratio of the radii
  set Q : ℝ := max (max 1 |Kod|) (KA * (|Cod| / θ) ^ 2) + 1 with hQ
  have hQ1 : 1 ≤ Q := by
    have : (1 : ℝ) ≤ max (max 1 |Kod|) (KA * (|Cod| / θ) ^ 2) := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  have hQK : |Kod| < Q := by
    have : |Kod| ≤ max (max 1 |Kod|) (KA * (|Cod| / θ) ^ 2) := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hQC : KA * (|Cod| / θ) ^ 2 ≤ Q := by
    have : KA * (|Cod| / θ) ^ 2 ≤ max (max 1 |Kod|) (KA * (|Cod| / θ) ^ 2) := le_max_right _ _
    linarith
  refine ⟨8 * Q * L, by positivity, ?_⟩
  filter_upwards [hmean, eventually_ge_atTop 1] with r hB' hr g s hs hV hsV
  obtain ⟨hf0, -⟩ := turnTests_bounds hf0' hfN' g
  have hr0 : 0 < r := by linarith
  have hJ : IsCoupling 0 criticalCoupling (coupling (criticalCoupling - s / bondUnit D r)) :=
    isCoupling_coupling (by linarith) (by have : 0 ≤ s / bondUnit D r := by positivity
                                          linarith)
  have hJ' : IsCoupling 0 criticalCoupling (tilted D (8 * Q * L) r s) :=
    (isCoupling_tilted hV hs le_rfl).mono (by linarith) le_rfl
  set u : ℕ := ⌈L * r⌉₊ with hu
  have hLr : 1 ≤ L * r := one_le_mul_of_one_le_of_one_le hL1 hr
  have hu1 : 1 ≤ u := Nat.one_le_ceil_iff.mpr (by linarith)
  have hu2 : (u : ℝ) ≤ 2 * (L * r) := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ L * r by linarith)).le
    linarith
  have hu0 : (0 : ℝ) < u := by exact_mod_cast hu1
  set l : ℕ := ⌊Q * u⌋₊ + 1 with hl
  have hl1 : Q * u < l := by rw [hl]; push_cast; exact Nat.lt_floor_add_one _
  have hl2 : (l : ℝ) ≤ Q * u + 1 := by rw [hl]; push_cast; linarith [Nat.floor_le (show 0 ≤ Q * u by positivity)]
  have hul : u ≤ l := by
    have : (u : ℝ) ≤ l := (le_mul_of_one_le_left hu0.le hQ1).trans hl1.le
    exact_mod_cast this
  set ρ : ℝ := 2 * l with hρ
  have hQLr : 1 ≤ Q * (L * r) := one_le_mul_of_one_le_of_one_le hQ1 hLr
  have hQu : Q * u ≤ 2 * (Q * (L * r)) := by
    calc Q * u ≤ Q * (2 * (L * r)) := by gcongr
      _ = _ := by ring
  have hρK : ρ + 1 ≤ 8 * Q * L * r := by
    rw [hρ]
    have : 8 * Q * L * r = 8 * (Q * (L * r)) := by ring
    linarith
  have hball : cube u ⊆ eBall 0 ρ := fun y hy => by
    rw [mem_eBall, sub_zero]
    have h1 := norm_scaled_le_two_mul y
    have h2 := mem_cube_iff_norm.mp hy
    have h3 : (u : ℝ) < l := lt_of_le_of_lt (le_mul_of_one_le_left hu0.le hQ1) hl1
    rw [hρ]
    linarith
  have hdisj : Disjoint (cube u) (eRim 0 ρ) :=
    ((encloses_eRim 0 (show 0 ≤ ρ by positivity)).disjoint).mono_left hball
  have hodd : ∀ J, IsCoupling 0 criticalCoupling J → OddsLe J (cube u) (eRim 0 ρ) θ := by
    intro J hJ
    refine (hodds J hJ (cube u) (eRim 0 ρ) hdisj 0 u l hu1 ?_ (fun y hy => ?_) fun y hy => ?_).mono ?_
    · calc Kod * u ≤ |Kod| * u := mul_le_mul_of_nonneg_right (le_abs_self _) hu0.le
        _ ≤ Q * u := mul_le_mul_of_nonneg_right hQK.le hu0.le
        _ < l := hl1
    · rw [dist_zero_right]
      exact mem_cube_iff_norm.mp hy
    · have h1 := (mem_eRim.mp hy).1
      rw [sub_zero] at h1
      have h2 := norm_scaled_le_two_mul y
      rw [dist_zero_right]
      rw [hρ] at h1
      linarith
    · have hAu : 0 < cubeAverage criticalCorr u := avg_pos criticalCoupling_nonneg hu1
      have hl0 : (0 : ℝ) < l := by exact_mod_cast hu1.trans hul
      have hdec := hA.decay u l hu1 hul
      have hq0 : 0 < (u : ℝ) / l := by positivity
      have hq1 : (u : ℝ) / l ≤ 1 := (div_le_one hl0).mpr (by exact_mod_cast hul)
      have hqQ : (u : ℝ) / l ≤ 1 / Q := by
        rw [div_le_div_iff₀ hl0 (by linarith), one_mul, mul_comm]
        exact hl1.le
      have hrat : cubeAverage criticalCorr l / cubeAverage criticalCorr u ≤ KA / Q := by
        rw [div_le_iff₀ hAu]
        refine hdec.trans (mul_le_mul_of_nonneg_right ?_ hAu.le)
        calc KA * ((u : ℝ) / l) ^ (1 + ε₀) ≤ KA * ((u : ℝ) / l) ^ (1 : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (by linarith)
              exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by linarith [hA.eps_pos])
          _ ≤ KA * (1 / Q) := by rw [Real.rpow_one]; gcongr
          _ = KA / Q := by ring
      by_cases hC0 : Cod = 0
      · rw [hC0, zero_mul]
        exact hθ0.le
      · have hC1 : 0 < |Cod| := abs_pos.mpr hC0
        have h3 : KA / Q ≤ (θ / |Cod|) ^ 2 := by
          rw [div_le_iff₀ (by linarith)]
          calc KA = (θ / |Cod|) ^ 2 * (KA * (|Cod| / θ) ^ 2) := by field_simp
            _ ≤ (θ / |Cod|) ^ 2 * Q := by gcongr
        calc Cod * √(cubeAverage criticalCorr l / cubeAverage criticalCorr u)
            ≤ |Cod| * √((θ / |Cod|) ^ 2) := mul_le_mul (le_abs_self _) (Real.sqrt_le_sqrt (hrat.trans h3))
              (Real.sqrt_nonneg _) hC1.le
          _ = θ := by rw [Real.sqrt_sq (by positivity)]; field_simp
  have hdep : DependsOn (fun σ => ∏ i, smearAt r 0 (turnTests g f i).1 σ) (cube u : Set Site) := by
    refine dependsOn_prod_family Finset.univ fun i _ => ?_
    refine dependsOn_weaken (dependsOn_smearAt (b := L) hr0 0 fun y hy => hf0 i y ((le_max_left _ _).trans_lt hy)) ?_
    intro y hy
    refine Finset.mem_coe.mpr (mem_smearBox hr0 ?_)
    have hy' : ‖scaled 1 (y - 0)‖ ≤ L * r := hy
    rw [sub_zero] at hy'
    rw [norm_scaled hr0, div_le_iff₀ hr0]
    exact hy'
  have hfin := abs_couplingMean_sub_le_of_agree hJ hJ' (fun w hw v => (tilted_eq_coupling (by positivity) hr0 hρK hw v).symm)
    (encloses_eRim 0 (show 0 ≤ ρ by positivity)) hball (hodd _ hJ) (hodd _ hJ') hdep
  refine hfin.trans (le_trans ?_ hθ)
  refine mul_le_mul_of_nonneg_left (hB' _ hJ' g) ?_
  have := Real.add_one_le_exp (2 * θ)
  linarith

end IsingMag
