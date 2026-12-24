-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.BallLimit
public import IsingMag.Limit.ThermalInterfaces

/-!
# The moments above the critical temperature converge

`exists_thermalMoments`: if `(β_c - β) V(R) → s`, the moments of the smears at the scale `R` in the state at
`β` converge, along the full family, to numbers that are invariant under rigid motions of the tests.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E : ℝ} {p : ℕ} {b c C : ℝ} {φ : CTest} {D : ℝ → ℝ}

/-- The pairs `(β, R)` with `β ≤ β_c`, `R → ∞` and `(β_c - β) V(R) → s`. -/
noncomputable def thermalFilter (V : ℝ → ℝ) (s : ℝ) : Filter (ℝ × ℝ) :=
  comap (fun q : ℝ × ℝ => ((criticalCoupling - q.1) * V q.2, q.2)) (𝓝 s ×ˢ atTop) ⊓ 𝓟 {q | q.1 ≤ criticalCoupling}

theorem tendsto_thermalFilter {V : ℝ → ℝ} {s : ℝ} {ι : Type*} {l : Filter ι} {β R : ι → ℝ}
    (hβ : ∀ᶠ i in l, β i ≤ criticalCoupling) (hR : Tendsto R l atTop)
    (hs : Tendsto (fun i => (criticalCoupling - β i) * V (R i)) l (𝓝 s)) :
    Tendsto (fun i => (β i, R i)) l (thermalFilter V s) :=
  tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (hs.prodMk hR), tendsto_principal.mpr hβ⟩

theorem thermalFilter_neBot {V : ℝ → ℝ} (hV : Tendsto V atTop atTop) {s : ℝ} (hs : 0 ≤ s) : (thermalFilter V s).NeBot := by
  have h1 : Tendsto (fun R : ℝ => (criticalCoupling - s / V R, R)) atTop (thermalFilter V s) := by
    refine tendsto_thermalFilter ?_ tendsto_id ?_
    · filter_upwards [hV.eventually_gt_atTop 0] with R hR
      have : 0 ≤ s / V R := by positivity
      linarith
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hV.eventually_gt_atTop 0] with R hR
      rw [sub_sub_cancel, div_mul_cancel₀ s hR.ne']
  exact h1.neBot

theorem thermalFilter_snd (V : ℝ → ℝ) (s : ℝ) : Tendsto (fun q : ℝ × ℝ => q.2) (thermalFilter V s) atTop :=
  (tendsto_snd.comp (tendsto_comap (f := fun q : ℝ × ℝ => ((criticalCoupling - q.1) * V q.2, q.2))
    (x := 𝓝 s ×ˢ atTop))).mono_left inf_le_left

theorem thermalFilter_time (V : ℝ → ℝ) (s : ℝ) :
    Tendsto (fun q : ℝ × ℝ => (criticalCoupling - q.1) * V q.2) (thermalFilter V s) (𝓝 s) :=
  (tendsto_fst.comp (tendsto_comap (f := fun q : ℝ × ℝ => ((criticalCoupling - q.1) * V q.2, q.2))
    (x := 𝓝 s ×ˢ atTop))).mono_left inf_le_left

theorem thermalFilter_le (V : ℝ → ℝ) (s : ℝ) : ∀ᶠ q in thermalFilter V s, q.1 ≤ criticalCoupling :=
  mem_inf_of_right (mem_principal_self _)

/-- Along the family the couplings are positive. -/
theorem thermalFilter_nonneg (hβ : 0 < criticalCoupling) {V : ℝ → ℝ} (hV : Tendsto V atTop atTop) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᶠ q in thermalFilter V s, 0 ≤ q.1 ∧ 0 < V q.2 := by
  filter_upwards [(thermalFilter_time V s).eventually_lt_const (show s < s + 1 by linarith),
    (hV.comp (thermalFilter_snd V s)).eventually_ge_atTop ((s + 1) / criticalCoupling)] with q h1 h2
  have h3 : (s + 1) / criticalCoupling ≤ V q.2 := h2
  have hV0 : 0 < V q.2 := (by positivity : 0 < (s + 1) / criticalCoupling).trans_le h3
  refine ⟨?_, hV0⟩
  rw [div_le_iff₀ hβ] at h3
  by_contra hneg
  have h4 : criticalCoupling * V q.2 ≤ (criticalCoupling - q.1) * V q.2 :=
    mul_le_mul_of_nonneg_right (by linarith [not_le.mp hneg]) hV0.le
  linarith

theorem criticalCoupling_pos_of (hin : ThermalInputs Δ E) : 0 < criticalCoupling := by
  obtain ⟨δ₀, t₁, R₁, C₁, hrb⟩ := exists_responseBounds hin
  linarith [hrb.time_pos, hrb.time_le]

/-- **The moments converge, to the same limit for all rotated tests.** -/
theorem BondRule.exists_moment_limit (h : BondRule b φ D c C) (hin : ThermalInputs Δ E) {s : ℝ} (hs : 0 ≤ s)
    (f : Fin p → CTest) : ∃ M : ℝ, ∀ g : Space ≃ₗᵢ[ℝ] Space,
      Tendsto (fun q : ℝ × ℝ => momentAt (coupling q.1) (turnTests g f) q.2) (thermalFilter (bondUnit D) s) (𝓝 M) := by
  have hVtop := h.tendsto_unit hin
  have hβ := criticalCoupling_pos_of hin
  haveI := thermalFilter_neBot hVtop hs
  refine exists_common_limit (a := fun (g : Space ≃ₗᵢ[ℝ] Space) (q : ℝ × ℝ) =>
    momentAt (coupling q.1) (turnTests g f) q.2) fun ε hε => ?_
  obtain ⟨K, hK, hout⟩ := exists_ball_outside_bound (D := D) hin f (show 0 < ε / 3 by positivity)
  obtain ⟨M, hMc, hM⟩ := h.exists_ball_limit hin hK (show 0 < s + 1 by linarith) f
  have hsnd := thermalFilter_snd (bondUnit D) s
  have htime := thermalFilter_time (bondUnit D) s
  refine ⟨M s, fun g => ?_⟩
  have hsS : s ∈ Icc 0 (s + 1) := ⟨hs, by linarith⟩
  have hin1 : ∀ᶠ q in thermalFilter (bondUnit D) s, (criticalCoupling - q.1) * bondUnit D q.2 ∈ Icc 0 (s + 1) := by
    filter_upwards [htime.eventually_lt_const (show s < s + 1 by linarith), thermalFilter_le (bondUnit D) s,
      thermalFilter_nonneg hβ hVtop hs] with q h1 h2 h3
    exact ⟨mul_nonneg (by linarith) h3.2.le, h1.le⟩
  have hcont : Tendsto (fun q : ℝ × ℝ => M ((criticalCoupling - q.1) * bondUnit D q.2)) (thermalFilter (bondUnit D) s)
      (𝓝 (M s)) := (hMc s hsS).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨htime, hin1⟩)
  filter_upwards [hsnd.eventually hout, hin1, thermalFilter_nonneg hβ hVtop hs,
    hsnd.eventually (Metric.tendstoUniformlyOn_iff.mp (hM g) (ε / 3) (by positivity)),
    (Metric.tendsto_nhds.mp hcont) (ε / 3) (by positivity)] with q h1 h2 h3 h4 h5
  set t := (criticalCoupling - q.1) * bondUnit D q.2 with ht
  have e1 : t / bondUnit D q.2 = criticalCoupling - q.1 := by rw [ht, mul_div_cancel_right₀ _ h3.2.ne']
  have h6 := h1 g t h2.1 h3.2 (by rw [e1]; linarith [h3.1])
  rw [e1, sub_sub_cancel] at h6
  have h7 := h4 t h2
  rw [Real.dist_eq, abs_sub_comm] at h7
  rw [Real.dist_eq] at h5
  have e2 : momentAt (coupling q.1) (turnTests g f) q.2 - M s
      = (momentAt (coupling q.1) (turnTests g f) q.2 - momentAt (tilted D K q.2 t) (turnTests g f) q.2)
        + ((momentAt (tilted D K q.2 t) (turnTests g f) q.2 - M t) + (M t - M s)) := by ring
  rw [e2]
  calc _ ≤ ε / 3 + (ε / 3 + ε / 3) := (abs_add_le _ _).trans (add_le_add h6 ((abs_add_le _ _).trans (add_le_add h7.le h5.le)))
    _ = ε := by ring

/-! ### Translations -/

theorem smearAt_shift (r : ℝ) (x : Site) (f : Space → ℝ) (σ : Site → Bool) :
    smearAt r x f (fun y => σ (y - x)) = smearAt r 0 f σ := by
  rw [smearAt, smearAt]
  congr 1
  rw [← (Equiv.addRight x).tsum_eq]
  refine tsum_congr fun y => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, sub_zero]

theorem couplingMean_shift {β : ℝ} (h0 : 0 ≤ β) (x : Site) {F : (Site → Bool) → ℝ} (hF : IsLocal F) :
    couplingMean (coupling β) F = couplingMean (coupling β) fun σ => F fun y => σ (y - x) := by
  have h := couplingMean_translate (isCoupling_coupling h0 le_rfl) x hF
  have hJ : (fun u v => coupling β (u - x) (v - x)) = coupling β := by
    funext u v
    have h1 := adjacent_sub u v x
    simp only [coupling, h1]
  rwa [hJ] at h

/-- The tests moved by `-a`. -/
theorem moveTest_one (Δ : ℝ) (a : Space) (f : CTest) :
    moveTest Δ 1 (-a) f = pullCTest (AffineIsometryEquiv.vaddConst ℝ a) f := by
  apply Subtype.ext
  ext x
  rw [moveTest_apply Δ one_pos, Real.one_rpow, one_mul, inv_one, one_smul, sub_neg_eq_add]
  rfl

/-- The moments of moved tests have the same limit. -/
theorem tendsto_moment_move (hin : ThermalInputs Δ E) {V : ℝ → ℝ} (hV : Tendsto V atTop atTop) {s : ℝ} (hs : 0 ≤ s)
    (f : Fin p → CTest) (a : Space) {M : ℝ}
    (hM : Tendsto (fun q : ℝ × ℝ => momentAt (coupling q.1) f q.2) (thermalFilter V s) (𝓝 M)) :
    Tendsto (fun q : ℝ × ℝ => momentAt (coupling q.1)
      (fun j => pullCTest (AffineIsometryEquiv.vaddConst ℝ a) (f j)) q.2) (thermalFilter V s) (𝓝 M) := by
  have hβ := criticalCoupling_pos_of hin
  have hsnd := thermalFilter_snd V s
  have hnn := thermalFilter_nonneg hβ hV hs
  have hS : ScaledFamily (thermalFilter V s) (fun q => coupling q.1) fun q => q.2 := by
    refine ⟨?_, hsnd⟩
    filter_upwards [hnn, thermalFilter_le V s] with q h1 h2 using isCoupling_coupling h1.1 h2
  let x : ℝ × ℝ → Site := fun q => latticePoint q.2 (-a)
  have hx : Tendsto (fun q : ℝ × ℝ => scaled q.2 (x q)) (thermalFilter V s) (𝓝 (-a)) := (tendsto_latticePoint (-a)).comp hsnd
  have hone : Tendsto (fun q : ℝ × ℝ => q.2 / q.2) (thermalFilter V s) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsnd.eventually_gt_atTop 0] with q hq
    rw [div_self hq.ne']
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin p)), IsNear (thermalFilter V s) (fun q => coupling q.1)
      (fun q => smearAt q.2 (x q) (f j).1)
      fun q => smearAt q.2 0 (pullCTest (AffineIsometryEquiv.vaddConst ℝ a) (f j)).1 := fun j _ => by
    have h2 := hS.near_smearAt_move hin.critical one_pos hone hx (f j)
    rwa [moveTest_one] at h2
  have h2 : ∀ j ∈ (Finset.univ : Finset (Fin p)), Tame (thermalFilter V s) (fun q => coupling q.1)
      fun q => smearAt q.2 0 (pullCTest (AffineIsometryEquiv.vaddConst ℝ a) (f j)).1 := fun j _ =>
    hS.tame_smearAt hin.critical _
  have h3 := (near_prod Finset.univ h1 h2).1
  have hl1 : ∀ᶠ q in thermalFilter V s, IsLocal fun σ => ∏ j, smearAt q.2 (x q) (f j).1 σ := by
    filter_upwards [hsnd.eventually_gt_atTop 0] with q hq
    exact isLocal_prod_family Finset.univ fun j => smearAt_eq_sum hq (x q) (f j)
  have hl2 : ∀ᶠ q in thermalFilter V s, IsLocal fun σ => ∏ j, smearAt q.2 0
      (pullCTest (AffineIsometryEquiv.vaddConst ℝ a) (f j)).1 σ := by
    filter_upwards [hsnd.eventually_gt_atTop 0] with q hq
    exact isLocal_prod_family Finset.univ fun j => smearAt_eq_sum hq 0 _
  refine h3.symm.tendsto_mean hl2 hl1 (hM.congr' ?_)
  filter_upwards [hl1, hnn] with q h4 h5
  rw [couplingMean_shift h5.1 (x q) h4, momentAt]
  simp only [smearAt_shift]

/-- A rigid motion is a linear isometry and a translation. -/
theorem rigid_apply (g : Space ≃ᵃⁱ[ℝ] Space) (x : Space) : g x = g.linearIsometryEquiv x + g 0 := by
  have h2 := g.map_vadd 0 x
  rwa [vadd_eq_add, add_zero, vadd_eq_add] at h2

theorem pullCTest_rigid (g : Space ≃ᵃⁱ[ℝ] Space) (f : CTest) :
    pullCTest g f = pullCTest g.linearIsometryEquiv.toAffineIsometryEquiv
      (pullCTest (AffineIsometryEquiv.vaddConst ℝ (g 0)) f) := by
  apply Subtype.ext
  ext x
  have h1 : (pullCTest g f).1 x = f.1 (g x) := rfl
  have h2 : (pullCTest g.linearIsometryEquiv.toAffineIsometryEquiv
      (pullCTest (AffineIsometryEquiv.vaddConst ℝ (g 0)) f)).1 x = f.1 (g.linearIsometryEquiv x + g 0) := rfl
  rw [h1, h2, rigid_apply g x]

theorem tests_rigid (g : Space ≃ᵃⁱ[ℝ] Space) (f : Fin p → CTest) : (fun j => pullCTest g (f j))
    = turnTests g.linearIsometryEquiv.symm fun j => pullCTest (AffineIsometryEquiv.vaddConst ℝ (g 0)) (f j) :=
  funext fun j => pullCTest_rigid g (f j)

theorem tendsto_moment_along {V : ℝ → ℝ} {s M : ℝ} {f : Fin p → CTest}
    (h : Tendsto (fun q : ℝ × ℝ => momentAt (coupling q.1) f q.2) (thermalFilter V s) (𝓝 M)) {ι : Type*} {l : Filter ι}
    {β R : ι → ℝ} (hβ : ∀ᶠ i in l, β i ≤ criticalCoupling) (hR : Tendsto R l atTop)
    (hs : Tendsto (fun i => (criticalCoupling - β i) * V (R i)) l (𝓝 s)) :
    Tendsto (fun i => couplingMean (coupling (β i)) fun σ => ∏ j, smearAt (R i) 0 (f j).1 σ) l (𝓝 M) := by
  have h1 := tendsto_thermalFilter (V := V) (s := s) hβ hR hs
  have h2 := h.comp h1
  simp only [Function.comp_def, momentAt] at h2
  exact h2

/-! ### The interface -/

/-- **The convergence of all moments of smooth tests with compact support above the critical temperature.** -/
theorem exists_thermalMoments (hin : ThermalInputs Δ E) :
    ∃ (θ : ℝ) (V : ℝ → ℝ) (M : (k : ℕ) → ℝ → (Fin k → CTest) → ℝ), ThermalMoments θ V M := by
  obtain ⟨b, φ, D, c, C, h⟩ := exists_bondRule hin
  obtain ⟨θ, hθ, hratio⟩ := h.exists_unit_power hin
  have hVtop := h.tendsto_unit hin
  have hc := h.low
  have hC := h.high
  have key : ∀ (k : ℕ) (s : ℝ) (f : Fin k → CTest), ∃ M : ℝ, 0 ≤ s → ∀ g : Space ≃ₗᵢ[ℝ] Space,
      Tendsto (fun q : ℝ × ℝ => momentAt (coupling q.1) (turnTests g f) q.2) (thermalFilter (bondUnit D) s) (𝓝 M) := by
    intro k s f
    by_cases hs : 0 ≤ s
    · obtain ⟨M, hM⟩ := h.exists_moment_limit hin hs f
      exact ⟨M, fun _ => hM⟩
    · exact ⟨0, fun h0 => absurd h0 hs⟩
  choose M hM using key
  have hM1 : ∀ (k : ℕ) (s : ℝ) (f : Fin k → CTest), 0 ≤ s →
      Tendsto (fun q : ℝ × ℝ => momentAt (coupling q.1) f q.2) (thermalFilter (bondUnit D) s) (𝓝 (M k s f)) :=
    fun k s f hs => by
      have h1 := hM k s f hs (LinearIsometryEquiv.refl ℝ Space)
      rwa [tests_turn_back (LinearIsometryEquiv.refl ℝ Space) f] at h1
  refine ⟨θ, bondUnit D, M,
    { exponent_pos := hθ
      weight_atTop := hVtop
      weight_ratio := fun a ha => ?_
      weight_compare := ⟨1 / C, 1 / c, by positivity, by positivity, ?_⟩
      convergence := fun ι l β R s hs hβ hR hst k f => ?_
      euclidean := fun s hs g k f => ?_ }⟩
  · refine (hratio (l := (atTop : Filter ℝ)) (R := fun R => R) (ρ := fun R => a * R) ha tendsto_id ?_).1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [mul_div_assoc, div_self hR.ne', mul_one]
  · filter_upwards [h.unit_compare] with R hR
    constructor
    · rw [one_div, inv_mul_le_iff₀ hC]
      exact hR.2.2
    · rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
      exact hR.2.1
  · exact tendsto_moment_along (hM1 k s f hs) hβ hR hst
  · haveI := thermalFilter_neBot hVtop hs
    have h2 := hM k s (fun j => pullCTest (AffineIsometryEquiv.vaddConst ℝ (g 0)) (f j)) hs g.linearIsometryEquiv.symm
    rw [← tests_rigid g f] at h2
    have h3 := tendsto_nhds_unique (hM1 k s _ hs) h2
    have h4 := tendsto_nhds_unique (hM1 k s _ hs) (tendsto_moment_move hin hVtop hs f (g 0) (hM1 k s f hs))
    rw [h3, h4]

end IsingMag
