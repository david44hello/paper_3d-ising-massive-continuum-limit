-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.BondRule
public import IsingMag.Units.Analysis

/-!
# The scaling of the prediction of a bond

`D(ρ) / D(r)` tends to a power of `a` if `r → ∞` and `ρ / r → a`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E : ℝ}

theorem rename_pull_refl (P : TestPoly) : MvPolynomial.rename
    (pullCTest (LinearIsometryEquiv.refl ℝ Space).toAffineIsometryEquiv) P = P := by
  have h : pullCTest (LinearIsometryEquiv.refl ℝ Space).toAffineIsometryEquiv = id :=
    funext RingData.pullCTest_refl
  rw [h, MvPolynomial.rename_id_apply]

theorem scaled_zero (r : ℝ) : scaled r (0 : Site) = 0 := by
  ext j
  simp [scaled]

/-- Polynomials at two comparable scales have a joint limit. -/
theorem tendsto_two_scales (hin : CriticalInputs Δ) {ι : Type*} {l : Filter ι} {R ρ ρ' : ι → ℝ} {a a' : ℝ}
    (hR : Tendsto R l atTop) (ha : 0 < a) (ha' : 0 < a') (hρ : Tendsto (fun i => ρ i / R i) l (𝓝 a))
    (hρ' : Tendsto (fun i => ρ' i / R i) l (𝓝 a')) (P Q : TestPoly) :
    Tendsto (fun i => critMean fun σ => polyAt (ρ i) 0 P σ * polyAt (ρ' i) 0 Q σ) l
      (𝓝 (limitMean (MvPolynomial.rename (moveTest Δ a 0) P * MvPolynomial.rename (moveTest Δ a' 0) Q))) := by
  have h := criticalLimit_critical hin hR
  have hS := h.toScaledFamily
  have hz : Tendsto (fun i => scaled (R i) (0 : Site)) l (𝓝 0) := by
    simp only [scaled_zero]
    exact tendsto_const_nhds
  have h1 := hS.near_polyAt_move hin ha hρ (x := fun _ => 0) hz P
  have h2 := hS.near_polyAt_move hin ha' hρ' (x := fun _ => 0) hz Q
  have hpos : ∀ {ρ : ι → ℝ} {a : ℝ}, 0 < a → Tendsto (fun i => ρ i / R i) l (𝓝 a) → ∀ᶠ i in l, 0 < ρ i := by
    intro ρ a ha hρ
    filter_upwards [hρ.eventually_const_lt ha, hR.eventually_gt_atTop 0] with i hi hi'
    exact (div_pos_iff_of_pos_right hi').mp hi
  have hl1 : ∀ᶠ i in l, IsLocal (polyAt (ρ i) 0 P) := by
    filter_upwards [hpos ha hρ] with i hi using isLocal_polyAt hi 0 P
  have hl2 : ∀ᶠ i in l, IsLocal (polyAt (ρ' i) 0 Q) := by
    filter_upwards [hpos ha' hρ'] with i hi using isLocal_polyAt hi 0 Q
  have h3 := h.tendsto_polyAt hin (MvPolynomial.rename (moveTest Δ a 0) P * MvPolynomial.rename (moveTest Δ a' 0) Q)
  simp only [polyAt_mul] at h3
  exact (h1.mul h2 (hS.tame_polyAt hin _) (hS.tame_polyAt hin _)).tendsto_mean
    (by filter_upwards [hl1, hl2] with i hi hi' using hi.mul' hi')
    (by filter_upwards [hS.isLocal_polyAt (MvPolynomial.rename (moveTest Δ a 0) P),
          hS.isLocal_polyAt (MvPolynomial.rename (moveTest Δ a' 0) Q)] with i hi hi' using hi.mul' hi') h3

section Ratio

variable {b c C : ℝ} {φ : CTest} {D : ℝ → ℝ}

/-- The pairs `(ρ / r, r)` with `ρ / r → a` and `r → ∞`. -/
def ratioFilter (a : ℝ) : Filter (ℝ × ℝ) := 𝓝 a ×ˢ atTop

instance (a : ℝ) : (ratioFilter a).NeBot := by unfold ratioFilter; infer_instance

theorem tendsto_ratio_snd (a : ℝ) : Tendsto (fun p : ℝ × ℝ => p.2) (ratioFilter a) atTop := tendsto_snd

theorem tendsto_ratio_fst (a : ℝ) : Tendsto (fun p : ℝ × ℝ => p.1) (ratioFilter a) (𝓝 a) := tendsto_fst

theorem tendsto_ratio_mul (a : ℝ) : Tendsto (fun p : ℝ × ℝ => p.1 * p.2 / p.2) (ratioFilter a) (𝓝 a) := by
  refine (tendsto_ratio_fst a).congr' ?_
  filter_upwards [(tendsto_ratio_snd a).eventually_gt_atTop 0] with p hp
  rw [mul_div_assoc, div_self hp.ne', mul_one]

theorem tendsto_ratio_prod {a : ℝ} (ha : 0 < a) : Tendsto (fun p : ℝ × ℝ => p.1 * p.2) (ratioFilter a) atTop :=
  (tendsto_ratio_fst a).pos_mul_atTop ha (tendsto_ratio_snd a)

/-- The ratio of `D` at the scale `ρ ~ a r` and at a smaller scale `e r` converges. -/
theorem BondRule.exists_ratio_limit (h : BondRule b φ D c C) (hin : ThermalInputs Δ E) {e a : ℝ} (he : 0 < e) (hea : e < a) :
    ∃ L : ℝ, Tendsto (fun p : ℝ × ℝ => D (p.1 * p.2) / D (e * p.2)) (ratioFilter a) (𝓝 L) := by
  have ha : 0 < a := he.trans hea
  obtain ⟨L, hL⟩ := exists_common_limit (Z := Unit) (l := ratioFilter a)
    (a := fun _ (p : ℝ × ℝ) => D (p.1 * p.2) / D (e * p.2)) (fun ε hε => by
      set CF := |limitMean (squarePoly φ * squarePoly φ)| + 2 with hCF
      have hCF0 : 0 < CF := by positivity
      obtain ⟨P, -, -, hP⟩ := h.rule (ε / 2 / CF) (by positivity)
      have hP1 := hP (LinearIsometryEquiv.refl ℝ Space)
      rw [rename_pull_refl] at hP1
      refine ⟨limitMean (MvPolynomial.rename (moveTest Δ e 0) P * MvPolynomial.rename (moveTest Δ a 0) (squarePoly φ)),
        fun _ => ?_⟩
      have hsnd := tendsto_ratio_snd a
      have her : Tendsto (fun p : ℝ × ℝ => e * p.2) (ratioFilter a) atTop := hsnd.const_mul_atTop he
      have hprod := tendsto_ratio_prod ha
      have he' : Tendsto (fun p : ℝ × ℝ => e * p.2 / p.2) (ratioFilter a) (𝓝 e) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hsnd.eventually_gt_atTop 0] with p hp
        rw [mul_div_assoc, div_self hp.ne', mul_one]
      have hlim := tendsto_two_scales hin.critical hsnd he ha he' (tendsto_ratio_mul a) P (squarePoly φ)
      filter_upwards [her.eventually hP1, her.eventually h.pos, (Metric.tendsto_nhds.mp hlim) (ε / 2) (by positivity),
        (criticalLimit_critical hin.critical hprod).eventually_norm_le hin.critical (squarePoly φ),
        hprod.eventually_gt_atTop 0, (tendsto_ratio_fst a).eventually (lt_mem_nhds hea), hsnd.eventually_gt_atTop 0]
        with p h1 h2 h3 h4 h5 h6 h7
      have hdep : DependsOn (polyAt (p.1 * p.2) 0 (squarePoly φ)) {y | e * p.2 ≤ ‖scaled 1 (y - 0)‖} :=
        fun σ τ hs => dependsOn_squarePoly h5 h.shell fun y hy => hs y ((mul_le_mul_of_nonneg_right h6.le h7.le).trans hy)
      have h8 := h1 0 (axisPoint 1) adjacent_zero_axisPoint _ (isLocal_polyAt h5 0 (squarePoly φ)) hdep
      rw [h.square _ h5] at h8
      rw [Real.dist_eq] at h3
      set M := critMean fun σ => polyAt (e * p.2) 0 P σ * polyAt (p.1 * p.2) 0 (squarePoly φ) σ with hM
      have h9 : |D (p.1 * p.2) / D (e * p.2) - M| ≤ ε / 2 := by
        have e1 : D (p.1 * p.2) / D (e * p.2) - M = (D (p.1 * p.2) - D (e * p.2) * M) / D (e * p.2) := by
          rw [sub_div, mul_div_cancel_left₀ _ h2.ne']
        rw [e1, abs_div, abs_of_pos h2, div_le_iff₀ h2]
        refine h8.trans ?_
        calc _ ≤ ε / 2 / CF * D (e * p.2) * CF := by gcongr
          _ = ε / 2 * D (e * p.2) := by field_simp
      calc _ = |(D (p.1 * p.2) / D (e * p.2) - M) + (M - limitMean (MvPolynomial.rename (moveTest Δ e 0) P
              * MvPolynomial.rename (moveTest Δ a 0) (squarePoly φ)))| := by ring_nf
        _ ≤ ε / 2 + ε / 2 := (abs_add_le _ _).trans (add_le_add h9 h3.le)
        _ = ε := by ring)
  exact ⟨L, hL ()⟩

/-- The ratio of `D` at comparable scales is bounded below. -/
theorem BondRule.eventually_ratio_ge (h : BondRule b φ D c C) (hin : ThermalInputs Δ E) {e a : ℝ} (he : 0 < e)
    (hea : e < a) : ∃ m : ℝ, 0 < m ∧ ∀ᶠ p in ratioFilter a, m ≤ D (p.1 * p.2) / D (e * p.2) := by
  obtain ⟨δ₀, t₁, R₁, C₁, hrb⟩ := exists_responseBounds hin
  have ha : 0 < a := he.trans hea
  have hC₁ := hrb.one_le
  have hc := h.low
  have hC := h.high
  have hE := hin.bond.one_lt
  have hsnd := tendsto_ratio_snd a
  have her : Tendsto (fun p : ℝ × ℝ => e * p.2) (ratioFilter a) atTop := hsnd.const_mul_atTop he
  have hprod := tendsto_ratio_prod ha
  set q := (2 * a / e) ^ (E + 1 / 100) with hq
  have hq0 : 0 < q := by positivity
  refine ⟨c / (C * (C₁ * q)), by positivity, ?_⟩
  filter_upwards [her.eventually h.pos, her.eventually h.compare, hprod.eventually h.compare,
    her.eventually_ge_atTop 1, hsnd.eventually_gt_atTop 0, (tendsto_ratio_fst a).eventually (lt_mem_nhds hea),
    (tendsto_ratio_fst a).eventually (gt_mem_nhds (show a < 2 * a by linarith))] with p h1 h2 h3 h4 h5 h6 h7
  have hle : e * p.2 ≤ p.1 * p.2 := mul_le_mul_of_nonneg_right h6.le h5.le
  have h8 := (critNorm_ratio hrb hin.bond h4 hle).1
  have h9 : (p.1 * p.2 / (e * p.2)) ^ (E + 1 / 100) ≤ q := by
    refine Real.rpow_le_rpow (div_nonneg (by linarith) (by linarith)) ?_ (by linarith)
    rw [mul_div_mul_right _ _ h5.ne']
    gcongr
  have hn := (critNorm_pos hrb (p.1 * p.2)).le
  rw [le_div_iff₀ h1, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc c * D (e * p.2) ≤ c * (C * critNorm (e * p.2)) := by gcongr; exact h2.2
    _ ≤ c * (C * (C₁ * q * critNorm (p.1 * p.2))) := by
        gcongr
        exact h8.trans (by gcongr)
    _ = c * critNorm (p.1 * p.2) * (C * (C₁ * q)) := by ring
    _ ≤ D (p.1 * p.2) * (C * (C₁ * q)) := by gcongr; exact h3.1

theorem BondRule.exists_limit (h : BondRule b φ D c C) (hin : ThermalInputs Δ E) {a : ℝ} (ha : 0 < a) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun p : ℝ × ℝ => D (p.1 * p.2) / D p.2) (ratioFilter a) (𝓝 L) := by
  have hm : 0 < min a 1 := lt_min ha one_pos
  have he : 0 < min a 1 / 2 := by positivity
  have hea : min a 1 / 2 < a := (half_lt_self hm).trans_le (min_le_left _ _)
  have he1 : min a 1 / 2 < 1 := (half_lt_self hm).trans_le (min_le_right _ _)
  obtain ⟨L, hL⟩ := h.exists_ratio_limit hin he hea
  obtain ⟨L', hL'⟩ := h.exists_ratio_limit hin he he1
  obtain ⟨m, hm0, hm1⟩ := h.eventually_ratio_ge hin he hea
  obtain ⟨m', hm0', hm1'⟩ := h.eventually_ratio_ge hin he he1
  have hLpos : 0 < L := hm0.trans_le (ge_of_tendsto hL hm1)
  have hLpos' : 0 < L' := hm0'.trans_le (ge_of_tendsto hL' hm1')
  have hmap : Tendsto (fun p : ℝ × ℝ => ((1 : ℝ), p.2)) (ratioFilter a) (ratioFilter 1) :=
    tendsto_const_nhds.prodMk (tendsto_ratio_snd a)
  have h1 := hL'.comp hmap
  refine ⟨L / L', by positivity, (hL.div h1 hLpos'.ne').congr' ?_⟩
  filter_upwards [((tendsto_ratio_snd a).const_mul_atTop he).eventually h.pos] with p hp
  change D (p.1 * p.2) / D (min a 1 / 2 * p.2) / (D (1 * p.2) / D (min a 1 / 2 * p.2)) = _
  rw [one_mul, div_div_div_cancel_right₀ hp.ne']

/-- **The scaling of the prediction of a bond.** -/
theorem BondRule.exists_power (h : BondRule b φ D c C) (hin : ThermalInputs Δ E) :
    ∃ θ : ℝ, -(E + 1 / 100) ≤ θ ∧ θ ≤ -E + 1 / 100 ∧
      ∀ a, 0 < a → Tendsto (fun p : ℝ × ℝ => D (p.1 * p.2) / D p.2) (ratioFilter a) (𝓝 (a ^ θ)) := by
  obtain ⟨δ₀, t₁, R₁, C₁, hrb⟩ := exists_responseBounds hin
  have hC₁ := hrb.one_le
  have hc := h.low
  have hC := h.high
  have key : ∀ a : ℝ, ∃ L : ℝ, 0 < a → 0 < L ∧
      Tendsto (fun p : ℝ × ℝ => D (p.1 * p.2) / D p.2) (ratioFilter a) (𝓝 L) := fun a => by
    by_cases ha : 0 < a
    · obtain ⟨L, h1, h2⟩ := h.exists_limit hin ha
      exact ⟨L, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h0 => absurd h0 ha⟩
  choose ϕ hϕ using key
  have hline : ∀ a, 0 < a → Tendsto (fun r : ℝ => D (a * r) / D r) atTop (𝓝 (ϕ a)) := fun a ha =>
    (hϕ a ha).2.comp (tendsto_const_nhds.prodMk tendsto_id : Tendsto (fun r : ℝ => (a, r)) atTop (ratioFilter a))
  have hmul : ∀ a a', 0 < a → 0 < a' → ϕ (a * a') = ϕ a * ϕ a' := by
    intro a a' ha ha'
    have ht : Tendsto (fun r : ℝ => a' * r) atTop atTop := tendsto_id.const_mul_atTop ha'
    refine tendsto_nhds_unique (hline _ (mul_pos ha ha')) ((((hline a ha).comp ht).mul (hline a' ha')).congr' ?_)
    filter_upwards [ht.eventually h.pos] with r hr
    simp only [Function.comp_apply]
    rw [div_mul_div_cancel₀ hr.ne', mul_assoc]
  obtain ⟨θ, h1, h2, h3⟩ := exists_rpow_of_mul (φ := ϕ) (c := c / (C * C₁)) (C := 64 * C₁ * C / c)
    (p := -(E + 1 / 100)) (q := -E + 1 / 100) (fun a ha => (hϕ a ha).1) hmul (by positivity) (fun a ha => by
      have ha0 : 0 < a := by linarith
      refine ge_of_tendsto (hline a ha0) ?_
      have ht : Tendsto (fun r : ℝ => a * r) atTop atTop := tendsto_id.const_mul_atTop ha0
      filter_upwards [h.compare, ht.eventually h.compare, h.pos, eventually_ge_atTop 1] with r g1 g2 g3 g4
      have hr0 : 0 < r := by linarith
      have g5 := (critNorm_ratio hrb hin.bond g4 (le_mul_of_one_le_left hr0.le ha)).1
      rw [mul_div_assoc, div_self hr0.ne', mul_one] at g5
      rw [le_div_iff₀ g3, Real.rpow_neg ha0.le]
      have hp : 0 < a ^ (E + 1 / 100) := Real.rpow_pos_of_pos ha0 _
      calc c / (C * C₁) * (a ^ (E + 1 / 100))⁻¹ * D r
          ≤ c / (C * C₁) * (a ^ (E + 1 / 100))⁻¹ * (C * (C₁ * a ^ (E + 1 / 100) * critNorm (a * r))) := by
            gcongr
            exact g1.2.trans (by gcongr)
        _ = c * critNorm (a * r) := by field_simp
        _ ≤ _ := g2.1) (fun a ha => by
      have ha0 : 0 < a := by linarith
      refine le_of_tendsto (hline a ha0) ?_
      have ht : Tendsto (fun r : ℝ => a * r) atTop atTop := tendsto_id.const_mul_atTop ha0
      filter_upwards [h.compare, ht.eventually h.compare, h.pos, eventually_ge_atTop 1] with r g1 g2 g3 g4
      have hr0 : 0 < r := by linarith
      have g5 := (critNorm_ratio hrb hin.bond g4 (le_mul_of_one_le_left hr0.le ha)).2
      rw [mul_div_assoc, div_self hr0.ne', mul_one] at g5
      rw [div_le_iff₀ g3]
      have hp : 0 < a ^ (-E + 1 / 100) := Real.rpow_pos_of_pos ha0 _
      calc D (a * r) ≤ C * (64 * C₁ * a ^ (-E + 1 / 100) * critNorm r) := g2.2.trans (by gcongr)
        _ = 64 * C₁ * C / c * a ^ (-E + 1 / 100) * (c * critNorm r) := by field_simp
        _ ≤ _ := by gcongr; exact g1.1)
  exact ⟨θ, h1, h2, fun a ha => by rw [← h3 a ha]; exact (hϕ a ha).2⟩

/-- The unit of a sum of bonds. -/
noncomputable def bondUnit (D : ℝ → ℝ) (r : ℝ) : ℝ := r ^ 3 * D r

theorem BondRule.exists_unit_power (h : BondRule b φ D c C) (hin : ThermalInputs Δ E) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {ι : Type*} {l : Filter ι} {R ρ : ι → ℝ} {a : ℝ}, 0 < a → Tendsto R l atTop →
      Tendsto (fun i => ρ i / R i) l (𝓝 a) →
        Tendsto (fun i => bondUnit D (ρ i) / bondUnit D (R i)) l (𝓝 (a ^ θ)) ∧
        Tendsto (fun i => D (ρ i) / D (R i)) l (𝓝 (a ^ (θ - 3))) := by
  obtain ⟨θ, h1, -, h3⟩ := h.exists_power hin
  have hE := hin.bond.lt
  refine ⟨3 + θ, by linarith, fun {ι l R ρ a} ha hR hρ => ?_⟩
  have h4 : Tendsto (fun i => D (ρ i) / D (R i)) l (𝓝 (a ^ θ)) := by
    refine ((h3 a ha).comp (hρ.prodMk hR : Tendsto (fun i => (ρ i / R i, R i)) l (ratioFilter a))).congr' ?_
    filter_upwards [hR.eventually_gt_atTop 0] with i hi
    simp only [Function.comp_apply]
    rw [div_mul_cancel₀ _ hi.ne']
  refine ⟨?_, by rwa [add_sub_cancel_left]⟩
  rw [Real.rpow_add ha]
  have h5 : (a : ℝ) ^ (3 : ℝ) = a ^ 3 := by exact_mod_cast Real.rpow_natCast a 3
  rw [h5]
  refine ((hρ.pow 3).mul h4).congr fun i => ?_
  rw [bondUnit, bondUnit, div_pow, div_mul_div_comm]

theorem BondRule.unit_compare (h : BondRule b φ D c C) : ∀ᶠ r in atTop, 0 < bondUnit D r ∧
    c * critWeight r ≤ bondUnit D r ∧ bondUnit D r ≤ C * critWeight r := by
  filter_upwards [h.compare, h.pos, eventually_gt_atTop 0] with r h1 h2 hr
  have hr3 : 0 < r ^ 3 := by positivity
  refine ⟨mul_pos hr3 h2, ?_, ?_⟩
  · calc c * critWeight r = r ^ 3 * (c * critNorm r) := by rw [critWeight]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1.1 hr3.le
  · calc bondUnit D r ≤ r ^ 3 * (C * critNorm r) := mul_le_mul_of_nonneg_left h1.2 hr3.le
      _ = _ := by rw [critWeight]; ring

theorem BondRule.tendsto_unit (h : BondRule b φ D c C) (hin : ThermalInputs Δ E) :
    Tendsto (bondUnit D) atTop atTop := by
  obtain ⟨δ₀, t₁, R₁, C₁, hrb⟩ := exists_responseBounds hin
  obtain ⟨G, hG, hgrow⟩ := critWeight_growth hin.bond hrb
  have hc := h.low
  have hw := critWeight_pos hrb one_pos
  have h1 : Tendsto (fun r : ℝ => c * (critWeight 1 / G) * r ^ (28 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [h.unit_compare, eventually_ge_atTop 1] with r h2 hr
  have hr0 : 0 < r := by linarith
  refine le_trans ?_ h2.2.1
  have h3 := (hgrow 1 r le_rfl hr).1
  have hp : 0 < r ^ (28 / 100 : ℝ) := Real.rpow_pos_of_pos hr0 _
  rw [one_div, Real.inv_rpow hr0.le] at h3
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  calc critWeight 1 * r ^ (28 / 100 : ℝ) ≤ G * (r ^ (28 / 100 : ℝ))⁻¹ * critWeight r * r ^ (28 / 100 : ℝ) := by gcongr
    _ = critWeight r * G := by field_simp

end Ratio

end IsingMag
