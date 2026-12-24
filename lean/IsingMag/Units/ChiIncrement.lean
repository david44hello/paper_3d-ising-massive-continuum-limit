-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.PairResponse
public import IsingMag.Thermal.PredictionBounds

/-!
# The growth of the susceptibility

* `unit71_chi_slope`: for every `κ < pairResponse β e₁` the susceptibility grows from `β` to `β + t` by at least
  `κ t`, for all small `t > 0`.  Only the bonds in one direction are used, and only finitely many of them.
* `unit71_chi_increment`: if `κ ≤ pairResponse β e₁` on an interval, the susceptibility grows by at least `κ`
  times the length of the interval.
* `unit71_bounded_of_increment`: a function with increments at least `c (t - s) y(s) ^ (1 + q)` is bounded at the
  left end of its interval.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {β : ℝ}

/-- The indicator of the bonds `u`, `u + e₁` with `u ∈ U`, in both orders. -/
noncomputable def lineBonds (U : Finset Site) (u v : Site) : ℝ :=
  (if v = u + axisPoint 1 ∧ u ∈ U then 1 else 0) + if u = v + axisPoint 1 ∧ v ∈ U then 1 else 0

theorem unit71_axis_ne : axisPoint 1 + axisPoint 1 ≠ 0 := fun h => by
  have := congrFun h 0
  simp [axisPoint] at this

theorem unit71_lineBonds_bounds (U : Finset Site) (u v : Site) :
    0 ≤ lineBonds U u v ∧ lineBonds U u v ≤ 1 := by
  rw [lineBonds]
  by_cases h1 : v = u + axisPoint 1 ∧ u ∈ U
  · by_cases h2 : u = v + axisPoint 1 ∧ v ∈ U
    · exfalso
      have h3 := h2.1
      rw [h1.1, add_assoc] at h3
      exact unit71_axis_ne (left_eq_add.mp h3)
    · rw [if_pos h1, if_neg h2]; norm_num
  · by_cases h2 : u = v + axisPoint 1 ∧ v ∈ U
    · rw [if_neg h1, if_pos h2]; norm_num
    · rw [if_neg h1, if_neg h2]; norm_num

theorem unit71_lineBonds_symm (U : Finset Site) (u v : Site) : lineBonds U u v = lineBonds U v u :=
  add_comm _ _

theorem unit71_lineBonds_zero (U : Finset Site) {u v : Site} (h : ¬ Adjacent u v) : lineBonds U u v = 0 := by
  have h1 : ¬ (v = u + axisPoint 1 ∧ u ∈ U) := fun h' => h (h'.1 ▸ adjacent_add_axisPoint u)
  have h2 : ¬ (u = v + axisPoint 1 ∧ v ∈ U) := fun h' => by
    refine h ?_
    have h3 := adjacent_add_axisPoint v
    rw [← h'.1] at h3
    rw [Adjacent] at h3 ⊢
    rw [← h3]
    exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
  rw [lineBonds, if_neg h1, if_neg h2, add_zero]

/-- The energy of the bonds. -/
theorem unit71_lineBonds_energy {U Λ : Finset Site} (hU : U ⊆ Λ) (hU' : ∀ u ∈ U, u + axisPoint 1 ∈ Λ)
    (δ : ℝ) (σ : Site → Bool) :
    pairEnergy Λ (fun u v => -δ * lineBonds U u v) σ = -δ * ∑ u ∈ U, bondSpin u (u + axisPoint 1) σ := by
  classical
  have h1 : ∑ u ∈ Λ, ∑ v ∈ Λ, (if v = u + axisPoint 1 ∧ u ∈ U then (1 : ℝ) else 0) * bondSpin u v σ
      = ∑ u ∈ U, bondSpin u (u + axisPoint 1) σ := by
    rw [← Finset.sum_subset hU fun u _ hu => Finset.sum_eq_zero fun v _ => by
      rw [if_neg fun h => hu h.2, zero_mul]]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_eq_single (u + axisPoint 1) (fun v _ hv => by rw [if_neg fun h => hv h.1, zero_mul])
      fun h => (h (hU' u hu)).elim, if_pos ⟨rfl, hu⟩, one_mul]
  have h2 : ∑ u ∈ Λ, ∑ v ∈ Λ, (if u = v + axisPoint 1 ∧ v ∈ U then (1 : ℝ) else 0) * bondSpin u v σ
      = ∑ u ∈ U, bondSpin u (u + axisPoint 1) σ := by
    rw [Finset.sum_comm, ← h1]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      rw [unit71_pair_comm v u]
  have h3 : ∀ u v, -δ * lineBonds U u v * bondSpin u v σ
      = -δ * ((if v = u + axisPoint 1 ∧ u ∈ U then (1 : ℝ) else 0) * bondSpin u v σ)
        + -δ * ((if u = v + axisPoint 1 ∧ v ∈ U then (1 : ℝ) else 0) * bondSpin u v σ) := fun u v => by
    rw [lineBonds]; ring
  rw [pairEnergy]
  simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1, h2]
  ring

/-- The response of a bond is attained by finitely many sites and bonds. -/
theorem unit71_exists_finite_response (hβ : 0 ≤ β) (hs : Summable (thermalPair β)) {κ : ℝ}
    (hκ : κ < pairResponse β (axisPoint 1)) : ∃ T U : Finset Site,
      κ < ∑ x ∈ T, ∑ u ∈ U, pairCovariance β (bondSpin 0 x) (u, u + axisPoint 1) := by
  classical
  have hsum := unit71_summable_cov hβ hs 0 (axisPoint 1)
  obtain ⟨A, hA⟩ := ((hsum.hasSum).eventually (lt_mem_nhds hκ)).exists
  let f : Site × Site → Site × Site := fun p => (p.2 - p.1, -p.1)
  have hf : Function.Injective f := fun p q h => by
    have h1 : p.2 - p.1 = q.2 - q.1 := congrArg Prod.fst h
    have h2 : -p.1 = -q.1 := congrArg Prod.snd h
    have h3 := neg_injective h2
    rw [h3] at h1
    exact Prod.ext h3 (sub_left_injective h1)
  have hval : ∀ p : Site × Site, pairCovariance β (bondSpin 0 (axisPoint 1)) p
      = pairCovariance β (bondSpin 0 (f p).1) ((f p).2, (f p).2 + axisPoint 1) := fun p => by
    have h1 := unit71_pairCovariance_translate hβ (-p.1) 0 (axisPoint 1) p.1 p.2
    rw [zero_add, add_neg_cancel, ← sub_eq_add_neg p.2] at h1
    rw [show p = (p.1, p.2) from rfl, ← h1, unit71_pairCovariance_eq hβ, unit71_pairCovariance_eq hβ]
    simp only [f]
    rw [add_comm (axisPoint 1) (-p.1), mul_comm (thermalPair β _)]
    congr 1
    congr 1
    funext σ
    ring
  refine ⟨(A.image f).image Prod.fst, (A.image f).image Prod.snd, hA.trans_le ?_⟩
  rw [← Finset.sum_product']
  calc ∑ p ∈ A, pairCovariance β (bondSpin 0 (axisPoint 1)) p
      = ∑ q ∈ A.image f, pairCovariance β (bondSpin 0 q.1) (q.2, q.2 + axisPoint 1) := by
        rw [Finset.sum_image fun p _ q _ h => hf h]
        exact Finset.sum_congr rfl fun p _ => hval p
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun q hq => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hq⟩)
        fun q _ _ => unit71_pairCovariance_nonneg hβ 0 q.1 _

/-- **The susceptibility grows at least with the response of a bond.** -/
theorem unit71_chi_slope (hβ : 0 ≤ β) (hβc : β < criticalCoupling)
    (hfin : ∀ b, 0 ≤ b → b < criticalCoupling → Summable (thermalPair b)) {κ : ℝ}
    (hκ : κ < pairResponse β (axisPoint 1)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), β + t < criticalCoupling ∧ κ * t ≤ thermalChi (β + t) - thermalChi β := by
  classical
  have hs := hfin β hβ hβc
  obtain ⟨κ', hκκ', hκ'⟩ := exists_between hκ
  obtain ⟨T, U, hTU⟩ := unit71_exists_finite_response hβ hs hκ'
  set δ := (criticalCoupling - β) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set Λ := U ∪ U.image (fun u => u + axisPoint 1) with hΛ
  have hUΛ : U ⊆ Λ := Finset.subset_union_left
  have hUΛ' : ∀ u ∈ U, u + axisPoint 1 ∈ Λ := fun u hu =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)
  let w : Site → Site → ℝ := fun u v => -δ * lineBonds U u v
  have hw : ∀ u v, ¬(u ∈ Λ ∧ v ∈ Λ) → w u v = 0 := fun u v h => by
    have h1 : ¬ (v = u + axisPoint 1 ∧ u ∈ U) := fun h' => h ⟨hUΛ h'.2, h'.1 ▸ hUΛ' u h'.2⟩
    have h2 : ¬ (u = v + axisPoint 1 ∧ v ∈ U) := fun h' => h ⟨h'.1 ▸ hUΛ' v h'.2, hUΛ h'.2⟩
    simp only [w, lineBonds, if_neg h1, if_neg h2, add_zero, mul_zero]
  have hle : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ u v, 0 ≤ coupling β u v - θ * w u v ∧
      coupling β u v - θ * w u v ≤ coupling (β + θ * δ) u v := fun θ hθ u v => by
    obtain ⟨h1, h2⟩ := unit71_lineBonds_bounds U u v
    have h3 : 0 ≤ θ * δ := mul_nonneg hθ.1 hδ0.le
    by_cases huv : Adjacent u v
    · simp only [w, coupling, if_pos huv]
      constructor <;> nlinarith
    · simp only [w, coupling, if_neg huv, unit71_lineBonds_zero U huv]
      constructor <;> linarith
  have hJ : ∀ θ ∈ Icc (0 : ℝ) 1, IsCoupling 0 criticalCoupling fun u v => coupling β u v - θ * w u v :=
    fun θ hθ =>
      { symm := fun u v => by simp only [w, coupling_comm β u v, unit71_lineBonds_symm U u v]
        zero := fun u v huv => by simp only [w, coupling, if_neg huv, unit71_lineBonds_zero U huv]; ring
        mem := fun u v huv => by
          obtain ⟨h1, h2⟩ := hle θ hθ u v
          refine ⟨h1, h2.trans ?_⟩
          rw [coupling, if_pos huv]
          have h3 : θ * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hθ.2 hδ0.le
          have h4 : criticalCoupling = β + 2 * δ := by rw [hδ]; ring
          linarith }
  -- the derivative at the coupling `β` in the direction of the finitely many bonds
  let f : ℝ → ℝ := fun s => ∑ x ∈ T, couplingMean (fun u v => coupling β u v - s * w u v) (bondSpin 0 x)
  have h00 : (fun u v => coupling β u v - (0 : ℝ) * w u v) = coupling β := by
    funext u v; ring
  have hder : HasDerivWithinAt f
      (δ * ∑ x ∈ T, ∑ u ∈ U, pairCovariance β (bondSpin 0 x) (u, u + axisPoint 1)) (Icc 0 1) 0 := by
    rw [Finset.mul_sum]
    refine HasDerivWithinAt.fun_sum fun x _ => ?_
    have h1 := hasDerivWithinAt_couplingMean hw hJ (isLocal_bondSpin 0 x) (left_mem_Icc.mpr zero_le_one)
    rw [h00] at h1
    refine h1.congr_deriv ?_
    have e1 : pairEnergy Λ w = fun σ => -δ * ∑ u ∈ U, bondSpin u (u + axisPoint 1) σ :=
      funext fun σ => unit71_lineBonds_energy hUΛ hUΛ' δ σ
    have e2 : (fun σ => bondSpin 0 x σ * pairEnergy Λ w σ)
        = fun σ => -δ * ∑ u ∈ U, bondSpin 0 x σ * bondSpin u (u + axisPoint 1) σ := by
      funext σ
      have e3 : pairEnergy Λ w σ = -δ * ∑ u ∈ U, bondSpin u (u + axisPoint 1) σ :=
        unit71_lineBonds_energy hUΛ hUΛ' δ σ
      rw [e3, ← Finset.mul_sum]
      ring
    rw [e2, e1, couplingMean_const_mul, couplingMean_const_mul,
      couplingMean_sum _ _ _ fun u _ => unit71_isLocal_four 0 x u _,
      couplingMean_sum _ _ _ fun u _ => isLocal_bondSpin u _, Finset.mul_sum U]
    simp only [pairCovariance, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  -- the slopes are eventually larger than `δ κ`
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hder).eventually
    (lt_mem_nhds (show δ * κ < _ from mul_lt_mul_of_pos_left (hκκ'.trans hTU) hδ0))
  have hset : 𝓝[Icc (0 : ℝ) 1 \ {0}] 0 = 𝓝[>] 0 := by
    have h1 : Icc (0 : ℝ) 1 \ {0} = Ioc 0 1 := Icc_diff_left
    rw [h1]
    exact nhdsWithin_Ioc_eq_nhdsGT zero_lt_one
  rw [hset] at hslope
  have hscale : Tendsto (fun t : ℝ => t / δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 : Tendsto (fun t : ℝ => t / δ) (𝓝 0) (𝓝 (0 / δ)) := tendsto_id.div_const δ
      rw [zero_div] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_pos ht hδ0
  filter_upwards [hscale.eventually hslope, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ0)] with t ht ht0 htδ
  have ht0' : 0 < t := ht0
  have htδ' : t < δ := htδ
  have h4 : criticalCoupling = β + 2 * δ := by rw [hδ]; ring
  have hbt : β + t < criticalCoupling := by linarith
  refine ⟨hbt, ?_⟩
  set θ := t / δ with hθ
  have hθ0 : 0 < θ := div_pos ht0' hδ0
  have hθ1 : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ0.le, (div_le_one hδ0).mpr htδ'.le⟩
  have hθδ : θ * δ = t := div_mul_cancel₀ t hδ0.ne'
  have h5 : κ * t ≤ f θ - f 0 := by
    have h6 : δ * κ < (f θ - f 0) / θ := by
      have h7 := ht
      rwa [slope_def_field, sub_zero] at h7
    rw [lt_div_iff₀ hθ0] at h6
    calc κ * t = δ * κ * θ := by rw [← hθδ]; ring
      _ ≤ _ := h6.le
  refine h5.trans ?_
  have hs' := hfin (β + t) (by linarith) hbt
  have hmono : ∀ x, thermalPair β x ≤ thermalPair (β + t) x := fun x => by
    have h7 := couplingMean_prod_mono (unit71_isCoupling hβ) (unit71_isCoupling (by linarith : 0 ≤ β + t))
      (gap_coupling_mono (by linarith : β ≤ β + t)) ![0, x]
    rwa [couplingMean_coupling_prod hβ, couplingMean_coupling_prod (by linarith)] at h7
  have hterm : ∀ x, couplingMean (fun u v => coupling β u v - θ * w u v) (bondSpin 0 x)
      ≤ thermalPair (β + t) x := fun x => by
    have h7 := couplingMean_prod_mono (hJ θ hθ1) (unit71_isCoupling (by linarith : 0 ≤ β + t))
      (fun u v => by have h8 := (hle θ hθ1 u v).2; rwa [hθδ] at h8) ![0, x]
    rw [couplingMean_coupling_prod (by linarith)] at h7
    have e : (fun σ : Site → Bool => ∏ i, spin (σ ((![0, x] : Fin 2 → Site) i))) = bondSpin 0 x := by
      funext σ
      rw [Fin.prod_univ_two]
      rfl
    rwa [e] at h7
  have h8 : f 0 = ∑ x ∈ T, thermalPair β x := by
    simp only [f, h00]
    exact Finset.sum_congr rfl fun x _ => by rw [unit71_pair_eq hβ, sub_zero]
  have h9 : f θ ≤ ∑ x ∈ T, thermalPair (β + t) x := Finset.sum_le_sum fun x _ => hterm x
  have h10 := (hs'.sub hs).sum_le_tsum T fun x _ => sub_nonneg.mpr (hmono x)
  rw [hs'.tsum_sub hs, Finset.sum_sub_distrib] at h10
  rw [h8]
  exact (sub_le_sub_right h9 _).trans h10

theorem unit71_pair_mono {b b' : ℝ} (hb : 0 ≤ b) (h : b ≤ b') (x : Site) :
    thermalPair b x ≤ thermalPair b' x := by
  have h7 := couplingMean_prod_mono (unit71_isCoupling hb) (unit71_isCoupling (hb.trans h))
    (gap_coupling_mono h) ![0, x]
  rwa [couplingMean_coupling_prod hb, couplingMean_coupling_prod (hb.trans h)] at h7

theorem unit71_chi_mono (hfin : ∀ b, 0 ≤ b → b < criticalCoupling → Summable (thermalPair b)) {b b' : ℝ}
    (hb : 0 ≤ b) (h : b ≤ b') (hb' : b' < criticalCoupling) : thermalChi b ≤ thermalChi b' :=
  (hfin b hb (h.trans_lt hb')).tsum_le_tsum (unit71_pair_mono hb h) (hfin b' (hb.trans h) hb')

/-- **The growth of the susceptibility over an interval.** -/
theorem unit71_chi_increment (hfin : ∀ b, 0 ≤ b → b < criticalCoupling → Summable (thermalPair b))
    {b₁ b₂ κ : ℝ} (h₁ : 0 ≤ b₁) (h₁₂ : b₁ ≤ b₂) (h₂ : b₂ < criticalCoupling)
    (hκ : ∀ b, b₁ ≤ b → b ≤ b₂ → κ ≤ pairResponse b (axisPoint 1)) :
    κ * (b₂ - b₁) ≤ thermalChi b₂ - thermalChi b₁ := by
  -- first for smaller numbers
  have key : ∀ κ' < κ, κ' * (b₂ - b₁) ≤ thermalChi b₂ - thermalChi b₁ := by
    intro κ' hκ'
    let S : Set ℝ := {b | b ∈ Icc b₁ b₂ ∧ κ' * (b - b₁) ≤ thermalChi b - thermalChi b₁}
    have hS1 : b₁ ∈ S := ⟨left_mem_Icc.mpr h₁₂, by simp⟩
    have hSb : BddAbove S := ⟨b₂, fun b hb => hb.1.2⟩
    set m := sSup S with hm
    have hm1 : b₁ ≤ m := le_csSup hSb hS1
    have hm2 : m ≤ b₂ := csSup_le ⟨_, hS1⟩ fun b hb => hb.1.2
    -- the supremum belongs to the set, because the susceptibility is monotone
    have hmS : κ' * (m - b₁) ≤ thermalChi m - thermalChi b₁ := by
      by_contra hcon
      push Not at hcon
      have h3 : 0 < κ' * (m - b₁) - (thermalChi m - thermalChi b₁) := by linarith
      obtain ⟨ε, hε, hε2⟩ : ∃ ε > 0, |κ'| * ε < κ' * (m - b₁) - (thermalChi m - thermalChi b₁) := by
        refine ⟨(κ' * (m - b₁) - (thermalChi m - thermalChi b₁)) / (2 * (|κ'| + 1)), by positivity, ?_⟩
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg κ']
      obtain ⟨b, hb, hbm⟩ := exists_lt_of_lt_csSup ⟨_, hS1⟩ (sub_lt_self m hε)
      have hbm' : b ≤ m := le_csSup hSb hb
      have h4 := unit71_chi_mono hfin (h₁.trans hb.1.1) hbm' (hm2.trans_lt h₂)
      have h5 : κ' * (m - b) ≤ |κ'| * ε := by
        calc κ' * (m - b) ≤ |κ'| * (m - b) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
          _ ≤ |κ'| * ε := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have h6 := hb.2
      nlinarith
    rcases hm2.eq_or_lt with h3 | h3
    · rwa [h3] at hmS
    · exfalso
      have h4 := unit71_chi_slope (h₁.trans hm1) (h3.trans h₂) hfin (κ := κ')
        (hκ'.trans_le (hκ m hm1 hm2))
      have h6 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      have h7 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < b₂ - m :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < b₂ - m by linarith))
      obtain ⟨t, ⟨-, ht⟩, ht0', ht2'⟩ := (h4.and (h6.and h7)).exists
      have h5 : m + t ∈ S := ⟨⟨by linarith, by linarith⟩, by linarith⟩
      linarith [le_csSup hSb h5]
  refine le_of_tendsto (f := fun κ' : ℝ => κ' * (b₂ - b₁)) (x := 𝓝[<] κ) ?_ ?_
  · exact ((continuous_id.mul continuous_const).tendsto κ).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with κ' hκ'
    exact key κ' hκ'

/-- A function whose increments grow like a power larger than one is bounded at the left end. -/
theorem unit71_bounded_of_increment {y : ℝ → ℝ} {a b c q : ℝ} (hab : a < b) (hc : 0 < c) (hq : 0 < q)
    (hpos : 0 < y a)
    (h : ∀ s t, a ≤ s → s ≤ t → t ≤ b → y s + c * (t - s) * y s ^ (1 + q) ≤ y t) :
    c * (b - a) * (1 - (2 : ℝ) ^ (-q)) * y a ^ q ≤ 1 := by
  by_contra hcon
  push Not at hcon
  set r := (2 : ℝ) ^ (-q) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hba : 0 < b - a := by linarith
  have hrk : ∀ k : ℕ, 0 < r ^ k ∧ r ^ k ≤ 1 := fun k => ⟨pow_pos hr0 k, pow_le_one₀ hr0.le hr1.le⟩
  let s : ℕ → ℝ := fun k => a + (b - a) * (1 - r ^ k)
  have hsa : ∀ k, a ≤ s k := fun k => by
    have := (hrk k).2
    have h1 : 0 ≤ (b - a) * (1 - r ^ k) := mul_nonneg hba.le (by linarith)
    simp only [s]; linarith
  have hsb : ∀ k, s k ≤ b := fun k => by
    have := (hrk k).1
    have h1 : 0 ≤ (b - a) * r ^ k := by positivity
    simp only [s]; nlinarith
  have hstep : ∀ k, s (k + 1) - s k = (b - a) * (1 - r) * r ^ k := fun k => by
    simp only [s, pow_succ]; ring
  have hgrow : ∀ k : ℕ, 2 ^ k * y a ≤ y (s k) := by
    intro k
    induction k with
    | zero => simp [s]
    | succ k ih =>
      have hk0 : 0 < 2 ^ k * y a := by positivity
      have hyk : 0 < y (s k) := hk0.trans_le ih
      have h1 := h (s k) (s (k + 1)) (hsa k) (by
        have := hstep k
        have h2 : 0 ≤ (b - a) * (1 - r) * r ^ k := by
          have := (hrk k).1
          have h3 : 0 < 1 - r := by linarith
          positivity
        linarith) (hsb _)
      rw [hstep, Real.rpow_add hyk, Real.rpow_one] at h1
      have h2 : (2 ^ k * y a) ^ q ≤ y (s k) ^ q := Real.rpow_le_rpow hk0.le ih hq.le
      have h3 : r ^ k * (2 ^ k * y a) ^ q = y a ^ q := by
        have e1 : r ^ k * ((2 : ℝ) ^ k) ^ q = 1 := by
          rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast,
            ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos,
            show -q * (k : ℝ) + (k : ℝ) * q = 0 by ring, Real.rpow_zero]
        rw [Real.mul_rpow (by positivity) hpos.le, ← mul_assoc, e1, one_mul]
      have h4 : 1 ≤ c * ((b - a) * (1 - r) * r ^ k) * y (s k) ^ q := by
        have h5 : 0 < 1 - r := by linarith
        have h6 := (hrk k).1
        calc (1 : ℝ) ≤ c * (b - a) * (1 - r) * y a ^ q := hcon.le
          _ = c * ((b - a) * (1 - r)) * (r ^ k * (2 ^ k * y a) ^ q) := by rw [h3]; ring
          _ ≤ c * ((b - a) * (1 - r)) * (r ^ k * y (s k) ^ q) := by gcongr
          _ = _ := by ring
      have h7 := mul_le_mul_of_nonneg_right h4 hyk.le
      calc 2 ^ (k + 1) * y a = 2 * (2 ^ k * y a) := by ring
        _ ≤ 2 * y (s k) := by linarith
        _ ≤ y (s (k + 1)) := by linarith
  have hyb : ∀ k : ℕ, 2 ^ k * y a ≤ y b := fun k => by
    have h1 := h (s k) b (hsa k) (hsb k) le_rfl
    have hk0 : 0 < 2 ^ k * y a := by positivity
    have hyk : 0 < y (s k) := hk0.trans_le (hgrow k)
    have h2 : 0 ≤ c * (b - s k) * y (s k) ^ (1 + q) :=
      mul_nonneg (mul_nonneg hc.le (by linarith [hsb k])) (Real.rpow_nonneg hyk.le _)
    linarith [hgrow k]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (y b / y a) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ hpos] at hk
  linarith [hyb k]

end IsingMag
