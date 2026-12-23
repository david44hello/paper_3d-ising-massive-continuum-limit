-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.ReturnFunction
public import IsingMag.Units.ReturnVector

/-!
# A return family from a failure of the return to a bond

If `ReturnToBond δ` fails, there are data at which the response of a bond is smaller and smaller, while the radii
grow and stay small compared with the first loss.  The functions `returnFunction` of these data are a return family.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {Δ E : ℝ}

/-- The data of step `j` of a sequence along which the response of the bond gets small. -/
structure ReturnData (δ C₁ : ℝ) (j : ℕ) (t β : ℝ) (r ρ : ℕ) : Prop where
  time_pos : 0 < t
  time_lt : t < 1 / (j + 1)
  ge : criticalCoupling - t ≤ β
  lt : β < criticalCoupling
  radius : j + 1 ≤ ρ
  outer : (j + 256) * ρ ≤ r
  loss : 2000 * r ≤ firstLoss (criticalCoupling - t) δ
  norm : responseNorm β r (64 * ρ) ≤ C₁ * responseNorm β r ρ
  small : pairResponse β (axisPoint 1) < 1 / (j + 1) * (critNorm ρ * responseNorm β r ρ)

theorem exists_returnData {δ : ℝ} (h : ¬ ReturnToBond δ) : ∃ (C₁ : ℝ) (t β : ℕ → ℝ) (r ρ : ℕ → ℕ),
    ∀ j, ReturnData δ C₁ j (t j) (β j) (r j) (ρ j) := by
  unfold ReturnToBond at h
  push Not at h
  obtain ⟨C₁, h⟩ := h
  have h1 : ∀ j : ℕ, ∃ (t β : ℝ) (r ρ : ℕ), ReturnData δ C₁ j t β r ρ := fun j => by
    obtain ⟨t, β, h2, h3, h4, h5, r, ρ, h6, h7, h8, h9, h10⟩ := h (j + 256) (1 / (j + 1)) (1 / (j + 1)) (by omega)
      (by positivity) (by positivity)
    exact ⟨t, β, r, ρ, h2, h3, h4, h5, by omega, h7, h8, h9, h10⟩
  choose t β r ρ hd using h1
  exact ⟨C₁, t, β, r, ρ, hd⟩

/-- The time in the unit of the bond at the radius `ρ` tends to zero. -/
theorem tendsto_time_weight (hin : ThermalInputs Δ E) {δ₁ t₁ C δ C₁ : ℝ} (hU : UnitBounds δ₁ t₁ C) (hδ : 0 < δ)
    (hδ₁ : δ ≤ δ₁) {t β : ℕ → ℝ} {r ρ : ℕ → ℕ} (hd : ∀ j, ReturnData δ C₁ j (t j) (β j) (r j) (ρ j)) :
    Tendsto (fun j => t j * critWeight (ρ j)) atTop (𝓝 0) := by
  obtain ⟨δ₀, t₂, R₁, C₂, hrb⟩ := exists_responseBounds hin
  obtain ⟨Cw, hCw, hw⟩ := exists_critWeight_le hin.bond hrb
  obtain ⟨t₀, c, ht₀, -, hloss⟩ := hU.loss δ hδ hδ₁
  have hC := hU.one_le
  have hinv : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun j : ℕ => Cw * (1 / ((j : ℝ) + 1)) ^ (28 / 100 : ℝ) * C) atTop (𝓝 0) := by
    have h2 := ((hinv.rpow_const (p := (28 / 100 : ℝ)) (Or.inr (by norm_num))).const_mul Cw).mul_const C
    rwa [Real.zero_rpow (by norm_num), mul_zero, zero_mul] at h2
  refine squeeze_zero' (Eventually.of_forall fun j => mul_nonneg (hd j).time_pos.le
    (critWeight_nonneg hrb (Nat.cast_nonneg _))) ?_ h1
  filter_upwards [hinv.eventually (gt_mem_nhds ht₀)] with j hj
  have hdj := hd j
  set N := firstLoss (criticalCoupling - t j) δ with hN
  have h2 := (hloss (t j) hdj.time_pos (hdj.time_lt.trans hj).le).2.2.2
  have hρ1 : (1 : ℝ) ≤ ρ j := by exact_mod_cast (Nat.le_add_left 1 j).trans hdj.radius
  have hρN : ((j : ℝ) + 1) * ρ j ≤ N := by
    have h3 := hdj.outer
    have h4 := hdj.loss
    have h5 : (j + 1) * ρ j ≤ N := by
      calc (j + 1) * ρ j ≤ (j + 256) * ρ j := Nat.mul_le_mul_right _ (by omega)
        _ ≤ r j := h3
        _ ≤ N := by omega
    exact_mod_cast h5
  have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hρN
  have h6 := (hw (ρ j) N hρ1 (le_trans (le_mul_of_one_le_left (by linarith) (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])) hρN)).1
  have h7 : ((ρ j : ℝ) / N) ^ (28 / 100 : ℝ) ≤ (1 / ((j : ℝ) + 1)) ^ (28 / 100 : ℝ) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [div_le_div_iff₀ hN0 hj0]
    linarith
  have hW0 := critWeight_nonneg hrb hN0.le
  calc t j * critWeight (ρ j) ≤ t j * (Cw * ((ρ j : ℝ) / N) ^ (28 / 100 : ℝ) * critWeight N) :=
        mul_le_mul_of_nonneg_left h6 hdj.time_pos.le
    _ = Cw * ((ρ j : ℝ) / N) ^ (28 / 100 : ℝ) * (t j * critWeight N) := by ring
    _ ≤ Cw * (1 / ((j : ℝ) + 1)) ^ (28 / 100 : ℝ) * C := by
        have := hdj.time_pos
        gcongr

/-- **A failure of the return to a bond gives a return family.** -/
theorem exists_returnFamily (hin : ThermalInputs Δ E) (hcit : SubcriticalInputs) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → ¬ ReturnToBond δ →
      ∃ (β : ℕ → ℝ) (ρ : ℕ → ℕ) (C₁ : ℝ) (g : ℕ → (Site → Bool) → ℝ), ReturnFamily atTop β ρ C₁ g := by
  obtain ⟨δ₀, t₂, R₁, C₂, hrb⟩ := exists_responseBounds hin
  obtain ⟨δ₁, t₁, C, hU⟩ := exists_unitBounds hin
  obtain ⟨Cm, Cp, δ₂, t₃, r₁, -, hδ₂, ht₃, ht₃', -, hset⟩ := unit71_exists_setup hin.critical hin.odds hcit
  refine ⟨min δ₁ δ₂, lt_min hU.delta_pos hδ₂, fun δ hδ hδ' hnot => ?_⟩
  obtain ⟨C₁, t, β, r, ρ, hd⟩ := exists_returnData hnot
  have hinv : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hρ : ∀ j, j + 1 ≤ ρ j := fun j => (hd j).radius
  have hρ1 : ∀ j, 1 ≤ ρ j := fun j => (Nat.le_add_left 1 j).trans (hρ j)
  have hr : ∀ j, 256 * ρ j ≤ r j := fun j => (Nat.mul_le_mul_right _ (by omega)).trans (hd j).outer
  have hsetup : ∀ᶠ j in atTop, ResponseSetup (β j) Cm Cp (r j) := by
    filter_upwards [hinv.eventually (gt_mem_nhds ht₃), eventually_ge_atTop r₁] with j hj hjr
    have hdj := hd j
    refine hset (t j) (β j) hdj.time_pos (hdj.time_lt.trans hj) hdj.ge hdj.lt (r j) (by
      have h1 := hr j
      have h2 := hρ j
      omega) ?_
    have h1 : 1000 * r j < firstLoss (criticalCoupling - t j) δ := by
      have h1 := hr j
      have h2 := hρ j
      have h3 := hdj.loss
      omega
    have h2 : IsStableThrough (criticalCoupling - t j) δ (1000 * r j) := by
      by_contra h3
      exact Nat.notMem_of_lt_sInf h1 h3
    exact h2.mono_tolerance (hδ'.trans (min_le_right _ _))
  have hpos : ∀ᶠ j in atTop, 0 < responseNorm (β j) (r j) (ρ j) := by
    filter_upwards [hsetup] with j hs
    have h1 := (unit71_response_nonneg hs.nonneg (axisPoint 1)).trans_lt (hd j).small
    have h2 := critNorm_pos hrb (ρ j)
    refine lt_of_le_of_ne (unit71_norm_nonneg _ _ _) fun h3 => ?_
    rw [← h3, mul_zero, mul_zero] at h1
    exact lt_irrefl _ h1
  have htime := tendsto_time_weight hin hU hδ (hδ'.trans (min_le_left _ _)) hd
  refine ⟨β, ρ, max C₁ 1, fun j => returnFunction (β j) (r j) (ρ j), ?_⟩
  exact
    { cold :=
        { nonneg := hsetup.mono fun j hs => hs.nonneg
          le := Eventually.of_forall fun j => (hd j).lt.le
          scale := tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun j => (Nat.le_succ j).trans (hρ j)) tendsto_id)
          time := by
            refine squeeze_zero (fun j => mul_nonneg (by linarith [(hd j).lt]) (critWeight_nonneg hrb (Nat.cast_nonneg _)))
              (fun j => mul_le_mul_of_nonneg_right (by linarith [(hd j).ge]) (critWeight_nonneg hrb (Nat.cast_nonneg _))) htime }
      const_pos := lt_max_of_lt_right one_pos
      bound := by
        filter_upwards [hsetup, hpos] with j hs hn σ
        exact (abs_returnFunction_le hs (hρ1 j) (hr j) hn (hd j).norm σ).trans (le_max_left _ _)
      loc := Eventually.of_forall fun j => isLocal_returnFunction _ _ _
      far := Eventually.of_forall fun j => dependsOn_mono (dependsOn_returnFunction _ _ _)
        fun y hy => (mem_returnShell (Finset.mem_coe.mp hy)).1
      even := hsetup.mono fun j hs σ => returnFunction_even hs σ
      mean := hsetup.mono fun j hs => returnFunction_mean_zero hs (hρ1 j) (hr j)
      bond := fun ε hε => by
        filter_upwards [hsetup, hpos, hinv.eventually (gt_mem_nhds hε)] with j hs hn hj x x' hx hxρ
        refine returnFunction_bond hin.critical hs (hρ1 j) (hr j) hn ?_ hx hxρ
        refine (hd j).small.le.trans ?_
        rw [← mul_assoc]
        have := critNorm_pos hrb (ρ j)
        gcongr
      overlap := hsetup.mono fun j hs x x' hx hxρ f hf0 hf =>
        returnFunction_overlap hin.critical hs (hρ1 j) (hr j) hx hxρ hf0 hf
      witness := by
        filter_upwards [hsetup, hpos] with j hs hn
        exact returnFunction_witness hs (hρ1 j) (hr j) hn }

theorem ReturnFamily.mono {ι : Type} {l l' : Filter ι} {β : ι → ℝ} {ρ : ι → ℕ} {C₁ : ℝ} {g : ι → (Site → Bool) → ℝ}
    (h : ReturnFamily l β ρ C₁ g) (hl : l' ≤ l) : ReturnFamily l' β ρ C₁ g where
  cold := h.cold.mono hl
  const_pos := h.const_pos
  bound := h.bound.filter_mono hl
  loc := h.loc.filter_mono hl
  far := h.far.filter_mono hl
  even := h.even.filter_mono hl
  mean := h.mean.filter_mono hl
  bond := fun ε hε => (h.bond ε hε).filter_mono hl
  overlap := h.overlap.filter_mono hl
  witness := h.witness.filter_mono hl

end IsingMag
