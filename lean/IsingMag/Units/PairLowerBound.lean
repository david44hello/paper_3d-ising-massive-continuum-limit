-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.TreeResponse
public import IsingMag.Units.BlockGrid
public import IsingMag.Limit.GapAxis

/-!
# The rows of the block bounds

* `unit71_pair_le_of_slab`: if the sums of the pair function over finite parts of a slab of width `r'` are at
  most `S`, then `G(x) ≤ 4096 S / (r |x|²)` for `|x| ≥ r`.
* `unit71_row_le`: if `G(x) ≤ 4096 h A_r (r / |x|)²` for `|x| ≥ r`, the sum over `a` of the bounds for the
  clusters of `x`, `a` that meet the cube `k` is at most a constant times `h χ / D²`, where `D` is the distance
  of `x` to the cube in units of `r`.  This uses the pin estimate at the radius `r`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {β : ℝ}

theorem unit71_cubeSum_nonneg (r : ℕ) : 0 ≤ cubeSum r := by
  rw [cubeSum, cubeAverage]
  exact mul_nonneg (by positivity) (div_nonneg (Finset.sum_nonneg fun x _ =>
    stateCorr_nonneg criticalCoupling_nonneg _) (by positivity))

theorem unit71_avg_pos {r : ℕ} (hr : 1 ≤ r) : 0 < cubeAverage criticalCorr r :=
  avg_pos criticalCoupling_nonneg hr

/-- The box in the slab whose sites are closer to the origin than `x`. -/
def slabBox (q m : ℕ) : Finset Site :=
  Fintype.piFinset fun i => if i = 0 then Finset.Ico (2 : ℤ) (2 + q) else Finset.Ico (0 : ℤ) m

theorem unit71_mem_slabBox {q m : ℕ} {y : Site} (hy : y ∈ slabBox q m) :
    (2 ≤ y 0 ∧ y 0 < 2 + q) ∧ (0 ≤ y 1 ∧ y 1 < m) ∧ (0 ≤ y 2 ∧ y 2 < m) := by
  rw [slabBox, Fintype.mem_piFinset] at hy
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  rw [if_pos rfl, Finset.mem_Ico] at h0
  rw [if_neg (by decide), Finset.mem_Ico] at h1 h2
  exact ⟨h0, h1, h2⟩

theorem unit71_card_slabBox (q m : ℕ) : (slabBox q m).card = q * m ^ 2 := by
  rw [slabBox, Fintype.card_piFinset, Fin.prod_univ_three, if_pos rfl, if_neg (by decide),
    if_neg (by decide), Int.card_Ico, Int.card_Ico]
  simp only [add_sub_cancel_left, sub_zero, Int.toNat_natCast]
  ring

/-- If the slab sums are at most `S`, the pair function is at most a multiple of `S / (r |x|²)`. -/
theorem unit71_pair_le_of_slab {Δ : ℝ} (hin : CriticalInputs Δ) (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling)
    {r r' : ℕ} (hr : 64 ≤ r) (hr' : r ≤ 2 * r') {S : ℝ}
    (hS : ∀ T : Finset Site, (∀ a ∈ T, 0 ≤ a 0 ∧ a 0 < r') → ∑ a ∈ T, thermalPair β a ≤ S) {x : Site}
    (hx : (r : ℝ) ≤ ‖x‖) : thermalPair β x * (r * ‖x‖ ^ 2) ≤ 4096 * S := by
  obtain ⟨N, hN⟩ := exists_norm_eq x
  have hNr : r ≤ N := by rw [hN] at hx; exact_mod_cast hx
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hplus := gap_tendsto_plusMean hin hβ hβc
  set q := r / 8 with hq
  set m := n / 4 with hm
  have hle : ∀ y ∈ slabBox q m, thermalPair β x ≤ thermalPair β y := fun y hy => by
    obtain ⟨h0, h1, h2⟩ := unit71_mem_slabBox hy
    have hsum : ∑ i, (y i).natAbs = (y 0).natAbs + (y 1).natAbs + (y 2).natAbs := Fin.sum_univ_three _
    have h := gap_pair_le_near hβ hplus hβc hN (y := y) (by rw [hsum]; omega) (by rw [hsum]; omega)
    rwa [gap_pairCov_eq hβ hβc, gap_pairCov_eq hβ hβc] at h
  have h1 := (Finset.card_nsmul_le_sum _ _ _ hle).trans (hS (slabBox q m) fun a ha => by
    obtain ⟨h0, -, -⟩ := unit71_mem_slabBox ha
    omega)
  rw [unit71_card_slabBox, nsmul_eq_mul] at h1
  have hG := gap_thermalPair_nonneg hβ x
  have hq1 : (r : ℝ) ≤ 16 * q := by
    have : r ≤ 16 * q := by omega
    exact_mod_cast this
  have hm1 : ((n + 1 : ℕ) : ℝ) ≤ 8 * m := by
    have : n + 1 ≤ 8 * m := by omega
    exact_mod_cast this
  have h2 : (r : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1024 * ((q : ℝ) * (m : ℝ) ^ 2) := by
    calc (r : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (16 * q) * (8 * m) ^ 2 := by gcongr
      _ = _ := by ring
  have hS0 : 0 ≤ S := by simpa using hS ∅ (by simp)
  rw [hN]
  calc thermalPair β x * (r * ((n + 1 : ℕ) : ℝ) ^ 2)
      ≤ thermalPair β x * (1024 * ((q : ℝ) * (m : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left h2 hG
    _ = 1024 * (((q * m ^ 2 : ℕ) : ℝ) * thermalPair β x) := by push_cast; ring
    _ ≤ 1024 * S := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ ≤ 4096 * S := by linarith

/-- The pin estimate at the radius `r`. -/
def PinnedAt (β C : ℝ) (r : ℕ) : Prop :=
  ∀ z i : Site, 8 * (r : ℝ) ≤ ‖i - z‖ →
    plusPin β (closedCube z r) i ≤ C * bandPair β r z i / √(cubeAverage criticalCorr r)

/-- The band of the averages. -/
def pinBand (r : ℕ) (z : Site) : Finset Site := closedCube z (6 * r) \ openCube z (2 * r)

theorem unit71_pinBand_card_pos {r : ℕ} (hr : 1 ≤ r) (z : Site) : 0 < (pinBand r z).card := by
  refine Finset.card_pos.mpr ⟨z + axisPoint (6 * r), Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
  · rw [mem_closedCube, dist_eq_norm, add_sub_cancel_left, norm_axisPoint]
  · intro h
    rw [openCube, Fintype.mem_piFinset] at h
    have h0 := (Finset.mem_Ioo.mp (h 0)).2
    simp only [Pi.add_apply, axisPoint, Pi.single_eq_same] at h0
    omega

theorem unit71_band_nonneg (hβ : 0 ≤ β) (r : ℕ) (z i : Site) : 0 ≤ bandPair β r z i :=
  div_nonneg (Finset.sum_nonneg fun _ _ => gap_thermalPair_nonneg hβ _) (by positivity)

theorem unit71_band_le {r : ℕ} (hr : 1 ≤ r) {z i : Site} {M : ℝ}
    (h : ∀ y ∈ pinBand r z, thermalPair β (y - i) ≤ M) : bandPair β r z i ≤ M := by
  have hc : (0 : ℝ) < (pinBand r z).card := by exact_mod_cast unit71_pinBand_card_pos hr z
  change (∑ y ∈ pinBand r z, thermalPair β (y - i)) / (pinBand r z).card ≤ M
  rw [div_le_iff₀ hc, mul_comm]
  have h1 := Finset.sum_le_card_nsmul _ _ _ h
  rwa [nsmul_eq_mul] at h1

/-- The bands have total mass at most `χ` in the second site. -/
theorem unit71_sum_band_le (hβ : 0 ≤ β) (hs : Summable (thermalPair β)) {r : ℕ} (hr : 1 ≤ r) (z : Site)
    (B : Finset Site) : ∑ a ∈ B, bandPair β r z a ≤ thermalChi β := by
  have hc : (0 : ℝ) < (pinBand r z).card := by exact_mod_cast unit71_pinBand_card_pos hr z
  change ∑ a ∈ B, (∑ y ∈ pinBand r z, thermalPair β (y - a)) / (pinBand r z).card ≤ _
  rw [← Finset.sum_div, div_le_iff₀ hc, Finset.sum_comm, mul_comm]
  have h1 : ∀ y ∈ pinBand r z, ∑ a ∈ B, thermalPair β (y - a) ≤ thermalChi β := fun y _ => by
    simp only [unit71_thermalPair_sub hβ y]
    exact unit71_sum_le_chi hβ hs B y
  have h2 := Finset.sum_le_card_nsmul _ _ _ h1
  rwa [nsmul_eq_mul] at h2

/-- The constant of the row sums over the blocks. -/
noncomputable def rowConst (C : ℝ) : ℝ := 256 + 4913 * 16384 + 16384 * C ^ 2

theorem unit71_one_le_rowConst (C : ℝ) : 1 ≤ rowConst C := by
  rw [rowConst]
  nlinarith [sq_nonneg C]

/-- The sum over `a` of the bounds for the clusters of `x`, `a` that meet one block. -/
theorem unit71_row_le {C : ℝ} (hβ : 0 ≤ β) (hβc : β ≤ criticalCoupling) (hs : Summable (thermalPair β)) {r : ℕ}
    (hr : 64 ≤ r) (hpin : PinnedAt β C r) {h : ℝ} (hh : 1 ≤ h) (hU : cubeSum r ≤ thermalChi β)
    (hdec : ∀ x : Site, (r : ℝ) ≤ ‖x‖ → thermalPair β x * (r * ‖x‖ ^ 2) ≤ 4096 * (h * cubeSum r))
    (x k : Site) (B : Finset Site) :
    ∑ a ∈ B, blockHit β (closedCube (gridSite r k) r) x a
      ≤ rowConst C * h * thermalChi β * (blockDist r x k ^ 2)⁻¹ := by
  classical
  have hr1 : 1 ≤ r := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  set χ := thermalChi β with hχ
  have hχ0 : 0 ≤ χ := unit71_chi_nonneg hβ hs
  set w := gridSite r k with hw
  set A := cubeAverage criticalCorr r with hA
  have hA0 : 0 < A := unit71_avg_pos hr1
  have hUA : cubeSum r = (r : ℝ) ^ 3 * A := rfl
  set D := blockDist r x k with hD
  have hD1 : 1 ≤ D := unit71_one_le_blockDist r x k
  have hD0 : 0 < D := by linarith
  have hG0 := gap_thermalPair_nonneg hβ
  by_cases hnear : ‖w - x‖ < 16 * r
  · -- close blocks
    have h1 : ∑ a ∈ B, blockHit β (closedCube w r) x a ≤ χ :=
      (Finset.sum_le_sum fun a _ => min_le_left _ _).trans (unit71_sum_le_chi hβ hs B x)
    have h2 : D ≤ 16 := max_le (by norm_num) ((div_le_iff₀ hr0).mpr hnear.le)
    have h3 : 1 ≤ 256 * (D ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      nlinarith
    have h4 : (256 : ℝ) ≤ rowConst C := by rw [rowConst]; nlinarith [sq_nonneg C]
    calc _ ≤ χ := h1
      _ = 1 * (1 * χ) := by ring
      _ ≤ (256 * (D ^ 2)⁻¹) * (h * χ) := by gcongr
      _ = 256 * h * χ * (D ^ 2)⁻¹ := by ring
      _ ≤ _ := by gcongr
  · push Not at hnear
    have hwx : 0 < ‖w - x‖ := lt_of_lt_of_le (by positivity) hnear
    have hDeq : D = ‖w - x‖ / r := max_eq_right ((one_le_div hr0).mpr (by linarith))
    -- the decay at sites close to the block
    set M := 16384 * h * A * (D ^ 2)⁻¹ with hM
    have hM0 : 0 ≤ M := by positivity
    have hfar : ∀ y : Site, ‖y - w‖ ≤ 8 * r → thermalPair β (y - x) ≤ M := fun y hy => by
      have h1 : ‖w - x‖ / 2 ≤ ‖y - x‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub w y x
        rw [norm_sub_rev w y] at this
        linarith
      have h2 := hdec (y - x) (by linarith)
      have h3 : (r : ℝ) * (‖w - x‖ / 2) ^ 2 ≤ r * ‖y - x‖ ^ 2 := by gcongr
      have h4 : thermalPair β (y - x) * (r * (‖w - x‖ / 2) ^ 2) ≤ 4096 * (h * ((r : ℝ) ^ 3 * A)) :=
        (mul_le_mul_of_nonneg_left h3 (hG0 _)).trans h2
      have h5 : (0 : ℝ) < r * (‖w - x‖ / 2) ^ 2 := by positivity
      rw [← le_div_iff₀ h5] at h4
      refine h4.trans (le_of_eq ?_)
      rw [hM, hDeq]
      field_simp
      ring
    rw [← Finset.sum_filter_add_sum_filter_not B (· ∈ closedCube w (8 * r))]
    have hpart1 : ∑ a ∈ B with a ∈ closedCube w (8 * r), blockHit β (closedCube w r) x a
        ≤ 4913 * 16384 * h * χ * (D ^ 2)⁻¹ := by
      have h1 : ∀ a ∈ closedCube w (8 * r), thermalPair β (a - x) ≤ M := fun a ha => by
        refine hfar a ?_
        rw [mem_closedCube, dist_eq_norm] at ha
        exact_mod_cast ha
      calc ∑ a ∈ B with a ∈ closedCube w (8 * r), blockHit β (closedCube w r) x a
          ≤ ∑ a ∈ B with a ∈ closedCube w (8 * r), thermalPair β (a - x) :=
            Finset.sum_le_sum fun a _ => min_le_left _ _
        _ ≤ ∑ a ∈ closedCube w (8 * r), thermalPair β (a - x) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => (Finset.mem_filter.mp ha).2)
              fun a _ _ => hG0 _
        _ ≤ (closedCube w (8 * r)).card • M := Finset.sum_le_card_nsmul _ _ _ h1
        _ = (2 * (8 * r : ℝ) + 1) ^ 3 * M := by
            rw [nsmul_eq_mul, card_closedCube]; push_cast; ring
        _ ≤ (17 * r) ^ 3 * M := by
            have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
            gcongr
            linarith
        _ = 4913 * 16384 * h * (r ^ 3 * A) * (D ^ 2)⁻¹ := by rw [hM]; ring
        _ ≤ _ := by rw [← hUA]; gcongr
    have hpart2 : ∑ a ∈ B with a ∉ closedCube w (8 * r), blockHit β (closedCube w r) x a
        ≤ 16384 * C ^ 2 * h * χ * (D ^ 2)⁻¹ := by
      have hs2 : √A * √A = A := Real.mul_self_sqrt hA0.le
      have hsA : 0 < √A := Real.sqrt_pos.mpr hA0
      have hbx : bandPair β r w x ≤ M := unit71_band_le hr1 fun y hy => by
        refine hfar y ?_
        have h1 := (Finset.mem_sdiff.mp hy).1
        rw [mem_closedCube, dist_eq_norm] at h1
        push_cast at h1
        linarith
      have hb0 := unit71_band_nonneg hβ r w
      have hx1 : plusPin β (closedCube w r) x ≤ C * bandPair β r w x / √A :=
        hpin w x (by rw [norm_sub_rev]; linarith)
      have hx0 := unit71_plusPin_nonneg hβ hβc (closedCube w r) x
      have hterm : ∀ a ∈ B.filter (· ∉ closedCube w (8 * r)), blockHit β (closedCube w r) x a
          ≤ C ^ 2 * M / A * bandPair β r w a := fun a ha => by
        have h1 := (Finset.mem_filter.mp ha).2
        rw [mem_closedCube, dist_eq_norm, not_le] at h1
        push_cast at h1
        have h2 := hpin w a h1.le
        have h3 := unit71_plusPin_nonneg hβ hβc (closedCube w r) a
        calc blockHit β (closedCube w r) x a
            ≤ plusPin β (closedCube w r) x * plusPin β (closedCube w r) a := min_le_right _ _
          _ ≤ (C * bandPair β r w x / √A) * (C * bandPair β r w a / √A) :=
              mul_le_mul hx1 h2 h3 (hx0.trans hx1)
          _ = C ^ 2 / A * (bandPair β r w x * bandPair β r w a) := by
              rw [div_mul_div_comm, hs2]; ring
          _ ≤ C ^ 2 / A * (M * bandPair β r w a) := by
              have := hb0 a
              gcongr
          _ = _ := by ring
      calc _ ≤ ∑ a ∈ B with a ∉ closedCube w (8 * r), C ^ 2 * M / A * bandPair β r w a :=
            Finset.sum_le_sum hterm
        _ = C ^ 2 * M / A * ∑ a ∈ B with a ∉ closedCube w (8 * r), bandPair β r w a := by
            rw [Finset.mul_sum]
        _ ≤ C ^ 2 * M / A * χ := by
            gcongr
            exact unit71_sum_band_le hβ hs hr1 w _
        _ = _ := by rw [hM]; field_simp
    calc _ ≤ 4913 * 16384 * h * χ * (D ^ 2)⁻¹ + 16384 * C ^ 2 * h * χ * (D ^ 2)⁻¹ :=
          add_le_add hpart1 hpart2
      _ = (4913 * 16384 + 16384 * C ^ 2) * h * χ * (D ^ 2)⁻¹ := by ring
      _ ≤ _ := by
          have : 4913 * 16384 + 16384 * C ^ 2 ≤ rowConst C := by rw [rowConst]; linarith
          gcongr

end IsingMag
