-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.GapAxis
public import IsingMag.Limit.GapSteps
public import IsingMag.Lattice.PinnedBlocks
public import IsingMag.Lattice.UniformMixing

/-!
# From block covariances to constant assignments for a scaling family

The oscillation bound is applied twice, first to a block spin and then to the indicator of a constant
assignment.  The recursion over the distance turns the decay of the block covariances into the decay
of the ranges between constant assignments of two blocks.  The block spins are normalized with the
averages of the critical pair function.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

section Steps

variable {β : ℝ}

/-- The oscillation bound for given constants, for cubes whose larger radius is at most `N`. -/
def OscillatesBelow (β : ℝ) (H : ℕ) (δ M N : ℝ) : Prop :=
  ∀ (z : Site) (d : ℕ), 1 ≤ d → (H * d : ℝ) ≤ N →
    ∀ F : (Site → Bool) → ℝ, IsLocal F → Monotone F →
      DependsOn F ((closedCube z (H * d) : Finset Site) : Set Site)ᶜ →
      stateRange β (constField 0) (closedCube z d) F
        ≤ δ * stateRange β (constField 0) (closedCube z (H * d)) F
          + M * covar β (constField 0) F (blockSpin (closedCube z d) (avg criticalCoupling d))

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- One application of Lemma 3.1 and of (3.7). -/
theorem gap_range_step {H : ℕ} (hH : 2 ≤ H) {δ M N c : ℝ} (hδ : 0 ≤ δ) (hosc : OscillatesBelow β H δ M N)
    (hc : 0 ≤ c) (hfar : FarOdds β c)
    (hδc : δ * ((12 * (H : ℝ)) ^ 3 * (2 * (Real.exp c * (Real.exp c - 1)))) ≤ 1 / 4)
    {a : ℕ} (ha : 1 ≤ a) (hsmall : (H * a : ℝ) ≤ N)
    {z : Site} (hz : (4 * (H : ℝ) + 1) * a < ‖z‖) {F : (Site → Bool) → ℝ} (hmono : Monotone F)
    (hdep : DependsOn F ((closedCube 0 a : Finset Site) : Set Site)) {Y : ℝ} (hY0 : 0 ≤ Y)
    (hY : ∀ w, dist w z = 3 * (H : ℝ) * a → stateRange β (constField 0) (closedCube w a) F ≤ Y) :
    stateRange β (constField 0) (closedCube z a) F
      ≤ 1 / 4 * Y
        + M * covar β (constField 0) F (blockSpin (closedCube z a) (avg criticalCoupling a)) := by
  have hF : IsLocal F := isLocal_of_dependsOn hdep
  have hH1 : 1 ≤ H := by omega
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH1
  have hoff : ∀ r : ℕ, r ≤ 4 * (H * a) →
      DependsOn F ((closedCube z r : Finset Site) : Set Site)ᶜ := fun r hr =>
    dependsOn_mono_set (fun x hx hx' => by
      have h1 := mem_closedCube.mp (mem_coe.mp hx)
      have h2 := mem_closedCube.mp (mem_coe.mp hx')
      have h3 := dist_triangle_left z 0 x
      have h4 : (r : ℝ) ≤ 4 * (H * a) := by exact_mod_cast hr
      rw [dist_zero_right] at h3
      nlinarith) hdep
  have h1 := hosc z a ha hsmall F hF hmono (hoff _ (by omega))
  have h2 := stateRange_cube_le_general hβ hplus hc hfar (constField 0) z hH1 ha hF hmono
    (hoff _ le_rfl) (Y := Y) (fun w hw => hY w (hw.trans (by push_cast; ring))) hY0
  have h3 := mul_le_mul_of_nonneg_left h2 hδ
  have h4 := mul_le_mul_of_nonneg_right hδc hY0
  calc _ ≤ _ := h1
    _ ≤ δ * ((12 * (H : ℝ)) ^ 3 * (2 * (Real.exp c * (Real.exp c - 1))) * Y) + _ :=
        add_le_add h3 le_rfl
    _ = δ * ((12 * (H : ℝ)) ^ 3 * (2 * (Real.exp c * (Real.exp c - 1)))) * Y + _ := by ring
    _ ≤ _ := add_le_add h4 le_rfl

/-- Translation invariance for the range of a block spin. -/
theorem gap_stateRange_blockSpin_translate (z : Site) (a : ℕ) (s : ℝ) :
    stateRange β (constField 0) (closedCube 0 a) (blockSpin (closedCube z a) s)
      = stateRange β (constField 0) (closedCube (-z) a) (blockSpin (closedCube 0 a) s) := by
  have hmem : ∀ x : Site, x ∈ closedCube (-z) a ↔ x + z ∈ closedCube 0 a := fun x => by
    rw [mem_closedCube, mem_closedCube, dist_zero_right, dist_eq_norm, sub_neg_eq_add]
  have hmem' : ∀ x : Site, x ∈ closedCube 0 a ↔ x + z ∈ closedCube z a := fun x => by
    rw [mem_closedCube, mem_closedCube, dist_zero_right, dist_eq_norm, add_sub_cancel_right]
  have hagree : ∀ (e : Bool) (σ : Site → Bool),
      agreeOn (closedCube 0 a : Finset Site) (fun _ => e) (fun x => σ (x - z))
        = agreeOn (closedCube (-z) a : Finset Site) (fun _ => e) σ := by
    intro e σ
    have hiff : (∀ x ∈ ((closedCube 0 a : Finset Site) : Set Site), σ (x - z) = e)
        ↔ ∀ x ∈ ((closedCube (-z) a : Finset Site) : Set Site), σ x = e := by
      constructor
      · intro hx x hxz
        have h1 := hx (x + z) (mem_coe.mpr ((hmem x).mp (mem_coe.mp hxz)))
        rwa [add_sub_cancel_right] at h1
      · intro hx x hx0
        refine hx (x - z) (mem_coe.mpr ((hmem (x - z)).mpr ?_))
        rw [sub_add_cancel]; exact mem_coe.mp hx0
    by_cases hh : ∀ x ∈ ((closedCube 0 a : Finset Site) : Set Site), σ (x - z) = e
    · rw [agreeOn_of_agree (S := ((closedCube 0 a : Finset Site) : Set Site)) hh,
        agreeOn_of_agree (hiff.mp hh)]
    · rw [agreeOn_of_not (S := ((closedCube 0 a : Finset Site) : Set Site)) hh,
        agreeOn_of_not fun h' => hh (hiff.mpr h')]
  have hspin : ∀ σ : Site → Bool, blockSpin (closedCube z a) s (fun x => σ (x - z))
      = blockSpin (closedCube 0 a) s σ := by
    intro σ
    unfold blockSpin
    rw [card_closedCube, card_closedCube]
    congr 1
    refine Finset.sum_bij' (fun x _ => x - z) (fun x _ => x + z) (fun x hx => ?_) (fun x hx => ?_)
      (fun x _ => sub_add_cancel x z) (fun x _ => add_sub_cancel_right x z) fun x _ => rfl
    · rw [hmem', sub_add_cancel]; exact hx
    · exact (hmem' x).mp hx
  have hcZ : Continuous (blockSpin (closedCube z a) s) := by
    rw [gap_blockSpin_eq]
    exact (isLocal_of_dependsOn (dependsOn_linearSum _ _)).continuous
  rw [stateRange_eq_expect hβ hplus, stateRange_eq_expect hβ hplus]
  have h1 : ∀ e : Bool, stateExpect β (constField 0)
      (fun σ => agreeOn (closedCube 0 a : Finset Site) (fun _ => e) σ * blockSpin (closedCube z a) s σ)
      = stateExpect β (constField 0) fun σ =>
        agreeOn (closedCube (-z) a : Finset Site) (fun _ => e) σ * blockSpin (closedCube 0 a) s σ := by
    intro e
    refine (stateExpect_translate hβ hplus 0 z
      (F := fun σ => agreeOn (closedCube 0 a : Finset Site) (fun _ => e) σ
        * blockSpin (closedCube z a) s σ) ((continuous_agreeOn hβ hplus _ e).mul hcZ)).trans ?_
    exact congrArg _ (funext fun σ => by rw [hagree, hspin])
  have h2 : ∀ e : Bool, stateExpect β (constField 0)
      (agreeOn (closedCube 0 a : Finset Site) fun _ => e)
      = stateExpect β (constField 0) (agreeOn (closedCube (-z) a : Finset Site) fun _ => e) := by
    intro e
    rw [stateExpect_translate hβ hplus 0 z (continuous_agreeOn hβ hplus _ e)]
    exact congrArg _ (funext fun σ => hagree e σ)
  rw [h1, h1, h2, h2]

/-- The ranges of a block spin and of the constant assignments of the block at the origin over the
assignments of all blocks at distance at least `ρ` are at most `Y`. -/
def GapRangeBound (β M : ℝ) (a : ℕ) (ρ Y : ℝ) : Prop :=
  ∀ z : Site, ρ ≤ siteNorm z →
    4 * M * stateRange β (constField 0) (closedCube z a)
        (blockSpin (closedCube 0 a) (avg criticalCoupling a)) ≤ Y ∧
    ∀ e : Bool, stateRange β (constField 0) (closedCube z a) (signedAgree (closedCube 0 a) e)
      ≤ Y * stateExpect β (constField 0) (agreeOn (closedCube 0 a : Finset Site) fun _ => e)

/-- One step of the recursion. -/
theorem gap_blockRangeBound_step {H : ℕ} (hH : 2 ≤ H) {δ M N c : ℝ} (hδ : 0 ≤ δ) (hM : 1 ≤ M)
    (hosc : OscillatesBelow β H δ M N) (hc : 0 ≤ c) (hfar : FarOdds β c)
    (hδc : δ * ((12 * (H : ℝ)) ^ 3 * (2 * (Real.exp c * (Real.exp c - 1)))) ≤ 1 / 4)
    {a : ℕ} (ha : 1 ≤ a) (hsmall : (H * a : ℝ) ≤ N) {ρ Y j : ℝ}
    (hρ : 2 * (4 * (H : ℝ) + 1) * a < ρ) (hY0 : 0 ≤ Y)
    (hY : GapRangeBound β M a (ρ - 6 * H * a) Y)
    (hj : ∀ z : Site, ρ ≤ siteNorm z →
      covar β (constField 0) (blockSpin (closedCube 0 a) (avg criticalCoupling a))
        (blockSpin (closedCube z a) (avg criticalCoupling a)) ≤ j) :
    GapRangeBound β M a ρ (Y / 2 + 4 * M ^ 2 * j) := by
  have hM0 : 0 < M := by linarith
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  set Z := blockSpin (closedCube 0 a) (avg criticalCoupling a) with hZ
  have hlin : ∀ z : Site, blockSpin (closedCube z a) (avg criticalCoupling a)
      = linearSum (closedCube z a) fun _ => ((closedCube z a).card * √(avg criticalCoupling a))⁻¹ :=
    fun z => gap_blockSpin_eq _ _
  have hZm : ∀ z : Site, Monotone (blockSpin (closedCube z a) (avg criticalCoupling a)) := fun z => by
    rw [hlin z]; exact linearSum_mono _ fun x _ => by positivity
  have hZd : ∀ z : Site, DependsOn (blockSpin (closedCube z a) (avg criticalCoupling a))
      ((closedCube z a : Finset Site) : Set Site) := fun z => by
    rw [hlin z]; exact dependsOn_linearSum _ _
  have hnear : ∀ z : Site, ρ ≤ siteNorm z → ∀ w, dist w z = 3 * (H : ℝ) * a →
      ρ - 6 * H * a ≤ siteNorm w := by
    intro z hz w hw
    have h1 := siteNorm_add_le w (z - w)
    have h2 := siteNorm_le_two_mul (z - w)
    rw [← dist_eq_norm, dist_comm, hw] at h2
    rw [add_sub_cancel] at h1
    linarith
  have hlarge : ∀ z : Site, ρ ≤ siteNorm z → (4 * (H : ℝ) + 1) * a < ‖z‖ := fun z hz => by
    have := siteNorm_le_two_mul z
    linarith
  have hYj : ∀ z : Site, ρ ≤ siteNorm z → 0 ≤ j := fun z hz =>
    (covar_nonneg hβ hplus _ (isLocal_of_dependsOn (hZd 0)).continuous
      (isLocal_of_dependsOn (hZd z)).continuous (hZm 0) (hZm z)).trans (hj z hz)
  intro z hz
  have hj0 := hYj z hz
  refine ⟨?_, fun e => ?_⟩
  · have h1 := gap_range_step hβ hplus hH hδ hosc hc hfar hδc ha hsmall (hlarge z hz) (hZm 0) (hZd 0)
      (Y := Y / (4 * M)) (by positivity) fun w hw => by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact (hY w (hnear z hz w hw)).1
    have h2 := mul_le_mul_of_nonneg_left (hj z hz) hM0.le
    calc 4 * M * stateRange β (constField 0) (closedCube z a) Z
        ≤ 4 * M * (1 / 4 * (Y / (4 * M)) + M * j) :=
          mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl h2)) (by positivity)
      _ = Y / 4 + 4 * M ^ 2 * j := by field_simp
      _ ≤ _ := by linarith
  · set P := stateExpect β (constField 0) (agreeOn (closedCube 0 a : Finset Site) fun _ => e) with hP
    have hP0 : 0 < P := stateExpect_agreeOn_pos' hβ hplus _ _ e
    have h1 := gap_range_step hβ hplus hH hδ hosc hc hfar hδc ha hsmall (hlarge z hz)
      (signedAgree_mono (closedCube 0 a) e) (dependsOn_signedAgree (closedCube 0 a) e)
      (Y := Y * P) (by positivity) fun w hw => (hY w (hnear z hz w hw)).2 e
    have h2 := covar_signedAgree_le hβ hplus (constField 0) (closedCube 0 a) e
      (isLocal_of_dependsOn (hZd z)).continuous (hZm z)
    rw [gap_stateRange_blockSpin_translate hβ hplus] at h2
    have h3 := (hY (-z) (by rw [siteNorm_neg]; have : 0 ≤ 6 * (H : ℝ) * a := by positivity
                            linarith)).1
    have h4 : M * covar β (constField 0) (signedAgree (closedCube 0 a) e)
        (blockSpin (closedCube z a) (avg criticalCoupling a)) ≤ 1 / 4 * Y * P := by
      calc _ ≤ M * (stateRange β (constField 0) (closedCube (-z) a) Z * P) :=
            mul_le_mul_of_nonneg_left h2 hM0.le
        _ = 1 / 4 * (4 * M * stateRange β (constField 0) (closedCube (-z) a) Z) * P := by ring
        _ ≤ 1 / 4 * Y * P := by gcongr
    have h5 : 0 ≤ 4 * M ^ 2 * j * P := by positivity
    calc _ ≤ _ := h1
      _ ≤ 1 / 4 * (Y * P) + 1 / 4 * Y * P := add_le_add le_rfl h4
      _ ≤ (Y / 2 + 4 * M ^ 2 * j) * P := by nlinarith

end State

end Steps

end IsingMag
