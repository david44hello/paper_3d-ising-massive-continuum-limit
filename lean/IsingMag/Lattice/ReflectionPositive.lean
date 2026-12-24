-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.FieldMaps
public import IsingMag.Lattice.SiteReflection

/-!
# Reflection positivity of the limit laws

* `mirror`: the reflection of the first coordinate on the lattice.  It keeps every cube and the
  constant field, and the block field of the reflected configuration is the reflected block field.
* `stateExpect_mirror_nonneg`, `stateExpect_mirror_symm`: reflection positivity and the symmetry of
  the reflected product in infinite volume.
* `reflection_positivity`: reflection positivity of every limit law.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate

namespace IsingMag

/-! ### The reflection of the lattice -/

/-- The reflection of the first coordinate of a site. -/
def mirror (z : Site) : Site := fun i => if i = 0 then -z i else z i

theorem mirror_mirror (z : Site) : mirror (mirror z) = z := by
  funext i
  simp only [mirror]
  split_ifs <;> simp

theorem mirror_involutive : Function.Involutive mirror := mirror_mirror

theorem mirror_mem_cube {z : Site} {n : ℕ} : mirror z ∈ cube n ↔ z ∈ cube n := by
  rw [mem_cube, mem_cube]
  refine forall_congr' fun i => ?_
  simp only [mirror]
  split_ifs <;> simp [abs_neg]

theorem coupling_mirror (β : ℝ) (u v : Site) :
    coupling β (mirror u) (mirror v) = coupling β u v := by
  have h : ∀ i, |mirror u i - mirror v i| = |u i - v i| := fun i => by
    simp only [mirror]
    split_ifs
    · rw [neg_sub_neg, abs_sub_comm]
    · rfl
  have hadj : Adjacent (mirror u) (mirror v) ↔ Adjacent u v := by simp only [Adjacent, h]
  simp only [coupling, hadj]

theorem scaled_mirror (R : ℝ) (z : Site) : scaled R (mirror z) = timeReflection (scaled R z) := by
  ext i
  rw [timeReflection_coord]
  simp only [scaled, mirror]
  split_ifs
  · push_cast; ring
  · rfl

/-- The block field of the reflected configuration. -/
theorem blockField_mirror (s : ℝ) {R : ℝ} (hR : 1 ≤ R) (σ : Site → Bool) :
    blockField s R (fun z => σ (mirror z)) = pullField timeReflection (blockField s R σ) := by
  refine field_ext fun f => ?_
  rw [pullField_apply, blockField_eq_tsum s hR, blockField_eq_tsum s hR,
    ← mirror_involutive.toPerm.tsum_eq fun z => f (scaled R z) * spin (σ (mirror z))]
  congr 1
  refine tsum_congr fun z => ?_
  change f (scaled R (mirror z)) * spin (σ (mirror (mirror z))) = _
  rw [mirror_mirror, scaled_mirror, pullTest_apply]

/-- The reflection of a cube. -/
def boxMirror (n : ℕ) (v : cube n) : cube n := ⟨mirror v, mirror_mem_cube.mpr v.2⟩

theorem extend_boxMirror (n : ℕ) (σ : cube n → Bool) :
    extend (cube n) (fun v => σ (boxMirror n v)) = fun z => extend (cube n) σ (mirror z) := by
  funext z
  by_cases hz : z ∈ cube n
  · have hz' : mirror z ∈ cube n := mirror_mem_cube.mpr hz
    simp only [extend, hz, hz', dite_true, boxMirror]
  · have hz' : mirror z ∉ cube n := fun h => hz (mirror_mem_cube.mp h)
    simp only [extend, hz, hz', dite_false]

variable {β : ℝ}

theorem isReflection_mirror (hβ : 0 ≤ β) (n : ℕ) (h : ℝ) :
    IsReflection (fun u v : cube n => coupling β u v) (fun _ => h) (boxMirror n)
      {v | (v : Site) 0 = 0} {v | 0 < (v : Site) 0} where
  nonneg u v := coupling_nonneg hβ _ _
  symm u v := coupling_comm β _ _
  involutive v := Subtype.ext (mirror_mirror v)
  coupling u v := coupling_mirror β u v
  field _ := rfl
  fixed v hv := by
    refine Subtype.ext (funext fun i => ?_)
    change mirror v i = (v : Site) i
    simp only [mirror]
    split_ifs with hi
    · have hv' : (v : Site) 0 = 0 := hv
      rw [hi, hv', neg_zero]
    · rfl
  mirror v hv := by
    have hv' : 0 < (v : Site) 0 := hv
    have hval : (boxMirror n v : Site) 0 = -(v : Site) 0 := by
      change mirror v 0 = _
      simp [mirror]
    constructor
    · intro h
      have h' : 0 < (boxMirror n v : Site) 0 := h
      omega
    · intro h
      have h' : (boxMirror n v : Site) 0 = 0 := h
      omega
  cover v := by
    have hval : (boxMirror n v : Site) 0 = -(v : Site) 0 := by
      change mirror v 0 = _
      simp [mirror]
    rcases lt_trichotomy ((v : Site) 0) 0 with h | h | h
    · refine Or.inr (Or.inr ?_)
      change 0 < (boxMirror n v : Site) 0
      omega
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  separated u hu v hv hv' := by
    have h1 : 0 < (u : Site) 0 := hu
    have h2 : ¬0 < (v : Site) 0 := hv
    have h3 : ¬(v : Site) 0 = 0 := hv'
    change coupling β u v = 0
    rw [coupling, if_neg]
    intro hadj
    have h4 : |(u : Site) 0 - (v : Site) 0| ≤ ∑ i, |(u : Site) i - (v : Site) i| :=
      Finset.single_le_sum (f := fun i => |(u : Site) i - (v : Site) i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ 0)
    rw [Adjacent] at hadj
    rw [hadj, abs_le] at h4
    omega

theorem stateExpect_add (β : ℝ) (g : Site → ℝ) {F G : (Site → Bool) → ℝ} (hF : Continuous F)
    (hG : Continuous G) :
    stateExpect β g (fun σ => F σ + G σ) = stateExpect β g F + stateExpect β g G :=
  integral_add (integrable_of_continuous hF _) (integrable_of_continuous hG _)

theorem stateExpect_sub (β : ℝ) (g : Site → ℝ) {F G : (Site → Bool) → ℝ} (hF : Continuous F)
    (hG : Continuous G) :
    stateExpect β g (fun σ => F σ - G σ) = stateExpect β g F - stateExpect β g G :=
  integral_sub (integrable_of_continuous hF _) (integrable_of_continuous hG _)

/-- `K` depends only on the spins with positive first coordinate. -/
def OnRight (K : (Site → Bool) → ℝ) : Prop :=
  ∀ σ τ : Site → Bool, (∀ z : Site, 0 < z 0 → σ z = τ z) → K σ = K τ

theorem OnRight.onSide {K : (Site → Bool) → ℝ} (hK : OnRight K) (n : ℕ) :
    OnSide {v : cube n | (v : Site) 0 = 0} {v | 0 < (v : Site) 0}
      fun σ => K (extend (cube n) σ) := fun σ τ h => by
  refine hK _ _ fun z hz => ?_
  by_cases hm : z ∈ cube n
  · simp only [extend, hm, dite_true]
    exact h ⟨z, hm⟩ (Or.inl hz)
  · simp only [extend, hm, dite_false]

theorem boxExpect_mirror_nonneg (hβ : 0 ≤ β) (n : ℕ) (h : ℝ) {K : (Site → Bool) → ℝ}
    (hK : OnRight K) :
    0 ≤ boxExpect β (cube n) (fun _ => h) fun σ => K (fun z => σ (mirror z)) * K σ := by
  have h1 := gibbsMean_reflect_nonneg (isReflection_mirror hβ n h) (hK.onSide n)
  simp only [extend_boxMirror] at h1
  exact h1

theorem boxExpect_mirror_symm (hβ : 0 ≤ β) (n : ℕ) (h : ℝ) {K K' : (Site → Bool) → ℝ}
    (hK : OnRight K) (hK' : OnRight K') :
    boxExpect β (cube n) (fun _ => h) (fun σ => K (fun z => σ (mirror z)) * K' σ)
      = boxExpect β (cube n) (fun _ => h) fun σ => K' (fun z => σ (mirror z)) * K σ := by
  have h1 := gibbsMean_reflect_mul (isReflection_mirror hβ n h) (hK.onSide n) (hK'.onSide n)
  have h2 := gibbsMean_reflect_mul (isReflection_mirror hβ n h) (hK'.onSide n) (hK.onSide n)
  simp only [extend_boxMirror] at h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  congr 1
  funext σ
  exact mul_comm _ _

theorem continuous_mirror : Continuous fun (σ : Site → Bool) z => σ (mirror z) :=
  continuous_pi fun z => continuous_apply (mirror z)

theorem stateExpect_mirror_nonneg (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (h : ℝ)
    {K : (Site → Bool) → ℝ} (hK : OnRight K) (hc : Continuous K) :
    0 ≤ stateExpect β (fun _ => h) fun σ => K (fun z => σ (mirror z)) * K σ :=
  ge_of_tendsto' (tendsto_boxExpect_cube hβ hplus _ ((hc.comp continuous_mirror).mul hc))
    fun n => boxExpect_mirror_nonneg hβ n h hK

theorem stateExpect_mirror_symm (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (h : ℝ)
    {K K' : (Site → Bool) → ℝ} (hK : OnRight K) (hc : Continuous K) (hK' : OnRight K')
    (hc' : Continuous K') :
    stateExpect β (fun _ => h) (fun σ => K (fun z => σ (mirror z)) * K' σ)
      = stateExpect β (fun _ => h) fun σ => K' (fun z => σ (mirror z)) * K σ :=
  tendsto_nhds_unique (tendsto_boxExpect_cube hβ hplus _ ((hc.comp continuous_mirror).mul hc'))
    ((tendsto_boxExpect_cube hβ hplus _ ((hc'.comp continuous_mirror).mul hc)).congr fun n =>
      boxExpect_mirror_symm hβ n h hK' hK)

/-! ### The limit -/

theorem CriticalInputs.tendsto_plus {Δ : ℝ} (hin : CriticalInputs Δ) :
    Tendsto (plusMean criticalCoupling) atTop (𝓝 0) :=
  tendsto_plusMean criticalCoupling_nonneg hin.limit.toZeroFieldMoments hin.plus

/-- A function of tests in the half space depends only on the spins there. -/
theorem onRight_blockField (s : ℝ) {R : ℝ} (hR : 1 ≤ R) {f : 𝓢(Space, ℝ)}
    (hf : tsupport f ⊆ {x | 0 < x 0}) {σ τ : Site → Bool} (h : ∀ z : Site, 0 < z 0 → σ z = τ z) :
    blockField s R σ f = blockField s R τ f := by
  rw [blockField_eq_tsum s hR, blockField_eq_tsum s hR]
  congr 1
  refine tsum_congr fun z => ?_
  by_cases hz : f (scaled R z) = 0
  · rw [hz, zero_mul, zero_mul]
  · have h1 : 0 < scaled R z 0 := hf (subset_tsupport f hz)
    have h2 : (0 : ℝ) < (z 0 : ℝ) := by
      have h3 : 0 < (z 0 : ℝ) / R := h1
      exact (div_pos_iff_of_pos_right (by linarith)).mp h3
    rw [h z (by exact_mod_cast h2)]

theorem IsHalfSpaceCylinder.onRight {F : TemperedField → ℂ} (hF : IsHalfSpaceCylinder F) (s : ℝ)
    {R : ℝ} (hR : 1 ≤ R) {σ τ : Site → Bool} (h : ∀ z : Site, 0 < z 0 → σ z = τ z) :
    F (blockField s R σ) = F (blockField s R τ) := by
  obtain ⟨n, f, φ, -, hf, -, -, rfl⟩ := hF
  exact congrArg φ (funext fun i => onRight_blockField s hR (hf i) h)

end IsingMag
