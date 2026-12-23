-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.PointIntegrals

/-!
# Lists of tests that concentrate at a list of points

Lists of nonnegative tests whose supports shrink to the points of a list, and their images under the
inversion, scalings, rotations, translations and permutations.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace ContDiff

namespace IsingMag

/-- The lists `f n` of nonnegative tests concentrate at the points `X i` with the masses `c i`. -/
structure Concentrates {κ : Type*} (l : Filter κ) {k : ℕ} (f : κ → Fin k → OffTest)
    (X : Fin k → Space) (c : Fin k → ℝ) : Prop where
  nonneg : ∀ᶠ n in l, ∀ i y, 0 ≤ (f n i).1 y
  mass : ∀ i, Tendsto (fun n => ∫ y, (f n i).1 y) l (𝓝 (c i))
  supp : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ i, tsupport ((f n i).1 : Space → ℝ) ⊆ Metric.closedBall (X i) ε

section Basic

variable {κ : Type*} {l : Filter κ} {k : ℕ} {f : κ → Fin k → OffTest} {X : Fin k → Space}
  {c : Fin k → ℝ}

theorem Concentrates.comp (h : Concentrates l f X c) {κ' : Type*} {l' : Filter κ'} {u : κ' → κ}
    (hu : Tendsto u l' l) : Concentrates l' (fun n => f (u n)) X c :=
  ⟨hu.eventually h.nonneg, fun i => (h.mass i).comp hu, fun ε hε => hu.eventually (h.supp ε hε)⟩

theorem Concentrates.tendsto_integral (h : Concentrates l f X c) {Γ : (Fin k → Space) → ℝ}
    (hΓ : ContinuousAt Γ X)
    (hI : ∀ᶠ n in l, Integrable fun Y : Fin k → Space => (∏ i, (f n i).1 (Y i)) * Γ Y) :
    Tendsto (fun n => ∫ Y : Fin k → Space, (∏ i, (f n i).1 (Y i)) * Γ Y) l
      (𝓝 ((∏ i, c i) * Γ X)) :=
  tendsto_integral_concentrate (φ := fun n i => (f n i).1) h.nonneg
    (Eventually.of_forall fun n i => integrable_offTest (f n i)) h.mass (fun ε hε => by
      filter_upwards [h.supp ε hε] with n hn i y hy
      exact hn i (subset_tsupport _ hy)) hΓ hI

theorem Concentrates.eventually_subset (h : Concentrates l f X c) {U : Set Space} (hU : IsOpen U)
    (hX : ∀ i, X i ∈ U) : ∀ᶠ n in l, ∀ i, tsupport ((f n i).1 : Space → ℝ) ⊆ U := by
  have h1 : ∀ i, ∃ ε : ℝ, 0 < ε ∧ Metric.closedBall (X i) ε ⊆ U := fun i =>
    Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds (hX i))
  choose ε hε hεU using h1
  have h2 : ∀ᶠ n in l, ∀ i, tsupport ((f n i).1 : Space → ℝ) ⊆ Metric.closedBall (X i) (ε i) :=
    eventually_all.mpr fun i => (h.supp (ε i) (hε i)).mono fun n hn => hn i
  exact h2.mono fun n hn i => (hn i).trans (hεU i)

/-- One test: the integral against a function that is continuous at the point. -/
theorem Concentrates.tendsto_integral_one (h : Concentrates l f X c) (i : Fin k) {Γ : Space → ℝ}
    (hΓ : ContinuousAt Γ (X i)) (hI : ∀ᶠ n in l, Integrable fun y => (f n i).1 y * Γ y) :
    Tendsto (fun n => ∫ y, (f n i).1 y * Γ y) l (𝓝 (c i * Γ (X i))) := by
  have h1 : Concentrates l (fun n (_ : Fin 1) => f n i) (fun _ => X i) fun _ => c i :=
    ⟨h.nonneg.mono fun n hn _ => hn i, fun _ => h.mass i, fun ε hε =>
      (h.supp ε hε).mono fun n hn _ => hn i⟩
  have hmp := volume_preserving_funUnique (Fin 1) Space
  have heq : ∀ G : Space → ℝ, ∫ Y : Fin 1 → Space, G (Y 0) = ∫ y, G y := fun G =>
    hmp.integral_comp (MeasurableEquiv.funUnique (Fin 1) Space).measurableEmbedding G
  have h2 := h1.tendsto_integral (Γ := fun Y => Γ (Y 0))
    (ContinuousAt.comp (f := fun Y : Fin 1 → Space => Y 0) hΓ (continuous_apply 0).continuousAt)
    (hI.mono fun n hn => by
      simp only [Fin.prod_univ_one, Fin.isValue]
      exact (hmp.integrable_comp_emb
        (MeasurableEquiv.funUnique (Fin 1) Space).measurableEmbedding).mpr hn)
  simp only [Fin.prod_univ_one, Fin.isValue] at h2
  exact h2.congr fun n => heq fun y => (f n i).1 y * Γ y

theorem Concentrates.append {k' : ℕ} {g : κ → Fin k' → OffTest} {Y : Fin k' → Space}
    {d : Fin k' → ℝ} (hf : Concentrates l f X c) (hg : Concentrates l g Y d) :
    Concentrates l (fun n => Fin.append (f n) (g n)) (Fin.append X Y) (Fin.append c d) := by
  refine ⟨?_, fun i => ?_, fun ε hε => ?_⟩
  · filter_upwards [hf.nonneg, hg.nonneg] with n h1 h2 i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Fin.append_left] using h1 i
    · simpa only [Fin.append_right] using h2 i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Fin.append_left] using hf.mass i
    · simpa only [Fin.append_right] using hg.mass i
  · filter_upwards [hf.supp ε hε, hg.supp ε hε] with n h1 h2 i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Fin.append_left] using h1 i
    · simpa only [Fin.append_right] using h2 i

theorem Concentrates.perm (h : Concentrates l f X c) {k' : ℕ} (π : Fin k' → Fin k) :
    Concentrates l (fun n i => f n (π i)) (fun i => X (π i)) fun i => c (π i) :=
  ⟨h.nonneg.mono fun _ hn i => hn (π i), fun i => h.mass (π i), fun ε hε =>
    (h.supp ε hε).mono fun _ hn i => hn (π i)⟩

end Basic

section Maps

variable {Δ : ℝ} (hm : TestMaps Δ) {κ : Type*} {l : Filter κ} {k : ℕ} {f : κ → Fin k → OffTest}
  {X : Fin k → Space} {c : Fin k → ℝ}
include hm

theorem Concentrates.inv (h : Concentrates l f X c) (hX : ∀ i, X i ≠ 0) :
    Concentrates l (fun n i => invTest Δ (f n i)) (fun i => invPoint (X i))
      fun i => c i * ‖X i‖ ^ (-(2 * Δ)) := by
  refine ⟨?_, fun i => ?_, fun ε hε => ?_⟩
  · filter_upwards [h.nonneg] with n hn i y
    rcases eq_or_ne y 0 with rfl | hy
    · rw [offTest_zero_apply]
    · rw [invTest_apply hm _ hy]
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hn i _)
  · have hc : ContinuousAt (fun x : Space => ‖x‖ ^ (-(2 * Δ))) (X i) :=
      continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr (hX i)))
    have h1 := h.tendsto_integral_one i hc (Eventually.of_forall fun n => by
      have hcont : Continuous fun y => (f n i).1 y * ‖y‖ ^ (-(2 * Δ)) := by
        rw [continuous_iff_continuousAt]
        intro y
        by_cases hy : y = 0
        · subst hy
          refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds (f n i).2.2] with z hz
          rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
        · exact (continuous_offTest _).continuousAt.mul
            (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hy)))
      exact hcont.integrable_of_hasCompactSupport (f n i).2.1.mul_right)
    refine h1.congr fun n => ?_
    have h2 := integral_invTest hm (f n i) fun _ => 1
    simp only [mul_one] at h2
    exact h2.symm
  · have h1 : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ x, dist x (X i) ≤ δ → dist (invPoint x) (invPoint (X i)) ≤ ε :=
      fun i => by
        obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.mp (continuousAt_invPoint (hX i)) ε hε
        exact ⟨δ / 2, half_pos hδ, fun x hx => (h2 (hx.trans_lt (half_lt_self hδ))).le⟩
    choose δ hδ hδε using h1
    have h2 : ∀ᶠ n in l, ∀ i, tsupport ((f n i).1 : Space → ℝ) ⊆ Metric.closedBall (X i) (δ i) :=
      eventually_all.mpr fun i => (h.supp (δ i) (hδ i)).mono fun n hn => hn i
    filter_upwards [h2] with n hn i y hy
    have h3 := hδε i _ (hn i (mem_tsupport_invTest hm hy).2)
    rwa [invPoint_invPoint] at h3

theorem Concentrates.scale (h : Concentrates l f X c) {s : ℝ} (hs : 0 < s) :
    Concentrates l (fun n i => scaleTest Δ s (f n i)) (fun i => s • X i) fun i => s ^ Δ * c i := by
  refine ⟨?_, fun i => ?_, fun ε hε => ?_⟩
  · filter_upwards [h.nonneg] with n hn i y
    rw [scaleTest_apply hm hs]
    exact mul_nonneg (Real.rpow_nonneg hs.le _) (hn i _)
  · refine ((h.mass i).const_mul (s ^ Δ)).congr fun n => ?_
    simp only [scaleTest_apply hm hs]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume (fun y => (f n i).1 y) hs.le,
      finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_add hs]
    congr 1
    push_cast
    ring
  · filter_upwards [h.supp (s⁻¹ * ε) (by positivity)] with n hn i y hy
    have h1 := hn i (mem_tsupport_scaleTest hm hs hy)
    rw [Metric.mem_closedBall, dist_eq_norm] at h1 ⊢
    have h2 : y - s • X i = s • (s⁻¹ • y - X i) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [h2, norm_smul, Real.norm_of_nonneg hs.le]
    calc s * ‖s⁻¹ • y - X i‖ ≤ s * (s⁻¹ * ε) := by gcongr
      _ = ε := by field_simp

theorem Concentrates.rot (h : Concentrates l f X c) (g : Space ≃ₗᵢ[ℝ] Space) :
    Concentrates l (fun n i => rotTest g (f n i)) (fun i => g.symm (X i)) c := by
  refine ⟨?_, fun i => ?_, fun ε hε => ?_⟩
  · filter_upwards [h.nonneg] with n hn i y
    rw [rotTest_apply hm]
    exact hn i _
  · refine (h.mass i).congr fun n => ?_
    simp only [rotTest_apply hm]
    exact (g.measurePreserving.integral_comp g.toHomeomorph.measurableEmbedding
      fun y => (f n i).1 y).symm
  · filter_upwards [h.supp ε hε] with n hn i y hy
    have h1 := hn i (mem_tsupport_rotTest hm hy)
    rw [Metric.mem_closedBall] at h1 ⊢
    rwa [← g.dist_map, g.apply_symm_apply]

end Maps

/-! ### Existence -/

open Classical in
/-- A normalized nonnegative bump in the closed ball of radius `r` about `x`. -/
noncomputable def pointBump (x : Space) (r : ℝ) : OffTest :=
  if h : 0 < r ∧ r < ‖x‖ then (exists_bump h.1 h.2).choose else 0

theorem pointBump_spec {x : Space} {r : ℝ} (h1 : 0 < r) (h2 : r < ‖x‖) :
    (∀ y, 0 ≤ (pointBump x r).1 y) ∧ ∫ y, (pointBump x r).1 y = 1 ∧
      tsupport ((pointBump x r).1 : Space → ℝ) ⊆ Metric.closedBall x r := by
  rw [pointBump, dif_pos ⟨h1, h2⟩]
  exact (exists_bump h1 h2).choose_spec

/-- The bumps of the radii `ρ / (n + 2)` concentrate. -/
theorem concentrates_pointBump {k : ℕ} {X : Fin k → Space} {ρ : ℝ} (hρ : 0 < ρ)
    (hX : ∀ i, ρ < ‖X i‖) :
    Concentrates atTop (fun (n : ℕ) i => pointBump (X i) (ρ / (n + 2))) X fun _ => 1 := by
  have h1 : ∀ n : ℕ, 0 < ρ / (n + 2) := fun n => by positivity
  have h2 : ∀ (n : ℕ) i, ρ / (n + 2) < ‖X i‖ := fun n i =>
    (div_le_self hρ.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])).trans_lt (hX i)
  refine ⟨Eventually.of_forall fun n i => (pointBump_spec (h1 n) (h2 n i)).1, fun i => ?_,
    fun ε hε => ?_⟩
  · simp only [(pointBump_spec (h1 _) (h2 _ i)).2.1, tendsto_const_nhds_iff]
  · have h3 : Tendsto (fun n : ℕ => ρ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    filter_upwards [h3.eventually_le_const hε] with n hn i
    exact (pointBump_spec (h1 n) (h2 n i)).2.2.trans (Metric.closedBall_subset_closedBall hn)

/-- Moved tests concentrate at the moved points. -/
theorem Concentrates.exists_shift {κ : Type*} {l : Filter κ} {k : ℕ} {f : κ → Fin k → OffTest}
    {X : Fin k → Space} {c : Fin k → ℝ} (h : Concentrates l f X c) (a : Space)
    (hX : ∀ i, X i + a ≠ 0) :
    ∃ f' : κ → Fin k → OffTest, Concentrates l f' (fun i => X i + a) c ∧
      ∀ᶠ n in l, ∀ i x, (f' n i).1 x = (f n i).1 (x - a) := by
  classical
  have hs : ∀ n i, HasCompactSupport fun x => (f n i).1 (x - a) := fun n i =>
    (f n i).2.1.comp_homeomorph (Homeomorph.subRight a)
  have hts : ∀ n i x, x ∈ tsupport (fun x => (f n i).1 (x - a)) →
      x - a ∈ tsupport ((f n i).1 : Space → ℝ) := fun n i x hx => by
    refine tsupport_subset_of_eq_zero
      (C := (fun y => y - a) ⁻¹' tsupport ((f n i).1 : Space → ℝ))
      ((isClosed_tsupport _).preimage (continuous_id.sub continuous_const)) (fun y hy => ?_) hx
    exact image_eq_zero_of_notMem_tsupport hy
  let f' : κ → Fin k → OffTest := fun n i =>
    if h0 : (0 : Space) ∉ tsupport (fun x => (f n i).1 (x - a)) then
      mkOff (fun x => (f n i).1 (x - a)) ((contDiff_offTest _).comp (contDiff_id.sub contDiff_const))
        (hs n i) h0 else 0
  have hev : ∀ᶠ n in l, ∀ i, (0 : Space) ∉ tsupport (fun x => (f n i).1 (x - a)) := by
    filter_upwards [h.eventually_subset (U := {-a}ᶜ) isOpen_compl_singleton fun i h0 => hX i (by
      rw [mem_singleton_iff.mp h0, neg_add_cancel])] with n hn i h0
    have h1 := hn i (hts n i 0 h0)
    rw [zero_sub] at h1
    exact h1 rfl
  have heq : ∀ᶠ n in l, ∀ i x, (f' n i).1 x = (f n i).1 (x - a) := hev.mono fun n hn i x => by
    simp only [f', dif_pos (hn i)]
    exact mkOff_apply _ _ _ x
  refine ⟨f', ⟨?_, fun i => ?_, fun ε hε => ?_⟩, heq⟩
  · filter_upwards [h.nonneg, heq] with n h1 h2 i y
    rw [h2]
    exact h1 i _
  · refine (h.mass i).congr' ?_
    filter_upwards [heq] with n h2
    simp only [h2]
    exact (integral_sub_right_eq_self (fun y => (f n i).1 y) a).symm
  · filter_upwards [h.supp ε hε, heq] with n h1 h2 i y hy
    have h3 : ((f' n i).1 : Space → ℝ) = fun x => (f n i).1 (x - a) := funext (h2 i)
    rw [h3] at hy
    have h4 := h1 i (hts n i y hy)
    rw [Metric.mem_closedBall, dist_eq_norm] at h4 ⊢
    rwa [show y - (X i + a) = y - a - X i by abel]

end IsingMag
