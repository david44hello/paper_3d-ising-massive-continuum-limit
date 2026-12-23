-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.ReflectionPositive
public import IsingMag.Lattice.Response

/-!
# Covariances of functions of the smeared field on the lattice

* `abs_covar_le_linear`: the covariance of two dominated functions is at most the covariance of
  their linear majorants (FKG with both signs).
* `stateExpect_translate`: the state in a constant field is invariant under translations.
* `dominated_smear`: a Lipschitz function of finitely many smears has a linear majorant.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap NNReal

namespace IsingMag

variable {β : ℝ}

/-! ### Linearity and the majorant -/

theorem covar_add_left (β : ℝ) (g : Site → ℝ) {F G K : (Site → Bool) → ℝ} (hF : Continuous F)
    (hG : Continuous G) (hK : Continuous K) :
    covar β g (fun σ => F σ + G σ) K = covar β g F K + covar β g G K := by
  have h1 : Continuous fun σ => F σ + G σ := by fun_prop
  have h2 : (fun σ => (F σ + G σ) * K σ) = fun σ => F σ * K σ + G σ * K σ := by
    funext σ; ring
  rw [covar_eq β g h1 hK, covar_eq β g hF hK, covar_eq β g hG hK, stateExpect_add β g hF hG, h2,
    stateExpect_add β g (F := fun σ => F σ * K σ) (G := fun σ => G σ * K σ) (hF.mul hK)
      (hG.mul hK)]
  ring

theorem covar_sub_left (β : ℝ) (g : Site → ℝ) {F G K : (Site → Bool) → ℝ} (hF : Continuous F)
    (hG : Continuous G) (hK : Continuous K) :
    covar β g (fun σ => F σ - G σ) K = covar β g F K - covar β g G K := by
  have h1 : Continuous fun σ => F σ - G σ := by fun_prop
  have h2 : (fun σ => (F σ - G σ) * K σ) = fun σ => F σ * K σ - G σ * K σ := by
    funext σ; ring
  rw [covar_eq β g h1 hK, covar_eq β g hF hK, covar_eq β g hG hK, stateExpect_sub β g hF hG, h2,
    stateExpect_sub β g (F := fun σ => F σ * K σ) (G := fun σ => G σ * K σ) (hF.mul hK)
      (hG.mul hK)]
  ring

theorem covar_symm (β : ℝ) (g : Site → ℝ) (F G : (Site → Bool) → ℝ) :
    covar β g F G = covar β g G F := ProbabilityTheory.covariance_comm _ _

theorem Dominated.continuous {A : Finset Site} {d : Site → ℝ} {F : (Site → Bool) → ℝ}
    (h : Dominated A d F) : Continuous F := (isLocal_of_dependsOn h.dependsOn).continuous

theorem linearSum_continuous (A : Finset Site) (d : Site → ℝ) : Continuous (linearSum A d) :=
  (isLocal_of_dependsOn (dependsOn_linearSum A d)).continuous

/-- FKG with both signs: the covariance of two dominated functions is at most the covariance of
their linear majorants. -/
theorem abs_covar_le_linear (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (g : Site → ℝ)
    {A B : Finset Site} {d e : Site → ℝ} {D E : (Site → Bool) → ℝ} (hD : Dominated A d D)
    (hE : Dominated B e E) :
    |covar β g D E| ≤ covar β g (linearSum A d) (linearSum B e) := by
  have hDc := hD.continuous
  have hEc := hE.continuous
  have hS := linearSum_continuous A d
  have hT := linearSum_continuous B e
  have p1 : Continuous fun σ => linearSum A d σ + D σ := by fun_prop
  have m1 : Continuous fun σ => linearSum A d σ - D σ := by fun_prop
  have p2 : Continuous fun σ => linearSum B e σ + E σ := by fun_prop
  have m2 : Continuous fun σ => linearSum B e σ - E σ := by fun_prop
  have h1 := covar_nonneg hβ hplus g p1 p2 hD.add_mono hE.add_mono
  have h2 := covar_nonneg hβ hplus g m1 m2 hD.sub_mono hE.sub_mono
  have h3 := covar_nonneg hβ hplus g p1 m2 hD.add_mono hE.sub_mono
  have h4 := covar_nonneg hβ hplus g m1 p2 hD.sub_mono hE.add_mono
  have right_add : ∀ {F : (Site → Bool) → ℝ}, Continuous F →
      covar β g F (fun σ => linearSum B e σ + E σ)
        = covar β g F (linearSum B e) + covar β g F E := fun {F} hF => by
    rw [covar_symm, covar_add_left β g hT hEc hF, covar_symm β g _ F, covar_symm β g E F]
  have right_sub : ∀ {F : (Site → Bool) → ℝ}, Continuous F →
      covar β g F (fun σ => linearSum B e σ - E σ)
        = covar β g F (linearSum B e) - covar β g F E := fun {F} hF => by
    rw [covar_symm, covar_sub_left β g hT hEc hF, covar_symm β g _ F, covar_symm β g E F]
  rw [covar_add_left β g hS hDc p2, right_add hS, right_add hDc] at h1
  rw [covar_sub_left β g hS hDc m2, right_sub hS, right_sub hDc] at h2
  rw [covar_add_left β g hS hDc m2, right_sub hS, right_sub hDc] at h3
  rw [covar_sub_left β g hS hDc p2, right_add hS, right_add hDc] at h4
  rw [abs_le]
  constructor <;> linarith

/-! ### Translations -/

theorem boxExpect_translate (β h : ℝ) {Λ Λ' : Finset Site} (a : Site)
    (hΛ : ∀ y, y ∈ Λ' ↔ y - a ∈ Λ) (F : (Site → Bool) → ℝ) :
    boxExpect β Λ' (fun _ => h) F = boxExpect β Λ (fun _ => h) fun σ => F fun z => σ (z - a) := by
  let e : Λ' ≃ Λ :=
    { toFun := fun v => ⟨v.1 - a, (hΛ _).mp v.2⟩
      invFun := fun w => ⟨w.1 + a, (hΛ _).mpr (by rw [add_sub_cancel_right]; exact w.2)⟩
      left_inv := fun v => by apply Subtype.ext; simp
      right_inv := fun w => by apply Subtype.ext; simp }
  rw [boxExpect, boxExpect, ← gibbsMean_relabel e (fun u v : Λ' => coupling β u v)
    (fun u v : Λ => coupling β u v) (fun _ => h) (fun _ => h) (fun u v => ?_) fun _ => rfl]
  · congr 1
    funext σ
    refine congrArg F (funext fun z => ?_)
    by_cases hz : z ∈ Λ'
    · have hz' : z - a ∈ Λ := (hΛ z).mp hz
      simp only [extend, hz, hz', dite_true]
      refine congrArg σ (Subtype.ext ?_)
      change z = z - a + a
      rw [sub_add_cancel]
    · have hz' : z - a ∉ Λ := fun h => hz ((hΛ z).mpr h)
      simp only [extend, hz, hz', dite_false]
  · change coupling β _ _ = coupling β ((u : Site) - a) ((v : Site) - a)
    simp only [coupling, adjacent_sub]

/-- The state in a constant field is invariant under translations. -/
theorem stateExpect_translate (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (h : ℝ)
    (a : Site) {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    stateExpect β (constField h) F
      = stateExpect β (constField h) fun σ => F fun z => σ (z - a) := by
  have h1 := tendsto_boxExpect hβ hplus (constField h) (l := atTop)
    (Λ := fun n : ℕ => (cube n).image (· + a)) (G := fun _ => constField h) (fun m => by
      obtain ⟨M, hM⟩ := exists_cube_superset ((cube m).image (· - a))
      filter_upwards [eventually_ge_atTop M] with n hn y hy
      exact Finset.mem_image.mpr ⟨y - a, hM n hn (Finset.mem_image_of_mem _ hy),
        sub_add_cancel y a⟩) (fun _ => Eventually.of_forall fun _ _ _ => rfl) hF
  have hshift : Continuous fun (σ : Site → Bool) z => σ (z - a) :=
    continuous_pi fun z => continuous_apply (z - a)
  have h2 := tendsto_boxExpect_cube hβ hplus (constField h) (hF.comp hshift)
  refine tendsto_nhds_unique h1 (h2.congr fun n => (boxExpect_translate β h a (fun y => ?_) F).symm)
  constructor
  · intro hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    simpa using hw
  · intro hy
    exact Finset.mem_image.mpr ⟨y - a, hy, sub_add_cancel y a⟩

theorem covar_spin_translate (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (h : ℝ)
    (x y : Site) :
    covar β (constField h) (fun σ => spin (σ x)) (fun σ => spin (σ y))
      = covar β (constField h) (fun σ => spin (σ 0)) fun σ => spin (σ (y - x)) := by
  have h1 := stateExpect_translate hβ hplus h x
    ((continuous_spin_apply x).mul (continuous_spin_apply y))
  rw [covar_eq β _ (continuous_spin_apply x) (continuous_spin_apply y),
    covar_eq β _ (continuous_spin_apply 0) (continuous_spin_apply (y - x)),
    stateExpect_spin hβ hplus, stateExpect_spin hβ hplus, stateExpect_spin hβ hplus,
    stateExpect_spin hβ hplus]
  congr 1
  refine h1.trans ?_
  simp only [Pi.mul_apply, sub_self]

/-- The covariance of two linear combinations of spins. -/
theorem covar_linearSum_linearSum (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (h : ℝ)
    (A B : Finset Site) (d e : Site → ℝ) :
    covar β (constField h) (linearSum A d) (linearSum B e)
      = ∑ x ∈ A, ∑ y ∈ B, d x * e y
          * covar β (constField h) (fun σ => spin (σ 0)) fun σ => spin (σ (y - x)) := by
  rw [covar_linearSum_right hβ hplus _ (linearSum_continuous A d), Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [covar_symm, covar_linearSum_right hβ hplus _ (continuous_spin_apply y), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [covar_symm, covar_spin_translate hβ hplus]
  ring

/-! ### Smears -/

theorem blockField_sub_le {f : 𝓢(Space, ℝ)} (hf : HasCompactSupport f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) {s R : ℝ} (hs : 0 < s) (hR : 1 ≤ R) {A : Finset Site}
    (hA : testSites f R ⊆ A) {σ τ : Site → Bool} (h : σ ≤ τ) :
    |blockField s R τ f - blockField s R σ f|
      ≤ linearSum A (fun _ => s⁻¹ * M) τ - linearSum A (fun _ => s⁻¹ * M) σ := by
  rw [blockField_eq_sum s hR τ hf hA, blockField_eq_sum s hR σ hf hA, linearSum, linearSum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  have h1 : 0 ≤ spin (τ z) - spin (σ z) := sub_nonneg.mpr (spin_mono (h z))
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_pos (inv_pos.mpr hs)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hM _) (inv_pos.mpr hs).le) h1

/-- A Lipschitz function of finitely many smears has a linear majorant. -/
theorem dominated_smear {n : ℕ} {f : Fin n → 𝓢(Space, ℝ)} (hf : ∀ i, HasCompactSupport (f i))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i x, |f i x| ≤ M) {s R : ℝ} (hs : 0 < s) (hR : 1 ≤ R)
    {A : Finset Site} (hA : ∀ i, testSites (f i) R ⊆ A) {φ : (Fin n → ℝ) → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) :
    Dominated A (fun _ => K * (s⁻¹ * M)) fun σ => φ fun i => blockField s R σ (f i) := by
  have hd : 0 ≤ s⁻¹ * M := mul_nonneg (inv_pos.mpr hs).le hM0
  have key : ∀ σ τ : Site → Bool, σ ≤ τ →
      |(φ fun i => blockField s R τ (f i)) - φ fun i => blockField s R σ (f i)|
        ≤ linearSum A (fun _ => K * (s⁻¹ * M)) τ - linearSum A (fun _ => K * (s⁻¹ * M)) σ := by
    intro σ τ h
    have h0 : 0 ≤ linearSum A (fun _ => s⁻¹ * M) τ - linearSum A (fun _ => s⁻¹ * M) σ :=
      sub_nonneg.mpr (linearSum_mono A (fun _ _ => hd) h)
    have h1 := hφ.dist_le_mul (fun i => blockField s R τ (f i)) fun i => blockField s R σ (f i)
    have h2 : dist (fun i => blockField s R τ (f i)) (fun i => blockField s R σ (f i))
        ≤ linearSum A (fun _ => s⁻¹ * M) τ - linearSum A (fun _ => s⁻¹ * M) σ :=
      (dist_pi_le_iff h0).mpr fun i => by
        rw [Real.dist_eq]
        exact blockField_sub_le (hf i) (hM i) hs hR (hA i) h
    have h3 : linearSum A (fun _ => K * (s⁻¹ * M)) τ - linearSum A (fun _ => K * (s⁻¹ * M)) σ
        = K * (linearSum A (fun _ => s⁻¹ * M) τ - linearSum A (fun _ => s⁻¹ * M) σ) := by
      have h4 : ∀ ξ, linearSum A (fun _ => K * (s⁻¹ * M)) ξ
          = K * linearSum A (fun _ => s⁻¹ * M) ξ := fun ξ => by
        rw [linearSum, linearSum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h4, h4, mul_sub]
    rw [h3, ← Real.dist_eq]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 K.2)
  refine ⟨fun _ _ => mul_nonneg K.2 hd, fun σ τ h => ?_, fun σ τ h => ?_, fun σ τ h => ?_⟩
  · refine congrArg φ (funext fun i => ?_)
    rw [blockField_eq_sum s hR σ (hf i) (hA i), blockField_eq_sum s hR τ (hf i) (hA i)]
    exact Finset.sum_congr rfl fun z hz => by rw [h z hz]
  · have := abs_le.mp (key σ τ h)
    simp only
    linarith [this.1]
  · have := abs_le.mp (key σ τ h)
    simp only
    linarith [this.2]

/-- A common ball for the supports and a common bound of finitely many compactly supported tests. -/
theorem exists_ball_bound {n : ℕ} (f : Fin n → 𝓢(Space, ℝ)) (hf : ∀ i, HasCompactSupport (f i)) :
    ∃ ρ M : ℝ, 0 ≤ ρ ∧ 0 ≤ M ∧ (∀ i x, f i x ≠ 0 → ‖x‖ ≤ ρ) ∧ ∀ i x, |f i x| ≤ M := by
  have h1 : ∀ i, ∃ ρ : ℝ, ∀ x, f i x ≠ 0 → ‖x‖ ≤ ρ := fun i => by
    obtain ⟨ρ, hρ⟩ := (hf i).isCompact.isBounded.exists_norm_le
    exact ⟨ρ, fun x hx => hρ x (subset_tsupport _ hx)⟩
  have h2 : ∀ i, ∃ M : ℝ, ∀ x, |f i x| ≤ M := fun i => by
    obtain ⟨M, hM⟩ := (hf i).exists_bound_of_continuous (f i).continuous
    exact ⟨M, hM⟩
  choose ρ hρ using h1
  choose M hM using h2
  refine ⟨∑ i, |ρ i|, ∑ i, |M i|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i x hx => ?_, fun i x => ?_⟩
  · exact ((hρ i x hx).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |ρ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  · exact ((hM i x).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

theorem norm_reflection (x : Space) : ‖timeReflection x‖ = ‖x‖ := by
  have h : ∀ i, ‖timeReflection x i‖ = ‖x i‖ := fun i => by
    rw [timeReflection_coord]
    split_ifs
    · exact norm_neg _
    · rfl
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [h]

/-! ### Averages at real radii -/

theorem norm_site_ge (z : Site) : |(z 0 : ℝ)| ≤ ‖z‖ := by
  have h := norm_le_pi_norm z 0
  rwa [Int.norm_eq_abs] at h

/-! ### Decay -/

/-! ### The lower bound -/

end IsingMag
