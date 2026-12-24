-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.RingGeometry
public import IsingMag.Thermal.LineAlgebra

/-!
# Local functions as vectors of `L²`

* `localClass μ F`: the class of the local function `F` in `L²(μ)`, with scalar products and norms.
* `evenSpace μ S`: the classes of the centred even functions of the spins in the finite set `S`.
* `lineChain_of_steps`: steps of the transport between consecutive sets form a chain that almost keeps
  a line.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace

namespace IsingMag

variable {μ : Measure (Site → Bool)} {F G : (Site → Bool) → ℝ}

theorem IsLocal.memLp [IsProbabilityMeasure μ] (hF : IsLocal F) : MemLp F 2 μ := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  exact MemLp.of_bound hF.continuous.aestronglyMeasurable M (Eventually.of_forall hM)

theorem IsLocal.add (hF : IsLocal F) (hG : IsLocal G) : IsLocal fun σ => F σ + G σ := by
  obtain ⟨m, hm⟩ := hF
  obtain ⟨n, hn⟩ := hG
  refine ⟨max m n, fun σ τ h => ?_⟩
  simp only
  rw [hm fun x hx => h x (cube_mono (le_max_left m n) hx),
    hn fun x hx => h x (cube_mono (le_max_right m n) hx)]

theorem IsLocal.const_mul (hF : IsLocal F) (c : ℝ) : IsLocal fun σ => c * F σ := by
  obtain ⟨m, hm⟩ := hF
  exact ⟨m, fun σ τ h => by simp only; rw [hm h]⟩

theorem IsLocal.sub_const (hF : IsLocal F) (c : ℝ) : IsLocal fun σ => F σ - c := by
  obtain ⟨m, hm⟩ := hF
  exact ⟨m, fun σ τ h => by simp only; rw [hm h]⟩

theorem IsLocal.abs (hF : IsLocal F) : IsLocal fun σ => |F σ| := by
  obtain ⟨m, hm⟩ := hF
  exact ⟨m, fun σ τ h => by simp only; rw [hm h]⟩

theorem IsLocal.prod_mul (hF : IsLocal F) (hG : IsLocal G) : IsLocal fun σ => F σ * G σ := by
  obtain ⟨m, hm⟩ := hF
  obtain ⟨n, hn⟩ := hG
  refine ⟨max m n, fun σ τ h => ?_⟩
  simp only
  rw [hm fun x hx => h x (cube_mono (le_max_left m n) hx),
    hn fun x hx => h x (cube_mono (le_max_right m n) hx)]

open scoped Classical in
/-- The class of `F` in `L²(μ)`, and zero if `F` is not square integrable. -/
noncomputable def localClass (μ : Measure (Site → Bool)) (F : (Site → Bool) → ℝ) : Lp ℝ 2 μ :=
  if h : MemLp F 2 μ then h.toLp F else 0

theorem coeFn_localClass [IsProbabilityMeasure μ] (hF : IsLocal F) : localClass μ F =ᵐ[μ] F := by
  rw [localClass, dif_pos hF.memLp]
  exact MemLp.coeFn_toLp _

theorem inner_localClass [IsProbabilityMeasure μ] (hF : IsLocal F) (hG : IsLocal G) :
    ⟪localClass μ F, localClass μ G⟫_ℝ = ∫ σ, F σ * G σ ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_localClass (μ := μ) hF, coeFn_localClass (μ := μ) hG] with σ h1 h2
  rw [h1, h2]
  exact mul_comm _ _

theorem norm_localClass [IsProbabilityMeasure μ] (hF : IsLocal F) :
    ‖localClass μ F‖ = stateNorm μ F := by
  rw [← Real.sqrt_sq (norm_nonneg (localClass μ F)), ← real_inner_self_eq_norm_sq,
    inner_localClass hF hF, stateNorm]
  simp only [sq]

theorem localClass_add [IsProbabilityMeasure μ] (hF : IsLocal F) (hG : IsLocal G) :
    localClass μ (fun σ => F σ + G σ) = localClass μ F + localClass μ G := by
  refine Lp.ext ?_
  filter_upwards [coeFn_localClass (μ := μ) hF, coeFn_localClass (μ := μ) hG,
    coeFn_localClass (μ := μ) (hF.add hG), Lp.coeFn_add (localClass μ F) (localClass μ G)]
    with σ h1 h2 h3 h4
  rw [h3, h4, Pi.add_apply, h1, h2]

theorem localClass_const_mul [IsProbabilityMeasure μ] (hF : IsLocal F) (c : ℝ) :
    localClass μ (fun σ => c * F σ) = c • localClass μ F := by
  refine Lp.ext ?_
  filter_upwards [coeFn_localClass (μ := μ) hF, coeFn_localClass (μ := μ) (hF.const_mul c),
    Lp.coeFn_smul c (localClass μ F)] with σ h1 h3 h4
  rw [h3, h4, Pi.smul_apply, h1, smul_eq_mul]

/-! ### The norm of local functions -/

theorem stateNorm_nonneg (μ : Measure (Site → Bool)) (F : (Site → Bool) → ℝ) : 0 ≤ stateNorm μ F :=
  Real.sqrt_nonneg _

theorem abs_integral_mul_le [IsProbabilityMeasure μ] (hF : IsLocal F) (hG : IsLocal G) :
    |∫ σ, F σ * G σ ∂μ| ≤ stateNorm μ F * stateNorm μ G := by
  rw [← inner_localClass hF hG, ← norm_localClass hF, ← norm_localClass hG]
  exact abs_real_inner_le_norm _ _

theorem stateNorm_add_le [IsProbabilityMeasure μ] (hF : IsLocal F) (hG : IsLocal G) :
    stateNorm μ (fun σ => F σ + G σ) ≤ stateNorm μ F + stateNorm μ G := by
  rw [← norm_localClass hF, ← norm_localClass hG, ← norm_localClass (hF.add hG), localClass_add hF hG]
  exact norm_add_le _ _

theorem stateNorm_const_mul (μ : Measure (Site → Bool)) (F : (Site → Bool) → ℝ) (c : ℝ) :
    stateNorm μ (fun σ => c * F σ) = |c| * stateNorm μ F := by
  simp only [stateNorm, mul_pow]
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem stateNorm_const [IsProbabilityMeasure μ] (c : ℝ) : stateNorm μ (fun _ => c) = |c| := by
  rw [stateNorm, integral_const]
  simp [Real.sqrt_sq_eq_abs]

theorem stateNorm_le_of_abs_le [IsProbabilityMeasure μ] (hF : IsLocal F) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ σ, |F σ| ≤ M) : stateNorm μ F ≤ M := by
  have h1 : ∫ σ, F σ ^ 2 ∂μ ≤ ∫ _σ : Site → Bool, M ^ 2 ∂μ := by
    refine integral_mono ?_ (integrable_const _) fun σ => sq_le_sq' (abs_le.mp (h σ)).1 (abs_le.mp (h σ)).2
    have h2 := (hF.prod_mul hF).integrable μ
    simpa only [sq] using h2
  rw [integral_const] at h1
  simp only [probReal_univ, one_smul] at h1
  exact (Real.sqrt_le_sqrt h1).trans (Real.sqrt_sq hM).le

theorem integral_abs_le_stateNorm [IsProbabilityMeasure μ] (hF : IsLocal F) :
    ∫ σ, |F σ| ∂μ ≤ stateNorm μ F := by
  have hone : IsLocal fun _ : Site → Bool => (1 : ℝ) := ⟨0, fun _ _ _ => rfl⟩
  have h := abs_integral_mul_le (μ := μ) hF.abs hone
  have h1 : stateNorm μ (fun σ => |F σ|) = stateNorm μ F := by simp only [stateNorm, sq_abs]
  rw [h1, stateNorm_const, abs_one, mul_one] at h
  simp only [mul_one] at h
  exact (le_abs_self _).trans h

/-! ### Centred even functions -/

theorem IsCentredEven.isLocal {S : Finset Site} (h : IsCentredEven μ (S : Set Site) F) : IsLocal F :=
  isLocal_of_dependsOn h.dep

theorem IsCentredEven.mono {S T : Set Site} (h : IsCentredEven μ S F) (hST : S ⊆ T) :
    IsCentredEven μ T F :=
  ⟨fun _ _ hs => h.dep fun x hx => hs x (hST hx), h.even, h.mean⟩

theorem IsCentredEven.add [IsProbabilityMeasure μ] {S : Finset Site}
    (hF : IsCentredEven μ (S : Set Site) F) (hG : IsCentredEven μ (S : Set Site) G) :
    IsCentredEven μ (S : Set Site) fun σ => F σ + G σ := by
  refine ⟨fun σ τ h => ?_, fun σ => ?_, ?_⟩
  · rw [hF.dep h, hG.dep h]
  · rw [hF.even, hG.even]
  · rw [integral_add (hF.isLocal.integrable μ) (hG.isLocal.integrable μ), hF.mean, hG.mean, add_zero]

theorem IsCentredEven.const_mul {S : Set Site} (hF : IsCentredEven μ S F) (c : ℝ) :
    IsCentredEven μ S fun σ => c * F σ := by
  refine ⟨fun σ τ h => ?_, fun σ => ?_, ?_⟩
  · rw [hF.dep h]
  · rw [hF.even]
  · rw [integral_const_mul, hF.mean, mul_zero]

/-- The classes of the centred even functions of the spins in `S`. -/
noncomputable def evenSpace (μ : Measure (Site → Bool)) [IsProbabilityMeasure μ] (S : Finset Site) :
    Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {v | ∃ F, IsCentredEven μ (S : Set Site) F ∧ v = localClass μ F}
  add_mem' := by
    rintro v w ⟨F, hF, rfl⟩ ⟨G, hG, rfl⟩
    exact ⟨_, hF.add hG, (localClass_add hF.isLocal hG.isLocal).symm⟩
  zero_mem' := by
    refine ⟨fun σ => 0 * (0 : ℝ), ⟨fun _ _ _ => rfl, fun _ => rfl, by simp⟩, ?_⟩
    rw [localClass_const_mul ⟨0, fun _ _ _ => rfl⟩, zero_smul]
  smul_mem' := by
    rintro c v ⟨F, hF, rfl⟩
    exact ⟨_, hF.const_mul c, (localClass_const_mul hF.isLocal c).symm⟩

theorem localClass_mem_evenSpace [IsProbabilityMeasure μ] {S : Finset Site}
    (hF : IsCentredEven μ (S : Set Site) F) : localClass μ F ∈ evenSpace μ S := ⟨F, hF, rfl⟩

/-- Steps of the transport between consecutive sets form a chain that almost keeps a line. -/
theorem lineChain_of_steps [IsProbabilityMeasure μ] {S : ℕ → Finset Site}
    {u : ℕ → (Site → Bool) → ℝ} {lam ε : ℝ} {m : ℕ} (hlam : 0 < lam) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 2000) (hu : ∀ k ≤ m, IsCentredEven μ (S k : Set Site) (u k))
    (hu1 : ∀ k ≤ m, stateNorm μ (u k) = 1)
    (h : ∀ k < m, TransportStep μ lam (ε ^ 2) (S k) (S (k + 1)) (u k) (u (k + 1))) :
    LineChain (fun k => evenSpace μ (S k)) (fun k => localClass μ (u k)) lam ε m where
  lam_pos := hlam
  eps_pos := hε
  eps_le := hε'
  mem k hk := localClass_mem_evenSpace (hu k hk)
  unit k hk := by rw [norm_localClass (hu k hk).isLocal, hu1 k hk]
  full k hk := by
    rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩
    rw [inner_localClass hF.isLocal hG.isLocal, norm_localClass hF.isLocal,
      norm_localClass hG.isLocal]
    exact (h k hk).full F G hF hG
  top k hk := by
    rw [inner_localClass (hu k hk.le).isLocal (hu (k + 1) hk).isLocal]
    exact (h k hk).top
  off k hk := by
    rintro _ ⟨F, hF, rfl⟩ h0
    rw [inner_localClass hF.isLocal (hu k hk.le).isLocal] at h0
    rw [inner_localClass hF.isLocal (hu (k + 1) hk).isLocal, norm_localClass hF.isLocal]
    obtain ⟨b, c, hb, hc, hbc, h1, -⟩ := (h k hk).off
    rw [Real.sqrt_sq hε.le] at hbc
    exact (h1 F hF h0).trans (mul_le_mul_of_nonneg_right (by linarith) (stateNorm_nonneg _ _))
  off' k hk := by
    rintro _ ⟨G, hG, rfl⟩ h0
    rw [inner_localClass hG.isLocal (hu (k + 1) hk).isLocal] at h0
    rw [inner_localClass (hu k hk.le).isLocal hG.isLocal, norm_localClass hG.isLocal]
    obtain ⟨b, c, hb, hc, hbc, -, h1⟩ := (h k hk).off
    rw [Real.sqrt_sq hε.le] at hbc
    exact (h1 G hG h0).trans (mul_le_mul_of_nonneg_right (by linarith) (stateNorm_nonneg _ _))
  rest k hk := by
    rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩ h0 h1
    rw [inner_localClass hF.isLocal (hu k hk.le).isLocal] at h0
    rw [inner_localClass hG.isLocal (hu (k + 1) hk).isLocal] at h1
    rw [inner_localClass hF.isLocal hG.isLocal, norm_localClass hF.isLocal,
      norm_localClass hG.isLocal]
    exact (h k hk).rest F G hF hG h0 h1

end IsingMag
