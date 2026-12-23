-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Definitions

/-!
# Further definitions of the library

Objects that the proofs use and the main statements do not: the covariance of the state in a field, some exponents,
the bounds that make a sum over the lattice a tempered distribution (`exists_smear`), and the odds estimate at the
critical coupling in the form that the proofs use (`ConditionalOdds`).
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate InnerProductSpace

namespace IsingMag

/-! ### Finite Ising models -/

section Finite

variable {V : Type*} [Fintype V]

variable [DecidableEq V]

/-- The mean of the spin at `x`. -/
noncomputable def spinMean (J : V → V → ℝ) (g : V → ℝ) (x : V) : ℝ :=
  gibbsMean J g (fun σ => spin (σ x))

end Finite

/-! ### Pressure and zeros -/

/-- The partition polynomial of the free box `Λ` in the variable `w = exp (-2 h)`: the coefficient
of `w ^ j` collects the configurations with `j` minus spins. -/
noncomputable def zeroPolynomial (β : ℝ) (Λ : Finset Site) : Polynomial ℂ :=
  ∑ σ : Λ → Bool, Polynomial.monomial (Finset.univ.filter fun v => σ v = false).card
    ((weight (fun u v : Λ => coupling β u v) (fun _ => 0) σ : ℝ) : ℂ)

/-- The average of `F ((1 - Re w) / 2)` over the roots `w` of the partition polynomial, counted with
multiplicity.  For a root `w = exp (-2 i θ)` on the unit circle this is `F (sin² θ)`. -/
noncomputable def zeroAverage (β : ℝ) (Λ : Finset Site) (F : ℝ → ℝ) : ℝ :=
  ((zeroPolynomial β Λ).roots.map fun w => F ((1 - w.re) / 2)).sum / Λ.card

/-! ### The infinite-volume state in a magnetic field -/

/-- The average `A_r = r⁻³ ∑_{|x| ≤ r} G(x)` for real `r > 0`. -/
noncomputable def realAverage (corr : (k : ℕ) → (Fin k → Site) → ℝ) (r : ℝ) : ℝ :=
  (∑ x ∈ cube ⌊r⌋₊, corr 2 ![0, x]) / r ^ 3

/-! ### The exponents -/

/-- `y_h = 3 - Δ`. -/
noncomputable def yh (Δ : ℝ) : ℝ := 3 - Δ

/-- `p = Δ / y_h`. -/
noncomputable def pExp (Δ : ℝ) : ℝ := Δ / yh Δ

/-- `α = (1 + p) / 2`. -/
noncomputable def alphaExp (Δ : ℝ) : ℝ := (1 + pExp Δ) / 2

/-- `b_R = R³ / s_R`. -/
noncomputable def bScale (s : ℝ → ℝ) (R : ℝ) : ℝ := R ^ 3 / s R

/-! ### Random distributions -/

/-- The decay that is used for test functions. -/
noncomputable def decay (x : Space) : ℝ := (1 + ‖x‖) ^ (-(4 : ℝ))

/-- The decay is positive. -/
theorem decay_pos (x : Space) : 0 < decay x := Real.rpow_pos_of_pos (by positivity) _

/-- The decay is summable over the lattice of mesh `1 / R`, for `R ≥ 1`. -/
theorem summable_decay {R : ℝ} (hR : 1 ≤ R) : Summable fun z : Site => decay (scaled R z) := by
  let L := Submodule.span ℤ (range (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
  have hmem (z : Site) : scaled 1 z ∈ L := by
    refine (Module.Basis.mem_span_iff_repr_mem ℤ _ _).mpr fun i => ⟨z i, by simp [scaled]⟩
  have hinj : Function.Injective fun z : Site => (⟨scaled 1 z, hmem z⟩ : L) := fun u v h => by
    funext i
    simpa [scaled] using congrArg (fun x : L => (x : Space) i) h
  have h := ZLattice.summable_norm_rpow L (-4) (by rw [ZLattice.rank ℝ L]; norm_num)
  refine ((h.comp_injective hinj).mul_left (R ^ 4)).of_norm_bounded_eventually ?_
  filter_upwards [(Set.finite_singleton (0 : Site)).compl_mem_cofinite] with z hz
  have hpos : 0 < ‖scaled 1 z‖ := norm_pos_iff.mpr fun h0 =>
    hz (hinj (Subtype.ext (h0.trans (by ext; simp [scaled]))))
  have hs : scaled R z = R⁻¹ • scaled 1 z := by ext; simp [scaled, div_eq_inv_mul]
  rw [Real.norm_of_nonneg (decay_pos _).le, decay, hs, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_left zero_le_one)
    (by norm_num)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) hpos.le, Real.inv_rpow (by positivity),
    Real.rpow_neg (by positivity), inv_inv]
  norm_cast

/-- A Schwartz function times a spin is bounded by a fixed seminorm times `decay`. -/
theorem norm_schwartz_mul_spin_le (f : 𝓢(Space, ℝ)) (x : Space) (b : Bool) :
    ‖f x * spin b‖ ≤ 2 ^ 4 * (Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℝ Space ℝ) f
      * decay x := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4, 0)) (k := 4) (n := 0)
    le_rfl le_rfl f x
  have hspin : ‖f x * spin b‖ = |f x| := by cases b <;> simp [spin]
  have hdecay : decay x = ((1 + ‖x‖) ^ 4)⁻¹ := by
    rw [decay, Real.rpow_neg (by positivity)]
    norm_cast
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  rwa [hspin, hdecay, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]

/-- The sum of a Schwartz function over the lattice of mesh `1 / R`, `R ≥ 1`, against spins
converges. -/
theorem summable_smear {R : ℝ} (hR : 1 ≤ R) (σ : Site → Bool) (f : 𝓢(Space, ℝ)) :
    Summable fun z : Site => f (scaled R z) * spin (σ z) :=
  .of_norm_bounded ((summable_decay hR).mul_left _) fun z => norm_schwartz_mul_spin_le f _ (σ z)

/-- The smeared sum is additive in the test function. -/
theorem smear_add {R : ℝ} (hR : 1 ≤ R) (s : ℝ) (σ : Site → Bool) (f g : 𝓢(Space, ℝ)) :
    s⁻¹ * ∑' z : Site, (f + g) (scaled R z) * spin (σ z)
      = s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z)
        + s⁻¹ * ∑' z : Site, g (scaled R z) * spin (σ z) := by
  rw [← mul_add, ← (summable_smear hR σ f).tsum_add (summable_smear hR σ g)]
  simp only [SchwartzMap.add_apply, add_mul]

/-- The smeared sum is homogeneous in the test function. -/
theorem smear_smul (s R : ℝ) (σ : Site → Bool) (a : ℝ) (f : 𝓢(Space, ℝ)) :
    s⁻¹ * ∑' z : Site, (a • f) (scaled R z) * spin (σ z)
      = (RingHom.id ℝ) a • (s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z)) := by
  simp only [SchwartzMap.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left, RingHom.id_apply]
  ring

/-- The smeared sum is bounded by a seminorm of the test function. -/
theorem smear_bound {R : ℝ} (hR : 1 ≤ R) (s : ℝ) (σ : Site → Bool) :
    ∃ (S : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ f : 𝓢(Space, ℝ),
      ‖s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z)‖
        ≤ C * S.sup (schwartzSeminormFamily ℝ Space ℝ) f := by
  refine ⟨Finset.Iic (4, 0), |s⁻¹| * (2 ^ 4 * ∑' z : Site, decay (scaled R z)),
    mul_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (tsum_nonneg fun z => (decay_pos _).le)),
    fun f => ?_⟩
  have h := tsum_of_norm_bounded ((summable_decay hR).mul_left _).hasSum fun z =>
    norm_schwartz_mul_spin_le f (scaled R z) (σ z)
  rw [tsum_mul_left] at h
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_right_comm _ _ _).le) (norm_nonneg _)

/-- For `R ≥ 1` the sum over the lattice is a tempered distribution. -/
theorem exists_smear (s : ℝ) {R : ℝ} (hR : 1 ≤ R) (σ : Site → Bool) :
    ∃ T : StrongField, ∀ f, T f = s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z) :=
  ⟨SchwartzMap.mkCLMtoNormedSpace (fun f => s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z))
    (smear_add hR s σ) (smear_smul s R σ) (smear_bound hR s σ), fun _ => rfl⟩

theorem strongField_apply (s : ℝ) {R : ℝ} (hR : 1 ≤ R) (σ : Site → Bool) (f : 𝓢(Space, ℝ)) :
    strongField s R σ f = s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z) := by
  have h : 1 ≤ R ∧ ∃ T : StrongField, ∀ f, T f = s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z) :=
    ⟨hR, exists_smear s hR σ⟩
  rw [strongField, dif_pos h]
  exact h.2.choose_spec f

theorem strongField_of_not (s : ℝ) {R : ℝ} (hR : ¬ 1 ≤ R) (σ : Site → Bool) : strongField s R σ = 0 :=
  dif_neg fun h => hR h.1

/-! ### Point correlations -/

/-- The site `⌊R x⌋`, with the integer part taken in every coordinate. -/
noncomputable def latticePoint (R : ℝ) (x : Space) : Site := fun i => ⌊R * x i⌋

/-! ### The odds at one coupling -/

/-- The last clause of `WeakOdds` for one coupling `β` on all bonds and averages `avg r` for `A_r`: `B` has diameter
at most `C₁ L` and distance at least `c₁ L` from `D`. -/
structure ConditionalOdds (β : ℝ) (avg : ℕ → ℝ) : Prop where
  bounded_ratio : ∀ c₁ C₁ : ℝ, 0 < c₁ → 0 < C₁ → ∃ C : ℝ,
    ∀ (Λ B D : Finset Site) (g : Site → ℝ) (τ : Site → Bool),
    B ⊆ Λ → D ⊆ Λ → Disjoint B D → ∀ L : ℕ, 1 ≤ L →
    (∀ b ∈ B, ∀ b' ∈ B, dist b b' ≤ C₁ * L) → (∀ b ∈ B, ∀ d ∈ D, c₁ * L ≤ dist b d) →
      |logOdds (boxLaw β Λ g) B D τ| ≤ C

/-- The critical coupling on all bonds is a case of `WeakOdds`. -/
theorem WeakOdds.critical (h : WeakOdds) (h0 : 0 ≤ criticalCoupling) :
    ConditionalOdds criticalCoupling (cubeAverage criticalCorr) := by
  refine ⟨fun c₁ C₁ hc hC => ?_⟩
  obtain ⟨C, hC'⟩ := h.bounded_ratio c₁ C₁ hc hC
  refine ⟨C, fun Λ B D g τ => hC' (coupling criticalCoupling) ⟨fun u v => ?_, fun u v huv => ?_, fun u v huv => ?_⟩ Λ B D g τ⟩
  · have huv : Adjacent u v ↔ Adjacent v u := by simp only [Adjacent, abs_sub_comm]
    simp only [coupling, huv]
  · exact if_neg huv
  · simp only [coupling, if_pos huv]
    exact ⟨h0, le_rfl⟩

end IsingMag
