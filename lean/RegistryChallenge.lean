-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# 3D Ising Field Theory Proven Unique with a Mass Gap Above the Curie Point

The definitions, and at the end the statements of Theorems 2.1, 7.1, 1.1 and 1.2 and Proposition 5.2 of this paper.  The
hypotheses are printed results of other papers on the same Ising model.  `PrintedResults` lists them, and none is a
result of this paper.  Distances between sites are maximum distances, if not said otherwise.

Conventions of Lean: `limUnder` has an arbitrary value if there is no limit.  A sum or an integral that does not
converge is `0`, and so are `x / 0`, `log 0`, the supremum of a set without an upper bound and the infimum of the empty
set.  The comments describe the case in which the limits, sums, integrals and quotients exist.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate InnerProductSpace

namespace IsingMag

/-! ### Finite Ising models -/

/-- The value `±1` of a Boolean spin. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

section Finite

variable {V : Type*} [Fintype V]

/-- The exponent of the Gibbs weight.  For a symmetric `J` with zero diagonal, half of the double sum over ordered
pairs counts every unordered pair of vertices once. -/
noncomputable def interaction (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) : ℝ :=
  (1 / 2) * ∑ u, ∑ v, J u v * (spin (σ u) * spin (σ v)) + ∑ u, g u * spin (σ u)

/-- The unnormalized Gibbs weight of a configuration. -/
noncomputable def weight (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) : ℝ := Real.exp (interaction J g σ)

theorem weight_pos (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) : 0 < weight J g σ := Real.exp_pos _

variable [DecidableEq V]

/-- The partition function. -/
noncomputable def partitionFn (J : V → V → ℝ) (g : V → ℝ) : ℝ := ∑ σ : V → Bool, weight J g σ
theorem partitionFn_pos (J : V → V → ℝ) (g : V → ℝ) : 0 < partitionFn J g :=
  Finset.sum_pos (fun σ _ => weight_pos J g σ) Finset.univ_nonempty

/-- The Gibbs expectation of an observable. -/
noncomputable def gibbsMean (J : V → V → ℝ) (g : V → ℝ) (F : (V → Bool) → ℝ) : ℝ :=
  (∑ σ : V → Bool, weight J g σ * F σ) / partitionFn J g

end Finite

/-! ### The cubic lattice -/

/-- The sites of the cubic lattice. -/
abbrev Site := Fin 3 → ℤ
/-- Nearest neighbours: the absolute coordinate differences add up to one. -/
def Adjacent (u v : Site) : Prop := ∑ i, |u i - v i| = 1
instance (u v : Site) : Decidable (Adjacent u v) := inferInstanceAs (Decidable (_ = _))
/-- The nearest-neighbour coupling of strength `β`. -/
def coupling (β : ℝ) (u v : Site) : ℝ := if Adjacent u v then β else 0

/-- The nearest neighbours of a site. -/
def neighbours (v : Site) : Finset Site :=
  (Fintype.piFinset fun i => Finset.Icc (v i - 1) (v i + 1)).filter (Adjacent v)

/-- The sites at maximum distance less than `r` from `x`. -/
def openCube (x : Site) (r : ℕ) : Finset Site := Fintype.piFinset fun i => Finset.Ioo (x i - r) (x i + r)
/-- The sites at maximum distance at most `r` from `z`. -/
def closedCube (z : Site) (r : ℕ) : Finset Site := Fintype.piFinset fun i => Finset.Icc (z i - r) (z i + r)
/-- The sites of maximum norm at most `n`. -/
def cube (n : ℕ) : Finset Site := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n
/-- The field that spins with values `τ` outside `Λ` exert on a site of `Λ`. -/
def boundaryField (β : ℝ) (Λ : Finset Site) (τ : Site → ℝ) (v : Site) : ℝ := β * ∑ u ∈ neighbours v \ Λ, τ u
/-- A configuration on `Λ`, continued by plus spins. -/
def extend (Λ : Finset Site) (σ : Λ → Bool) (x : Site) : Bool := if h : x ∈ Λ then σ ⟨x, h⟩ else true

/-- The Gibbs expectation in the finite box `Λ` under the external field `g`.  The box has a free boundary.  A
boundary condition `τ` enters through the field `boundaryField β Λ τ`. -/
noncomputable def boxExpect (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (F : (Site → Bool) → ℝ) : ℝ :=
  gibbsMean (fun u v : Λ => coupling β u v) (fun u : Λ => g u) (fun σ => F (extend Λ σ))

/-- The mean of the spin at `x` in the finite free box `Λ` under the external field `g`.  For `x` outside `Λ` the
value is `1`.  Spins outside `Λ` do not act on the box. -/
noncomputable def boxMean (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (x : Site) : ℝ :=
  boxExpect β Λ g (fun σ => spin (σ x))

/-- The mean of the central spin at zero field when all spins at maximum distance `r` are plus. -/
noncomputable def plusMean (β : ℝ) (r : ℕ) : ℝ := boxMean β (openCube 0 r) (boundaryField β (openCube 0 r) fun _ => 1) 0

/-- The critical coupling: the infimum of the couplings `β ≥ 0` at which the mean of the central spin with plus
boundary stays away from zero as the box grows. -/
noncomputable def criticalCoupling : ℝ := sInf {β : ℝ | 0 ≤ β ∧ ∃ c > 0, ∀ r, c ≤ plusMean β r}

/-- The correlation of the spins at the sites `z 0, …, z (k - 1)` in infinite volume at zero field, as the limit over
growing free cubes.  Sites may repeat. -/
noncomputable def stateCorr (β : ℝ) (k : ℕ) (z : Fin k → Site) : ℝ :=
  limUnder atTop fun n => boxExpect β (cube n) 0 fun σ => ∏ i, spin (σ (z i))

/-- The zero-field correlations of the critical model. -/
noncomputable def criticalCorr : (k : ℕ) → (Fin k → Site) → ℝ := stateCorr criticalCoupling

/-- The average `A_r = r⁻³ ∑_{|x| ≤ r} G(x)` of the pair function, for `r ≥ 1`. -/
noncomputable def cubeAverage (corr : (k : ℕ) → (Fin k → Site) → ℝ) (r : ℕ) : ℝ :=
  (∑ x ∈ cube r, corr 2 ![0, x]) / (r : ℝ) ^ 3

/-! ### Smeared spins and the critical scale -/

/-- Euclidean space `ℝ³`. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)
/-- The point `z / R`. -/
noncomputable def scaled (R : ℝ) (z : Site) : Space := WithLp.toLp 2 fun i => (z i : ℝ) / R
/-- The profile `g(x) = exp (-|x|²)` in the scale `s_R`. -/
noncomputable def gauss (x : Space) : ℝ := Real.exp (-‖x‖ ^ 2)

/-- The scale `s_R` for given correlations: the square root of the sum of `g(z / R) g(z' / R)` times the pair
correlation of `z` and `z'`.  At zero field spins have mean zero, and the sum is the variance of `∑ g(z / R) σ_z`. -/
noncomputable def blockScale (corr : (k : ℕ) → (Fin k → Site) → ℝ) (R : ℝ) : ℝ :=
  √(∑' z : Site × Site, gauss (scaled R z.1) * gauss (scaled R z.2) * corr 2 ![z.1, z.2])

/-- The scale `s_R` of the critical model at zero field, the unit of all critical fields here. -/
noncomputable def criticalScale : ℝ → ℝ := blockScale criticalCorr

/-- The joint moment of `X_R(f 0), …, X_R(f (k - 1))`, where `X_R(f) = s_R⁻¹ ∑ f(z / R) σ_z`. -/
noncomputable def latticeMoment (corr : (k : ℕ) → (Fin k → Site) → ℝ) (R : ℝ) {k : ℕ} (f : Fin k → Space → ℝ) : ℝ :=
  (blockScale corr R)⁻¹ ^ k * ∑' z : Fin k → Site, (∏ i, f i (scaled R (z i))) * corr k z

/-- The point `j e₁`. -/
def axisPoint (j : ℕ) : Site := Pi.single 0 (j : ℤ)

/-- The logarithm of the partition function of the free cube of radius `n` per site, at the constant field `h`. -/
noncomputable def pressureBox (β : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  Real.log (partitionFn (fun u v : cube n => coupling β u v) fun _ => h) / (cube n).card

/-! ### States in infinite volume -/

/-- Symmetric nearest-neighbour couplings with values in `[b₀, b₁]`. -/
structure IsCoupling (b₀ b₁ : ℝ) (J : Site → Site → ℝ) : Prop where
  symm : ∀ u v, J u v = J v u
  zero : ∀ u v, ¬ Adjacent u v → J u v = 0
  mem : ∀ u v, Adjacent u v → b₀ ≤ J u v ∧ J u v ≤ b₁

/-- The probabilities `weight σ / partition function` add up to one. -/
theorem isProbabilityMeasure_couplingSum (J : Site → Site → ℝ) (Λ : Finset Site) (g : Site → ℝ) :
    IsProbabilityMeasure (∑ σ : Λ → Bool, ENNReal.ofReal (weight (fun u v : Λ => J u v) (fun u : Λ => g u) σ
      / partitionFn (fun u v : Λ => J u v) fun u : Λ => g u) • Measure.dirac (extend Λ σ)) := by
  refine ⟨?_⟩
  have hZ := partitionFn_pos (fun u v : Λ => J u v) fun u : Λ => g u
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ => div_nonneg (weight_pos _ _ σ).le hZ.le, ← Finset.sum_div]
  exact (congrArg ENNReal.ofReal (div_self hZ.ne')).trans ENNReal.ofReal_one

/-- The Gibbs law of the free box `Λ` with the couplings `J` and the field `g`: `σ` has the probability `weight σ /
partition function`.  Outside `Λ` all spins are plus.  They do not act on the box. -/
noncomputable def couplingLaw (J : Site → Site → ℝ) (Λ : Finset Site) (g : Site → ℝ) :
    ProbabilityMeasure (Site → Bool) :=
  ⟨∑ σ : Λ → Bool, ENNReal.ofReal (weight (fun u v : Λ => J u v) (fun u : Λ => g u) σ
      / partitionFn (fun u v : Λ => J u v) fun u : Λ => g u) • Measure.dirac (extend Λ σ),
    isProbabilityMeasure_couplingSum J Λ g⟩

/-- The zero-field state in infinite volume: the limit of the laws of free cubes. -/
noncomputable def couplingState (J : Site → Site → ℝ) : ProbabilityMeasure (Site → Bool) :=
  limUnder atTop fun n => couplingLaw J (cube n) 0

/-- The Gibbs law of the free box `Λ` at the coupling `β` and the field `g`. -/
noncomputable def boxLaw (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) : ProbabilityMeasure (Site → Bool) :=
  couplingLaw (coupling β) Λ g

/-- The infinite-volume state in the external field `g`: the limit of the laws of free cubes. -/
noncomputable def fieldState (β : ℝ) (g : Site → ℝ) : ProbabilityMeasure (Site → Bool) :=
  limUnder atTop fun n => boxLaw β (cube n) g

/-- The infinite-volume state `P_h` at the critical coupling in the constant field `h`. -/
noncomputable def criticalState (h : ℝ) : ProbabilityMeasure (Site → Bool) := fieldState criticalCoupling fun _ => h

/-- The mean of `F` in the zero-field state with the couplings `J`. -/
noncomputable def couplingMean (J : Site → Site → ℝ) (F : (Site → Bool) → ℝ) : ℝ :=
  ∫ σ, F σ ∂(couplingState J : Measure (Site → Bool))

/-- `F` depends on finitely many spins. -/
def IsLocal (F : (Site → Bool) → ℝ) : Prop := ∃ m : ℕ, DependsOn F (cube m : Set Site)

/-! ### Random distributions -/

/-- Real tempered distributions with the topology of pointwise convergence. -/
abbrev TemperedField := 𝓢(Space, ℝ) →Lₚₜ[ℝ] ℝ
noncomputable instance : MeasurableSpace TemperedField := borel _
instance : BorelSpace TemperedField := ⟨rfl⟩
noncomputable instance : Inhabited TemperedField := ⟨0⟩

/-- Real tempered distributions, strong dual topology: uniform convergence on bounded sets of Schwartz functions. -/
abbrev StrongField := 𝓢(Space, ℝ) →L[ℝ] ℝ

noncomputable instance : MeasurableSpace StrongField := borel _
instance : BorelSpace StrongField := ⟨rfl⟩

/-- The same distribution in the space with the pointwise topology. -/
noncomputable def toPointwise (T : StrongField) : TemperedField :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) 𝓢(Space, ℝ) ℝ T

open scoped Classical in
/-- The distribution `f ↦ s⁻¹ ∑ f(z / R) σ_z` of a spin configuration, for `R ≥ 1`.  It exists for every `R ≥ 1`
(theorem `exists_smear` of the library), and its values fix it. -/
noncomputable def strongField (s R : ℝ) (σ : Site → Bool) : StrongField :=
  if h : 1 ≤ R ∧ ∃ T : StrongField, ∀ f, T f = s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z) then h.2.choose
  else 0

/-- The same distribution in the space with the pointwise topology. -/
noncomputable def blockField (s R : ℝ) (σ : Site → Bool) : TemperedField := toPointwise (strongField s R σ)

/-- The law of `X_R`, for `R ≥ 1`, in the infinite-volume state of the critical model at the field `t / s_R`. -/
noncomputable def magneticLaw (R t : ℝ) : ProbabilityMeasure TemperedField :=
  (criticalState (t / criticalScale R)).map (blockField (criticalScale R) R)

/-- The law of the continuum magnetic field `Φ_t`: the limit of the laws of `X_R` at the field `t / s_R`. -/
noncomputable def magneticLimit (t : ℝ) : ProbabilityMeasure TemperedField :=
  limUnder atTop fun R : ℝ => magneticLaw R t

/-- The joint cumulant (connected correlation) of `X 0, …, X (k - 1)`, `k ≥ 1`: the sum over all partitions of the
index set into `m` blocks of `(-1)^(m-1) (m-1)!` times the product of the moments of the blocks. -/
noncomputable def jointCumulant {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {k : ℕ} (X : Fin k → Ω → ℝ) : ℝ :=
  ∑ π : Finpartition (Finset.univ : Finset (Fin k)), (-1) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ) *
      ∏ B ∈ π.parts, ∫ ω, ∏ i ∈ B, X i ω ∂μ

/-- For a law `μ` with second moments: `Γ` is a finite measure on `ℝ³`, and the covariance of the field at the tests
`f` and `g` is the integral of `f(u) g(u + v)` over `du dΓ(v)`. -/
structure IsCovarianceMeasure (μ : Measure TemperedField) (Γ : Measure Space) : Prop where
  finite : IsFiniteMeasure Γ
  covariance : ∀ f g : 𝓢(Space, ℝ), ProbabilityTheory.covariance (fun ω : TemperedField => ω f) (fun ω => ω g) μ
      = ∫ v : Space, (∫ u : Space, f u * g (u + v)) ∂Γ

/-- For a law `μ` with all moments: `U` is the connected `(k + 1)`-point function of the law `μ` with the first point
moved to the origin: an integrable function of the `k` differences whose integral against the overlap of the tests is
the joint cumulant.  Such a function is unique up to null sets. -/
structure IsReducedCumulant (μ : Measure TemperedField) (k : ℕ) (U : (Fin k → Space) → ℝ) : Prop where
  integrable : Integrable U
  cumulant : ∀ f : Fin (k + 1) → 𝓢(Space, ℝ), jointCumulant μ (fun (i : Fin (k + 1)) (ω : TemperedField) => ω (f i))
      = ∫ v : Fin k → Space, (∫ u : Space, f 0 u * ∏ i : Fin k, f i.succ (u + v i)) * U v

/-! ### Rigid motions and dilations -/

theorem motion_temperate (g : Space ≃ᵃⁱ[ℝ] Space) : Function.HasTemperateGrowth ⇑g := by
  have h : ⇑g = fun x => (g.linearIsometryEquiv.toContinuousLinearEquiv : Space →L[ℝ] Space) x + g 0 :=
    funext fun x => by simpa using g.map_vadd 0 x
  exact h ▸ (ContinuousLinearMap.hasTemperateGrowth _).add (Function.HasTemperateGrowth.const _)

/-- The test function `f ∘ g` for a rigid motion `g`. -/
noncomputable def pullTest (g : Space ≃ᵃⁱ[ℝ] Space) : 𝓢(Space, ℝ) →L[ℝ] 𝓢(Space, ℝ) :=
  SchwartzMap.compCLMOfAntilipschitz ℝ (motion_temperate g) g.antilipschitzWith

/-- The distribution `f ↦ T (f ∘ g)` for a rigid motion `g`. -/
noncomputable def pullField (g : Space ≃ᵃⁱ[ℝ] Space) (T : TemperedField) : TemperedField :=
  PointwiseConvergenceCLM.precomp ℝ (pullTest g) T

/-- The reflection of the first coordinate, which plays the role of time. -/
noncomputable def timeReflection : Space ≃ᵃⁱ[ℝ] Space := (LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 3 =>
    if i = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ).toAffineIsometryEquiv

/-- The motion `x ↦ x - u e₁`.  Composition with it moves the support of a test function by `u e₁`. -/
noncomputable def timeShift (u : ℝ) : Space ≃ᵃⁱ[ℝ] Space :=
  AffineIsometryEquiv.constVAdd ℝ Space (-(EuclideanSpace.single 0 u))

/-- The test function `x ↦ f (x / b)` for `b ≠ 0`. -/
noncomputable def dilateTest (b : ℝ) : 𝓢(Space, ℝ) →L[ℝ] 𝓢(Space, ℝ) :=
  if hb : b ≠ 0 then SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.smulLeft (Units.mk0 b hb)⁻¹)
  else 0

/-! ### Reflection positivity, time evolution and gap -/

/-- A bounded continuous complex function of finitely many smears of the field with smooth compact tests supported in
the half space `x₁ > 0`. -/
def IsHalfSpaceCylinder (F : TemperedField → ℂ) : Prop := ∃ (n : ℕ) (f : Fin n → 𝓢(Space, ℝ)) (φ : (Fin n → ℝ) → ℂ),
    (∀ i, HasCompactSupport (f i)) ∧ (∀ i, tsupport (f i) ⊆ {x | 0 < x 0}) ∧
      Continuous φ ∧ (∃ C, ∀ y, ‖φ y‖ ≤ C) ∧ F = fun T => φ fun i => T (f i)

/-- Sums of such functions are such functions. -/
theorem IsHalfSpaceCylinder.add {F G : TemperedField → ℂ} (hF : IsHalfSpaceCylinder F)
    (hG : IsHalfSpaceCylinder G) : IsHalfSpaceCylinder (F + G) := by
  obtain ⟨n, f, φ, hf, hf', hφ, ⟨C, hC⟩, rfl⟩ := hF
  obtain ⟨m, g, ψ, hg, hg', hψ, ⟨D, hD⟩, rfl⟩ := hG
  exact ⟨n + m, Fin.append f g, fun y => φ (fun i => y (Fin.castAdd m i)) + ψ fun i => y (Fin.natAdd n i),
    Fin.addCases (by simpa using hf) (by simpa using hg), Fin.addCases (by simpa using hf') (by simpa using hg'),
    by fun_prop, ⟨C + D, fun y => (norm_add_le _ _).trans (add_le_add (hC _) (hD _))⟩, by funext T; simp⟩

/-- The zero function is such a function. -/
theorem IsHalfSpaceCylinder.zero : IsHalfSpaceCylinder 0 :=
  ⟨0, Fin.elim0, 0, fun i => i.elim0, fun i => i.elim0, continuous_const, ⟨0, by simp⟩, rfl⟩

/-- Multiples of such functions are such functions. -/
theorem IsHalfSpaceCylinder.smul (c : ℂ) {F : TemperedField → ℂ} (hF : IsHalfSpaceCylinder F) :
    IsHalfSpaceCylinder (c • F) := by
  obtain ⟨n, f, φ, hf, hf', hφ, ⟨C, hC⟩, rfl⟩ := hF
  exact ⟨n, f, fun y => c * φ y, hf, hf', by fun_prop, ⟨‖c‖ * C, fun y => (norm_mul c (φ y)).trans_le
    (mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _))⟩, rfl⟩

/-- The constant function one is such a function. -/
theorem IsHalfSpaceCylinder.one : IsHalfSpaceCylinder fun _ => 1 :=
  ⟨0, Fin.elim0, fun _ => 1, fun i => i.elim0, fun i => i.elim0, continuous_const, ⟨1, by simp⟩, rfl⟩

/-- The complex vector space of these functions. -/
def halfSpaceCylinders : Submodule ℂ (TemperedField → ℂ) where
  carrier := {F | IsHalfSpaceCylinder F}
  add_mem' hF hG := IsHalfSpaceCylinder.add hF hG
  zero_mem' := IsHalfSpaceCylinder.zero
  smul_mem' c _ hF := IsHalfSpaceCylinder.smul c hF

/-- The constant function one, which becomes the vacuum. -/
def oneCylinder : halfSpaceCylinders := ⟨fun _ => 1, IsHalfSpaceCylinder.one⟩

/-- The Hilbert space and the time evolution of a law `μ` on distributions.  Every `F` in `halfSpaceCylinders` gives a
vector `vec F`, the scalar product of `vec F` and `vec G` is the mean of `(Θ F) G`, where `Θ F` is the complex
conjugate of `F` with reflected tests, these vectors are dense, and `T u` translates supports by `u e₁`.  The
operators `T u` for `u ≥ 0` form a strongly continuous semigroup of symmetric contractions.  If `H` is complete, as in
`HasMassGap`, then `T u = exp (-u A)` with a nonnegative self-adjoint generator `A`, which is not constructed here. -/
structure IsTimeEvolution (μ : Measure TemperedField) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (vec : halfSpaceCylinders →ₗ[ℂ] H) (T : ℝ → H →L[ℂ] H) : Prop where
  inner_vec : ∀ F G : halfSpaceCylinders, ⟪vec F, vec G⟫_ℂ = ∫ ω, conj (F.1 (pullField timeReflection ω)) * G.1 ω ∂μ
  dense : DenseRange vec
  shift : ∀ u, 0 ≤ u → ∀ F G : halfSpaceCylinders,
    (∀ ω, G.1 ω = F.1 (pullField (timeShift u) ω)) → T u (vec F) = vec G
  semigroup : ∀ u v, 0 ≤ u → 0 ≤ v → T (u + v) = T u ∘L T v
  symmetric : ∀ u, 0 ≤ u → ∀ v w, ⟪T u v, w⟫_ℂ = ⟪v, T u w⟫_ℂ
  contraction : ∀ u, 0 ≤ u → ‖T u‖ ≤ 1
  strongly_continuous : ∀ v, ContinuousOn (fun u => T u v) (Ici 0)

/-- The time evolution of the law `μ` has a simple vacuum and the gap `m`: the only invariant vectors are the
multiples of the vacuum `Ω = vec 1`, and on the orthogonal complement of `Ω` the norm of `T u = exp (-u A)` is exactly
`exp (-m u)`.  So `m` is the infimum of the spectrum of `A` there, and for `m > 0` it is a gap in the proper sense. -/
def HasMassGap (μ : Measure TemperedField) (m : ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (vec : halfSpaceCylinders →ₗ[ℂ] H) (T : ℝ → H →L[ℂ] H),
    IsTimeEvolution μ vec T ∧ (∀ v, (∀ u, 0 ≤ u → T u v = v) → ∃ c : ℂ, v = c • vec oneCylinder) ∧
      ∀ u, 0 ≤ u → IsLUB {r : ℝ | ∃ v, ⟪vec oneCylinder, v⟫_ℂ = 0 ∧ ‖v‖ ≤ 1 ∧ r = ‖T u v‖} (Real.exp (-(m * u)))

/-! ### Below the critical coupling -/

/-- The pair function `G_β(x)` of the zero-field state. -/
noncomputable def thermalPair (β : ℝ) (x : Site) : ℝ := stateCorr β 2 ![0, x]
/-- The susceptibility `χ`, the sum of the pair function. -/
noncomputable def thermalChi (β : ℝ) : ℝ := ∑' x : Site, thermalPair β x

/-- The second moment correlation length `ξ`: `ξ² = ∑ |x|² G_β(x) / (6 χ)`, for the Euclidean norm and `0 ≤ β < β_c`. -/
noncomputable def thermalLength (β : ℝ) : ℝ := √((∑' x : Site, ‖scaled 1 x‖ ^ 2 * thermalPair β x) / (6 * thermalChi β))

/-- The inverse `1 / ξ_exp` of the exponential correlation length along an axis. -/
noncomputable def thermalMass (β : ℝ) : ℝ := limUnder atTop fun n : ℕ => -Real.log (thermalPair β (axisPoint n)) / n

/-- The field unit `√(χ ξ³)`. -/
noncomputable def thermalScale (β : ℝ) : ℝ := √(thermalChi β * thermalLength β ^ 3)
/-- `U_r = r³ A_r`, the sum of the critical pair function over the cube of radius `r ≥ 1`. -/
noncomputable def cubeSum (r : ℕ) : ℝ := (r : ℝ) ^ 3 * cubeAverage criticalCorr r

/-- The pair function at `β` is at most `δ A_r` below the critical one, at all maximum distances `1 ≤ r ≤ R`. -/
def IsStableThrough (β δ : ℝ) (R : ℕ) : Prop := ∀ (x : Site) (r : ℕ), 1 ≤ r → r ≤ R → ‖x‖ = r →
    criticalCorr 2 ![0, x] - thermalPair β x ≤ δ * cubeAverage criticalCorr r

/-- The scale `N`: the first integer through which the pair function is not stable at tolerance `δ`, `0` if none. -/
noncomputable def firstLoss (β δ : ℝ) : ℕ := sInf {R : ℕ | ¬ IsStableThrough β δ R}

/-- The law of the rescaled magnetization field `𝒳_t` at `β = β_c - t`, for `ξ ≥ 1`. -/
noncomputable def thermalLaw (β : ℝ) : ProbabilityMeasure StrongField :=
  (fieldState β 0).map (strongField (thermalScale β) (thermalLength β))

/-- The pressure per site in infinite volume at the coupling `β` and the constant field `h`. -/
noncomputable def pressure (β h : ℝ) : ℝ := limUnder atTop fun n => pressureBox β n h

/-- The magnetization in infinite volume at the coupling `β` and the constant field `h`. -/
noncomputable def thermalMagnetization (β h : ℝ) : ℝ :=
  ∫ σ : Site → Bool, spin (σ 0) ∂(fieldState β fun _ => h : Measure (Site → Bool))

/-! ### The radial space of the critical field -/

/-- The joint moment of the critical field on the tests `f 0, …, f (k - 1)`, in the units of `s_R`. -/
noncomputable def criticalMoment {k : ℕ} (f : Fin k → 𝓢(Space, ℝ)) : ℝ :=
  limUnder atTop fun R : ℝ => latticeMoment criticalCorr R fun i => ⇑(f i)

/-- A smooth test with compact support in the open unit ball without its centre. -/
def BallTest (f : 𝓢(Space, ℝ)) : Prop := HasCompactSupport f ∧ tsupport f ⊆ {x | x ≠ 0 ∧ ‖x‖ < 1}
/-- A smooth test with compact support that does not contain the origin. -/
def OffZero (f : 𝓢(Space, ℝ)) : Prop := HasCompactSupport f ∧ (0 : Space) ∉ tsupport f

/-- `f'` is the test of the inverted field: `f' x = |x| ^ (2 Δ - 6) f (x / |x|²)`. -/
def IsInverted (Δ : ℝ) (f f' : 𝓢(Space, ℝ)) : Prop :=
  ∀ x : Space, x ≠ 0 → f' x = ‖x‖ ^ (2 * Δ - 6) * f ((‖x‖ ^ 2)⁻¹ • x)

/-- `f'` is the test of the field scaled by `s`: `f' x = s ^ (Δ - 3) f (x / s)`. -/
def IsScaled (Δ s : ℝ) (f f' : 𝓢(Space, ℝ)) : Prop := ∀ x : Space, f' x = s ^ (Δ - 3) * f (s⁻¹ • x)

section Radial

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The real radial space: `vec k f` is the vector of the product of the smeared spins with the tests `f 0, …, f (k -
1)` in the unit ball.  The scalar product is the moment of the inverted first list together with the second list, and
these vectors span a dense subspace.  That `H` is complete is a separate hypothesis. -/
structure IsRadialSpace (Δ : ℝ) (vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H) : Prop where
  inner_vec : ∀ (k l : ℕ) (f f' : Fin k → 𝓢(Space, ℝ)) (g : Fin l → 𝓢(Space, ℝ)),
    (∀ i, BallTest (f i)) → (∀ i, IsInverted Δ (f i) (f' i)) → (∀ i, BallTest (g i)) →
      ⟪vec k f, vec l g⟫_ℝ = criticalMoment (Fin.append f' g)
  dense : (Submodule.span ℝ {v | ∃ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
    (∀ i, BallTest (f i)) ∧ v = vec k f}).topologicalClosure = ⊤

variable (Δ : ℝ) (vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H)

/-- The vacuum, the vector of the empty product. -/
def vacuum : H := vec 0 Fin.elim0

/-- `v` is an eigenvector of the radial Hamiltonian `D` with eigenvalue `E`, or zero: the pairings with products
scaled by `0 < s ≤ 1` carry the factor `s ^ E`. -/
def HasEnergy (E : ℝ) (v : H) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ (k : ℕ) (f f' : Fin k → 𝓢(Space, ℝ)), (∀ i, BallTest (f i)) →
    (∀ i, IsScaled Δ s (f i) (f' i)) → ⟪v, vec k f'⟫_ℝ = s ^ E * ⟪v, vec k f⟫_ℝ

/-- `v` is even under spin reversal: it is orthogonal to all products of odd order. -/
def IsSpinEven (v : H) : Prop := ∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)), Odd k → (∀ i, BallTest (f i)) → ⟪v, vec k f⟫_ℝ = 0
/-- `v` is odd under spin reversal: it is orthogonal to all products of even order. -/
def IsSpinOdd (v : H) : Prop := ∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)), Even k → (∀ i, BallTest (f i)) → ⟪v, vec k f⟫_ℝ = 0

/-- `v` is invariant under all rotations and reflections that fix the origin. -/
def IsRotationInvariant (v : H) : Prop :=
  ∀ (g : Space ≃ₗᵢ[ℝ] Space) (k : ℕ) (f f' : Fin k → 𝓢(Space, ℝ)), (∀ i, BallTest (f i)) →
    (∀ i x, f' i x = f i (g x)) → ⟪v, vec k f'⟫_ℝ = ⟪v, vec k f⟫_ℝ

/-- `v` is primary, that is, annihilated by the special conformal generators: its pairing with a product does not
change if the product is translated inside the unit ball. -/
def IsPrimary (v : H) : Prop := ∀ (a : Space) (k : ℕ) (f f' : Fin k → 𝓢(Space, ℝ)), (∀ i, BallTest (f i)) →
    (∀ i, BallTest (f' i)) → (∀ i x, f' i x = f i (x - a)) → ⟪v, vec k f'⟫_ℝ = ⟪v, vec k f⟫_ℝ

/-- The pairing of a scalar `v` of energy `E` with two spins at `x ≠ y` is `C |x - y| ^ (E - 2 Δ)`. -/
def HasPairCoupling (E : ℝ) (v : H) (C : ℝ) : Prop :=
  ∀ f g : 𝓢(Space, ℝ), BallTest f → BallTest g → Disjoint (tsupport f) (tsupport g) → ⟪v, vec 2 ![f, g]⟫_ℝ
      = C * ∫ p : Space × Space, f p.1 * g p.2 * ‖p.1 - p.2‖ ^ (E - 2 * Δ)

/-- The strictly positive energies of vectors that are even under spin reversal. -/
def evenEnergies : Set ℝ := {E | 0 < E ∧ ∃ w : H, w ≠ 0 ∧ HasEnergy Δ vec E w ∧ IsSpinEven vec w}

/-! ### Printed results on the radial space -/

/-- T. C. Huang, Hexagon 2612.02399v2, Theorem 35.5: the radial Hamiltonian has pure point spectrum in `[0, ∞)` with
finite multiplicities and no finite accumulation point. -/
def DiscreteEnergies : Prop := ∃ (J : Type) (e : HilbertBasis J ℝ H) (lam : J → ℝ), (∀ j, 0 ≤ lam j) ∧
    (∀ j, HasEnergy Δ vec (lam j) (e j)) ∧ ∀ L : ℝ, {j | lam j ≤ L}.Finite

/-- T. C. Huang, Hexagon 2612.02399v2, Lemma 35.3: on the even vectors off the vacuum the energies are at least `2 Δ`.
On the odd vectors off the state `σ` of a single spin, of energy `Δ`, they are at least `Δ + c` for some `c > 0`. -/
structure FirstStates : Prop where
  even : ∀ (E : ℝ) (v : H), v ≠ 0 → HasEnergy Δ vec E v → IsSpinEven vec v →
    (E = 0 ∧ ∃ a : ℝ, v = a • vacuum vec) ∨ 2 * Δ ≤ E
  odd : ∃ (σ : H) (c : ℝ), 0 < c ∧ σ ≠ 0 ∧ HasEnergy Δ vec Δ σ ∧ IsSpinOdd vec σ ∧
    ∀ (E : ℝ) (v : H), v ≠ 0 → HasEnergy Δ vec E v → IsSpinOdd vec v → (E = Δ ∧ ∃ a : ℝ, v = a • σ) ∨ Δ + c ≤ E

/-- The derivative of a test in the direction `i`. -/
def IsDerivative (i : Fin 3) (f f' : 𝓢(Space, ℝ)) : Prop := ∀ x : Space, f' x = fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The rotation derivative `x_j ∂_i f - x_i ∂_j f` of a test. -/
def IsRotationDerivative (i j : Fin 3) (f f' : 𝓢(Space, ℝ)) : Prop :=
  ∀ x : Space, f' x = x j * fderiv ℝ f x (EuclideanSpace.single i 1) - x i * fderiv ℝ f x (EuclideanSpace.single j 1)

/-- T. C. Huang, Hexagon 2612.02399v2, (35.11) and (35.12): translations `P i`, special conformal generators `K i` and
rotations `J i j` act on the eigenvectors of the radial Hamiltonian, `P i` raises the energy by one, `K i` is its
adjoint, and `[K i, P j] = 2 δ_ij D - 2 J i j`.  On products `P i` is the derivative of the points and `J i j` is `x_j
∂_i - x_i ∂_j`.  Here both are moved to the tests by partial integration. -/
def ConformalGenerators : Prop := ∃ (P K : Fin 3 → H → H) (J : Fin 3 → Fin 3 → H → H),
    (∀ (i : Fin 3) (E : ℝ) (v : H), HasEnergy Δ vec E v →
      HasEnergy Δ vec (E + 1) (P i v) ∧ HasEnergy Δ vec (E - 1) (K i v)) ∧
    (∀ (i j : Fin 3) (E : ℝ) (v : H), HasEnergy Δ vec E v → HasEnergy Δ vec E (J i j v)) ∧
    (∀ (i : Fin 3) (E E' : ℝ) (u v : H), HasEnergy Δ vec E u → HasEnergy Δ vec E' v → ⟪P i u, v⟫_ℝ = ⟪u, K i v⟫_ℝ) ∧
    (∀ (i j : Fin 3) (E : ℝ) (v : H), HasEnergy Δ vec E v →
      K i (P j v) - P j (K i v) = (if i = j then (2 * E) • v else 0) - (2 : ℝ) • J i j v) ∧
    (∀ (i : Fin 3) (E : ℝ) (v : H), HasEnergy Δ vec E v → ∀ (k : ℕ) (f f' : Fin k → 𝓢(Space, ℝ)),
      (∀ l, BallTest (f l)) → (∀ l, IsDerivative i (f l) (f' l)) →
        ⟪K i v, vec k f⟫_ℝ = -∑ l, ⟪v, vec k (Function.update f l (f' l))⟫_ℝ) ∧
    ∀ (i j : Fin 3) (E : ℝ) (v : H), HasEnergy Δ vec E v → ∀ (k : ℕ) (f f' : Fin k → 𝓢(Space, ℝ)),
      (∀ l, BallTest (f l)) → (∀ l, IsRotationDerivative i j (f l) (f' l)) →
        ⟪J i j v, vec k f⟫_ℝ = ∑ l, ⟪v, vec k (Function.update f l (f' l))⟫_ℝ

/-- D. Goel, Hexagon 2612.03280v1, Proposition 3.1, without its bounds for the energy and without the word primary,
which are not needed: there is a first positive even energy `E`, and at energy `E` some vector that is invariant under
rotations and reflections has a nonzero pairing with a pair of spins. -/
def ScalarAtFirstEnergy : Prop := ∃ E : ℝ, IsLeast (evenEnergies Δ vec) E ∧
    ∃ v : H, HasEnergy Δ vec E v ∧ IsSpinEven vec v ∧ IsRotationInvariant vec v ∧
      ∃ f g : 𝓢(Space, ℝ), BallTest f ∧ BallTest g ∧ Disjoint (tsupport f) (tsupport g) ∧ ⟪v, vec 2 ![f, g]⟫_ℝ ≠ 0

end Radial

/-- T. C. Huang, Hexagon 2612.02399v2, Theorem 1.1, the parts on the correlation functions, on the inversion `x ↦ x /
|x|²` and on radial reflection: the moments have locally integrable densities that are real analytic at distinct
points, they are invariant under inversion with the weight of a scalar of dimension `Δ`, and the form `(f, g) ↦
E[(inverted f) g]` on the products in the unit ball is positive. -/
structure CriticalCorrelations (Δ : ℝ) : Prop where
  density : ∀ k : ℕ, ∃ S : (Fin k → Space) → ℝ, AnalyticOnNhd ℝ S {x | Function.Injective x} ∧
    ∀ f : Fin k → 𝓢(Space, ℝ), (∀ i, HasCompactSupport (f i)) → Integrable (fun x => (∏ i, f i (x i)) * S x) ∧
      criticalMoment f = ∫ x : Fin k → Space, (∏ i, f i (x i)) * S x
  inversion : ∀ (k : ℕ) (f f' : Fin k → 𝓢(Space, ℝ)), (∀ i, OffZero (f i)) →
    (∀ i, IsInverted Δ (f i) (f' i)) → criticalMoment f' = criticalMoment f
  radial_nonneg : ∀ (n : ℕ) (c : Fin n → ℝ) (k : Fin n → ℕ) (f f' : (a : Fin n) → Fin (k a) → 𝓢(Space, ℝ)),
    (∀ a i, BallTest (f a i)) → (∀ a i, IsInverted Δ (f a i) (f' a i)) →
      0 ≤ ∑ a, ∑ b, c a * c b * criticalMoment (Fin.append (f' a) (f b))

/-! ### Printed results on the critical model -/

/-- T. C. Huang, Hexagon 2612.02399v2, Theorem 1.1, the parts used here, for given correlations `corr` and spin
dimension `Δ`: all joint moments of `X_R` on Schwartz functions converge as `R → ∞`, and the two-point function of the
limit is `c |x - y|^(-2 Δ)` with `c > 0` and `1 / 2 < Δ < 3 / 4`. -/
structure ZeroFieldMoments (corr : (k : ℕ) → (Fin k → Site) → ℝ) (Δ : ℝ) : Prop where
  lower : 1 / 2 < Δ
  upper : Δ < 3 / 4
  moments : ∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
    ∃ L : ℝ, Tendsto (fun R => latticeMoment corr R fun i => ⇑(f i)) atTop (𝓝 L)
  pair : ∃ c : ℝ, 0 < c ∧ ∀ f g : 𝓢(Space, ℝ), Tendsto (fun R => latticeMoment corr R ![⇑f, ⇑g]) atTop
      (𝓝 (c * ∫ x : Space × Space, f x.1 * g x.2 * ‖x.1 - x.2‖ ^ (-(2 * Δ))))

/-- T. C. Huang, Hexagon 2612.02399v2, Theorem 1.1: besides the convergence of all moments and the two-point function
(`ZeroFieldMoments`), the limit has Euclidean symmetry, and its fourth cumulant is strictly negative on four nonzero
nonnegative smooth compactly supported tests.  At zero field the moments of odd order vanish, so the fourth cumulant
is the fourth moment minus the three products of two-point functions. -/
structure ZeroFieldLimit (corr : (k : ℕ) → (Fin k → Site) → ℝ) (Δ : ℝ) : Prop extends ZeroFieldMoments corr Δ where
  euclidean : ∀ (g : Space ≃ᵃⁱ[ℝ] Space) (k : ℕ) (f f' : Fin k → 𝓢(Space, ℝ)), (∀ i x, f' i x = f i (g x)) → ∀ L : ℝ,
      Tendsto (fun R => latticeMoment corr R fun i => ⇑(f i)) atTop (𝓝 L) →
      Tendsto (fun R => latticeMoment corr R fun i => ⇑(f' i)) atTop (𝓝 L)
  fourth_cumulant : ∀ f : Fin 4 → 𝓢(Space, ℝ), (∀ i, HasCompactSupport (f i)) →
    (∀ i x, 0 ≤ f i x) → (∀ i, ∃ x, f i x ≠ 0) →
    ∃ L : ℝ, L < 0 ∧ Tendsto (fun R => latticeMoment corr R (fun i => ⇑(f i))
      - latticeMoment corr R ![⇑(f 0), ⇑(f 1)] * latticeMoment corr R ![⇑(f 2), ⇑(f 3)]
      - latticeMoment corr R ![⇑(f 0), ⇑(f 2)] * latticeMoment corr R ![⇑(f 1), ⇑(f 3)]
      - latticeMoment corr R ![⇑(f 0), ⇑(f 3)] * latticeMoment corr R ![⇑(f 1), ⇑(f 2)])
      atTop (𝓝 L)

/-- T. C. Huang, Hexagon 2612.02399v2, Theorem 14.8, the upper bound in (14.18), for given correlations `corr` and
plus means `plus`: the mean of a central spin with plus boundary at distance `r ≥ 1` is at most `C √A_r`. -/
def PlusBoundaryBound (corr : (k : ℕ) → (Fin k → Site) → ℝ) (plus : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r → plus r ≤ C * √(cubeAverage corr r)

/-- T. C. Huang, Hexagon 2612.02399v2, (3.9): `G(x)` is comparable to `A_r` at `|x| = r ≥ 1`, in the maximum norm. -/
def PairAverageBound (corr : (k : ℕ) → (Fin k → Site) → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ (x : Site) (r : ℕ), 1 ≤ r → ‖x‖ = r →
    c * cubeAverage corr r ≤ corr 2 ![0, x] ∧ corr 2 ![0, x] ≤ C * cubeAverage corr r

/-- T. C. Huang, Hexagon 2612.02399v2, (1.4), from (5.13): for `1 ≤ r ≤ L` the ratio `A_r / A_L` lies between constant
multiples of `(L / r)^(1 + ε)` and `(L / r)^(3 / 2 - ξ)`, for some `ε, ξ > 0`. -/
def AverageRatioBound (corr : (k : ℕ) → (Fin k → Site) → ℝ) : Prop :=
  ∃ ε ξ c C : ℝ, 0 < ε ∧ 0 < ξ ∧ 0 < c ∧ ∀ r L : ℕ, 1 ≤ r → r ≤ L →
    c * ((L : ℝ) / r) ^ (1 + ε) ≤ cubeAverage corr r / cubeAverage corr L ∧
      cubeAverage corr r / cubeAverage corr L ≤ C * ((L : ℝ) / r) ^ (3 / 2 - ξ)

/-- The probability that the spins in `S` have the values `τ`. -/
noncomputable def assignmentMass (μ : Measure (Site → Bool)) (S : Finset Site) (τ : Site → Bool) : ℝ :=
  μ.real {σ | ∀ x ∈ S, σ x = τ x}

/-- The logarithm of `p(b, e) / (p_B(b) p_D(e))` for the assignments `b`, `e` of `τ` on the disjoint sets `B`, `D`. -/
noncomputable def logOdds (μ : Measure (Site → Bool)) (B D : Finset Site) (τ : Site → Bool) : ℝ :=
  Real.log (assignmentMass μ (B ∪ D) τ / (assignmentMass μ B τ * assignmentMass μ D τ))

/-- T. C. Huang, Hexagon 2612.02399v2, Corollary 14.10, first line of (14.21) and last sentence: the conditional odds
estimates hold for all free subgraphs with weakened bonds and any fields, with the averages of the critical state. -/
structure WeakOdds : Prop where
  exterior : ∃ K C : ℝ, ∀ J, IsCoupling 0 criticalCoupling J → ∀ (Λ B D : Finset Site)
    (g : Site → ℝ) (τ : Site → Bool), B ⊆ Λ → D ⊆ Λ → Disjoint B D → ∀ (x : Site) (u l : ℕ),
    1 ≤ u → K * u < l → (∀ b ∈ B, dist b x ≤ u) → (∀ d ∈ D, (l : ℝ) ≤ dist d x) →
      |logOdds (couplingLaw J Λ g) B D τ| ≤ C * √(cubeAverage criticalCorr l / cubeAverage criticalCorr u)
  bounded_ratio : ∀ c₁ C₁ : ℝ, 0 < c₁ → 0 < C₁ → ∃ C : ℝ, ∀ J, IsCoupling 0 criticalCoupling J →
    ∀ (Λ B D : Finset Site) (g : Site → ℝ) (τ : Site → Bool), B ⊆ Λ → D ⊆ Λ → Disjoint B D →
    ∀ l : ℕ, 1 ≤ l → (∀ b ∈ B, ∀ b' ∈ B, dist b b' ≤ C₁ * l) →
    (∀ b ∈ B, ∀ d ∈ D, c₁ * l ≤ dist b d) → |logOdds (couplingLaw J Λ g) B D τ| ≤ C

/-- The printed results on the critical model.  `odds` speaks about weaker couplings, too. -/
structure CriticalInputs (Δ : ℝ) : Prop where
  limit : ZeroFieldLimit criticalCorr Δ
  plus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling)
  pair : PairAverageBound criticalCorr
  ratio : AverageRatioBound criticalCorr
  odds : WeakOdds

/-! ### Printed results on the critical bond -/

/-- D. Goel, Hexagon 2612.03280v1, Theorem 1.1, second sentence, lower half: two critical bonds at distance `n` have a
covariance of at least `n ^ (-2 E - ε)`, for every `ε > 0` and large `n`.  The first sentence gives `1 < E < 2.71`. -/
structure BondLower (E : ℝ) : Prop where
  one_lt : 1 < E
  lt : E < 2.71
  bound : ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (n : ℕ) (x x' y y' : Site), n₀ ≤ n → dist x y = n →
    Adjacent x x' → Adjacent y y' → (n : ℝ) ^ (-(2 * E) - ε) ≤
      criticalCorr 4 ![x, x', y, y'] - criticalCorr 2 ![x, x'] * criticalCorr 2 ![y, y']

/-- The sites `y` with `s e^{-a} < |y - z| < s e^a` in the Euclidean norm. -/
def ringSet (a s : ℝ) (z : Site) : Set Site :=
  {y | s * Real.exp (-a) < ‖scaled 1 (y - z)‖ ∧ ‖scaled 1 (y - z)‖ < s * Real.exp a}

/-- Functions of the spins in `S` that are even under the flip of all spins and have mean zero. -/
structure IsCentredEven (μ : Measure (Site → Bool)) (S : Set Site) (F : (Site → Bool) → ℝ) : Prop where
  dep : DependsOn F S
  even : ∀ σ, (F fun x => !σ x) = F σ
  mean : ∫ σ, F σ ∂μ = 0

/-- The norm in `L²`. -/
noncomputable def stateNorm (μ : Measure (Site → Bool)) (F : (Site → Bool) → ℝ) : ℝ := √(∫ σ, F σ ^ 2 ∂μ)

/-- One step between two rings `S`, `S'` with the unit vectors `q`, `q'`: the transport of the centred even functions
has the norm `lam` up to `η`, almost keeps the line of `q`, and is at most `lam / 3` off these lines. -/
structure TransportStep (μ : Measure (Site → Bool)) (lam η : ℝ) (S S' : Set Site)
    (q q' : (Site → Bool) → ℝ) : Prop where
  full : ∀ f g, IsCentredEven μ S f → IsCentredEven μ S' g →
    |∫ σ, f σ * g σ ∂μ| ≤ (1 + η) * lam * stateNorm μ f * stateNorm μ g
  top : |∫ σ, q σ * q' σ ∂μ - lam| ≤ η * lam
  off : ∃ b c : ℝ, 0 ≤ b ∧ 0 ≤ c ∧ b + c ≤ 4 * √η * lam ∧ (∀ f, IsCentredEven μ S f → ∫ σ, f σ * q σ ∂μ = 0 →
      |∫ σ, f σ * q' σ ∂μ| ≤ b * stateNorm μ f) ∧
    ∀ g, IsCentredEven μ S' g → ∫ σ, g σ * q' σ ∂μ = 0 →
      |∫ σ, q σ * g σ ∂μ| ≤ c * stateNorm μ g
  rest : ∀ f g, IsCentredEven μ S f → IsCentredEven μ S' g → ∫ σ, f σ * q σ ∂μ = 0 →
    ∫ σ, g σ * q' σ ∂μ = 0 → |∫ σ, f σ * g σ ∂μ| ≤ lam / 3 * stateNorm μ f * stateNorm μ g

/-- The polynomial `P` in the smeared spins `s_s⁻¹ ∑ f i ((y - z) / s) σ_y`, in critical units. -/
noncomputable def smearPoly {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (f : Fin n → 𝓢(Space, ℝ)) (s : ℝ)
    (z : Site) (σ : Site → Bool) : ℝ :=
  MvPolynomial.eval (fun i => (criticalScale s)⁻¹ * ∑' y : Site, f i (scaled s (y - z)) * spin (σ y)) P

/-- The function `p`, centred and normalized in the law `μ`. -/
noncomputable def unitFunction (μ : Measure (Site → Bool)) (p : (Site → Bool) → ℝ) (σ : Site → Bool) : ℝ :=
  (p σ - ∫ τ, p τ ∂μ) / √(ProbabilityTheory.variance p μ)

/-- D. Goel, Hexagon 2612.03280v1, Lemma 3.2, in the case that the energy `E` has multiplicity one: one step of the
transport between two rings of ratio `L`, for large `L` and `s`, small `η`, `β` close to `β_c` and all couplings in
`[β, β_c]`, as long as the pair function at `β` is stable at tolerance `δ₀` through `100 L s`.  The last clause, a
lower bound for the variance of the polynomials, is printed in the proof of the lemma (p. 12: "Their centered Gram
matrices are uniformly close to the identity"), not in its statement. -/
def SimpleTransport (E : ℝ) : Prop := ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ ∃ (n : ℕ) (f : Fin n → 𝓢(Space, ℝ)) (P : MvPolynomial (Fin n) ℝ)
      (s₀ δ₀ β₀ : ℝ), 0 < δ₀ ∧ β₀ < criticalCoupling ∧
      (∀ i, HasCompactSupport (f i) ∧ tsupport (f i) ⊆ {x | Real.exp (-a) < ‖x‖ ∧ ‖x‖ < Real.exp a}) ∧
      (∀ m ∈ P.support, Even (m.sum fun _ k => k)) ∧
      ∀ β : ℝ, β₀ ≤ β → β ≤ criticalCoupling → ∀ J, IsCoupling β criticalCoupling J →
      ∀ R : ℕ, IsStableThrough β δ₀ R → ∀ (z : Site) (s : ℝ), s₀ ≤ s → 100 * L * s ≤ R →
        TransportStep (couplingState J : Measure (Site → Bool)) ((L : ℝ) ^ (-E)) η
          (ringSet a s z) (ringSet a (L * s) z)
          (unitFunction (couplingState J : Measure (Site → Bool)) (smearPoly P f s z))
          (unitFunction (couplingState J : Measure (Site → Bool)) (smearPoly P f (L * s) z)) ∧
        1 / 2 ≤ ProbabilityTheory.variance (smearPoly P f s z) (couplingState J : Measure (Site → Bool))

/-! ### Printed results below the critical coupling -/

/-- The difference `D(F, B) = E[F | B+] - E[F | B-]` of the means of `F` with all spins of `B` plus and with all minus.
For increasing `F` in the ferromagnetic model it is the range of the conditional mean over the assignments of `B`. -/
noncomputable def pinnedRange (μ : Measure (Site → Bool)) (F : (Site → Bool) → ℝ) (B : Finset Site) : ℝ :=
  (∫ σ in {σ | ∀ x ∈ B, σ x = true}, F σ ∂μ) / μ.real {σ | ∀ x ∈ B, σ x = true}
    - (∫ σ in {σ | ∀ x ∈ B, σ x = false}, F σ ∂μ) / μ.real {σ | ∀ x ∈ B, σ x = false}

/-- The normalized block spin `Z_B = (|B| √a)⁻¹ ∑_{x ∈ B} σ_x`. -/
noncomputable def blockSpin (B : Finset Site) (a : ℝ) (σ : Site → Bool) : ℝ := (∑ x ∈ B, spin (σ x)) / (B.card * √a)

/-- D. Goel, Thermal critical exponents and hyperscaling proved for 3D Ising magnets, Hexagon 2612.03280v1, Lemma 2.3,
(2.2), for the zero-field state at a coupling `β ≤ β_c`: there is an integer `H ≥ 2` such that for every `a > 0` there
are a tolerance `δ > 0`, a finite `M` and `β₁ < β_c` with `D(F, B) ≤ a D(F, H B) + M Cov(F, Z_B)` for all
`β₁ ≤ β ≤ β_c`, all cubes `B` of radius `d ≥ 1` with `2 H d ≤ R`, if the pair function at `β` stays within `δ A_r` of
the critical one at all distances `r ≤ R`, and for all increasing `F` of finitely many spins outside `H B`. The print
also allows couplings between `β` and `β_c`, fields off `H B` and deletions outside. Here: one coupling, no field. -/
def ThermalOscillation : Prop := ∃ H : ℕ, 2 ≤ H ∧ ∀ a : ℝ, 0 < a → ∃ δ M β₁ : ℝ, 0 < δ ∧ β₁ < criticalCoupling ∧
    ∀ β : ℝ, β₁ ≤ β → β ≤ criticalCoupling → ∀ R : ℕ, IsStableThrough β δ R →
    ∀ (z : Site) (d : ℕ), 1 ≤ d → 2 * (H * d) ≤ R → ∀ F : (Site → Bool) → ℝ, Monotone F →
      (∃ T : Finset Site, DependsOn F T ∧ Disjoint T (closedCube z (H * d))) →
      pinnedRange (fieldState β 0) F (closedCube z d) ≤ a * pinnedRange (fieldState β 0) F (closedCube z (H * d))
          + M * ProbabilityTheory.covariance F (blockSpin (closedCube z d) (cubeAverage criticalCorr d))
              (fieldState β 0 : Measure (Site → Bool))

open scoped Classical in
/-- The indicator of the event that the spins in `S` have the values `τ`. -/
noncomputable def agreeOn (S : Set Site) (τ σ : Site → Bool) : ℝ := if ∀ x ∈ S, σ x = τ x then 1 else 0

/-- The mean of `F` given that the spins in `S` are those of `τ`. -/
noncomputable def condMean (μ : Measure (Site → Bool)) (S : Finset Site) (F : (Site → Bool) → ℝ)
    (τ : Site → Bool) : ℝ := (∫ σ, agreeOn (S : Set Site) τ σ * F σ ∂μ) / ∫ σ, agreeOn (S : Set Site) τ σ ∂μ

/-- The conditional mean in the zero-field state with the couplings `J`. -/
noncomputable def predict (J : Site → Site → ℝ) (S : Finset Site) (F : (Site → Bool) → ℝ) : (Site → Bool) → ℝ :=
  condMean (couplingState J : Measure (Site → Bool)) S F

/-- The mean of the spin at `i` in the zero-field state at `β`, given that all spins in `P` are plus. -/
noncomputable def plusPin (β : ℝ) (P : Finset Site) (i : Site) : ℝ :=
  predict (coupling β) P (fun σ => spin (σ i)) fun _ => true

/-- The average of the pair function of `i` and `y` over the sites `y` with `2 r ≤ |y - z| ≤ 6 r`. -/
noncomputable def bandPair (β : ℝ) (r : ℕ) (z i : Site) : ℝ :=
  (∑ y ∈ closedCube z (6 * r) \ openCube z (2 * r), thermalPair β (y - i))
    / (closedCube z (6 * r) \ openCube z (2 * r)).card

/-- H. Duminil-Copin and V. Tassion, arXiv:1502.03050v2, Theorem 2.1 (2), for the plus state there, whose pair
function is at least the one here.  Quoted in D. Goel, Hexagon 2612.03280v1, p. 2: "Strictly below `β_c`,
susceptibility is finite". -/
def FiniteSusceptibility : Prop := ∀ β : ℝ, 0 ≤ β → β < criticalCoupling → Summable (thermalPair β)

/-- D. Goel, Hexagon 2612.03280v1, formula (6.4), an estimate with its proof in Section 6.1, not a numbered theorem, for
the full lattice with `β` on all bonds, where the original loss is `K = 1` (p. 21: "The full graph has K = 1"), and for
`P` the closed cube of radius `r` about `z`, as assumed in Proposition 6.1: stability through `1000 r` at a small enough
fixed tolerance, `r` large enough, `β` close enough to `β_c`, and `|i - z| ≥ 8 r`. -/
def PlusPinBound : Prop := ∃ (C δ₁ β₁ : ℝ) (r₁ : ℕ), 0 < δ₁ ∧ β₁ < criticalCoupling ∧
    ∀ β : ℝ, β₁ ≤ β → β < criticalCoupling → ∀ r : ℕ, r₁ ≤ r → IsStableThrough β δ₁ (1000 * r) →
      ∀ z i : Site, 8 * (r : ℝ) ≤ ‖i - z‖ →
        plusPin β (closedCube z r) i ≤ C * bandPair β r z i / √(cubeAverage criticalCorr r)

/-- D. Goel, Hexagon 2612.03280v1, Proposition 6.1, formula (6.2): for one coupling `β` on all bonds: exponential
decay on the scale `r max(1, χ / U_r)`, under stability through `1000 r` at a sufficiently small fixed tolerance, for
`r` sufficiently large and `β` sufficiently close to `β_c`. -/
def StableTail : Prop := ∃ (C c δ₁ β₁ : ℝ) (r₁ : ℕ), 0 < c ∧ 0 < δ₁ ∧ β₁ < criticalCoupling ∧
    ∀ β : ℝ, β₁ ≤ β → β < criticalCoupling → ∀ r : ℕ, r₁ ≤ r → IsStableThrough β δ₁ (1000 * r) →
      ∀ z : Site, thermalPair β z ≤ C * Real.exp (-(c * ‖z‖ / (r * max 1 (thermalChi β / cubeSum r))))

/-- The three printed results together. -/
structure SubcriticalInputs : Prop where
  finite : FiniteSusceptibility
  pin : PlusPinBound
  tail : StableTail

/-- The linear combination of all spins with coefficients `d`. -/
noncomputable def spinSum (d : Site → ℝ) (σ : Site → Bool) : ℝ := ∑' z, d z * spin (σ z)

/-- The volume of the intersection of the cell `y + [0, 1)³` with the box `r [a, b)`, for `r ≥ 0`. -/
noncomputable def cellWeight (a b : Fin 3 → ℝ) (r : ℝ) (y : Site) : ℝ :=
  ∏ k, max 0 (min ((y k : ℝ) + 1) (r * b k) - max (y k : ℝ) (r * a k))

/-- The integral over the box `[a, b)` of the step field at the radius `r` about `z`, which has the value `b_r σ_(z +
y)`, `b_r = r³ / s_r`, on the cell `r⁻¹ (y + [0, 1)³)`. -/
noncomputable def boxReading (a b : Fin 3 → ℝ) (r : ℕ) (z : Site) (σ : Site → Bool) : ℝ :=
  spinSum (fun y => (criticalScale r)⁻¹ * cellWeight a b r (y - z)) σ

/-- Finitely many boxes in the collar `5/4 < |x| < 7/4` (maximum norm) and finitely many positive uniformly continuous
functions of the box integrals that add up to one. -/
structure IsReading {m I : ℕ} (a b : Fin m → Fin 3 → ℝ) (p : Fin I → (Fin m → ℝ) → ℝ) : Prop where
  ordered : ∀ k i, a k i ≤ b k i
  collar : ∀ (k : Fin m) (x : Fin 3 → ℝ), (∀ i, a k i ≤ x i ∧ x i ≤ b k i) → 5 / 4 < ‖x‖ ∧ ‖x‖ < 7 / 4
  uniform : ∀ c, UniformContinuous (p c)
  pos : ∀ c y, 0 < p c y
  sum : ∀ y, ∑ c, p c y = 1

/-- The value of the reading `c` in the configuration `σ`, at the radius `r` about `z`. -/
noncomputable def readingAt {m I : ℕ} (a b : Fin m → Fin 3 → ℝ) (p : Fin I → (Fin m → ℝ) → ℝ) (r : ℕ)
    (z : Site) (c : Fin I) (σ : Site → Bool) : ℝ := p c fun k => boxReading (a k) (b k) r z σ

/-- D. Goel, Hexagon 2612.03280v1, Lemma 2.6, formula (2.8), for one coupling `β` on all bonds, the inner region `|x|
≤ 1`, the exterior `|x| ≥ 2` and the collar `5/4 < |x| < 7/4`, for large `r`, `β ≤ β_c` close to `β_c` and stability
through `K r`.  There `P f = E[E[f | Y] | σ]` for a finite reading `Y` of the step field in the collar: rectangular
bins of finitely many box coordinates of the field plus independent Gaussian noise.  So `E[(P f) g] = ∑ E[f p_c] E[p_c
g] / E[p_c]` with `p_c(σ) = P(Y = c | σ)`, which is a positive, uniformly continuous function of the box integrals.
The print also allows couplings between `β` and `β_c`, all integrable tests, and adds that the joint probabilities of
the readings converge.  Of the reading only the properties in `IsReading` are kept here. -/
def FiniteReadings : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (m I : ℕ) (a b : Fin m → Fin 3 → ℝ) (p : Fin I → (Fin m → ℝ) → ℝ), IsReading a b p ∧
    ∃ (δ₀ β₀ : ℝ) (r₀ K : ℕ), 0 < δ₀ ∧ β₀ < criticalCoupling ∧
      ∀ β : ℝ, β₀ ≤ β → β ≤ criticalCoupling → ∀ r : ℕ, r₀ ≤ r → IsStableThrough β δ₀ (K * r) →
        ∀ (z : Site) (f g : (Site → Bool) → ℝ), DependsOn f (closedCube z r : Set Site) → IsLocal g →
          DependsOn g ((openCube z (2 * r) : Set Site)ᶜ) →
            |(couplingMean (coupling β) fun σ => f σ * g σ)
              - ∑ c, (couplingMean (coupling β) fun σ => f σ * readingAt a b p r z c σ)
                * (couplingMean (coupling β) fun σ => readingAt a b p r z c σ * g σ)
                  / couplingMean (coupling β) (readingAt a b p r z c)|
              ≤ ε * (couplingMean (coupling β) fun σ => |f σ|) * couplingMean (coupling β) fun σ => |g σ|

/-! ### The list of the printed results -/

/-- The printed results on a radial space of the critical field.  Section 35 of Huang's paper is written for one limit
law with conformal covariance.  By its Theorem 1.1 there is only one limit law, the critical field.  `scalar`, `bond`
and `transport` are results of D. Goel, Hexagon 2612.03280v1, the last two for the first positive even energy `E`.
`transport` is printed for a multiplicity of `E`.  It is used here for multiplicity one, the case by Theorem 2.1. -/
structure RadialResults {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (Δ : ℝ)
    (vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H) : Prop where
  discrete : DiscreteEnergies Δ vec
  first : FirstStates Δ vec
  generators : ConformalGenerators Δ vec
  scalar : ScalarAtFirstEnergy Δ vec
  bond : ∀ E : ℝ, IsLeast (evenEnergies Δ vec) E → BondLower E
  transport : ∀ E : ℝ, IsLeast (evenEnergies Δ vec) E →
    (∃ v : H, v ≠ 0 ∧ ∀ w : H, HasEnergy Δ vec E w ∧ IsSpinEven vec w ↔ ∃ a : ℝ, w = a • v) → SimpleTransport E

/-- The printed results that Theorems 7.1, 1.1 and 1.2 and Proposition 5.2 assume, each of them the whole list, for the
dimension `Δ` of the spin. The proof of Proposition 5.2 uses `critical`, `correlations` and `radial`, that of Theorem
7.1 all but `oscillation`. Theorem 2.1 assumes `critical`, `correlations` and the first four clauses of `radial`.
`critical`, `correlations` and three clauses of `radial` are printed by T. C. Huang (Hexagon 2612.02399v2),
`subcritical.finite` by H. Duminil-Copin and V. Tassion, all others by D. Goel (Hexagon 2612.03280v1). -/
structure PrintedResults (Δ : ℝ) : Prop where
  critical : CriticalInputs Δ
  correlations : CriticalCorrelations Δ
  radial : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H), IsRadialSpace Δ vec → RadialResults Δ vec
  subcritical : SubcriticalInputs
  readings : FiniteReadings
  oscillation : ThermalOscillation

/-! ### The statements of Theorems 2.1, 7.1, 1.1 and 1.2 -/

/-- Theorem 2.1, given `CriticalInputs` and `CriticalCorrelations`: the real radial space of the critical field exists,
and every complete one with the four properties below has a least positive even energy `E`. Its even eigenvectors are
the multiples of one vector `v`, invariant under rotations and reflections, primary, and coupled to two spins. -/
def SimpleFirstEnergy : Prop := ∀ (Δ : ℝ), CriticalInputs Δ → CriticalCorrelations Δ →
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H), IsRadialSpace Δ vec) ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H), IsRadialSpace Δ vec →
      DiscreteEnergies Δ vec → FirstStates Δ vec → ConformalGenerators Δ vec →
      ScalarAtFirstEnergy Δ vec → ∃ E : ℝ, IsLeast (evenEnergies Δ vec) E ∧ ∃ v : H, v ≠ 0 ∧
          (∀ w : H, HasEnergy Δ vec E w ∧ IsSpinEven vec w ↔ ∃ a : ℝ, w = a • v) ∧
          IsRotationInvariant vec v ∧ IsPrimary vec v ∧ ∃ C : ℝ, C ≠ 0 ∧ HasPairCoupling Δ vec E v C

/-- Theorem 7.1.  For every small tolerance `δ` the first loss `N` exists for all `β < β_c` close to `β_c`, the sums
that define `χ` and `ξ` converge, `χ` is comparable to `U_N`, and both correlation lengths are comparable to `N`.
`cubeSum r` is `U_r = r³ A_r` for `r ≥ 1`, and here `N ≥ 1`. -/
def LengthScales : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ β₀ c C : ℝ, β₀ < criticalCoupling ∧ 0 < c ∧ 0 < C ∧
    ∀ β : ℝ, β₀ < β → β < criticalCoupling → (∃ R : ℕ, ¬ IsStableThrough β δ R) ∧ (Summable (thermalPair β) ∧
        c * cubeSum (firstLoss β δ) ≤ thermalChi β ∧ thermalChi β ≤ C * cubeSum (firstLoss β δ)) ∧
      ((Tendsto (fun n : ℕ => -Real.log (thermalPair β (axisPoint n)) / n) atTop
          (𝓝 (thermalMass β))) ∧ 0 < thermalMass β ∧
        c * firstLoss β δ ≤ 1 / thermalMass β ∧ 1 / thermalMass β ≤ C * firstLoss β δ) ∧
      (Summable (fun x : Site => ‖scaled 1 x‖ ^ 2 * thermalPair β x) ∧
        c * firstLoss β δ ≤ thermalLength β ∧ thermalLength β ≤ C * firstLoss β δ)

/-- Theorem 1.1 for a given limit law `𝒳` and a given gap `m`.  As `β ↑ β_c` the laws of the rescaled magnetization
field converge to `𝒳` for the strong topology, together with all joint moments of Schwartz tests, and no other law is
a limit.  It is invariant under Euclidean motions, reflection positive and not Gaussian.  Its covariance has integral
one and second moment six.  Its time evolution has a simple vacuum and the gap `m`, the limit of `ξ / ξ_exp`.  At
short distances it becomes a positive multiple of the critical field: the laws of `b^(Δ - 3) 𝒳(f(· / b))` converge for
the strong topology as `b ↓ 0`, together with all moments, and the limit is the law of `a Φ₀`.  That the zero-field
states `fieldState β 0`, for `β < β_c` close to `β_c`, and the critical field `magneticLimit 0` are limits, as their
definitions say, is part of the statement (`state`, `critical_field`).  So is `ξ → ∞`, hence `ξ ≥
1` for `β < β_c` close to `β_c`, the case in which `strongField` is the rescaled magnetization field.  That `χ` and
`ξ` are given by convergent sums and `ξ_exp` by a limit for such `β` is a part of Theorem 7.1, `LengthScales`. -/
structure IsMassiveLimit (Δ : ℝ) (𝒳 : ProbabilityMeasure StrongField) (m : ℝ) : Prop where
  state : ∀ᶠ β in 𝓝[<] criticalCoupling, Tendsto (fun n => boxLaw β (cube n) 0) atTop (𝓝 (fieldState β 0))
  critical_field : Tendsto (fun R : ℝ => magneticLaw R 0) atTop (𝓝 (magneticLimit 0))
  length_atTop : Tendsto thermalLength (𝓝[<] criticalCoupling) atTop
  law : Tendsto thermalLaw (𝓝[<] criticalCoupling) (𝓝 𝒳)
  unique : ∀ 𝒴 : ProbabilityMeasure StrongField, Tendsto thermalLaw (𝓝[<] criticalCoupling) (𝓝 𝒴) → 𝒴 = 𝒳
  moments : ∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
    Integrable (fun T : StrongField => ∏ i, T (f i)) (𝒳 : Measure StrongField) ∧
    (∀ᶠ β in 𝓝[<] criticalCoupling,
      Integrable (fun T : StrongField => ∏ i, T (f i)) (thermalLaw β : Measure StrongField)) ∧
    Tendsto (fun β => ∫ T : StrongField, ∏ i, T (f i) ∂(thermalLaw β : Measure StrongField))
      (𝓝[<] criticalCoupling) (𝓝 (∫ T : StrongField, ∏ i, T (f i) ∂(𝒳 : Measure StrongField)))
  euclidean : ∀ g : Space ≃ᵃⁱ[ℝ] Space, ((𝒳 : Measure StrongField).map toPointwise).map (pullField g)
      = (𝒳 : Measure StrongField).map toPointwise
  reflection_positive : ∀ F : TemperedField → ℂ, IsHalfSpaceCylinder F →
    0 ≤ (∫ ω, conj (F (pullField timeReflection ω)) * F ω ∂(𝒳 : Measure StrongField).map toPointwise).re ∧
      (∫ ω, conj (F (pullField timeReflection ω)) * F ω ∂(𝒳 : Measure StrongField).map toPointwise).im = 0
  not_gaussian : ∃ f : 𝓢(Space, ℝ), ∀ (a : ℝ) (v : NNReal),
    (𝒳 : Measure StrongField).map (fun T => T f) ≠ ProbabilityTheory.gaussianReal a v
  covariance : ∃ Γ : Measure Space,
    IsCovarianceMeasure ((𝒳 : Measure StrongField).map toPointwise) Γ ∧ Γ.real univ = 1 ∧
      Integrable (fun v : Space => ‖v‖ ^ 2) Γ ∧ ∫ v : Space, ‖v‖ ^ 2 ∂Γ = 6
  gap_pos : 0 < m
  gap : HasMassGap ((𝒳 : Measure StrongField).map toPointwise) m
  gap_limit : Tendsto (fun β => thermalLength β * thermalMass β) (𝓝[<] criticalCoupling) (𝓝 m)
  short_distance : ∃ (a : ℝ) (Φ : ProbabilityMeasure StrongField), 0 < a ∧ (Φ : Measure StrongField).map toPointwise
      = (magneticLimit 0 : Measure TemperedField).map (fun ω => a • ω) ∧
    Tendsto (fun b : ℝ => 𝒳.map fun T : StrongField => b ^ (Δ - 3) • T.comp (dilateTest b)) (𝓝[>] 0) (𝓝 Φ) ∧
    ∀ (n : ℕ) (f : Fin n → 𝓢(Space, ℝ)),
      Integrable (fun ω : TemperedField => ∏ i, a * ω (f i)) (magneticLimit 0 : Measure TemperedField) ∧
      Tendsto (fun b : ℝ => ∫ T : StrongField, ∏ i, b ^ (Δ - 3) * T (dilateTest b (f i))
          ∂(𝒳 : Measure StrongField)) (𝓝[>] 0)
        (𝓝 (∫ ω : TemperedField, ∏ i, a * ω (f i) ∂(magneticLimit 0 : Measure TemperedField)))

/-- Theorem 1.2 for the limit law `𝒳` of Theorem 1.1.  The rescaled magnetization converges locally uniformly on `u ≥
0` to a nondecreasing `1`-Lipschitz function `𝓜` with `𝓜 0 = 0`, the rescaled pressure differences to its integral,
and the rescaled zero-field derivatives of even order `2 j ≥ 2` to the integrals of the connected `2 j`-point
functions of `𝒳`.  For `j = 2` the limit is negative.  For `β` below and close to `β_c` the states in a constant field
and the pressure are the limits of their definitions (`state_exists`, `pressure_exists`). -/
structure HasNonlinearResponse (𝒳 : ProbabilityMeasure StrongField) (𝓜 : ℝ → ℝ) : Prop where
  state_exists : ∀ᶠ β in 𝓝[<] criticalCoupling, ∀ h : ℝ,
    Tendsto (fun n => boxLaw β (cube n) fun _ => h) atTop (𝓝 (fieldState β fun _ => h))
  pressure_exists : ∀ᶠ β in 𝓝[<] criticalCoupling, ∀ h : ℝ,
    Tendsto (fun n => pressureBox β n h) atTop (𝓝 (IsingMag.pressure β h))
  monotone : MonotoneOn 𝓜 (Ici 0)
  lipschitz : LipschitzOnWith 1 𝓜 (Ici 0)
  zero : 𝓜 0 = 0
  is_derivative : ∀ᶠ β in 𝓝[<] criticalCoupling, ∀ h : ℝ, HasDerivAt (pressure β) (thermalMagnetization β h) h
  magnetization : TendstoLocallyUniformlyOn
    (fun β u => √(thermalLength β ^ 3 / thermalChi β) * thermalMagnetization β (u / thermalScale β)) 𝓜
    (𝓝[<] criticalCoupling) (Ici 0)
  pressure : TendstoLocallyUniformlyOn
    (fun β u => thermalLength β ^ 3 * (pressure β (u / thermalScale β) - pressure β 0))
    (fun u => ∫ v in (0 : ℝ)..u, 𝓜 v) (𝓝[<] criticalCoupling) (Ici 0)
  smooth : ∀ᶠ β in 𝓝[<] criticalCoupling, ∀ n : ℕ, ContDiffAt ℝ n (IsingMag.pressure β) 0
  responses : ∀ j : ℕ, 1 ≤ j → ∃ U : (Fin (2 * j - 1) → Space) → ℝ,
    IsReducedCumulant ((𝒳 : Measure StrongField).map toPointwise) (2 * j - 1) U ∧
    (∀ U', IsReducedCumulant ((𝒳 : Measure StrongField).map toPointwise) (2 * j - 1) U' → U' =ᵐ[volume] U) ∧
    Tendsto (fun β => iteratedDeriv (2 * j) (IsingMag.pressure β) 0
      / (thermalChi β ^ j * thermalLength β ^ (3 * (j - 1)))) (𝓝[<] criticalCoupling)
      (𝓝 (∫ v, U v))
  fourth_neg : ∀ U : (Fin 3 → Space) → ℝ,
    IsReducedCumulant ((𝒳 : Measure StrongField).map toPointwise) 3 U → ∫ v, U v < 0

/-! ### The statement of Proposition 5.2 -/

/-- The bond at `x` in the direction `i`: the product of the spins at `x` and at `x + e_i`. -/
def edgeSpin (e : Site × Fin 3) (σ : Site → Bool) : ℝ := spin (σ e.1) * spin (σ (e.1 + Pi.single e.2 1))

/-- The number `d_r`: the norm of the prediction of a centred critical bond from the spins at Euclidean distance `> r`
from its first end, that is, the largest covariance with a local function of these spins of second moment at most one. -/
noncomputable def bondNorm (r : ℝ) : ℝ :=
  sSup {u : ℝ | ∃ F : (Site → Bool) → ℝ, IsLocal F ∧ DependsOn F {y | r < ‖scaled 1 y‖} ∧
    couplingMean (coupling criticalCoupling) (fun σ => F σ ^ 2) ≤ 1 ∧
    u = ProbabilityTheory.covariance (edgeSpin (0, 0)) F (couplingState (coupling criticalCoupling) : Measure _)}

/-- The bonds with both ends in the Euclidean ball of radius `K r`, for `r > 0`. -/
def ballEdges (K r : ℝ) : Set (Site × Fin 3) := {e | ‖scaled r e.1‖ ≤ K ∧ ‖scaled r (e.1 + Pi.single e.2 1)‖ ≤ K}

open scoped Classical in
/-- The coupling `β_c - t` on the bonds with both ends in this ball, and `β_c` on all others. -/
noncomputable def ballCoupling (K r t : ℝ) (x y : Site) : ℝ :=
  coupling criticalCoupling x y - if Adjacent x y ∧ ‖scaled r x‖ ≤ K ∧ ‖scaled r y‖ ≤ K then t else 0

/-- The product of the smeared critical spins `X_r(f_i) = s_r⁻¹ ∑ f_i (z / r) σ_z`. -/
noncomputable def smearProd {p : ℕ} (r : ℝ) (f : Fin p → Space → ℝ) (σ : Site → Bool) : ℝ :=
  ∏ i, (criticalScale r)⁻¹ * ∑' z : Site, f i (scaled r z) * spin (σ z)

/-- The field about `y` on the scale `ε`, in critical units: the test `f` goes to `ε ^ (Δ - 3) ω (f ((· - y) / ε))`. -/
noncomputable def zoomField (Δ ε : ℝ) (y : Space) (ω : TemperedField) : TemperedField :=
  ε ^ (Δ - 3) • PointwiseConvergenceCLM.precomp ℝ (dilateTest ε) (pullField (.constVAdd ℝ Space (-y)) ω)

/-- `V` is the variable of the vector `v` on the unit sphere: a bounded function of the critical field, a limit in
square mean of polynomials in smears outside the unit ball, whose means with products of such smears are the pairings
of `v` with the inverted tests.  This fixes `V` up to null sets. -/
structure IsSphereVariable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (Δ : ℝ)
    (vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H) (v : H) (V : TemperedField → ℝ) : Prop where
  measurable : Measurable V
  bounded : ∃ M : ℝ, ∀ ω, |V ω| ≤ M
  outside : ∀ κ : ℝ, 0 < κ → ∃ (n : ℕ) (g : Fin n → 𝓢(Space, ℝ)) (P : MvPolynomial (Fin n) ℝ),
    (∀ i, HasCompactSupport (g i) ∧ tsupport (g i) ⊆ {x | 1 < ‖x‖}) ∧
      ∫ ω : TemperedField, (V ω - MvPolynomial.eval (fun i => ω (g i)) P) ^ 2 ∂(magneticLimit 0 : Measure _) ≤ κ
  pairing : ∀ (n : ℕ) (f g : Fin n → 𝓢(Space, ℝ)), (∀ i, BallTest (f i)) → (∀ i, IsInverted Δ (f i) (g i)) →
    ∫ ω : TemperedField, V ω * ∏ i, ω (g i) ∂(magneticLimit 0 : Measure _) = ⟪v, vec n f⟫_ℝ

/-- `c` is the connected correlation of `p` spins, as one factor, and `k` copies of the local field `ε ^ (-E) V`: for
`ε > 0`, compactly supported tests `g` and almost all points `y` at distances `> 2 ε` with `ε`-balls off the supports,
the integral of `c` against the tests is the joint cumulant. This fixes a jointly measurable `c` up to null sets. -/
def IsScalarCorrelation (Δ E : ℝ) (V : TemperedField → ℝ) {p k : ℕ}
    (c : (Fin p → Space) → (Fin k → Space) → ℝ) : Prop :=
  ∀ (ε : ℝ) (g : Fin p → 𝓢(Space, ℝ)), 0 < ε → (∀ i, HasCompactSupport (g i)) → ∀ᵐ y : Fin k → Space,
    (∀ i j, i ≠ j → 2 * ε < ‖y i - y j‖) → (∀ i j, Disjoint (tsupport (g i)) (Metric.closedBall (y j) ε)) →
      Integrable (fun x => (∏ i, g i (x i)) * c x y) ∧
      ∫ x, (∏ i, g i (x i)) * c x y = jointCumulant (magneticLimit 0 : Measure TemperedField)
        (Fin.cons (fun ω => ∏ i, ω (g i)) fun j ω => ε ^ (-E) * V (zoomField Δ ε (y j) ω))

/-- Proposition 5.2, given the printed results, on any complete radial space (one exists by Theorem 2.1). There is one
vector `v` as in Theorem 2.1, with a positive coupling to two spins and a variable `V` with `E[V²] = 1` (in print `v` is
a unit vector), such that for all `K > 0` and all bounded `f_i` with support in the ball of radius `K`, continuous off a
closed null set: the sums over `k ≥ 1` bonds in the ball `K r` of the cumulants of `∏ X_r(f_i)` and the bonds, divided
by `W(r)^k` with `W(r) = r³ d_r`, converge to `3^k` times the integral of `∏ f_i` against the correlation `c`, with the
scalars in the ball of radius `K`. It does not change if all `f_i` are turned. For large `r` the sum is, up to the sign
`(-1)^k`, the `k`-th derivative from the right at `t = 0` of the mean of `∏ X_r(f_i)` at the coupling `β_c - t` in the
ball `K r`. For `r > 0` and `0 ≤ t ≤ β_c` the states are limits of free cubes (first two clauses). -/
def LocalTemperature (Δ : ℝ) : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H), IsRadialSpace Δ vec → ∀ E : ℝ, IsLeast (evenEnergies Δ vec) E →
    Tendsto (fun n => boxLaw criticalCoupling (cube n) 0) atTop (𝓝 (couplingState (coupling criticalCoupling))) ∧
    (∀ K r t : ℝ, 0 < r → t ∈ Icc 0 criticalCoupling →
      Tendsto (fun n => couplingLaw (ballCoupling K r t) (cube n) 0) atTop (𝓝 (couplingState (ballCoupling K r t)))) ∧
    ∃ (v : H) (V : TemperedField → ℝ), HasEnergy Δ vec E v ∧ IsSpinEven vec v ∧ IsSphereVariable Δ vec v V ∧
      ∫ ω, V ω ^ 2 ∂(magneticLimit 0 : Measure _) = 1 ∧ (∃ C : ℝ, 0 < C ∧ HasPairCoupling Δ vec E v C) ∧
      ∀ p k : ℕ, 1 ≤ k → ∃ c : (Fin p → Space) → (Fin k → Space) → ℝ, IsScalarCorrelation Δ E V c ∧
        ∀ (K : ℝ) (f : Fin p → Space → ℝ), 0 < K → (∀ i, (∃ N : ℝ, ∀ x, |f i x| ≤ N) ∧ (∀ x, K < ‖x‖ → f i x = 0) ∧
            ∃ Z : Set Space, IsClosed Z ∧ volume Z = 0 ∧ ContinuousOn (f i) Zᶜ) →
          let S : ℝ → ℝ := fun r => ∑ᶠ e ∈ {e : Fin k → Site × Fin 3 | ∀ j, e j ∈ ballEdges K r},
            jointCumulant (couplingState (coupling criticalCoupling) : Measure (Site → Bool))
              (Fin.cons (smearProd r f) fun j => edgeSpin (e j))
          let I : (Space ≃ₗᵢ[ℝ] Space) → ℝ := fun g =>
            ∫ q in {q : (Fin p → Space) × (Fin k → Space) | ∀ j, ‖q.2 j‖ ≤ K}, (∏ i, f i (g (q.1 i))) * c q.1 q.2
          IntegrableOn (fun q : (Fin p → Space) × (Fin k → Space) => (∏ i, f i (q.1 i)) * c q.1 q.2)
            {q | ∀ j, ‖q.2 j‖ ≤ K} ∧
          Tendsto (fun r => S r / (r ^ 3 * bondNorm r) ^ k) atTop (𝓝 (3 ^ k * I (.refl ℝ Space))) ∧
          (∀ g, I g = I (.refl ℝ Space)) ∧
          ∀ᶠ r in atTop, let m : ℝ → ℝ := fun t => couplingMean (ballCoupling K r t) (smearProd r f)
            ContDiffWithinAt ℝ k m (Ici 0) 0 ∧ iteratedDerivWithin k m (Ici 0) 0 = (-1) ^ k * S r

/-! ### The five main theorems -/

/-- **Theorem 2.1.**  The first positive even energy of the critical field is simple, given the printed results that
`SimpleFirstEnergy` lists. -/
theorem simple_first_energy : SimpleFirstEnergy := by
  sorry

/-- **Theorem 7.1.** For `β < β_c` close to `β_c` the susceptibility and both correlation lengths have the orders `U_N`
and `N` of the first loss `N`. -/
theorem length_scales {Δ : ℝ} (h : PrintedResults Δ) : LengthScales := by
  sorry

/-- **Theorem 1.1.**  The massive scaling limit at zero field, as `β` tends to the critical coupling from below. -/
theorem massive_limit {Δ : ℝ} (h : PrintedResults Δ) :
    ∃ (𝒳 : ProbabilityMeasure StrongField) (m : ℝ), IsMassiveLimit Δ 𝒳 m := by
  sorry

/-- **Theorem 1.2.**  The response to a constant field, for every limit law `𝒳` as in Theorem 1.1. -/
theorem nonlinear_response {Δ : ℝ} (h : PrintedResults Δ) {𝒳 : ProbabilityMeasure StrongField} {m : ℝ}
    (hX : IsMassiveLimit Δ 𝒳 m) : ∃ 𝓜 : ℝ → ℝ, HasNonlinearResponse 𝒳 𝓜 := by
  sorry

/-- **Proposition 5.2.**  A local change of the temperature at the critical coupling. -/
theorem local_temperature {Δ : ℝ} (h : PrintedResults Δ) : LocalTemperature Δ := by
  sorry

end IsingMag
