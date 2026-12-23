-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Finite
public import IsingMag.Lattice.Riemann
public import IsingMag.Lattice.Objects
public import IsingMag.Lattice.Pinned
public import IsingMag.Lattice.State
public import IsingMag.Lattice.DingSongSun
public import IsingMag.Lattice.Exponential

/-!
# The infinite-volume state for an arbitrary external field

When the mean `p_r` of a central spin with plus boundary tends to zero, the laws of finite boxes
converge for every external field, and the limit does not depend on the shape of the boxes or on
the boundary conditions.

The expectations of a function of finitely many spins are compared through increasing functions:
a function `F` and a linear combination `∑ d_x σ_x` with `∑ d_x σ_x ± F` both increasing.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

open Filter Topology MeasureTheory Finset

namespace IsingMag

section Weights

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem isSpinWeight_weight (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (g : V → ℝ) :
    IsSpinWeight (weight J g) :=
  ⟨weight_pos J g, fun a b => by
    rw [weight, weight, weight, weight, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (interaction_add_le J hJ g a b)⟩

theorem pinMean_empty (J : V → V → ℝ) (g : V → ℝ) (η : V → Bool) (F : (V → Bool) → ℝ) :
    pinMean (weight J g) ∅ η F = gibbsMean J g F := by
  have h : ∀ σ, pinWeight (weight J g) ∅ η σ = weight J g σ := fun σ =>
    pinWeight_of_agree _ fun x hx => hx.elim
  simp only [pinMean, h, gibbsMean, partitionFn]

/-- The mean of an increasing function does not decrease when the field is raised. -/
theorem gibbsMean_mono_field (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) {g k : V → ℝ}
    (hgk : ∀ v, g v ≤ k v) {F : (V → Bool) → ℝ} (hF : Monotone F) :
    gibbsMean J g F ≤ gibbsMean J k F := by
  set tilt : (V → Bool) → ℝ := fun σ => Real.exp (∑ u, (k u - g u) * spin (σ u)) with htilt
  have hweight : ∀ σ, weight J k σ = weight J g σ * tilt σ := by
    intro σ
    rw [htilt, weight, weight, ← Real.exp_add]
    congr 1
    simp only [interaction, sub_mul, Finset.sum_sub_distrib]
    ring
  have hmono : Monotone tilt := fun a b hab => Real.exp_le_exp.mpr
    (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (spin_mono (hab u))
      (sub_nonneg.mpr (hgk u)))
  have hcov := pinCov_nonneg (isSpinWeight_weight J hJ g) ∅ (fun _ => true) hF hmono
  simp only [pinCov, pinMean_empty] at hcov
  have hZ := partitionFn_pos J g
  have hZ' := partitionFn_pos J k
  have h1 : gibbsMean J g tilt = partitionFn J k / partitionFn J g := by
    simp only [gibbsMean, partitionFn, hweight]
  have h2 : gibbsMean J g (fun σ => F σ * tilt σ)
      = gibbsMean J k F * (partitionFn J k / partitionFn J g) := by
    have : ∀ σ, weight J g σ * (F σ * tilt σ) = weight J k σ * F σ := fun σ => by
      rw [hweight]; ring
    simp only [gibbsMean, this]
    field_simp
  rw [h1, h2] at hcov
  have hpos := div_pos hZ' hZ
  nlinarith

end Weights

/-! ### Boxes -/

/-- Expectations in a box are integrals against its law. -/
theorem boxExpect_eq_integral (β : ℝ) (Λ : Finset Site) (g : Site → ℝ)
    (F : (Site → Bool) → ℝ) :
    boxExpect β Λ g F = ∫ σ, F σ ∂(boxLaw β Λ g : Measure (Site → Bool)) := by
  have hZ := partitionFn_pos (fun u v : Λ => coupling β u v) fun u : Λ => g u
  have hint : ∀ σ ∈ (univ : Finset (Λ → Bool)), Integrable F
      (ENNReal.ofReal (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u) σ
        / partitionFn (fun u v : Λ => coupling β u v) fun u : Λ => g u) •
      Measure.dirac (extend Λ σ)) := fun σ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  change _ = ∫ σ, F σ ∂(∑ σ : Λ → Bool, _)
  rw [integral_finset_sum_measure hint, boxExpect, gibbsMean, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
    (div_nonneg (weight_pos _ _ σ).le hZ.le), smul_eq_mul]
  ring

theorem extend_mono (Λ : Finset Site) : Monotone (extend Λ) := fun σ τ h x => by
  by_cases hx : x ∈ Λ
  · simp only [extend, hx, dite_true]; exact h ⟨x, hx⟩
  · simp only [extend, hx, dite_false]; exact le_rfl

theorem boxExpect_congr_field (β : ℝ) {Λ : Finset Site} {g k : Site → ℝ}
    (h : ∀ y ∈ Λ, g y = k y) (F : (Site → Bool) → ℝ) : boxExpect β Λ g F = boxExpect β Λ k F := by
  unfold boxExpect
  have : (fun u : Λ => g u) = fun u : Λ => k u := funext fun u => h u u.2
  rw [this]

theorem boxExpect_sum {ι : Type*} (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (s : Finset ι)
    (F : ι → (Site → Bool) → ℝ) :
    boxExpect β Λ g (fun σ => ∑ i ∈ s, F i σ) = ∑ i ∈ s, boxExpect β Λ g (F i) :=
  gibbsMean_sum _ _ s fun i σ => F i (extend Λ σ)

theorem boxExpect_const_mul (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (c : ℝ)
    (F : (Site → Bool) → ℝ) :
    boxExpect β Λ g (fun σ => c * F σ) = c * boxExpect β Λ g F :=
  gibbsMean_const_mul _ _ c fun σ => F (extend Λ σ)

theorem boxExpect_add (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (F G : (Site → Bool) → ℝ) :
    boxExpect β Λ g (fun σ => F σ + G σ) = boxExpect β Λ g F + boxExpect β Λ g G := by
  simp only [boxExpect, gibbsMean, mul_add, Finset.sum_add_distrib, add_div]

theorem boxExpect_sub (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (F G : (Site → Bool) → ℝ) :
    boxExpect β Λ g (fun σ => F σ - G σ) = boxExpect β Λ g F - boxExpect β Λ g G := by
  simp only [boxExpect, gibbsMean, mul_sub, Finset.sum_sub_distrib, sub_div]

/-- The part of a box inside a smaller box is the model on the smaller box. -/
theorem gibbsMean_inside_eq (β : ℝ) {Λ Q : Finset Site} (hQ : Q ⊆ Λ) (k : Site → ℝ)
    (F : (Site → Bool) → ℝ) :
    gibbsMean (fun u v : {v : Λ // (v : Site) ∈ Q} => coupling β u v) (fun v => k v)
        (fun ξ => F (extend Q fun q => ξ ⟨⟨q, hQ q.2⟩, q.2⟩))
      = boxExpect β Q k F := by
  let e : {v : Λ // (v : Site) ∈ Q} ≃ Q :=
    { toFun := fun v => ⟨v, v.2⟩
      invFun := fun q => ⟨⟨q, hQ q.2⟩, q.2⟩
      left_inv := fun v => rfl
      right_inv := fun q => rfl }
  exact gibbsMean_relabel e _ (fun u v : Q => coupling β u v) _ (fun u : Q => k u)
    (fun u v => rfl) (fun u => rfl) fun σ => F (extend Q σ)

theorem dependsOn_extend {Λ Q : Finset Site} (hQ : Q ⊆ Λ) {F : (Site → Bool) → ℝ}
    (hF : DependsOn F (Q : Set Site)) (σ : Λ → Bool) :
    F (extend Λ σ) = F (extend Q fun q => σ ⟨q, hQ q.2⟩) := by
  refine hF fun x hx => ?_
  have hx' : x ∈ Q := hx
  simp only [extend, hx', hQ hx', dite_true]

/-- The mean of an increasing function of the spins in `Q` is at most its mean in the box `Q` with
plus spins outside. -/
theorem boxExpect_le_plus {β : ℝ} (hβ : 0 ≤ β) {Λ Q : Finset Site} (hQ : Q ⊆ Λ) (g : Site → ℝ)
    {F : (Site → Bool) → ℝ} (hF : Monotone F) (hdep : DependsOn F (Q : Set Site)) :
    boxExpect β Λ g F ≤ boxExpect β Q (fun y => g y + boundaryField β Q (fun _ => 1) y) F := by
  rw [← gibbsMean_inside_eq β hQ, boxExpect]
  simp only [dependsOn_extend hQ hdep]
  refine gibbsMean_le_of_conditional (fun v : Λ => (v : Site) ∈ Q) _
    (fun u v => coupling_comm β u v) _
    (fun ξ => F (extend Q fun q => ξ ⟨⟨q, hQ q.2⟩, q.2⟩)) _ fun η =>
    gibbsMean_mono_field _ (fun u v => coupling_nonneg hβ _ _) (fun v => ?_)
      (fun σ τ h => hF (extend_mono Q fun q => h _))
  exact add_le_add le_rfl (abs_le.mp (abs_exterior_le hβ Λ Q (v : Site) η)).2

/-- The mean of an increasing function of the spins in `Q` is at least its mean in the box `Q` with
minus spins outside. -/
theorem minus_le_boxExpect {β : ℝ} (hβ : 0 ≤ β) {Λ Q : Finset Site} (hQ : Q ⊆ Λ) (g : Site → ℝ)
    {F : (Site → Bool) → ℝ} (hF : Monotone F) (hdep : DependsOn F (Q : Set Site)) :
    boxExpect β Q (fun y => g y - boundaryField β Q (fun _ => 1) y) F ≤ boxExpect β Λ g F := by
  rw [← gibbsMean_inside_eq β hQ, boxExpect]
  simp only [dependsOn_extend hQ hdep]
  refine le_gibbsMean_of_conditional (fun v : Λ => (v : Site) ∈ Q) _
    (fun u v => coupling_comm β u v) _
    (fun ξ => F (extend Q fun q => ξ ⟨⟨q, hQ q.2⟩, q.2⟩)) _ fun η =>
    gibbsMean_mono_field _ (fun u v => coupling_nonneg hβ _ _) (fun v => ?_)
      (fun σ τ h => hF (extend_mono Q fun q => h _))
  have := (abs_le.mp (abs_exterior_le hβ Λ Q (v : Site) η)).1
  simp only [inducedField, sub_eq_add_neg]
  exact add_le_add le_rfl this

/-! ### Comparison of local expectations -/

/-- The linear combination of the spins in `A`. -/
noncomputable def linearSum (A : Finset Site) (d : Site → ℝ) (σ : Site → Bool) : ℝ :=
  ∑ x ∈ A, d x * spin (σ x)

theorem boxExpect_linearSum (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (A : Finset Site)
    (d : Site → ℝ) :
    boxExpect β Λ g (linearSum A d) = ∑ x ∈ A, d x * boxMean β Λ g x := by
  unfold linearSum
  rw [boxExpect_sum]
  exact Finset.sum_congr rfl fun x _ => boxExpect_const_mul β Λ g _ _

theorem dependsOn_linearSum (A : Finset Site) (d : Site → ℝ) :
    DependsOn (linearSum A d) (A : Set Site) := fun σ τ h =>
  Finset.sum_congr rfl fun x hx => by rw [h x hx]

theorem linearSum_mono (A : Finset Site) {d : Site → ℝ} (hd : ∀ x ∈ A, 0 ≤ d x) :
    Monotone (linearSum A d) := fun _ _ h =>
  Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (spin_mono (h x)) (hd x hx)

/-- `F` is a function of the spins in `A` that is dominated by the linear combination with
coefficients `d`: both `∑ d_x σ_x + F` and `∑ d_x σ_x - F` are increasing. -/
structure Dominated (A : Finset Site) (d : Site → ℝ) (F : (Site → Bool) → ℝ) : Prop where
  nonneg : ∀ x ∈ A, 0 ≤ d x
  dependsOn : DependsOn F (A : Set Site)
  add_mono : Monotone fun σ => linearSum A d σ + F σ
  sub_mono : Monotone fun σ => linearSum A d σ - F σ

/-- A bounded function of finitely many spins is dominated by a multiple of their sum. -/
theorem dominated_of_bounded {A : Finset Site} {F : (Site → Bool) → ℝ}
    (hdep : DependsOn F (A : Set Site)) {M : ℝ} (hM : ∀ σ, |F σ| ≤ M) :
    Dominated A (fun _ => M) F := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM fun _ => true)
  have key : ∀ σ τ : Site → Bool, σ ≤ τ →
      |F τ - F σ| ≤ linearSum A (fun _ => M) τ - linearSum A (fun _ => M) σ := by
    intro σ τ h
    by_cases heq : ∀ x ∈ A, σ x = τ x
    · rw [hdep heq, dependsOn_linearSum A _ heq, sub_self, sub_self, abs_zero]
    · push Not at heq
      obtain ⟨x, hx, hne⟩ := heq
      have hterm : ∀ y ∈ A, 0 ≤ M * spin (τ y) - M * spin (σ y) := fun y _ => by
        rw [← mul_sub]
        exact mul_nonneg hM0 (sub_nonneg.mpr (spin_mono (h y)))
      have hle : M * spin (τ x) - M * spin (σ x)
          ≤ linearSum A (fun _ => M) τ - linearSum A (fun _ => M) σ := by
        unfold linearSum
        rw [← Finset.sum_sub_distrib]
        exact Finset.single_le_sum hterm hx
      have hx1 : σ x = false ∧ τ x = true := by
        have := h x
        revert this hne
        cases σ x <;> cases τ x <;> simp
      rw [hx1.1, hx1.2] at hle
      have h1 := abs_le.mp (hM σ)
      have h2 := abs_le.mp (hM τ)
      refine le_trans ?_ hle
      norm_num [spin]
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨fun _ _ => hM0, hdep, fun σ τ h => ?_, fun σ τ h => ?_⟩
  · have := abs_le.mp (key σ τ h)
    simp only
    linarith [this.1]
  · have := abs_le.mp (key σ τ h)
    simp only
    linarith [this.2]

variable {β : ℝ}

/-- **Comparison of local expectations.**  Two boxes contain the cube of radius `n`, and the two
fields agree there.  Then the expectations of a dominated function differ by at most three times the
sum of its coefficients times the widths of the single spins. -/
theorem abs_boxExpect_sub_le (hβ : 0 ≤ β) {A : Finset Site} {d : Site → ℝ}
    {F : (Site → Bool) → ℝ} (hF : Dominated A d F) {n : ℕ} (hA : A ⊆ cube n)
    {Λ₁ Λ₂ : Finset Site} (h₁ : cube n ⊆ Λ₁) (h₂ : cube n ⊆ Λ₂) {g₁ g₂ : Site → ℝ}
    (hg : ∀ y ∈ cube n, g₁ y = g₂ y) (r : ℕ) (hr : ∀ x ∈ A, openCube x r ⊆ openCube 0 n) :
    |boxExpect β Λ₁ g₁ F - boxExpect β Λ₂ g₂ F| ≤ 6 * (∑ x ∈ A, d x) * plusMean β r := by
  set up : ((Site → Bool) → ℝ) → ℝ :=
    boxExpect β (cube n) (fun y => g₁ y + boundaryField β (cube n) (fun _ => 1) y) with hup
  set low : ((Site → Bool) → ℝ) → ℝ :=
    boxExpect β (cube n) (fun y => g₁ y - boundaryField β (cube n) (fun _ => 1) y) with hlow
  have hupper : ∀ G : (Site → Bool) → ℝ, Monotone G → DependsOn G (A : Set Site) →
      (low G ≤ boxExpect β Λ₁ g₁ G ∧ boxExpect β Λ₁ g₁ G ≤ up G) ∧
        (low G ≤ boxExpect β Λ₂ g₂ G ∧ boxExpect β Λ₂ g₂ G ≤ up G) := by
    intro G hG hdep
    have hdep' : DependsOn G (cube n : Set Site) := fun σ τ h => hdep fun x hx => h x (hA hx)
    have e1 : up G = boxExpect β (cube n)
        (fun y => g₂ y + boundaryField β (cube n) (fun _ => 1) y) G :=
      boxExpect_congr_field β (fun y hy => by rw [hg y hy]) G
    have e2 : low G = boxExpect β (cube n)
        (fun y => g₂ y - boundaryField β (cube n) (fun _ => 1) y) G :=
      boxExpect_congr_field β (fun y hy => by rw [hg y hy]) G
    refine ⟨⟨minus_le_boxExpect hβ h₁ g₁ hG hdep', boxExpect_le_plus hβ h₁ g₁ hG hdep'⟩, ?_, ?_⟩
    · rw [e2]; exact minus_le_boxExpect hβ h₂ g₂ hG hdep'
    · rw [e1]; exact boxExpect_le_plus hβ h₂ g₂ hG hdep'
  have hwidth : up (linearSum A d) - low (linearSum A d) ≤ (∑ x ∈ A, d x) * (2 * plusMean β r) := by
    rw [hup, hlow, boxExpect_linearSum, boxExpect_linearSum, ← Finset.sum_sub_distrib,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (hF.nonneg x hx)
    refine abs_boxMean_sub_le dingSongSunComparison hβ (cube n) x r
      ((hr x hx).trans (openCube_subset_cube le_rfl)) _ _ fun y hy => ?_
    rw [boundaryField_interior β le_rfl _ (hr x hx hy), add_zero, sub_zero]
  have hplus1 := hupper _ hF.add_mono fun σ τ h => by
    simp only [dependsOn_linearSum A d h, hF.dependsOn h]
  have hminus1 := hupper _ hF.sub_mono fun σ τ h => by
    simp only [dependsOn_linearSum A d h, hF.dependsOn h]
  have hlin := hupper _ (linearSum_mono A hF.nonneg) (dependsOn_linearSum A d)
  simp only [hup, hlow, boxExpect_add, boxExpect_sub] at hplus1 hminus1 hlin hwidth
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := hplus1
  obtain ⟨⟨m1, m2⟩, m3, m4⟩ := hminus1
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := hlin
  rw [abs_le]
  constructor <;> linarith

/-- The same bound for a function of finitely many spins that is bounded by `M`. -/
theorem abs_boxExpect_sub_le_of_bounded (hβ : 0 ≤ β) {m n : ℕ} {F : (Site → Bool) → ℝ}
    (hdep : DependsOn F (cube m : Set Site)) {M : ℝ} (hM : ∀ σ, |F σ| ≤ M) (hmn : m ≤ n)
    {Λ₁ Λ₂ : Finset Site} (h₁ : cube n ⊆ Λ₁) (h₂ : cube n ⊆ Λ₂) {g₁ g₂ : Site → ℝ}
    (hg : ∀ y ∈ cube n, g₁ y = g₂ y) :
    |boxExpect β Λ₁ g₁ F - boxExpect β Λ₂ g₂ F|
      ≤ 6 * ((cube m).card * M) * plusMean β (n - m) := by
  have h := abs_boxExpect_sub_le hβ (dominated_of_bounded hdep hM) (cube_mono hmn) h₁ h₂ hg (n - m)
    fun x hx y hy => ?_
  · simpa using h
  · refine mem_openCube.mpr fun i => ?_
    have h1 := abs_le.mp (mem_cube.mp hx i)
    have h2 := mem_openCube.mp hy i
    have h3 : ((n - m : ℕ) : ℤ) = n - m := by omega
    rw [h3] at h2
    simp only [Pi.zero_apply]
    omega

/-! ### Functions of finitely many spins -/

theorem isLocal_of_dependsOn {F : (Site → Bool) → ℝ} {A : Finset Site}
    (h : DependsOn F (A : Set Site)) : IsLocal F := by
  obtain ⟨N, hN⟩ := exists_cube fun i : Fin A.card => (A.equivFin.symm i : Site)
  refine ⟨N, fun σ τ hστ => h fun x hx => hστ x ?_⟩
  have := hN N le_rfl (A.equivFin ⟨x, hx⟩)
  simpa using this

/-- A function of finitely many spins factors through a finite set of configurations. -/
theorem dependsOn_eq_comp {A : Finset Site} {F : (Site → Bool) → ℝ}
    (h : DependsOn F (A : Set Site)) (σ : Site → Bool) :
    F σ = F (extend A fun v => σ v) := by
  refine h fun x hx => ?_
  have hx' : x ∈ A := hx
  simp only [extend, hx', dite_true]

theorem IsLocal.exists_bound {F : (Site → Bool) → ℝ} (hF : IsLocal F) : ∃ M, ∀ σ, |F σ| ≤ M := by
  obtain ⟨m, hm⟩ := hF
  refine ⟨∑ ξ : cube m → Bool, |F (extend (cube m) ξ)|, fun σ => ?_⟩
  rw [dependsOn_eq_comp hm σ]
  exact Finset.single_le_sum (f := fun ξ => |F (extend (cube m) ξ)|) (fun _ _ => abs_nonneg _)
    (mem_univ _)

theorem IsLocal.continuous {F : (Site → Bool) → ℝ} (hF : IsLocal F) : Continuous F := by
  obtain ⟨m, hm⟩ := hF
  have h : F = (fun ξ : cube m → Bool => F (extend (cube m) ξ)) ∘ fun σ v => σ v :=
    funext fun σ => dependsOn_eq_comp hm σ
  rw [h]
  exact continuous_of_discreteTopology.comp (by fun_prop)

theorem IsLocal.integrable {F : (Site → Bool) → ℝ} (hF : IsLocal F)
    (μ : Measure (Site → Bool)) [IsFiniteMeasure μ] : Integrable F μ := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  exact Integrable.of_bound hF.continuous.aestronglyMeasurable M (Eventually.of_forall hM)

/-- Laws on configurations agree when all functions of finitely many spins have equal means. -/
theorem law_ext_of_local {μ ν : ProbabilityMeasure (Site → Bool)}
    (h : ∀ F, IsLocal F → ∫ σ, F σ ∂(μ : Measure (Site → Bool))
      = ∫ σ, F σ ∂(ν : Measure (Site → Bool))) : μ = ν := by
  apply Subtype.ext
  change (μ : Measure (Site → Bool)) = (ν : Measure (Site → Bool))
  refine ext_of_generate_finite (measurableCylinders fun _ : Site => Bool)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun E hE => ?_)
    (by simp)
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders _).mp hE
  have hmeas : MeasurableSet (cylinder (α := fun _ : Site => Bool) s S) := .cylinder s hS
  have hloc : IsLocal ((cylinder (α := fun _ : Site => Bool) s S).indicator fun _ => (1 : ℝ)) := by
    refine isLocal_of_dependsOn (A := s) fun σ τ hστ => ?_
    have hr : s.restrict σ = s.restrict τ := funext fun x => hστ x x.2
    have hiff : σ ∈ cylinder (α := fun _ : Site => Bool) s S
        ↔ τ ∈ cylinder (α := fun _ : Site => Bool) s S := by
      rw [mem_cylinder, mem_cylinder, hr]
    by_cases hσ : σ ∈ cylinder (α := fun _ : Site => Bool) s S
    · rw [Set.indicator_of_mem hσ, Set.indicator_of_mem (hiff.mp hσ)]
    · rw [Set.indicator_of_notMem hσ, Set.indicator_of_notMem fun hh => hσ (hiff.mpr hh)]
  have key := h _ hloc
  rw [integral_indicator_const _ hmeas, integral_indicator_const _ hmeas] at key
  simpa [measureReal_def, ENNReal.toReal_eq_toReal_iff'] using key

/-! ### The limit -/

/-- Expectations of local functions converge along any exhaustion. -/
theorem tendsto_boxExpect_sub (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    {ι : Type*} {l : Filter ι} {Λ Λ' : ι → Finset Site} {G G' : ι → Site → ℝ}
    (hΛ : ∀ m, ∀ᶠ i in l, cube m ⊆ Λ i) (hΛ' : ∀ m, ∀ᶠ i in l, cube m ⊆ Λ' i)
    (hG : ∀ m, ∀ᶠ i in l, ∀ y ∈ cube m, G i y = G' i y)
    {F : (Site → Bool) → ℝ} (hF : IsLocal F) :
    Tendsto (fun i => boxExpect β (Λ i) (G i) F - boxExpect β (Λ' i) (G' i) F) l (𝓝 0) := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  obtain ⟨m, hm⟩ := hF
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall : Tendsto (fun r => 6 * ((cube m).card * M) * plusMean β r) atTop (𝓝 0) := by
    simpa using hplus.const_mul (6 * ((cube m).card * M))
  obtain ⟨r, hr⟩ := (hsmall.eventually_lt_const hε).exists
  filter_upwards [hΛ (r + m), hΛ' (r + m), hG (r + m)] with i h1 h2 h3
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt (abs_boxExpect_sub_le_of_bounded hβ hm hM (Nat.le_add_left m r) h1 h2 h3) ?_
  rwa [Nat.add_sub_cancel]

theorem eventually_cube_subset (m : ℕ) : ∀ᶠ n : ℕ in atTop, cube m ⊆ cube n :=
  (eventually_ge_atTop m).mono fun _ hn => cube_mono hn

/-- There is one law on configurations that gives the limits of all local expectations. -/
theorem exists_limit_law (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (g : Site → ℝ) :
    ∃ μ : ProbabilityMeasure (Site → Bool), ∀ F, IsLocal F →
      Tendsto (fun n => boxExpect β (cube n) g F) atTop
        (𝓝 (∫ σ, F σ ∂(μ : Measure (Site → Bool)))) := by
  obtain ⟨μ, hμ⟩ := exists_clusterPt_of_compactSpace
    (map (fun n => boxLaw β (cube n) g) atTop)
  refine ⟨μ, fun F hF => ?_⟩
  obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hμ
  have hcauchy : CauchySeq fun n => boxExpect β (cube n) g F := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h1 : Tendsto (fun p : ℕ × ℕ => p.1) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_fst
    have h2 : Tendsto (fun p : ℕ × ℕ => p.2) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_snd
    have := (tendsto_boxExpect_sub hβ hplus (l := atTop) (Λ := fun p : ℕ × ℕ => cube p.1)
      (Λ' := fun p => cube p.2) (G := fun _ => g) (G' := fun _ => g)
      (fun m => h1.eventually (eventually_cube_subset m))
      (fun m => h2.eventually (eventually_cube_subset m))
      (fun m => Eventually.of_forall fun _ _ _ => rfl) hF).abs
    simpa [Real.dist_eq] using this
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨M, hM⟩ := hF.exists_bound
  let Fb : BoundedContinuousFunction (Site → Bool) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup F hF.continuous M hM
  have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) Fb
  have hU' : Tendsto (fun n => boxExpect β (cube n) g F) U
      (𝓝 (∫ σ, F σ ∂(μ : Measure (Site → Bool)))) :=
    hint.congr fun n => (boxExpect_eq_integral β (cube n) g F).symm
  rwa [tendsto_nhds_unique hU' (hL.mono_left hU)]

theorem tendsto_boxLaw_of_limit (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    {g : Site → ℝ} {μ : ProbabilityMeasure (Site → Bool)}
    (hμ : ∀ F, IsLocal F → Tendsto (fun n => boxExpect β (cube n) g F) atTop
      (𝓝 (∫ σ, F σ ∂(μ : Measure (Site → Bool)))))
    {ι : Type*} {l : Filter ι} {Λ : ι → Finset Site} {G : ι → Site → ℝ}
    (hΛ : ∀ m, ∀ᶠ i in l, cube m ⊆ Λ i) (hG : ∀ m, ∀ᶠ i in l, ∀ y ∈ cube m, G i y = g y) :
    Tendsto (fun i => boxLaw β (Λ i) (G i)) l (𝓝 μ) := by
  refine tendsto_nhds_of_unique_mapClusterPt fun ν hν => law_ext_of_local fun F hF => ?_
  obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hν
  obtain ⟨M, hM⟩ := hF.exists_bound
  let Fb : BoundedContinuousFunction (Site → Bool) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup F hF.continuous M hM
  have h1 : Tendsto (fun i => boxExpect β (Λ i) (G i) F) U
      (𝓝 (∫ σ, F σ ∂(ν : Measure (Site → Bool)))) :=
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) Fb).congr fun i =>
      (boxExpect_eq_integral β (Λ i) (G i) F).symm
  -- compare with a fixed large cube
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨m, hm⟩ := id hF
  have hsmall : Tendsto (fun r => 6 * ((cube m).card * M) * plusMean β r) atTop (𝓝 0) := by
    simpa using hplus.const_mul (6 * ((cube m).card * M))
  obtain ⟨r, hr⟩ := (hsmall.eventually_lt_const hε).exists
  have h2 : ∀ᶠ i in (U : Filter ι), ∀ᶠ n in atTop,
      |boxExpect β (Λ i) (G i) F - boxExpect β (cube n) g F| ≤ ε := by
    filter_upwards [hU (hΛ (r + m)), hU (hG (r + m))] with i hi hi'
    filter_upwards [eventually_cube_subset (r + m)] with n hn
    refine (abs_boxExpect_sub_le_of_bounded hβ hm hM (Nat.le_add_left m r) hi hn hi').trans ?_
    rw [Nat.add_sub_cancel]
    exact hr.le
  have h3 : ∀ᶠ i in (U : Filter ι),
      |boxExpect β (Λ i) (G i) F - ∫ σ, F σ ∂(μ : Measure (Site → Bool))| ≤ ε := by
    filter_upwards [h2] with i hi
    exact le_of_tendsto (((hμ F hF).const_sub _).abs) hi
  rw [Real.dist_eq]
  exact le_of_tendsto ((h1.sub_const _).abs) h3

/-- **The infinite-volume state.**  The laws of any boxes that exhaust the lattice, with fields that
agree with `g` on larger and larger cubes, converge to `fieldState β g`. -/
theorem tendsto_boxLaw (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (g : Site → ℝ)
    {ι : Type*} {l : Filter ι} {Λ : ι → Finset Site} {G : ι → Site → ℝ}
    (hΛ : ∀ m, ∀ᶠ i in l, cube m ⊆ Λ i) (hG : ∀ m, ∀ᶠ i in l, ∀ y ∈ cube m, G i y = g y) :
    Tendsto (fun i => boxLaw β (Λ i) (G i)) l (𝓝 (fieldState β g)) := by
  obtain ⟨μ, hμ⟩ := exists_limit_law hβ hplus g
  have hstate : fieldState β g = μ :=
    (tendsto_boxLaw_of_limit hβ hplus hμ (l := atTop) (Λ := fun n => cube n) (G := fun _ => g)
      eventually_cube_subset fun m => Eventually.of_forall fun _ _ _ => rfl).limUnder_eq
  rw [hstate]
  exact tendsto_boxLaw_of_limit hβ hplus hμ hΛ hG

/-- Local expectations converge to the expectations in the infinite-volume state. -/
theorem tendsto_boxExpect (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (g : Site → ℝ)
    {ι : Type*} {l : Filter ι} {Λ : ι → Finset Site} {G : ι → Site → ℝ}
    (hΛ : ∀ m, ∀ᶠ i in l, cube m ⊆ Λ i) (hG : ∀ m, ∀ᶠ i in l, ∀ y ∈ cube m, G i y = g y)
    {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    Tendsto (fun i => boxExpect β (Λ i) (G i) F) l
      (𝓝 (∫ σ, F σ ∂(fieldState β g : Measure (Site → Bool)))) := by
  let Fb : BoundedContinuousFunction (Site → Bool) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩
  exact ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_boxLaw hβ hplus g hΛ hG)) Fb).congr fun i => (boxExpect_eq_integral β _ _ F).symm

theorem tendsto_boxExpect_cube (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (g : Site → ℝ) {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    Tendsto (fun n => boxExpect β (cube n) g F) atTop
      (𝓝 (∫ σ, F σ ∂(fieldState β g : Measure (Site → Bool)))) :=
  tendsto_boxExpect hβ hplus g eventually_cube_subset
    (fun _ => Eventually.of_forall fun _ _ _ => rfl) hF

end IsingMag
