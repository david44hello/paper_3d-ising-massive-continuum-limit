-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Susceptibility
public import IsingMag.Lattice.SmearCovariance

/-!
# The derivative of a local expectation in the field

* `hasDerivAt_stateExpect_raise`: the derivative of a local expectation when the field is raised on a
  finite set.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingMag

/-! ### The inequality of Griffiths, Hurst and Sherman for two spins -/

namespace GHS

variable {V : Type*} [Fintype V] [DecidableEq V]

end GHS

variable {β : ℝ}

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- The covariance of a bounded function of the spins in `A` with one spin. -/
theorem abs_covar_spin_le_sum (g : Site → ℝ) {A : Finset Site} {F : (Site → Bool) → ℝ}
    (hdep : DependsOn F (A : Set Site)) {M : ℝ} (hM : ∀ σ, |F σ| ≤ M) (y : Site) :
    |covar β g F fun σ => spin (σ y)|
      ≤ M * ∑ a ∈ A, covar β g (fun σ => spin (σ a)) fun σ => spin (σ y) := by
  have hy : Dominated {y} (fun _ => 1) fun σ : Site → Bool => spin (σ y) :=
    dominated_of_bounded (by simpa using dependsOn_spin y) fun σ => by
      cases σ y <;> simp [spin]
  have h := abs_covar_le_linear hβ hplus g (dominated_of_bounded hdep hM) hy
  rw [covar_linearSum_right hβ hplus g (linearSum_continuous A _), Finset.sum_singleton, one_mul,
    covar_symm β g (linearSum A _), covar_linearSum_right hβ hplus g (continuous_spin_apply y),
    ← Finset.mul_sum] at h
  refine h.trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun a _ => covar_symm β g _ _

/-! ### Finite volume and infinite volume, uniformly in the field -/

/-- Local expectations in large cubes are close to the expectation in infinite volume, uniformly in
the field. -/
theorem exists_boxExpect_close {F : (Site → Bool) → ℝ} (hF : IsLocal F) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ g : Site → ℝ,
      |boxExpect β (cube n) g F - stateExpect β g F| ≤ ε n := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  have hc := hF.continuous
  obtain ⟨m, hm⟩ := hF
  refine ⟨fun n => 6 * ((cube m).card * M) * plusMean β (n - m), ?_, ?_⟩
  · simpa using (hplus.comp (tendsto_sub_atTop_nat m)).const_mul (6 * ((cube m).card * M))
  · filter_upwards [eventually_ge_atTop m] with n hn g
    refine le_of_tendsto ((tendsto_boxExpect_cube hβ hplus g hc).const_sub _).abs ?_
    filter_upwards [eventually_ge_atTop n] with N hN
    exact abs_boxExpect_sub_le_of_bounded hβ hm hM hn subset_rfl (cube_mono hN) fun _ _ => rfl

/-- The covariances of two local functions in large cubes are close to the covariance in infinite
volume, uniformly in the field. -/
theorem exists_boxCov_close {F K : (Site → Bool) → ℝ} (hF : IsLocal F) (hK : IsLocal K) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ g : Site → ℝ,
      |boxCov β (cube n) g F K - covar β g F K| ≤ ε n := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  obtain ⟨L, hL⟩ := hK.exists_bound
  obtain ⟨e₁, h1, h1'⟩ := exists_boxExpect_close hβ hplus (IsLocal.mul hβ hplus hF hK)
  obtain ⟨e₂, h2, h2'⟩ := exists_boxExpect_close hβ hplus hF
  obtain ⟨e₃, h3, h3'⟩ := exists_boxExpect_close hβ hplus hK
  have hboxK : ∀ n g, |boxExpect β (cube n) g K| ≤ L := fun n g => by
    have k1 := gibbsMean_mono (fun u v : cube n => coupling β u v) (fun u : cube n => g u)
      (F := fun _ => -L) (G := fun σ => K (extend (cube n) σ)) fun σ => (abs_le.mp (hL _)).1
    have k2 := gibbsMean_mono (fun u v : cube n => coupling β u v) (fun u : cube n => g u)
      (F := fun σ => K (extend (cube n) σ)) (G := fun _ => L) fun σ => (abs_le.mp (hL _)).2
    rw [gibbsMean_const] at k1 k2
    exact abs_le.mpr ⟨k1, k2⟩
  have hstateF : ∀ g, |stateExpect β g F| ≤ M := fun g => by
    have h := norm_integral_le_of_norm_le_const
      (μ := (fieldState β g : Measure (Site → Bool))) (f := F) (C := M)
      (Eventually.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hM σ))
    simpa [stateExpect] using h
  refine ⟨fun n => e₁ n + (e₂ n * L + M * e₃ n), ?_, ?_⟩
  · simpa using h1.add ((h2.mul_const L).add (h3.const_mul M))
  · filter_upwards [h1', h2', h3'] with n k1 k2 k3 g
    have hsplit : boxCov β (cube n) g F K - covar β g F K
        = (boxExpect β (cube n) g (fun σ => F σ * K σ) - stateExpect β g fun σ => F σ * K σ)
          - ((boxExpect β (cube n) g F - stateExpect β g F) * boxExpect β (cube n) g K
            + stateExpect β g F * (boxExpect β (cube n) g K - stateExpect β g K)) := by
      rw [covar_eq β g hF.continuous hK.continuous, boxCov]
      ring
    rw [hsplit]
    refine (abs_sub _ _).trans (add_le_add (k1 g) ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
    · rw [abs_mul]
      exact mul_le_mul (k2 g) (hboxK n g) (abs_nonneg _) ((abs_nonneg _).trans (k2 g))
    · rw [abs_mul]
      exact mul_le_mul (hstateF g) (k3 g) (abs_nonneg _) ((abs_nonneg _).trans (hstateF g))

/-- The covariances of two local functions are close for fields that agree on a large cube, uniformly
in these fields. -/
theorem exists_covar_close {F K : (Site → Bool) → ℝ} (hF : IsLocal F) (hK : IsLocal K) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ g₁ g₂ : Site → ℝ,
      (∀ y ∈ cube n, g₁ y = g₂ y) → |covar β g₁ F K - covar β g₂ F K| ≤ ε n := by
  obtain ⟨ε, h, h'⟩ := exists_boxCov_close hβ hplus hF hK
  refine ⟨fun n => ε n + ε n, by simpa using h.add h, ?_⟩
  filter_upwards [h'] with n hn g₁ g₂ hg
  have heq : boxCov β (cube n) g₁ F K = boxCov β (cube n) g₂ F K := by
    simp only [boxCov, boxExpect_congr_field β hg]
  have h1 := abs_le.mp (hn g₁)
  have h2 := abs_le.mp (hn g₂)
  rw [heq] at h1
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### Raising the field on a finite set -/

omit hplus in
theorem hasDerivAt_boxExpect_raise {Λ Q : Finset Site} (hQ : Q ⊆ Λ) (g : Site → ℝ)
    (F : (Site → Bool) → ℝ) (s : ℝ) :
    HasDerivAt (fun s => boxExpect β Λ (raise g Q s) F)
      (boxCov β Λ (raise g Q s) F (linearSum Q fun _ => 1)) s := by
  have h := GHS.hasDerivAt_gibbsMean_line (fun u v : Λ => coupling β u v)
    (fun u v => coupling_nonneg hβ _ _) (fun u : Λ => g u)
    (fun v : Λ => 1 * if (v : Site) ∈ Q then 1 else 0) (fun σ => F (extend Λ σ)) s
  have hfield : ∀ s : ℝ, (fun v : Λ => g v + s * (1 * if (v : Site) ∈ Q then 1 else 0))
      = fun v : Λ => raise g Q s v := fun s => funext fun v => by rw [raise_apply, one_mul]
  have hlin : linearSpin (fun v : Λ => 1 * if (v : Site) ∈ Q then (1 : ℝ) else 0)
      = fun σ => linearSum Q (fun _ => 1) (extend Λ σ) :=
    funext fun σ => linearSpin_indicator Λ Q hQ 1 σ
  simp only [hfield, hlin] at h
  exact h

/-- The derivative of a local expectation in infinite volume, when the field is raised on the finite
set `Q`. -/
theorem hasDerivAt_stateExpect_raise {F : (Site → Bool) → ℝ} (hF : IsLocal F) (g : Site → ℝ)
    (Q : Finset Site) (s : ℝ) :
    HasDerivAt (fun s => stateExpect β (raise g Q s) F)
      (covar β (raise g Q s) F (linearSum Q fun _ => 1)) s := by
  obtain ⟨ε, hε, hle⟩ := exists_boxCov_close hβ hplus hF
    (isLocal_of_dependsOn (dependsOn_linearSum Q fun _ => 1))
  obtain ⟨N, hN⟩ := exists_cube_superset Q
  refine hasDerivAt_of_tendstoUniformlyOnFilter (l := atTop)
    (f := fun n s => boxExpect β (cube n) (raise g Q s) F)
    (f' := fun n s => boxCov β (cube n) (raise g Q s) F (linearSum Q fun _ => 1))
    (g' := fun s => covar β (raise g Q s) F (linearSum Q fun _ => 1)) ?_ ?_ ?_
  · rw [Metric.tendstoUniformlyOnFilter_iff]
    intro δ hδ
    have hev : ∀ᶠ n in atTop, ∀ s : ℝ, dist (covar β (raise g Q s) F (linearSum Q fun _ => 1))
        (boxCov β (cube n) (raise g Q s) F (linearSum Q fun _ => 1)) < δ := by
      filter_upwards [hle, hε.eventually_lt_const hδ] with n h1 h2 s
      rw [dist_comm, Real.dist_eq]
      exact (h1 _).trans_lt h2
    exact (hev.prod_inl _).mono fun q hq => hq q.2
  · exact ((eventually_ge_atTop N).prod_inl _).mono fun q hq =>
      hasDerivAt_boxExpect_raise hβ (hN q.1 hq) g F q.2
  · exact Eventually.of_forall fun s => tendsto_boxExpect_cube hβ hplus _ hF.continuous

/-! ### The derivative in a constant field -/

end State

end IsingMag
