-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Response

/-!
# Symmetries of the lattice

A bijection of the lattice that keeps nearest neighbours maps the infinite-volume states to
infinite-volume states.  In a constant field the covariance of two spins depends only on the
difference `y - x` of the sites, and `pairCov β h (y - x)` does not change under permutations and
sign changes of the coordinates.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

/-- The box `φ(Λ)` in the field `g` is the image of the box `Λ` in the field `g ∘ φ`. -/
theorem boxExpect_map (β : ℝ) (φ : Site ≃ Site)
    (hφ : ∀ u v, Adjacent (φ u) (φ v) ↔ Adjacent u v) (Λ : Finset Site) (g : Site → ℝ)
    (F : (Site → Bool) → ℝ) :
    boxExpect β Λ (fun x => g (φ x)) (fun σ => F fun x => σ (φ.symm x))
      = boxExpect β (Λ.map φ.toEmbedding) g F := by
  have hmem : ∀ a, a ∈ Λ ↔ φ a ∈ Λ.map φ.toEmbedding := fun a => by simp
  let e : Λ ≃ (Λ.map φ.toEmbedding : Finset Site) := φ.subtypeEquiv hmem
  have he : ∀ u : Λ, (e u : Site) = φ u := fun u => rfl
  have hsymm : ∀ w : (Λ.map φ.toEmbedding : Finset Site), (e.symm w : Site) = φ.symm w :=
    fun w => rfl
  have h := gibbsMean_relabel e (fun u v : Λ => coupling β u v)
    (fun u v : (Λ.map φ.toEmbedding : Finset Site) => coupling β u v) (fun u : Λ => g (φ u))
    (fun u => g u) (fun u v => by simp only [coupling, he, hφ]) (fun u => by rw [he])
    (fun σ => F (extend (Λ.map φ.toEmbedding) σ))
  unfold boxExpect
  rw [← h]
  refine congrArg _ (funext fun σ => congrArg F (funext fun x => ?_))
  by_cases hx : φ.symm x ∈ Λ
  · have hx' : x ∈ Λ.map φ.toEmbedding := by simpa using (hmem _).mp hx
    simp only [extend, hx, hx', dite_true]
    exact congrArg σ (Subtype.ext (hsymm ⟨x, hx'⟩).symm)
  · have hx' : x ∉ Λ.map φ.toEmbedding := fun h => hx ((hmem _).mpr (by simpa using h))
    simp only [extend, hx, hx', dite_false]

section State

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- Expectations in the image of a state under a symmetry of the lattice. -/
theorem stateExpect_map (φ : Site ≃ Site) (hφ : ∀ u v, Adjacent (φ u) (φ v) ↔ Adjacent u v)
    (g : Site → ℝ) {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    stateExpect β (fun x => g (φ x)) (fun σ => F fun x => σ (φ.symm x)) = stateExpect β g F := by
  have hcont : Continuous fun σ : Site → Bool => F fun x => σ (φ.symm x) :=
    hF.comp (continuous_pi fun x => continuous_apply (φ.symm x))
  refine tendsto_nhds_unique (tendsto_boxExpect_cube hβ hplus (fun x => g (φ x)) hcont) ?_
  have hexhaust : ∀ m, ∀ᶠ n in atTop, cube m ⊆ (cube n).map φ.toEmbedding := fun m => by
    obtain ⟨N, hN⟩ := exists_cube_superset ((cube m).map φ.symm.toEmbedding)
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    have h1 : φ.symm x ∈ cube n := hN n hn (mem_map_of_mem φ.symm.toEmbedding hx)
    have h2 := mem_map_of_mem φ.toEmbedding h1
    simpa using h2
  have hlim := tendsto_boxExpect hβ hplus g (Λ := fun n => (cube n).map φ.toEmbedding)
    (G := fun _ => g) hexhaust (fun _ => Eventually.of_forall fun _ _ _ => rfl) hF
  exact hlim.congr fun n => (boxExpect_map β φ hφ (cube n) g F).symm

/-- The covariance of two spins under a symmetry of the lattice. -/
theorem covar_spin_map (φ : Site ≃ Site) (hφ : ∀ u v, Adjacent (φ u) (φ v) ↔ Adjacent u v)
    (g : Site → ℝ) (x y : Site) :
    covar β g (fun σ => spin (σ (φ x))) (fun σ => spin (σ (φ y)))
      = covar β (fun z => g (φ z)) (fun σ => spin (σ x)) fun σ => spin (σ y) := by
  have hx := continuous_spin_apply (φ x)
  have hy := continuous_spin_apply (φ y)
  have hxy : Continuous fun σ : Site → Bool => spin (σ (φ x)) * spin (σ (φ y)) := hx.mul hy
  rw [covar_eq β _ hx hy, covar_eq β _ (continuous_spin_apply x) (continuous_spin_apply y),
    ← stateExpect_map hβ hplus φ hφ g hxy, ← stateExpect_map hβ hplus φ hφ g hx,
    ← stateExpect_map hβ hplus φ hφ g hy]
  simp only [Equiv.symm_apply_apply]

end State

/-! ### The pair covariance in a constant field -/

/-- The covariance `K_h(x)` of the spins at `0` and `x` in the constant field `h`. -/
noncomputable def pairCov (β h : ℝ) (x : Site) : ℝ :=
  covar β (constField h) (fun σ => spin (σ 0)) fun σ => spin (σ x)

section PairCov

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- The covariance of two spins depends only on the difference of the sites. -/
theorem covar_eq_pairCov (h : ℝ) (x y : Site) :
    covar β (constField h) (fun σ => spin (σ x)) (fun σ => spin (σ y)) = pairCov β h (y - x) := by
  have hφ : ∀ u v : Site, Adjacent (Equiv.addRight x u) (Equiv.addRight x v) ↔ Adjacent u v :=
    fun u v => by simp only [Adjacent, Equiv.coe_addRight, Pi.add_apply, add_sub_add_right_eq_sub]
  have key := covar_spin_map hβ hplus (Equiv.addRight x) hφ (constField h) 0 (y - x)
  simp only [Equiv.coe_addRight, zero_add, sub_add_cancel] at key
  exact key

/-- A symmetry of the lattice that fixes the origin keeps the pair covariance. -/
theorem pairCov_map (h : ℝ) (φ : Site ≃ Site) (hφ : ∀ u v, Adjacent (φ u) (φ v) ↔ Adjacent u v)
    (h0 : φ 0 = 0) (x : Site) : pairCov β h (φ x) = pairCov β h x := by
  have key := covar_spin_map hβ hplus φ hφ (constField h) 0 x
  rw [h0] at key
  exact key

/-- Permutations of the coordinates keep the pair covariance. -/
theorem pairCov_perm (h : ℝ) (e : Equiv.Perm (Fin 3)) (x : Site) :
    pairCov β h (fun i => x (e i)) = pairCov β h x := by
  let φ : Site ≃ Site := Equiv.arrowCongr e.symm (Equiv.refl ℤ)
  have happ : ∀ z i, φ z i = z (e i) := fun z i => rfl
  refine pairCov_map hβ hplus h φ (fun u v => ?_) (funext fun i => rfl) x
  simp only [Adjacent, happ]
  rw [Equiv.sum_comp e fun i => |u i - v i|]

/-- Sign changes of the coordinates keep the pair covariance. -/
theorem pairCov_abs (h : ℝ) (x : Site) : pairCov β h (fun i => |x i|) = pairCov β h x := by
  classical
  let f : Site → Site := fun z i => if x i < 0 then -z i else z i
  have hf : Function.Involutive f := fun z => by
    funext i
    simp only [f]
    split_ifs <;> simp
  let φ : Site ≃ Site := hf.toPerm
  have happ : ∀ z i, φ z i = if x i < 0 then -z i else z i := fun z i => rfl
  have hx : φ x = fun i => |x i| := by
    funext i
    rw [happ]
    split_ifs with hi
    · rw [abs_of_neg hi]
    · rw [abs_of_nonneg (not_lt.mp hi)]
  rw [← hx]
  refine pairCov_map hβ hplus h φ (fun u v => ?_) (funext fun i => by rw [happ]; simp) x
  have habs : ∀ i, |φ u i - φ v i| = |u i - v i| := fun i => by
    rw [happ, happ]
    split_ifs
    · rw [neg_sub_neg, abs_sub_comm]
    · rfl
  simp only [Adjacent, habs]

theorem pairCov_neg (h : ℝ) (x : Site) : pairCov β h (-x) = pairCov β h x := by
  rw [← pairCov_abs hβ hplus h (-x), ← pairCov_abs hβ hplus h x]
  simp only [Pi.neg_apply, abs_neg]

theorem pairCov_nonneg (h : ℝ) (x : Site) : 0 ≤ pairCov β h x :=
  covar_nonneg hβ hplus _ (continuous_spin_apply 0) (continuous_spin_apply x) (spin_monotone 0)
    (spin_monotone x)

theorem pairCov_le (h : ℝ) (x : Site) : pairCov β h x ≤ stateCorr β 2 ![0, x] :=
  covar_spin_le hβ hplus _ 0 x

end PairCov

end IsingMag
