-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.SiteReflection
public import IsingMag.Lattice.Symmetry

/-!
# Reflections of the lattice through planes of sites

* `covar_reflect_sq_le`: the inequality of Cauchy and Schwarz for two spins and their mirror images.
* `covar_reflect_le`: two spins on the same side of the plane are at least as strongly correlated as
  one of them with the mirror image of the other.
* `pairCov_axis_sq_le`: with the plane `z₁ = 0`, the sequence `i ↦ K_h(2 i e₁)` is log convex.
* `pairCov_axis_le`: with two diagonal planes, `K_h(x)` is at least `K_h(|x|₁ e₁)`.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

/-- A reflection `θ` of the lattice through the plane `S`, which separates the side `L` from its
mirror image, and which maps every centred cube to itself. -/
structure IsPlaneReflection (θ : Site → Site) (S L : Set Site) : Prop where
  involutive : Function.Involutive θ
  adjacent : ∀ u v, Adjacent (θ u) (θ v) ↔ Adjacent u v
  cube : ∀ n, ∀ z ∈ cube n, θ z ∈ IsingMag.cube n
  fixed : ∀ v ∈ S, θ v = v
  mirror : ∀ v ∈ L, θ v ∉ L ∧ θ v ∉ S
  cover : ∀ v, v ∈ L ∨ v ∈ S ∨ θ v ∈ L
  separated : ∀ u ∈ L, ∀ v, v ∉ L → v ∉ S → ¬ Adjacent u v

/-- The reflection of a cube. -/
def cubeReflect {θ : Site → Site} {S L : Set Site} (h : IsPlaneReflection θ S L) (n : ℕ)
    (v : cube n) : cube n := ⟨θ v, h.cube n v v.2⟩

theorem isReflection_cube {β : ℝ} (hβ : 0 ≤ β) {θ : Site → Site} {S L : Set Site}
    (h : IsPlaneReflection θ S L) (c : ℝ) (n : ℕ) :
    IsReflection (fun u v : cube n => coupling β u v) (fun _ => c) (cubeReflect h n)
      (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' L) where
  nonneg u v := coupling_nonneg hβ _ _
  symm u v := coupling_comm β _ _
  involutive v := Subtype.ext (h.involutive v)
  coupling u v := by simp only [IsingMag.coupling, cubeReflect, h.adjacent]
  field _ := rfl
  fixed v hv := Subtype.ext (h.fixed v hv)
  mirror v hv := h.mirror v hv
  cover v := h.cover v
  separated u hu v hv hv' := ite_eq_right (h.separated u hu v hv hv')

section State

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- The covariance as the mean of a product of centred spins. -/
theorem stateExpect_centred (c : ℝ) (x y : Site) :
    stateExpect β (constField c) (fun σ => (spin (σ x) - magnetization β c)
        * (spin (σ y) - magnetization β c))
      = covar β (constField c) (fun σ => spin (σ x)) fun σ => spin (σ y) := by
  have hx := stateExpect_spin hβ hplus c x
  have hy := stateExpect_spin hβ hplus c y
  unfold stateExpect at hx hy
  rw [covar, ProbabilityTheory.covariance, hx, hy]
  rfl

theorem tendsto_centred (c : ℝ) (x y : Site) :
    Tendsto (fun n => boxExpect β (cube n) (constField c) fun σ =>
        (spin (σ x) - magnetization β c) * (spin (σ y) - magnetization β c)) atTop
      (𝓝 (covar β (constField c) (fun σ => spin (σ x)) fun σ => spin (σ y))) := by
  rw [← stateExpect_centred hβ hplus c x y]
  exact tendsto_boxExpect_cube hβ hplus _
    (((continuous_spin_apply x).sub continuous_const).mul
      ((continuous_spin_apply y).sub continuous_const))

variable {θ : Site → Site} {S L : Set Site} (hθ : IsPlaneReflection θ S L)

include hθ

/-- The inequality of Cauchy and Schwarz for two spins on one side and their mirror images. -/
theorem covar_reflect_sq_le (c : ℝ) {a b : Site} (ha : a ∈ L ∨ a ∈ S) (hb : b ∈ L ∨ b ∈ S) :
    covar β (constField c) (fun σ => spin (σ (θ a))) (fun σ => spin (σ b)) ^ 2
      ≤ covar β (constField c) (fun σ => spin (σ (θ a))) (fun σ => spin (σ a))
        * covar β (constField c) (fun σ => spin (σ (θ b))) fun σ => spin (σ b) := by
  refine le_of_tendsto_of_tendsto ((tendsto_centred hβ hplus c (θ a) b).pow 2)
    ((tendsto_centred hβ hplus c (θ a) a).mul (tendsto_centred hβ hplus c (θ b) b)) ?_
  obtain ⟨N, hN⟩ := exists_cube_superset {a, b}
  filter_upwards [eventually_ge_atTop N] with n hn
  have han : a ∈ cube n := hN n hn (by simp)
  have hbn : b ∈ cube n := hN n hn (by simp)
  set m := magnetization β c
  have hside : ∀ x (hx : x ∈ cube n), (x ∈ L ∨ x ∈ S) →
      OnSide (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' L)
        (fun σ : cube n → Bool => spin (σ ⟨x, hx⟩) - m) := fun x hx hs σ τ h => by
    simp only [h ⟨x, hx⟩ hs]
  have key := gibbsMean_reflect_sq_le (isReflection_cube hβ hθ c n) (hside a han ha)
    (hside b hbn hb)
  have hbox : ∀ x y (hx : x ∈ cube n) (hy : y ∈ cube n),
      boxExpect β (cube n) (constField c) (fun σ => (spin (σ (θ x)) - m) * (spin (σ y) - m))
        = gibbsMean (fun u v : cube n => coupling β u v) (fun _ => c)
          fun σ => (spin (σ (cubeReflect hθ n ⟨x, hx⟩)) - m) * (spin (σ ⟨y, hy⟩) - m) :=
    fun x y hx hy => by
      have hθx := hθ.cube n x hx
      simp only [boxExpect, extend, hθx, hy, dite_true, cubeReflect]
  rw [hbox a b han hbn, hbox a a han han, hbox b b hbn hbn]
  exact key

/-- Two spins on the same side are at least as strongly correlated as one of them with the mirror
image of the other. -/
theorem covar_reflect_le (c : ℝ) {a b : Site} (ha : a ∈ L ∨ a ∈ S) (hb : b ∈ L ∨ b ∈ S) :
    covar β (constField c) (fun σ => spin (σ (θ a))) (fun σ => spin (σ b))
      ≤ covar β (constField c) (fun σ => spin (σ a)) fun σ => spin (σ b) := by
  refine le_of_tendsto_of_tendsto (tendsto_centred hβ hplus c (θ a) b)
    (tendsto_centred hβ hplus c a b) ?_
  obtain ⟨N, hN⟩ := exists_cube_superset {a, b}
  filter_upwards [eventually_ge_atTop N] with n hn
  have han : a ∈ cube n := hN n hn (by simp)
  have hbn : b ∈ cube n := hN n hn (by simp)
  set m := magnetization β c
  have hside : ∀ x (hx : x ∈ cube n), (x ∈ L ∨ x ∈ S) →
      OnSide (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' L)
        (fun σ : cube n → Bool => spin (σ ⟨x, hx⟩) - m) := fun x hx hs σ τ h => by
    simp only [h ⟨x, hx⟩ hs]
  have hmono : ∀ x : cube n, Monotone fun σ : cube n → Bool => spin (σ x) - m :=
    fun x σ τ h => sub_le_sub_right (spin_mono (h x)) m
  have key := gibbsMean_reflect_le (isReflection_cube hβ hθ c n) (hside a han ha)
    (hside b hbn hb) (hmono _) (hmono _)
  have hθa := hθ.cube n a han
  have h1 : boxExpect β (cube n) (constField c)
      (fun σ => (spin (σ (θ a)) - m) * (spin (σ b) - m))
        = gibbsMean (fun u v : cube n => coupling β u v) (fun _ => c)
          fun σ => (spin (σ (cubeReflect hθ n ⟨a, han⟩)) - m) * (spin (σ ⟨b, hbn⟩) - m) := by
    simp only [boxExpect, extend, hθa, hbn, dite_true, cubeReflect]
  have h2 : boxExpect β (cube n) (constField c)
      (fun σ => (spin (σ a) - m) * (spin (σ b) - m))
        = gibbsMean (fun u v : cube n => coupling β u v) (fun _ => c)
          fun σ => (spin (σ ⟨a, han⟩) - m) * (spin (σ ⟨b, hbn⟩) - m) := by
    simp only [boxExpect, extend, han, hbn, dite_true]
  rw [h1, h2]
  exact key

end State

/-! ### The two kinds of planes -/

/-- Two coordinates of neighbours differ by at most one in total. -/
theorem Adjacent.pair_le {u v : Site} (h : Adjacent u v) {i j : Fin 3} (hij : i ≠ j) :
    |u i - v i| + |u j - v j| ≤ 1 := by
  have h' : ∑ k, |u k - v k| = 1 := h
  rw [← h', ← Finset.sum_pair (f := fun k => |u k - v k|) hij]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _

/-- The reflection of the first coordinate. -/
def axisReflect (z : Site) : Site := fun i => if i = 0 then -z i else z i

theorem isPlaneReflection_axis :
    IsPlaneReflection axisReflect {z | z 0 = 0} {z | z 0 < 0} where
  involutive z := by
    funext i
    simp only [axisReflect]
    split_ifs <;> simp
  adjacent u v := by
    have habs : ∀ i, |axisReflect u i - axisReflect v i| = |u i - v i| := fun i => by
      simp only [axisReflect]
      split_ifs
      · rw [neg_sub_neg, abs_sub_comm]
      · rfl
    simp only [Adjacent, habs]
  cube n z hz := mem_cube.mpr fun i => by
    have h := mem_cube.mp hz i
    simp only [axisReflect]
    split_ifs
    · rwa [abs_neg]
    · exact h
  fixed v hv := by
    funext i
    simp only [axisReflect]
    split_ifs with hi
    · rw [hi, show v 0 = 0 from hv, neg_zero]
    · rfl
  mirror v hv := by
    have h : v 0 < 0 := hv
    have h0 : axisReflect v 0 = -v 0 := rfl
    simp only [Set.mem_ofPred_eq, h0]
    omega
  cover v := by
    have h0 : axisReflect v 0 = -v 0 := rfl
    simp only [Set.mem_ofPred_eq, h0]
    omega
  separated u hu v hv hv' h := by
    have h1 := h.pair_le (i := 0) (j := 1) (by decide)
    have h2 := abs_nonneg (u 1 - v 1)
    have h3 := neg_abs_le (u 0 - v 0)
    have h4 : u 0 < 0 := hu
    have h5 : ¬ v 0 < 0 := hv
    have h6 : ¬ v 0 = 0 := hv'
    omega

/-- The exchange of two coordinates. -/
def swapReflect (i j : Fin 3) (z : Site) : Site := fun k => z (Equiv.swap i j k)

theorem isPlaneReflection_swap {i j : Fin 3} (hij : i ≠ j) :
    IsPlaneReflection (swapReflect i j) {z | z i = z j} {z | z i < z j} where
  involutive z := by
    funext k
    simp only [swapReflect, Equiv.swap_apply_self]
  adjacent u v := by
    simp only [Adjacent, swapReflect]
    rw [Equiv.sum_comp (Equiv.swap i j) fun k => |u k - v k|]
  cube n z hz := mem_cube.mpr fun k => mem_cube.mp hz _
  fixed v hv := by
    have h : v i = v j := hv
    funext k
    simp only [swapReflect, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, h]
    · rw [h2, h]
    · rfl
  mirror v hv := by
    have h : v i < v j := hv
    have h1 : swapReflect i j v i = v j := by simp [swapReflect]
    have h2 : swapReflect i j v j = v i := by simp [swapReflect]
    simp only [Set.mem_ofPred_eq, h1, h2]
    omega
  cover v := by
    have h1 : swapReflect i j v i = v j := by simp [swapReflect]
    have h2 : swapReflect i j v j = v i := by simp [swapReflect]
    simp only [Set.mem_ofPred_eq, h1, h2]
    omega
  separated u hu v hv hv' h := by
    have h1 := h.pair_le hij
    have h2 := neg_abs_le (u i - v i)
    have h3 := le_abs_self (u j - v j)
    have h4 : u i < u j := hu
    have h5 : ¬ v i < v j := hv
    have h6 : ¬ v i = v j := hv'
    omega

section PairCov

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- The even terms of the sequence `K_h(j e₁)` are log convex. -/
theorem pairCov_axis_sq_le (h : ℝ) (i : ℕ) :
    pairCov β h (axisPoint (2 * (i + 1))) ^ 2
      ≤ pairCov β h (axisPoint (2 * i)) * pairCov β h (axisPoint (2 * (i + 2))) := by
  let p : ℕ → Site := fun k => Pi.single 0 (-(k : ℤ))
  have hp : ∀ k, p k ∈ {z : Site | z 0 < 0} ∨ p k ∈ {z : Site | z 0 = 0} := fun k => by
    simp only [Set.mem_ofPred_eq, p, Pi.single_eq_same]
    omega
  have hdiff : ∀ k l : ℕ, p l - axisReflect (p k) = -axisPoint (k + l) := fun k l => by
    funext c
    by_cases hc : c = 0
    · subst hc
      simp only [p, axisPoint, axisReflect, Pi.sub_apply, Pi.neg_apply, Pi.single_eq_same, ite_true]
      push_cast
      ring
    · simp only [p, axisPoint, axisReflect, Pi.sub_apply, Pi.neg_apply, Pi.single_eq_of_ne hc,
        ite_eq_right hc]
      ring
  have hcov : ∀ k l : ℕ, covar β (constField h) (fun σ => spin (σ (axisReflect (p k))))
      (fun σ => spin (σ (p l))) = pairCov β h (axisPoint (k + l)) := fun k l => by
    rw [covar_eq_pairCov hβ hplus, hdiff, pairCov_neg hβ hplus]
  have key := covar_reflect_sq_le hβ hplus isPlaneReflection_axis h (hp i) (hp (i + 2))
  rw [hcov, hcov, hcov] at key
  convert key using 3 <;> congr 1 <;> ring

/-- The diagonal reflection moves the coordinate `i` into the coordinate `j` and does not increase
the pair covariance. -/
theorem pairCov_diagonal_le (h : ℝ) {i j : Fin 3} (hij : i ≠ j) {x : Site} (hi : 0 ≤ x i)
    (hj : 0 ≤ x j) :
    pairCov β h (Function.update (Function.update x i 0) j (x i + x j)) ≤ pairCov β h x := by
  let a : Site := Pi.single i (-x i)
  let b : Site := Function.update x i 0
  have ha : a ∈ {z : Site | z i < z j} ∨ a ∈ {z : Site | z i = z j} := by
    simp only [Set.mem_ofPred_eq, a, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm]
    omega
  have hb : b ∈ {z : Site | z i < z j} ∨ b ∈ {z : Site | z i = z j} := by
    simp only [Set.mem_ofPred_eq, b, Function.update_self, Function.update_of_ne hij.symm]
    omega
  have key := covar_reflect_le hβ hplus (isPlaneReflection_swap hij) h ha hb
  rw [covar_eq_pairCov hβ hplus, covar_eq_pairCov hβ hplus] at key
  have h1 : b - swapReflect i j a = Function.update (Function.update x i 0) j (x i + x j) := by
    funext k
    by_cases hkj : k = j
    · subst hkj
      simp [a, b, swapReflect, Function.update_of_ne hij.symm, add_comm]
    · by_cases hki : k = i
      · subst hki
        simp [a, b, swapReflect, Function.update_of_ne hij, Pi.single_eq_of_ne hij.symm]
      · simp [a, b, swapReflect, Function.update_of_ne hkj, Function.update_of_ne hki,
          Equiv.swap_apply_of_ne_of_ne hki hkj, Pi.single_eq_of_ne hki]
  have h2 : b - a = x := by
    funext k
    by_cases hki : k = i
    · subst hki
      simp [a, b]
    · simp [a, b, Function.update_of_ne hki, Pi.single_eq_of_ne hki]
  rwa [h1, h2] at key

/-- The pair covariance at `x` is at least the one at the point of the axis with the same sum of the
absolute values of the coordinates. -/
theorem pairCov_axis_le (h : ℝ) (x : Site) :
    pairCov β h (axisPoint (∑ i, (x i).natAbs)) ≤ pairCov β h x := by
  rw [← pairCov_abs hβ hplus h x]
  set y : Site := fun i => |x i| with hy
  have hy0 : ∀ i, 0 ≤ y i := fun i => abs_nonneg _
  have h1 := pairCov_diagonal_le hβ hplus h (i := 1) (j := 0) (by decide) (hy0 1) (hy0 0)
  set z : Site := Function.update (Function.update y 1 0) 0 (y 1 + y 0) with hz
  have hz0 : z 0 = y 1 + y 0 := by simp [hz]
  have hz1 : z 1 = 0 := by simp [hz]
  have hz2 : z 2 = y 2 := by simp [hz]
  have h2 := pairCov_diagonal_le hβ hplus h (i := 2) (j := 0) (x := z) (by decide)
    (by rw [hz2]; exact hy0 2) (by rw [hz0]; exact add_nonneg (hy0 1) (hy0 0))
  refine le_trans (le_of_eq (congrArg _ ?_)) (h2.trans h1)
  funext k
  have hsum : ((∑ i, (x i).natAbs : ℕ) : ℤ) = y 0 + y 1 + y 2 := by
    simp only [Fin.sum_univ_three, hy]
    push_cast
    ring
  fin_cases k
  · change axisPoint _ 0 = _
    rw [axisPoint, Pi.single_eq_same, hsum]
    simp only [Fin.zero_eta, Function.update_self, hz2, hz0]
    ring
  · simp [axisPoint, hz1]
  · simp [axisPoint]

end PairCov

end IsingMag
