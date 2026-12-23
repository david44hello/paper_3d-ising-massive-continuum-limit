-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Tightness

/-!
# Bounded sets of Schwartz functions are precompact

Every continuous seminorm of the Schwartz space of `ℝ³` is at most the largest of finitely many
supremum norms `sup |B_i f|`, where the `B_i` are continuous operators of the Schwartz space: products
of a polynomial and derivatives.  On a bounded set the functions `B_i f` have a common decay and a
common Lipschitz constant.  So finitely many of them come close to all of them.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

/-! ### Seminorms and supremum norms -/

/-- The seminorm `sup |x|^k |D^m f(x)|` of a function with values in a finite-dimensional space is at
most a constant times the largest of finitely many supremum norms of real Schwartz functions, which
depend on `f` in a linear and continuous way. -/
theorem strong_seminorm_le_coord (m : ℕ) : ∀ (k : ℕ) (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F],
    ∃ (ι : Type) (_ : Fintype ι) (B : ι → 𝓢(Space, F) →L[ℝ] 𝓢(Space, ℝ)) (C : ℝ),
      0 ≤ C ∧ ∀ (f : 𝓢(Space, F)) (a : ℝ), 0 ≤ a → (∀ i x, |B i f x| ≤ a) →
        SchwartzMap.seminorm ℝ k m f ≤ C * a := by
  induction m with
  | zero =>
    intro k F _ _ _
    let b := Module.finBasis ℝ F
    have hw : Function.HasTemperateGrowth fun x : Space => (1 + ‖x‖ ^ 2) ^ k :=
      ((Function.HasTemperateGrowth.const (1 : ℝ)).add
        (Function.hasTemperateGrowth_norm_sq Space)).pow k
    refine ⟨Fin (Module.finrank ℝ F), inferInstance, fun i =>
      (SchwartzMap.smulLeftCLM ℝ fun x : Space => (1 + ‖x‖ ^ 2) ^ k).comp
        (SchwartzMap.postcompCLM (LinearMap.toContinuousLinearMap (b.coord i))),
      ∑ i, ‖b i‖, Finset.sum_nonneg fun i _ => norm_nonneg _, fun f a ha h => ?_⟩
    refine SchwartzMap.seminorm_le_bound ℝ k 0 f
      (mul_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _) ha) fun x => ?_
    rw [norm_iteratedFDeriv_zero]
    have h1 : ‖x‖ ^ k ≤ (1 + ‖x‖ ^ 2) ^ k :=
      pow_le_pow_left₀ (norm_nonneg x) (by nlinarith [sq_nonneg (‖x‖ - 1)]) k
    have h2 : ‖f x‖ ≤ ∑ i, |b.coord i (f x)| * ‖b i‖ := by
      conv_lhs => rw [← b.sum_repr (f x)]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      rfl
    have h3 : ∀ i, (1 + ‖x‖ ^ 2) ^ k * |b.coord i (f x)| ≤ a := fun i => by
      have h4 := h i x
      rw [ContinuousLinearMap.comp_apply, SchwartzMap.smulLeftCLM_apply_apply hw,
        SchwartzMap.postcompCLM_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖x‖ ^ 2) ^ k)] at h4
      exact h4
    calc ‖x‖ ^ k * ‖f x‖
        ≤ (1 + ‖x‖ ^ 2) ^ k * ∑ i, |b.coord i (f x)| * ‖b i‖ :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = ∑ i, ((1 + ‖x‖ ^ 2) ^ k * |b.coord i (f x)|) * ‖b i‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i, a * ‖b i‖ :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h3 i) (norm_nonneg _)
      _ = (∑ i, ‖b i‖) * a := by rw [← Finset.mul_sum, mul_comm]
  | succ m ih =>
    intro k F _ _ _
    obtain ⟨ι, hι, B, C, hC, h⟩ := ih k (Space →L[ℝ] F)
    refine ⟨ι, hι, fun i => (B i).comp (SchwartzMap.fderivCLM ℝ Space F), C, hC, fun f a ha hf => ?_⟩
    refine SchwartzMap.seminorm_le_bound ℝ k (m + 1) f (mul_nonneg hC ha) fun x => ?_
    have h1 := h (SchwartzMap.fderivCLM ℝ Space F f) a ha hf
    have h2 := (SchwartzMap.le_seminorm ℝ k m (SchwartzMap.fderivCLM ℝ Space F f) x).trans h1
    have h3 : ⇑(SchwartzMap.fderivCLM ℝ Space F f) = fderiv ℝ f :=
      funext fun y => SchwartzMap.fderivCLM_apply ℝ f y
    rwa [h3, norm_iteratedFDeriv_fderiv] at h2

/-- Every continuous seminorm is at most the largest of finitely many supremum norms `sup |B_i f|`
with continuous operators `B_i` of the Schwartz space. -/
theorem strong_exists_sup_bound (p : Seminorm ℝ 𝓢(Space, ℝ)) (hp : Continuous p) :
    ∃ (ι : Type) (_ : Fintype ι) (B : ι → 𝓢(Space, ℝ) →L[ℝ] 𝓢(Space, ℝ)),
      ∀ (f : 𝓢(Space, ℝ)) (a : ℝ), 0 ≤ a → (∀ i x, |B i f x| ≤ a) → p f ≤ a := by
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ Space ℝ) p hp
  choose ι hι B c hc h using fun m : ℕ × ℕ => strong_seminorm_le_coord m.2 m.1 ℝ
  set D : ℝ := C * ∑ m ∈ s, c m with hD
  have hD0 : 0 ≤ D := mul_nonneg C.2 (Finset.sum_nonneg fun m _ => hc m)
  have hD1 : 0 < D + 1 := by linarith
  refine ⟨Σ m : s, ι m, inferInstance, fun i => (D + 1) • B i.1 i.2, fun f a ha hf => ?_⟩
  have h1 : ∀ m ∈ s, SchwartzMap.seminorm ℝ m.1 m.2 f ≤ c m * (a / (D + 1)) := fun m hm => by
    refine h m f (a / (D + 1)) (by positivity) fun i x => ?_
    have h2 := hf ⟨⟨m, hm⟩, i⟩ x
    rw [le_div_iff₀ hD1]
    have h3 : (((D + 1) • B m i) f) x = (D + 1) * B m i f x := rfl
    rw [h3, abs_mul, abs_of_pos hD1] at h2
    linarith
  have h4 : (s.sup (schwartzSeminormFamily ℝ Space ℝ) : Seminorm ℝ 𝓢(Space, ℝ)) f
      ≤ (∑ m ∈ s, c m) * (a / (D + 1)) := by
    refine Seminorm.finset_sup_apply_le
      (mul_nonneg (Finset.sum_nonneg fun m _ => hc m) (by positivity)) fun m hm => (h1 m hm).trans ?_
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun m _ => hc m) hm) (by positivity)
  calc p f ≤ C * (s.sup (schwartzSeminormFamily ℝ Space ℝ) : Seminorm ℝ 𝓢(Space, ℝ)) f := hC f
    _ ≤ C * ((∑ m ∈ s, c m) * (a / (D + 1))) := mul_le_mul_of_nonneg_left h4 C.2
    _ = D / (D + 1) * a := by rw [hD]; ring
    _ ≤ 1 * a := mul_le_mul_of_nonneg_right ((div_le_one hD1).mpr (by linarith)) ha
    _ = a := one_mul a

/-- Finitely many continuous seminorms are below one continuous seminorm. -/
theorem strong_exists_dominating {ι : Type*} [Fintype ι] (q : ι → Seminorm ℝ 𝓢(Space, ℝ))
    (hq : ∀ i, Continuous (q i)) :
    ∃ p : Seminorm ℝ 𝓢(Space, ℝ), Continuous p ∧ ∀ i f, q i f ≤ p f := by
  classical
  have h : ∀ s : Finset ι, ∃ p : Seminorm ℝ 𝓢(Space, ℝ), Continuous p ∧ ∀ i ∈ s, ∀ f, q i f ≤ p f := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, continuous_const, by simp⟩
    | insert a s _ ih =>
      obtain ⟨p, hp, h⟩ := ih
      refine ⟨p + q a, hp.add (hq a), fun i hi f => ?_⟩
      have h1 : (p + q a) f = p f + q a f := rfl
      rw [h1]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · linarith [apply_nonneg p f]
      · linarith [h i hi f, apply_nonneg (q a) f]
  obtain ⟨p, hp, h⟩ := h Finset.univ
  exact ⟨p, hp, fun i => h i (Finset.mem_univ i)⟩

/-! ### Bounded sets -/

/-- A continuous seminorm is bounded on a bounded set. -/
theorem strong_seminorm_bounded {S : Set 𝓢(Space, ℝ)} (hS : Bornology.IsVonNBounded ℝ S)
    (q : Seminorm ℝ 𝓢(Space, ℝ)) (hq : Continuous q) : ∃ r : ℝ, 0 < r ∧ ∀ f ∈ S, q f ≤ r := by
  obtain ⟨s, C, hC0, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ Space ℝ) q hq
  obtain ⟨r, hr, h⟩ :=
    ((schwartz_withSeminorms ℝ Space ℝ).isVonNBounded_iff_finset_seminorm_bounded.mp hS) s
  have hC1 : (0 : ℝ) < C := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC0)
  exact ⟨C * r, by positivity, fun f hf =>
    (hC f).trans (mul_le_mul_of_nonneg_left (h f hf).le hC1.le)⟩

/-- A Schwartz function is Lipschitz with the constant `sup |D f|`. -/
theorem strong_lipschitz (f : 𝓢(Space, ℝ)) (x y : Space) :
    |f x - f y| ≤ SchwartzMap.seminorm ℝ 0 1 f * ‖x - y‖ := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := ⇑f) (s := univ)
    (C := SchwartzMap.seminorm ℝ 0 1 f) (fun z _ => (f.smooth 1).differentiable one_ne_zero z)
    (fun z _ => by
      rw [← norm_iteratedFDeriv_one]
      exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f 1 z) convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using h

/-- The decay is small outside of a ball. -/
theorem strong_decay_le {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) {x : Space} (hx : D / ε ≤ ‖x‖) :
    D * decay x ≤ ε := by
  have h1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have h2 : 1 + ‖x‖ ≤ (1 + ‖x‖) ^ 4 := le_self_pow₀ h1 (by norm_num)
  rw [decay_eq, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hε] at hx
  nlinarith

/-- **Bounded sets are precompact**: for every continuous seminorm `p` and `ε > 0`, a bounded set of
Schwartz functions contains a finite set such that every function of the set is within `ε` of it. -/
theorem strong_precompact {S : Set 𝓢(Space, ℝ)} (hS : Bornology.IsVonNBounded ℝ S)
    (p : Seminorm ℝ 𝓢(Space, ℝ)) (hp : Continuous p) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset 𝓢(Space, ℝ), ↑N ⊆ S ∧ ∀ f ∈ S, ∃ g ∈ N, p (f - g) ≤ ε := by
  classical
  obtain ⟨ι, hι, B, hB⟩ := strong_exists_sup_bound p hp
  obtain ⟨q, hq, hqB⟩ := strong_exists_dominating (fun i => decaySeminorm.comp (B i).toLinearMap)
    fun i => continuous_decaySeminorm.comp (B i).continuous
  let lip : ι → Seminorm ℝ 𝓢(Space, ℝ) := fun i =>
    (SchwartzMap.seminorm ℝ 0 1).comp (B i).toLinearMap
  have hlipc : ∀ i, Continuous (lip i) := fun i =>
    ((schwartz_withSeminorms ℝ Space ℝ).continuous_seminorm (0, 1)).comp (B i).continuous
  obtain ⟨q', hq', hqB'⟩ := strong_exists_dominating lip hlipc
  obtain ⟨D, hD, hDS⟩ := strong_seminorm_bounded hS q hq
  obtain ⟨L, hL, hLS⟩ := strong_seminorm_bounded hS q' hq'
  have hdec : ∀ f ∈ S, ∀ i x, |B i f x| ≤ D * decay x := fun f hf i x =>
    (abs_le_decaySeminorm (B i f) x).trans
      (mul_le_mul_of_nonneg_right ((hqB i f).trans (hDS f hf)) (decay_pos x).le)
  have hlip : ∀ f ∈ S, ∀ i x y, |B i f x - B i f y| ≤ L * ‖x - y‖ := fun f hf i x y =>
    (strong_lipschitz (B i f) x y).trans
      (mul_le_mul_of_nonneg_right ((hqB' i f).trans (hLS f hf)) (norm_nonneg _))
  -- a finite net of points
  obtain ⟨t, -, htfin, ht⟩ := (isCompact_closedBall (0 : Space) (D / (ε / 2))).finite_cover_balls
    (e := ε / (3 * L)) (by positivity)
  haveI : Fintype t := htfin.fintype
  -- a finite net of values at these points
  let Φ : 𝓢(Space, ℝ) → (ι × t → ℝ) := fun f z => B z.1 f z.2
  have hbdd : TotallyBounded (Φ '' S) := by
    refine (isCompact_closedBall (0 : ι × t → ℝ) D).totallyBounded.subset ?_
    rintro _ ⟨f, hf, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hD.le]
    intro z
    refine (hdec f hf z.1 z.2).trans ?_
    exact mul_le_of_le_one_right hD.le (decay_le_one _)
  obtain ⟨u, huS, hufin, hu⟩ := Metric.finite_approx_of_totallyBounded hbdd (ε / 3) (by positivity)
  obtain ⟨N, hNS, hN⟩ := Finset.subset_set_image_iff.mp
    (show (↑hufin.toFinset : Set (ι × t → ℝ)) ⊆ Φ '' S by simpa using huS)
  refine ⟨N, hNS, fun f hf => ?_⟩
  obtain ⟨v, hv, hfv⟩ := mem_iUnion₂.mp (hu (mem_image_of_mem Φ hf))
  have hv' : v ∈ N.image Φ := by rw [hN]; exact hufin.mem_toFinset.mpr hv
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hv'
  have hgS : g ∈ S := hNS hg
  refine ⟨g, hg, hB _ ε hε.le fun i x => ?_⟩
  have hsub : B i (f - g) x = B i f x - B i g x := by rw [map_sub]; rfl
  rw [hsub]
  rcases le_total (D / (ε / 2)) ‖x‖ with hx | hx
  · have h1 := (hdec f hf i x).trans (strong_decay_le hD (by positivity) hx)
    have h2 := (hdec g hgS i x).trans (strong_decay_le hD (by positivity) hx)
    calc |B i f x - B i g x| ≤ |B i f x| + |B i g x| := abs_sub _ _
      _ ≤ ε := by linarith
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht (mem_closedBall_zero_iff.mpr hx))
    have h1 : L * ‖x - y‖ ≤ ε / 3 := by
      have h2 : ‖x - y‖ < ε / (3 * L) := by rwa [mem_ball_iff_norm] at hxy
      calc L * ‖x - y‖ ≤ L * (ε / (3 * L)) := mul_le_mul_of_nonneg_left h2.le hL.le
        _ = ε / 3 := by field_simp
    have h3 := (hlip f hf i x y).trans h1
    have h4 := (hlip g hgS i x y).trans h1
    have h5 : |B i f y - B i g y| ≤ ε / 3 := by
      have h6 := (dist_le_pi_dist (Φ f) (Φ g) (i, ⟨y, hy⟩)).trans (Metric.mem_ball.mp hfv).le
      rwa [Real.dist_eq] at h6
    rw [abs_le] at h3 h4 h5 ⊢
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

end IsingMag
