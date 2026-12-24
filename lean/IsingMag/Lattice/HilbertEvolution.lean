-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# A Hilbert space and a semigroup from a positive form

A complex vector space with a positive semidefinite hermitian form and a semigroup of linear maps
that are symmetric for the form and have bounded orbits.  The quotient by the null vectors has a
completion, and the maps extend to a strongly continuous semigroup of symmetric contractions.
-/

@[expose] public section

open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate

namespace PreInnerProductSpace.Core

private noncomputable abbrev toSeminormedAddCommGroup
    {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [c : PreInnerProductSpace.Core 𝕜 V] : SeminormedAddCommGroup V :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := c)

private noncomputable abbrev toNormedSpace
    {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [c : PreInnerProductSpace.Core 𝕜 V] :
    letI : SeminormedAddCommGroup V :=
      toSeminormedAddCommGroup (𝕜 := 𝕜)
    NormedSpace 𝕜 V := by
  letI : SeminormedAddCommGroup V :=
    toSeminormedAddCommGroup (𝕜 := 𝕜)
  exact (InnerProductSpace.ofCore c).toNormedSpace

end PreInnerProductSpace.Core

namespace IsingMag

/-- The form and the semigroup. -/
structure IsPositiveEvolution {E : Type} [AddCommGroup E] [Module ℂ E] (B : E → E → ℂ)
    (τ : ℝ → E →ₗ[ℂ] E) : Prop where
  add_right : ∀ F G K, B F (G + K) = B F G + B F K
  smul_right : ∀ (c : ℂ) F G, B F (c • G) = c * B F G
  conj_symm : ∀ F G, conj (B F G) = B G F
  nonneg : ∀ F, 0 ≤ (B F F).re
  semigroup : ∀ u v, 0 ≤ u → 0 ≤ v → τ (u + v) = τ u ∘ₗ τ v
  symmetric : ∀ u, 0 ≤ u → ∀ F G, B (τ u F) G = B F (τ u G)
  bounded : ∀ F, ∃ C : ℝ, ∀ u, 0 ≤ u → (B (τ u F) (τ u F)).re ≤ C
  continuous : ∀ F G, ContinuousOn (fun u => B F (τ u G)) (Ici 0)

variable {E : Type} [AddCommGroup E] [Module ℂ E] {B : E → E → ℂ} {τ : ℝ → E →ₗ[ℂ] E}

private theorem form_add_left (h : IsPositiveEvolution B τ) (F G K : E) :
    B (F + G) K = B F K + B G K := by
  have hh := congrArg conj (h.add_right K F G)
  simpa only [map_add, h.conj_symm] using hh

private theorem form_smul_left (h : IsPositiveEvolution B τ) (c : ℂ) (F G : E) :
    B (c • F) G = conj c * B F G := by
  have hh := congrArg conj (h.smul_right c G F)
  simpa only [map_mul, h.conj_symm] using hh

private def evolutionCore (h : IsPositiveEvolution B τ) :
    PreInnerProductSpace.Core ℂ E where
  inner := B
  conj_inner_symm := fun F G => h.conj_symm G F
  re_inner_nonneg := h.nonneg
  add_left := form_add_left h
  smul_left := fun F G c => form_smul_left h c F G

private theorem form_re_symm (h : IsPositiveEvolution B τ) (F G : E) :
    (B F G).re = (B G F).re := by
  have hh := congrArg Complex.re (h.conj_symm F G)
  simpa only [Complex.conj_re] using hh

private theorem form_zero_right (h : IsPositiveEvolution B τ) (F : E) :
    B F (0 : E) = 0 := by
  simpa only [zero_smul, zero_mul] using h.smul_right (0 : ℂ) F (0 : E)

private theorem form_neg_right (h : IsPositiveEvolution B τ) (F G : E) :
    B F (-G) = -B F G := by
  simpa only [neg_one_smul, neg_one_mul] using h.smul_right (-1 : ℂ) F G

private theorem form_sub_right (h : IsPositiveEvolution B τ) (F G K : E) :
    B F (G - K) = B F G - B F K := by
  simpa only [sub_eq_add_neg, form_neg_right h] using h.add_right F G (-K)

private theorem form_sub_left (h : IsPositiveEvolution B τ) (F G K : E) :
    B (F - G) K = B F K - B G K := by
  have hh := congrArg conj (form_sub_right h K F G)
  simpa only [map_sub, h.conj_symm] using hh

private theorem form_sub_self_re (h : IsPositiveEvolution B τ) (F G : E) :
    (B (F - G) (F - G)).re =
      (B F F).re - 2 * (B F G).re + (B G G).re := by
  simp only [form_sub_left h, form_sub_right h, Complex.sub_re]
  rw [← form_re_symm h F G]
  ring

private theorem form_evolution_pair (h : IsPositiveEvolution B τ)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (F G : E) :
    B (τ u F) (τ v G) = B F (τ (u + v) G) := by
  calc
    B (τ u F) (τ v G) = B F (τ u (τ v G)) := h.symmetric u hu _ _
    _ = B F (τ (u + v) G) := by
      simp only [h.semigroup u v hu hv, LinearMap.comp_apply]

private theorem evolution_distance_sq (h : IsPositiveEvolution B τ)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (F : E) :
    (B (τ u F - τ v F) (τ u F - τ v F)).re =
      (B F (τ (2 * u) F)).re - 2 * (B F (τ (u + v) F)).re +
        (B F (τ (2 * v) F)).re := by
  rw [form_sub_self_re h, form_evolution_pair h hu hu,
    form_evolution_pair h hu hv, form_evolution_pair h hv hv]
  simp only [two_mul]

private theorem form_quadratic_nonneg (h : IsPositiveEvolution B τ)
    (F G : E) (t : ℝ) :
    0 ≤ (B F F).re * t ^ 2 + 2 * (B F G).re * t + (B G G).re := by
  have hp := h.nonneg (G + (t : ℂ) • F)
  simp only [form_add_left h, h.add_right, form_smul_left h, h.smul_right,
    Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero] at hp
  rw [← form_re_symm h F G] at hp
  nlinarith

private theorem real_quadratic_cs (a b c : ℝ) (ha : 0 ≤ a)
    (hq : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c) :
    b ^ 2 ≤ a * c := by
  classical
  by_cases ha0 : a = 0
  · by_contra hbad
    have hb : b ≠ 0 := by
      intro hb
      apply hbad
      simp [ha0, hb]
    have hid : 2 * b * (-(c + 1) / (2 * b)) = -(c + 1) := by
      field_simp [hb] <;> ring
    have hp := hq (-(c + 1) / (2 * b))
    simp only [ha0, zero_mul, zero_add, hid] at hp
    linarith
  · have hapos : 0 < a := by
      by_contra hle
      exact ha0 (le_antisymm (le_of_not_gt hle) ha)
    have hid :
        a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (a * c - b ^ 2) / a := by
      field_simp [ha0] <;> ring
    have hp := hq (-b / a)
    rw [hid] at hp
    by_contra hbad
    have hnum : a * c - b ^ 2 < 0 := by
      linarith
    have hneg : (a * c - b ^ 2) / a < 0 :=
      div_neg_of_neg_of_pos hnum hapos
    linarith

private theorem form_re_cauchy_schwarz (h : IsPositiveEvolution B τ) (F G : E) :
    (B F G).re ^ 2 ≤ (B F F).re * (B G G).re := by
  exact real_quadratic_cs _ _ _ (h.nonneg F) (form_quadratic_nonneg h F G)

/-- The maps do not increase the form. -/
theorem evolution_contraction (h : IsPositiveEvolution B τ) {u : ℝ} (hu : 0 ≤ u) (F : E) :
    (B (τ u F) (τ u F)).re ≤ (B F F).re := by
  classical
  let a : ℝ → ℝ := fun s => (B (τ s F) (τ s F)).re
  let n : ℝ := (B F F).re
  have hn : 0 ≤ n := h.nonneg F
  have hdouble (s : ℝ) (hs : 0 ≤ s) :
      a s ^ 2 ≤ n * a (2 * s) := by
    have hident : B (τ s F) (τ s F) = B F (τ (2 * s) F) := by
      calc
        B (τ s F) (τ s F) = B F (τ s (τ s F)) := h.symmetric s hs _ _
        _ = B F (τ (2 * s) F) := by
          simp only [two_mul, h.semigroup s s hs hs, LinearMap.comp_apply]
    have hcs := form_re_cauchy_schwarz h F (τ (2 * s) F)
    dsimp only [a, n]
    rw [hident]
    exact hcs
  by_cases hn0 : n = 0
  · have hsq : a u ^ 2 = 0 := by
      apply le_antisymm
      · simpa only [hn0, zero_mul] using hdouble u hu
      · exact sq_nonneg (a u)
    have hz : a u = 0 := sq_eq_zero_iff.mp hsq
    change a u ≤ n
    simpa only [hz, hn0] using (le_refl (0 : ℝ))
  · have hnpos : 0 < n := by
      by_contra hle
      exact hn0 (le_antisymm (le_of_not_gt hle) hn)
    have hstep (s : ℝ) (hs : 0 ≤ s) :
        2 * a s - n ≤ a (2 * s) := by
      by_contra hbad
      have hpos : 0 < n * (2 * a s - n - a (2 * s)) :=
        mul_pos hnpos (by linarith)
      nlinarith [hdouble s hs, sq_nonneg (a s - n)]
    change a u ≤ n
    by_contra hcontra
    have hdelta : 0 < a u - n := by
      linarith
    let s : ℕ → ℝ := fun k => (2 : ℝ) ^ k * u
    have hs (k : ℕ) : 0 ≤ s k := by
      dsimp only [s]
      exact mul_nonneg (pow_nonneg (by norm_num) k) hu
    have hs0 : s 0 = u := by
      simp [s]
    have hsucc (k : ℕ) : s (k + 1) = 2 * s k := by
      dsimp only [s]
      rw [pow_succ]
      ring
    have hgrowth : ∀ k : ℕ, a u + (k : ℝ) * (a u - n) ≤ a (s k) := by
      intro k
      induction k with
      | zero =>
          simpa only [Nat.cast_zero, zero_mul, add_zero, hs0] using (le_refl (a u))
      | succ k ih =>
          have ht := hstep (s k) (hs k)
          rw [hsucc, Nat.cast_add, Nat.cast_one]
          have hkdelta : 0 ≤ (k : ℝ) * (a u - n) :=
            mul_nonneg (Nat.cast_nonneg k) (le_of_lt hdelta)
          nlinarith
    obtain ⟨C, hC⟩ := h.bounded F
    obtain ⟨k, hk⟩ := exists_nat_gt ((C - a u) / (a u - n))
    have hlower := hgrowth k
    have hupper : a (s k) ≤ C := hC (s k) (hs k)
    have hmul : C - a u < (k : ℝ) * (a u - n) :=
      (div_lt_iff₀ hdelta).mp hk
    linarith

private theorem evolution_distance_continuousOn (h : IsPositiveEvolution B τ)
    {v : ℝ} (hv : 0 ≤ v) (F : E) :
    ContinuousOn
      (fun u : ℝ => Real.sqrt (B (τ u F - τ v F) (τ u F - τ v F)).re)
      (Ici 0) := by
  have hc : ContinuousOn (fun u : ℝ => (B F (τ u F)).re) (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (h.continuous F F)
  have hdiag :
      ContinuousOn (fun u : ℝ => (B F (τ (2 * u) F)).re) (Ici 0) :=
    hc.comp
      (show ContinuousOn (fun u : ℝ => 2 * u) (Ici 0) from
        (continuous_const.mul continuous_id).continuousOn)
      (by
        intro u hu
        exact mul_nonneg (by norm_num) hu)
  have hcross :
      ContinuousOn (fun u : ℝ => (B F (τ (u + v) F)).re) (Ici 0) :=
    hc.comp
      (show ContinuousOn (fun u : ℝ => u + v) (Ici 0) from
        (continuous_id.add continuous_const).continuousOn)
      (by
        intro u hu
        exact add_nonneg hu hv)
  have hexp :
      ContinuousOn
        (fun u : ℝ =>
          (B F (τ (2 * u) F)).re - 2 * (B F (τ (u + v) F)).re +
            (B F (τ (2 * v) F)).re)
        (Ici 0) :=
    (hdiag.sub (continuousOn_const.mul hcross)).add continuousOn_const
  have hroot := Real.continuous_sqrt.comp_continuousOn hexp
  apply hroot.congr
  intro u hu
  exact congrArg Real.sqrt (evolution_distance_sq h hu hv F)

private theorem evolution_distance_tendsto_zero (h : IsPositiveEvolution B τ)
    {v : ℝ} (hv : 0 ≤ v) (F : E) :
    Tendsto
      (fun u : ℝ => Real.sqrt (B (τ u F - τ v F) (τ u F - τ v F)).re)
      (𝓝[Ici 0] v) (𝓝 0) := by
  have hc :
      Tendsto
        (fun u : ℝ => Real.sqrt (B (τ u F - τ v F) (τ u F - τ v F)).re)
        (𝓝[Ici 0] v)
        (𝓝 (Real.sqrt (B (τ v F - τ v F) (τ v F - τ v F)).re)) :=
    (evolution_distance_continuousOn h hv F) v hv
  simpa only [sub_self, form_zero_right h, Complex.zero_re, Real.sqrt_zero] using hc

private theorem evolution_vec_norm_le {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (h : IsPositiveEvolution B τ) (vec : E →ₗ[ℂ] H)
    (hvec : ∀ F G, ⟪vec F, vec G⟫_ℂ = B F G)
    {u : ℝ} (hu : 0 ≤ u) (F : E) :
    ‖vec (τ u F)‖ ≤ ‖vec F‖ := by
  have hnorm (G : E) : ‖vec G‖ ^ 2 = (B G G).re := by
    calc
      ‖vec G‖ ^ 2 = (⟪vec G, vec G⟫_ℂ).re :=
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (vec G)
      _ = (B G G).re := congrArg Complex.re (hvec G G)
  have hsq : ‖vec (τ u F)‖ ^ 2 ≤ ‖vec F‖ ^ 2 := by
    calc
      ‖vec (τ u F)‖ ^ 2 = (B (τ u F) (τ u F)).re := hnorm (τ u F)
      _ ≤ (B F F).re := evolution_contraction h hu F
      _ = ‖vec F‖ ^ 2 := (hnorm F).symm
  nlinarith [norm_nonneg (vec (τ u F)), norm_nonneg (vec F)]

private theorem evolution_vec_continuousOn {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (h : IsPositiveEvolution B τ) (vec : E →ₗ[ℂ] H)
    (hvec : ∀ F G, ⟪vec F, vec G⟫_ℂ = B F G) (F : E) :
    ContinuousOn (fun u => vec (τ u F)) (Ici 0) := by
  intro v hv
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hnorm (u : ℝ) :
      ‖vec (τ u F) - vec (τ v F)‖ =
        Real.sqrt (B (τ u F - τ v F) (τ u F - τ v F)).re := by
    have hs :
        ‖vec (τ u F - τ v F)‖ ^ 2 =
          (B (τ u F - τ v F) (τ u F - τ v F)).re := by
      calc
        ‖vec (τ u F - τ v F)‖ ^ 2 =
            (⟪vec (τ u F - τ v F), vec (τ u F - τ v F)⟫_ℂ).re :=
          InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _
        _ = (B (τ u F - τ v F) (τ u F - τ v F)).re :=
          congrArg Complex.re (hvec _ _)
    calc
      ‖vec (τ u F) - vec (τ v F)‖ = ‖vec (τ u F - τ v F)‖ := by
        rw [map_sub]
      _ = Real.sqrt (B (τ u F - τ v F) (τ u F - τ v F)).re := by
        rw [← hs, Real.sqrt_sq (norm_nonneg _)]
  simpa only [hnorm] using (evolution_distance_tendsto_zero h hv F)

private theorem evolution_semigroup_of_dense {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (h : IsPositiveEvolution B τ)
    (vec : E →ₗ[ℂ] H) (T : ℝ → H →L[ℂ] H) (hd : DenseRange vec)
    (hT : ∀ u, 0 ≤ u → ∀ F, T u (vec F) = vec (τ u F)) :
    ∀ u v, 0 ≤ u → 0 ≤ v → T (u + v) = T u ∘L T v := by
  intro u v hu hv
  ext x
  change T (u + v) x = T u (T v x)
  have hclosed : IsClosed {x : H | T (u + v) x = T u (T v x)} :=
    isClosed_eq (T (u + v)).continuous ((T u).continuous.comp (T v).continuous)
  have hsub : range vec ⊆ {x : H | T (u + v) x = T u (T v x)} := by
    rintro _ ⟨F, rfl⟩
    change T (u + v) (vec F) = T u (T v (vec F))
    rw [hT (u + v) (add_nonneg hu hv) F, hT v hv F, hT u hu (τ v F)]
    rw [h.semigroup u v hu hv]
    rfl
  exact (closure_minimal hsub hclosed) (hd x)

private theorem evolution_symmetric_of_dense {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (h : IsPositiveEvolution B τ)
    (vec : E →ₗ[ℂ] H) (T : ℝ → H →L[ℂ] H)
    (hvec : ∀ F G, ⟪vec F, vec G⟫_ℂ = B F G) (hd : DenseRange vec)
    (hT : ∀ u, 0 ≤ u → ∀ F, T u (vec F) = vec (τ u F)) :
    ∀ u, 0 ≤ u → ∀ x y : H, ⟪T u x, y⟫_ℂ = ⟪x, T u y⟫_ℂ := by
  intro u hu x y
  have hleft (F : E) (z : H) :
      ⟪T u (vec F), z⟫_ℂ = ⟪vec F, T u z⟫_ℂ := by
    have hclosed :
        IsClosed {z : H | ⟪T u (vec F), z⟫_ℂ = ⟪vec F, T u z⟫_ℂ} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have hsub :
        range vec ⊆ {z : H | ⟪T u (vec F), z⟫_ℂ = ⟪vec F, T u z⟫_ℂ} := by
      rintro _ ⟨G, rfl⟩
      change ⟪T u (vec F), vec G⟫_ℂ = ⟪vec F, T u (vec G)⟫_ℂ
      simpa only [hT u hu, hvec] using (h.symmetric u hu F G)
    exact (closure_minimal hsub hclosed) (hd z)
  have hclosed : IsClosed {z : H | ⟪T u z, y⟫_ℂ = ⟪z, T u y⟫_ℂ} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hsub : range vec ⊆ {z : H | ⟪T u z, y⟫_ℂ = ⟪z, T u y⟫_ℂ} := by
    rintro _ ⟨F, rfl⟩
    exact hleft F y
  exact (closure_minimal hsub hclosed) (hd x)

private theorem evolution_opNorm_le_of_dense {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (h : IsPositiveEvolution B τ)
    (vec : E →ₗ[ℂ] H) (T : ℝ → H →L[ℂ] H)
    (hvec : ∀ F G, ⟪vec F, vec G⟫_ℂ = B F G) (hd : DenseRange vec)
    (hT : ∀ u, 0 ≤ u → ∀ F, T u (vec F) = vec (τ u F)) :
    ∀ u, 0 ≤ u → ‖T u‖ ≤ 1 := by
  intro u hu
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 1)
  intro x
  have hclosed : IsClosed {x : H | ‖T u x‖ ≤ (1 : ℝ) * ‖x‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hsub : range vec ⊆ {x : H | ‖T u x‖ ≤ (1 : ℝ) * ‖x‖} := by
    rintro _ ⟨F, rfl⟩
    change ‖T u (vec F)‖ ≤ (1 : ℝ) * ‖vec F‖
    rw [one_mul, hT u hu F]
    exact evolution_vec_norm_le h vec hvec hu F
  exact (closure_minimal hsub hclosed) (hd x)

private theorem continuousOn_of_dense_contractions {H : Type} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (vec : E →ₗ[ℂ] H) (T : ℝ → H →L[ℂ] H)
    (hd : DenseRange vec) (hbound : ∀ u, 0 ≤ u → ‖T u‖ ≤ 1)
    (hcont : ∀ F, ContinuousOn (fun u => T u (vec F)) (Ici 0))
    (x : H) :
    ContinuousOn (fun u => T u x) (Ici 0) := by
  have hdist (t : ℝ) (ht : 0 ≤ t) (y z : H) :
      dist (T t y) (T t z) ≤ dist y z := by
    calc
      dist (T t y) (T t z) = ‖T t (y - z)‖ := by
        rw [dist_eq_norm, map_sub]
      _ ≤ ‖T t‖ * ‖y - z‖ := (T t).le_opNorm _
      _ ≤ 1 * ‖y - z‖ :=
        mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)
      _ = dist y z := by rw [one_mul, dist_eq_norm]
  intro u hu
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y, hy, hxy⟩ :=
    (Metric.mem_closure_iff.1 (hd x)) (ε / 3) (by linarith)
  obtain ⟨F, rfl⟩ := hy
  have hnear : dist x (vec F) < ε / 3 := by
    simpa only [dist_comm] using hxy
  have hnear' : dist (vec F) x < ε / 3 := by
    simpa only [dist_comm] using hxy
  have hevent :
      ∀ᶠ t in 𝓝[Ici (0 : ℝ)] u,
        dist (T t (vec F)) (T u (vec F)) < ε / 3 :=
    (Metric.tendsto_nhds.1 (hcont F u hu)) (ε / 3) (by linarith)
  filter_upwards [hevent, self_mem_nhdsWithin] with t ht ht0
  have hfirst := hdist t ht0 x (vec F)
  have hlast := hdist u hu (vec F) x
  have htriangle₁ := dist_triangle (T t x) (T t (vec F)) (T u x)
  have htriangle₂ := dist_triangle (T t (vec F)) (T u (vec F)) (T u x)
  linarith

private theorem evolution_completion_core (h : IsPositiveEvolution B τ) :
    letI : PreInnerProductSpace.Core ℂ E := evolutionCore h
    letI : SeminormedAddCommGroup E :=
      PreInnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
    letI : NormedSpace ℂ E :=
      PreInnerProductSpace.Core.toNormedSpace (𝕜 := ℂ)
    ∃ c : PreInnerProductSpace.Core ℂ (UniformSpace.Completion E),
      (∀ x : UniformSpace.Completion E, ‖x‖ ^ 2 = (c.inner x x).re) ∧
      ∀ F G : E,
        c.inner (F : UniformSpace.Completion E) (G : UniformSpace.Completion E) = B F G := by
  letI : PreInnerProductSpace.Core ℂ E := evolutionCore h
  letI : SeminormedAddCommGroup E :=
    PreInnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  letI : NormedSpace ℂ E :=
    PreInnerProductSpace.Core.toNormedSpace (𝕜 := ℂ)
  letI : InnerProductSpace ℂ E := InnerProductSpace.ofCore (evolutionCore h)
  refine ⟨
    { inner := fun x y => ⟪x, y⟫_ℂ
      conj_inner_symm := fun x y => inner_conj_symm x y
      re_inner_nonneg := fun x => by
        rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x]
        exact sq_nonneg ‖x‖
      add_left := fun x y z => inner_add_left x y z
      smul_left := fun x y c => inner_smul_left x y c },
    ?_, ?_⟩
  · intro x
    exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x
  · intro F G
    change
      ⟪(F : UniformSpace.Completion E), (G : UniformSpace.Completion E)⟫_ℂ = B F G
    rw [UniformSpace.Completion.inner_coe]
    rfl

private theorem exists_hilbert_evolution_lift (h : IsPositiveEvolution B τ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (vec : E →ₗ[ℂ] H) (T : ℝ → H →L[ℂ] H),
      (∀ F G, ⟪vec F, vec G⟫_ℂ = B F G) ∧ DenseRange vec ∧
      (∀ u, 0 ≤ u → ∀ F, T u (vec F) = vec (τ u F)) := by
  classical
  letI : PreInnerProductSpace.Core ℂ E := evolutionCore h
  letI : SeminormedAddCommGroup E :=
    PreInnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  letI : NormedSpace ℂ E :=
    PreInnerProductSpace.Core.toNormedSpace (𝕜 := ℂ)
  have hnorm (F : E) : ‖F‖ ^ 2 = (B F F).re := by
    change (Real.sqrt (B F F).re) ^ 2 = (B F F).re
    exact Real.sq_sqrt (h.nonneg F)
  let A (u : ℝ) (hu : 0 ≤ u) : E →L[ℂ] E :=
    (τ u).mkContinuous 1
      (show ∀ F : E, ‖τ u F‖ ≤ (1 : ℝ) * ‖F‖ from by
        intro F
        rw [one_mul]
        have hsq : ‖τ u F‖ ^ 2 ≤ ‖F‖ ^ 2 := by
          rw [hnorm (τ u F), hnorm F]
          exact evolution_contraction h hu F
        nlinarith [norm_nonneg (τ u F), norm_nonneg F])
  obtain ⟨c, hc, hcoe⟩ := evolution_completion_core h
  letI : InnerProductSpace ℂ (UniformSpace.Completion E) :=
    { c with
      norm_sq_eq_re_inner := hc }
  let T : ℝ → UniformSpace.Completion E →L[ℂ] UniformSpace.Completion E :=
    fun u => if hu : 0 ≤ u then (A u hu).completion else 0
  refine ⟨UniformSpace.Completion E, inferInstance, inferInstance, inferInstance,
    (UniformSpace.Completion.toComplL :
      E →L[ℂ] UniformSpace.Completion E).toLinearMap, T, ?_, ?_, ?_⟩
  · intro F G
    exact hcoe F G
  · exact UniformSpace.Completion.denseRange_coe
  · intro u hu F
    change
      (if ht : 0 ≤ u then (A u ht).completion else 0)
          (F : UniformSpace.Completion E) =
        ((τ u F : E) : UniformSpace.Completion E)
    rw [dif_pos hu, ContinuousLinearMap.completion_apply_coe]
    rfl

/-- **The Hilbert space and the semigroup.** -/
theorem exists_hilbert_evolution (h : IsPositiveEvolution B τ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (vec : E →ₗ[ℂ] H) (T : ℝ → H →L[ℂ] H),
      (∀ F G, ⟪vec F, vec G⟫_ℂ = B F G) ∧ DenseRange vec ∧
      (∀ u, 0 ≤ u → ∀ F, T u (vec F) = vec (τ u F)) ∧
      (∀ u v, 0 ≤ u → 0 ≤ v → T (u + v) = T u ∘L T v) ∧
      (∀ u, 0 ≤ u → ∀ v w, ⟪T u v, w⟫_ℂ = ⟪v, T u w⟫_ℂ) ∧
      (∀ u, 0 ≤ u → ‖T u‖ ≤ 1) ∧
      ∀ v, ContinuousOn (fun u => T u v) (Ici 0) := by
  obtain ⟨H, hnorm, hinner, hcomplete, vec, T, hvec, hd, hT⟩ :=
    exists_hilbert_evolution_lift h
  letI : NormedAddCommGroup H := hnorm
  letI : InnerProductSpace ℂ H := hinner
  letI : CompleteSpace H := hcomplete
  have hb : ∀ u, 0 ≤ u → ‖T u‖ ≤ 1 :=
    evolution_opNorm_le_of_dense h vec T hvec hd hT
  refine ⟨H, hnorm, hinner, hcomplete, vec, T, hvec, hd, hT,
    evolution_semigroup_of_dense h vec T hd hT,
    evolution_symmetric_of_dense h vec T hvec hd hT, hb, ?_⟩
  have hc : ∀ F, ContinuousOn (fun u => T u (vec F)) (Ici 0) := by
    intro F
    apply (evolution_vec_continuousOn h vec hvec F).congr
    intro u hu
    exact hT u hu F
  exact continuousOn_of_dense_contractions vec T hd hb hc

end IsingMag
