-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Convergence in mean square

Lemmas on square integrable real functions, stated with integrals: completeness, continuity of the
scalar product, almost sure convergence along a common subsequence, and approximation by finite linear
combinations of a family that has no nonzero orthogonal function.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace

namespace IsingMag

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem inner_toLp {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ ω, f ω * g ω ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
  rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply]
  simp [mul_comm]

theorem norm_toLp_sub_sq {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂μ := by
  rw [← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, inner_toLp]
  exact integral_congr_ae (Eventually.of_forall fun ω => (sq _).symm)

/-- Convergence in mean square is convergence in the space `L²`. -/
theorem tendsto_toLp_iff {ι : Type*} {l : Filter ι} {F : ι → Ω → ℝ} {f : Ω → ℝ}
    (hF : ∀ i, MemLp (F i) 2 μ) (hf : MemLp f 2 μ) :
    Tendsto (fun i => (hF i).toLp (F i)) l (𝓝 (hf.toLp f))
      ↔ Tendsto (fun i => ∫ ω, (F i ω - f ω) ^ 2 ∂μ) l (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← norm_toLp_sub_sq (hF _) hf]
  constructor
  · intro h
    simpa using h.pow 2
  · intro h
    have h1 := h.sqrt
    simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h1
    exact h1

/-- A Cauchy sequence in mean square has a limit in mean square. -/
theorem exists_sq_limit {F : ℕ → Ω → ℝ} (hF : ∀ n, MemLp (F n) 2 μ)
    (hc : Tendsto (fun p : ℕ × ℕ => ∫ ω, (F p.1 ω - F p.2 ω) ^ 2 ∂μ) (atTop ×ˢ atTop) (𝓝 0)) :
    ∃ f : Ω → ℝ, MemLp f 2 μ ∧ Tendsto (fun n => ∫ ω, (F n ω - f ω) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hcauchy : CauchySeq fun n => (hF n).toLp (F n) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    have h1 := hc.sqrt
    rw [Real.sqrt_zero] at h1
    refine h1.congr fun p => ?_
    rw [dist_eq_norm, ← norm_toLp_sub_sq (hF p.1) (hF p.2), Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨f, Lp.memLp f, (tendsto_toLp_iff hF (Lp.memLp f)).mp ?_⟩
  rwa [Lp.toLp_coeFn]

/-- The scalar product is continuous for convergence in mean square. -/
theorem tendsto_integral_mul {ι : Type*} {l : Filter ι} {F G : ι → Ω → ℝ} {f g : Ω → ℝ}
    (hF : ∀ i, MemLp (F i) 2 μ) (hG : ∀ i, MemLp (G i) 2 μ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h1 : Tendsto (fun i => ∫ ω, (F i ω - f ω) ^ 2 ∂μ) l (𝓝 0))
    (h2 : Tendsto (fun i => ∫ ω, (G i ω - g ω) ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, F i ω * G i ω ∂μ) l (𝓝 (∫ ω, f ω * g ω ∂μ)) := by
  have h := ((tendsto_toLp_iff hF hf).mpr h1).inner (𝕜 := ℝ) ((tendsto_toLp_iff hG hg).mpr h2)
  simpa only [inner_toLp] using h

/-- The mean square distance of two functions. -/
theorem integral_sub_sq {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, (f ω - g ω) ^ 2 ∂μ
      = ∫ ω, f ω * f ω ∂μ - 2 * ∫ ω, f ω * g ω ∂μ + ∫ ω, g ω * g ω ∂μ := by
  have e1 : Integrable (fun ω => f ω * f ω) μ := hf.integrable_mul hf
  have e2 : Integrable (fun ω => g ω * g ω) μ := hg.integrable_mul hg
  have e3 : Integrable (fun ω => 2 * (f ω * g ω)) μ := (hf.integrable_mul hg).const_mul 2
  have e4 : Integrable (fun ω => f ω * f ω - 2 * (f ω * g ω)) μ := e1.sub e3
  have h : ∀ ω, (f ω - g ω) ^ 2 = f ω * f ω - 2 * (f ω * g ω) + g ω * g ω := fun ω => by ring
  simp only [h]
  rw [integral_add e4 e2, integral_sub e1 e3, integral_const_mul]

/-- The square of a sum of two functions. -/
theorem integral_add_sq_le {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, (f ω + g ω) ^ 2 ∂μ ≤ 2 * ∫ ω, f ω ^ 2 ∂μ + 2 * ∫ ω, g ω ^ 2 ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hf.integrable_sq.const_mul 2) (hg.integrable_sq.const_mul 2)]
  refine integral_mono (hf.add hg).integrable_sq
    ((hf.integrable_sq.const_mul 2).add (hg.integrable_sq.const_mul 2)) fun ω => ?_
  change (f ω + g ω) ^ 2 ≤ 2 * f ω ^ 2 + 2 * g ω ^ 2
  nlinarith [sq_nonneg (f ω - g ω)]

/-- Convergence in mean square of finitely many sequences gives almost sure convergence along a
common subsequence. -/
theorem exists_subseq_ae {κ : Type*} [Fintype κ] {F : κ → ℕ → Ω → ℝ} {f : κ → Ω → ℝ}
    (hF : ∀ j n, MemLp (F j n) 2 μ) (hf : ∀ j, MemLp (f j) 2 μ)
    (h : ∀ j, Tendsto (fun n => ∫ ω, (F j n ω - f j ω) ^ 2 ∂μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂μ, ∀ j, Tendsto (fun k => F j (ns k) ω) atTop (𝓝 (f j ω)) := by
  let S : ℕ → Ω → ℝ := fun n ω => ∑ j, (F j n ω - f j ω) ^ 2
  have hint : ∀ j n, Integrable (fun ω => (F j n ω - f j ω) ^ 2) μ := fun j n =>
    ((hF j n).sub (hf j)).integrable_sq
  have hS : ∀ n, Integrable (S n) μ := fun n => integrable_finsetSum _ fun j _ => hint j n
  have hlim : Tendsto (fun n => ∫ ω, S n ω ∂μ) atTop (𝓝 0) := by
    have h1 : ∀ n, ∫ ω, S n ω ∂μ = ∑ j, ∫ ω, (F j n ω - f j ω) ^ 2 ∂μ := fun n =>
      integral_finsetSum _ fun j _ => hint j n
    simp only [h1]
    simpa using tendsto_finsetSum Finset.univ fun j _ => h j
  have hS0 : ∀ n ω, 0 ≤ S n ω := fun n ω => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hnorm : Tendsto (fun n => eLpNorm (S n - 0) 1 μ) atTop (𝓝 0) := by
    have h1 : ∀ n, eLpNorm (S n - 0) 1 μ = ENNReal.ofReal (∫ ω, S n ω ∂μ) := fun n => by
      rw [sub_zero, eLpNorm_one_eq_lintegral_enorm (hS n).aestronglyMeasurable,
        ofReal_integral_eq_lintegral_ofReal (hS n) (Eventually.of_forall (hS0 n))]
      exact lintegral_congr fun ω => Real.enorm_of_nonneg (hS0 n ω)
    simp only [h1]
    simpa using ENNReal.tendsto_ofReal hlim
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hnorm).exists_seq_tendsto_ae
  refine ⟨ns, hns, hae.mono fun ω hω j => ?_⟩
  have h1 : Tendsto (fun k => (F j (ns k) ω - f j ω) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun k => sq_nonneg _)
      (fun k => Finset.single_le_sum (f := fun j => (F j (ns k) ω - f j ω) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ j)) hω
  have h2 := h1.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h2
  have h3 := (tendsto_zero_iff_abs_tendsto_zero _).mpr h2
  simpa using h3.add_const (f j ω)

/-- A square integrable function that is orthogonal to all functions orthogonal to a family is a limit
in mean square of finite linear combinations of the family. -/
theorem exists_combination_near {I : Type*} {v : I → Ω → ℝ} (hv : ∀ i, MemLp (v i) 2 μ) {f : Ω → ℝ}
    (hf : MemLp f 2 μ) (h : ∀ g : Ω → ℝ, MemLp g 2 μ → (∀ i, ∫ ω, v i ω * g ω ∂μ = 0) →
      ∫ ω, f ω * g ω ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : Fin N → ℝ) (k : Fin N → I),
      ∫ ω, (f ω - ∑ i, c i * v (k i) ω) ^ 2 ∂μ < ε := by
  let S : Submodule ℝ (Lp ℝ 2 μ) := Submodule.span ℝ (range fun i => (hv i).toLp (v i))
  have hmem : hf.toLp f ∈ S.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal']
    intro g hg
    have h1 := h g (Lp.memLp g) fun i => by
      have h2 := (Submodule.mem_orthogonal S g).mp hg _ (Submodule.subset_span ⟨i, rfl⟩)
      rwa [← Lp.toLp_coeFn g (Lp.memLp g), inner_toLp] at h2
    rwa [← Lp.toLp_coeFn g (Lp.memLp g), inner_toLp]
  have hmem' : hf.toLp f ∈ closure (S : Set (Lp ℝ 2 μ)) := hmem
  obtain ⟨s, hs, hd⟩ := Metric.mem_closure_iff.mp hmem' (√ε) (Real.sqrt_pos.mpr hε)
  obtain ⟨N, c, k, hsum⟩ := Submodule.mem_span_set'.mp hs
  choose i hi using fun j => (k j).2
  refine ⟨N, c, i, ?_⟩
  have hcomb : MemLp (fun ω => ∑ j, c j * v (i j) ω) 2 μ :=
    memLp_finsetSum _ fun j _ => (hv (i j)).const_mul (c j)
  have hs' : s = hcomb.toLp _ := by
    rw [← hsum]
    have h1 : ∀ j, c j • ((k j : Lp ℝ 2 μ)) = ((hv (i j)).const_mul (c j)).toLp _ := fun j => by
      rw [← hi j]
      exact (MemLp.toLp_const_smul (c j) (hv (i j))).symm
    rw [Finset.sum_congr rfl fun j _ => h1 j]
    apply Lp.ext
    have h2 := Lp.coeFn_finsetSum Finset.univ
      fun j => ((hv (i j)).const_mul (c j)).toLp (fun ω => c j * v (i j) ω)
    refine h2.trans ?_
    have h3 : ∀ᵐ ω ∂μ, ∀ j, (((hv (i j)).const_mul (c j)).toLp (fun ω => c j * v (i j) ω)) ω
        = c j * v (i j) ω := ae_all_iff.mpr fun j => MemLp.coeFn_toLp _
    filter_upwards [h3, hcomb.coeFn_toLp] with ω h4 h5
    rw [h5, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => h4 j
  rw [hs', dist_eq_norm, Real.lt_sqrt (norm_nonneg _), norm_toLp_sub_sq] at hd
  exact hd

end IsingMag
