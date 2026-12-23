-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.StrongTopology

/-!
# Tightness from a bound of second moments

Let `X` be a random tempered distribution with `E (X f)² ≤ p(f)²` for all Schwartz functions `f` and one
continuous seminorm `p`.  Then there is a continuous seminorm `q`, which depends on `p` only, such that
`|X f| ≤ K q(f)` holds for all `f` at once, outside of an event of probability at most `1 / K²`.

The seminorm `p` is bounded by a norm `‖J f‖` of a Hilbert space, for which `∑ p(e_k)²` is bounded for
all finite systems `e_k` with orthonormal images `J e_k`.  For such a system
`E ∑ (X e_k)² ≤ ∑ p(e_k)²`, and on the span of the system `|X f|² ≤ ‖J f‖² ∑ (X e_k)²`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace

namespace IsingMag

/-! ### Seminorms and square integrable functions -/

theorem strong_norm_toL2_sq (g : 𝓢(Space, ℝ)) :
    ‖g.toLp 2 (volume : Measure Space)‖ ^ 2 = ∫ x, g x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [g.coeFn_toLp 2 volume] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The values of a Schwartz function are bounded by the `L²` norm of a continuous operator applied to
it. -/
theorem strong_exists_abs_le_L2 : ∃ A : 𝓢(Space, ℝ) →L[ℝ] 𝓢(Space, ℝ),
    ∀ (g : 𝓢(Space, ℝ)) (x : Space), |g x| ≤ ‖(A g).toLp 2 (volume : Measure Space)‖ := by
  let W : Space → ℝ := fun y => (1 + ‖y‖ ^ 2) ^ 2
  let w : Space → ℝ := fun y => (W y)⁻¹
  have hW : W.HasTemperateGrowth :=
    ((Function.HasTemperateGrowth.const (1 : ℝ)).add
      (Function.hasTemperateGrowth_norm_sq Space)).pow 2
  have hW0 : ∀ y, 0 < W y := fun y => by positivity
  have hw0 : ∀ y, 0 < w y := fun y => inv_pos.mpr (hW0 y)
  have hwle : ∀ y, w y ≤ 4 * decay y := fun y => by
    rw [decay_eq, ← div_eq_mul_inv]
    change (W y)⁻¹ ≤ _
    rw [inv_eq_one_div, div_le_div_iff₀ (hW0 y) (by positivity), one_mul]
    have h1 : (1 + ‖y‖) ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (‖y‖ - 1)]
    calc (1 + ‖y‖) ^ 4 = ((1 + ‖y‖) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (1 + ‖y‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 4 * W y := by change _ = 4 * (1 + ‖y‖ ^ 2) ^ 2; ring
  have hwc : Continuous w :=
    (((continuous_const.add (continuous_norm.pow 2)).pow 2)).inv₀ fun y => (hW0 y).ne'
  have hw : MemLp w 2 (volume : Measure Space) := by
    refine (memLp_two_iff_integrable_sq hwc.aestronglyMeasurable).mpr
      ((decay_integrable.const_mul 16).mono' (hwc.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := hwle y
    have h2 := decay_le_one y
    have h3 := (decay_pos y).le
    nlinarith [hw0 y]
  set c : ℝ := ‖hw.toLp w‖ with hc
  let A₀ : 𝓢(Space, ℝ) →L[ℝ] 𝓢(Space, ℝ) := (SchwartzMap.smulLeftCLM ℝ W).comp kernelOpCLM
  refine ⟨c • A₀, fun g x => ?_⟩
  have hA : ∀ y, A₀ g y = W y * kernelOp g y := fun y => by
    change (SchwartzMap.smulLeftCLM ℝ W (kernelOpCLM g)) y = _
    rw [SchwartzMap.smulLeftCLM_apply_apply hW, smul_eq_mul, kernelOpCLM_apply]
  have hker : ∀ y, octantKernel (x - y) ≤ 1 := fun y =>
    (octantKernel_le _).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg _)))
  let v : Space → ℝ := fun y => octantKernel (x - y) * w y
  have hvm : Measurable v :=
    (octantKernel_measurable.comp (measurable_const.sub measurable_id)).mul hwc.measurable
  have hvw : ∀ y, ‖v y‖ ≤ ‖w y‖ := fun y => by
    change ‖octantKernel (x - y) * w y‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (octantKernel_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hker y)
  have hv : MemLp v 2 (volume : Measure Space) :=
    hw.mono hvm.aestronglyMeasurable (Eventually.of_forall hvw)
  have h1 : g x = ⟪(A₀ g).toLp 2 (volume : Measure Space), hv.toLp v⟫_ℝ := by
    rw [L2.inner_def, eq_integral_octantKernel g x]
    refine integral_congr_ae ?_
    filter_upwards [(A₀ g).coeFn_toLp 2 volume, hv.coeFn_toLp] with y hy1 hy2
    rw [hy1, hy2, hA]
    simp only [RCLike.inner_apply, conj_trivial]
    change _ = octantKernel (x - y) * (W y)⁻¹ * (W y * kernelOp g y)
    have := (hW0 y).ne'
    field_simp
  have h2 : ‖hv.toLp v‖ ≤ c := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hv.coeFn_toLp, hw.coeFn_toLp] with y hy1 hy2
    rw [hy1, hy2]
    exact hvw y
  have h3 : ((c • A₀) g).toLp 2 (volume : Measure Space) = c • (A₀ g).toLp 2 volume :=
    (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure Space)).map_smul c (A₀ g)
  rw [h3, norm_smul, Real.norm_of_nonneg (norm_nonneg _), h1, mul_comm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

/-- The map of a Schwartz function to the `L²` classes of the functions `B_i f`. -/
noncomputable def strongL2 {ι : Type} [Fintype ι] (B : ι → 𝓢(Space, ℝ) →L[ℝ] 𝓢(Space, ℝ)) :
    𝓢(Space, ℝ) →L[ℝ] PiLp 2 fun _ : ι => Lp ℝ 2 (volume : Measure Space) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι =>
    Lp ℝ 2 (volume : Measure Space)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i => (SchwartzMap.toLpCLM ℝ ℝ 2 volume).comp (B i))

theorem strongL2_norm_sq {ι : Type} [Fintype ι] (B : ι → 𝓢(Space, ℝ) →L[ℝ] 𝓢(Space, ℝ))
    (f : 𝓢(Space, ℝ)) : ‖strongL2 B f‖ ^ 2 = ∑ i, ∫ x, B i f x ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => strong_norm_toL2_sq (B i f)

/-- Every continuous seminorm is bounded by the norm of a continuous map into a Hilbert space. -/
theorem strong_exists_L2_bound (p : Seminorm ℝ 𝓢(Space, ℝ)) (hp : Continuous p) :
    ∃ (ι : Type) (_ : Fintype ι) (B : ι → 𝓢(Space, ℝ) →L[ℝ] 𝓢(Space, ℝ)),
      ∀ f, p f ≤ ‖strongL2 B f‖ := by
  obtain ⟨ι, hι, B, hB⟩ := strong_exists_sup_bound p hp
  obtain ⟨A, hA⟩ := strong_exists_abs_le_L2
  refine ⟨ι, hι, fun i => A.comp (B i), fun f => hB f _ (norm_nonneg _) fun i x => ?_⟩
  exact (hA (B i f) x).trans (PiLp.norm_apply_le (strongL2 (fun i => A.comp (B i)) f) i)

/-- Bessel's inequality for a linear functional that is bounded by a multiple of `‖J f‖`. -/
theorem strong_sum_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : 𝓢(Space, ℝ) →L[ℝ] H) {κ : Type*} [Fintype κ] (e : κ → 𝓢(Space, ℝ))
    (he : Orthonormal ℝ fun k => J (e k)) (φ : 𝓢(Space, ℝ) →ₗ[ℝ] ℝ) {c : ℝ}
    (h : ∀ f, |φ f| ≤ c * ‖J f‖) : ∑ k, φ (e k) ^ 2 ≤ c ^ 2 := by
  set S : ℝ := ∑ k, φ (e k) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => sq_nonneg _
  have h1 : φ (∑ k, φ (e k) • e k) = S := by
    rw [map_sum, hS]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, sq]
  have h2 : ‖J (∑ k, φ (e k) • e k)‖ ^ 2 = S := by
    rw [← real_inner_self_eq_norm_sq, map_sum]
    simp only [map_smul]
    rw [he.inner_sum]
    simp only [conj_trivial, hS, sq]
  have h3 := h (∑ k, φ (e k) • e k)
  rw [h1, abs_of_nonneg hS0] at h3
  have h4 : S * S ≤ c ^ 2 * S := by
    calc S * S ≤ (c * ‖J (∑ k, φ (e k) • e k)‖) * (c * ‖J (∑ k, φ (e k) • e k)‖) :=
          mul_self_le_mul_self hS0 h3
      _ = c ^ 2 * ‖J (∑ k, φ (e k) • e k)‖ ^ 2 := by ring
      _ = c ^ 2 * S := by rw [h2]
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0]; exact sq_nonneg c
  · exact le_of_mul_le_mul_right h4 h0

/-- **The Schwartz space is nuclear.**  For every continuous seminorm `p` there is a continuous map `J`
into a Hilbert space with `p(f)² ≤ C ‖J f‖²`, and with `∑ p(e_k)² ≤ C` for all finite systems with
orthonormal images `J e_k`. -/
theorem strong_exists_hilbertSchmidt (p : Seminorm ℝ 𝓢(Space, ℝ)) (hp : Continuous p) :
    ∃ (ι : Type) (_ : Fintype ι) (B : ι → 𝓢(Space, ℝ) →L[ℝ] 𝓢(Space, ℝ)) (C : ℝ), 0 < C ∧
      (∀ f, p f ^ 2 ≤ C * ‖strongL2 B f‖ ^ 2) ∧
      ∀ (n : ℕ) (e : Fin n → 𝓢(Space, ℝ)), (Orthonormal ℝ fun k => strongL2 B (e k)) →
        ∑ k, p (e k) ^ 2 ≤ C := by
  obtain ⟨ι₀, hι₀, B₀, h₀⟩ := strong_exists_L2_bound p hp
  let r : ι₀ → Seminorm ℝ 𝓢(Space, ℝ) := fun i => decaySeminorm.comp (B₀ i).toLinearMap
  have hr : ∀ i, Continuous (r i) := fun i => continuous_decaySeminorm.comp (B₀ i).continuous
  obtain ⟨q, hq, hrq⟩ := strong_exists_dominating r hr
  obtain ⟨ι, hι, B, hB⟩ := strong_exists_L2_bound q hq
  have hpt : ∀ i f x, |B₀ i f x| ≤ decay x * ‖strongL2 B f‖ := fun i f x => by
    rw [mul_comm]
    exact (abs_le_decaySeminorm (B₀ i f) x).trans
      (mul_le_mul_of_nonneg_right ((hrq i f).trans (hB f)) (decay_pos x).le)
  have hdec : Integrable (fun x => decay x ^ 2) (volume : Measure Space) := by
    refine decay_integrable.mono' (decay_integrable.aestronglyMeasurable.pow 2)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [decay_le_one x, decay_pos x]
  have hsqint : ∀ g : 𝓢(Space, ℝ), Integrable (fun x => g x ^ 2) (volume : Measure Space) :=
    fun g => (g.memLp 2 volume).integrable_sq
  set I : ℝ := ∫ x : Space, decay x ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => sq_nonneg _
  have hp2 : ∀ f, p f ^ 2 ≤ ∑ i, ∫ x, B₀ i f x ^ 2 := fun f => by
    rw [← strongL2_norm_sq]
    exact pow_le_pow_left₀ (apply_nonneg p f) (h₀ f) 2
  refine ⟨ι, hι, B, Fintype.card ι₀ * I + 1, by positivity, fun f => ?_, fun n e he => ?_⟩
  · have h1 : ∀ i, ∫ x, B₀ i f x ^ 2 ≤ I * ‖strongL2 B f‖ ^ 2 := fun i => by
      rw [hI, ← integral_mul_const]
      refine integral_mono (hsqint _) (hdec.mul_const _) fun x => ?_
      change B₀ i f x ^ 2 ≤ decay x ^ 2 * ‖strongL2 B f‖ ^ 2
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hpt i f x) 2
    calc p f ^ 2 ≤ ∑ i : ι₀, I * ‖strongL2 B f‖ ^ 2 :=
          (hp2 f).trans (Finset.sum_le_sum fun i _ => h1 i)
      _ = Fintype.card ι₀ * I * ‖strongL2 B f‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      _ ≤ (Fintype.card ι₀ * I + 1) * ‖strongL2 B f‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · have h1 : ∀ i, ∑ k, ∫ x, B₀ i (e k) x ^ 2 ≤ I := fun i => by
      rw [← integral_finsetSum _ fun k _ => hsqint (B₀ i (e k))]
      refine integral_mono (integrable_finsetSum _ fun k _ => hsqint (B₀ i (e k))) hdec fun x => ?_
      let φ : 𝓢(Space, ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun f => B₀ i f x
          map_add' := fun f g => by rw [map_add]; rfl
          map_smul' := fun a f => by rw [map_smul]; rfl }
      exact strong_sum_sq_le (strongL2 B) e he φ fun f => hpt i f x
    calc ∑ k, p (e k) ^ 2 ≤ ∑ k, ∑ i, ∫ x, B₀ i (e k) x ^ 2 := Finset.sum_le_sum fun k _ => hp2 (e k)
      _ = ∑ i, ∑ k, ∫ x, B₀ i (e k) x ^ 2 := Finset.sum_comm
      _ ≤ ∑ _i : ι₀, I := Finset.sum_le_sum fun i _ => h1 i
      _ = Fintype.card ι₀ * I := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card ι₀ * I + 1 := by linarith

/-! ### Random distributions with a bound of second moments -/

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → StrongField} {p : Seminorm ℝ 𝓢(Space, ℝ)}

/-- The exceedance bound for finitely many test functions, with a constant that does not depend on
their number. -/
theorem strong_finite_exceed_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : 𝓢(Space, ℝ) →L[ℝ] H) {C : ℝ} (hC : 0 < C) (h1 : ∀ f, p f ^ 2 ≤ C * ‖J f‖ ^ 2)
    (h2 : ∀ (n : ℕ) (e : Fin n → 𝓢(Space, ℝ)), (Orthonormal ℝ fun k => J (e k)) →
      ∑ k, p (e k) ^ 2 ≤ C)
    (hX : ∀ f, Integrable (fun ω => X ω f ^ 2) P ∧ ∫ ω, X ω f ^ 2 ∂P ≤ p f ^ 2)
    {K : ℝ} (hK : 0 < K) {n : ℕ} (d : Fin n → 𝓢(Space, ℝ)) :
    P.real {ω | ∃ j, K * (√C * ‖J (d j)‖) < |X ω (d j)|} ≤ 1 / K ^ 2 := by
  let V : Submodule ℝ H := Submodule.span ℝ (range fun j => J (d j))
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (finite_range _)
  let b := stdOrthonormalBasis ℝ V
  have hV : V ≤ LinearMap.range J.toLinearMap := Submodule.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    exact ⟨d j, rfl⟩)
  choose e he using fun k => LinearMap.mem_range.mp (hV (b k).2)
  have he' : ∀ k, J (e k) = (b k : H) := he
  have horth : Orthonormal ℝ fun k => J (e k) := by
    have h3 := b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
    have h4 : (fun k => J (e k)) = ⇑V.subtypeₗᵢ ∘ ⇑b := funext he'
    rwa [h4]
  let v : Fin n → V := fun j => ⟨J (d j), Submodule.subset_span ⟨j, rfl⟩⟩
  let c : Fin n → Fin (Module.finrank ℝ V) → ℝ := fun j k => ⟪b k, v j⟫_ℝ
  have hcsum : ∀ j, ∑ k, c j k ^ 2 = ‖J (d j)‖ ^ 2 := fun j => b.sum_sq_inner_right (v j)
  have hexp : ∀ j, J (d j - ∑ k, c j k • e k) = 0 := fun j => by
    have h3 := congrArg (Subtype.val : V → H) (b.sum_repr' (v j))
    rw [map_sub, map_sum, sub_eq_zero]
    simp only [map_smul, he']
    rw [Submodule.coe_sum] at h3
    exact h3.symm
  -- almost surely `X` vanishes on these differences
  have hae : ∀ᵐ ω ∂P, ∀ j, X ω (d j - ∑ k, c j k • e k) = 0 := by
    refine ae_all_iff.mpr fun j => ?_
    have h3 := h1 (d j - ∑ k, c j k • e k)
    rw [hexp, norm_zero, zero_pow two_ne_zero, mul_zero] at h3
    obtain ⟨h4, h5⟩ := hX (d j - ∑ k, c j k • e k)
    have h6 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) h4).mp
      (le_antisymm (h5.trans h3) (integral_nonneg fun ω => sq_nonneg _))
    filter_upwards [h6] with ω hω
    exact pow_eq_zero_iff two_ne_zero |>.mp hω
  let Z : Ω → ℝ := fun ω => ∑ k, X ω (e k) ^ 2
  have hZi : Integrable Z P := integrable_finsetSum _ fun k _ => (hX (e k)).1
  have hZ : ∫ ω, Z ω ∂P ≤ C := by
    change ∫ ω, ∑ k, X ω (e k) ^ 2 ∂P ≤ C
    rw [integral_finsetSum _ fun k _ => (hX (e k)).1]
    exact (Finset.sum_le_sum fun k _ => (hX (e k)).2).trans (h2 _ e horth)
  have hsub : {ω | ∃ j, K * (√C * ‖J (d j)‖) < |X ω (d j)|} ≤ᵐ[P] {ω | K ^ 2 * C ≤ Z ω} := by
    filter_upwards [hae] with ω hω
    rintro ⟨j, hj⟩
    have h3 : X ω (d j) = ∑ k, c j k * X ω (e k) := by
      have h4 := hω j
      rw [map_sub, map_sum, sub_eq_zero] at h4
      rw [h4]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
    have h5 : X ω (d j) ^ 2 ≤ ‖J (d j)‖ ^ 2 * Z ω := by
      rw [h3, ← hcsum]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h6 : (K * (√C * ‖J (d j)‖)) ^ 2 < X ω (d j) ^ 2 := by
      rw [← sq_abs (X ω (d j))]
      exact pow_lt_pow_left₀ hj (by positivity) two_ne_zero
    have h7 : (K * (√C * ‖J (d j)‖)) ^ 2 = ‖J (d j)‖ ^ 2 * (K ^ 2 * C) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hC.le]; ring
    rw [h7] at h6
    exact (lt_of_mul_lt_mul_left (h6.trans_le h5) (sq_nonneg _)).le
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => Finset.sum_nonneg fun k _ => sq_nonneg (X ω (e k))) hZi (K ^ 2 * C)
  have hle : P.real {ω | ∃ j, K * (√C * ‖J (d j)‖) < |X ω (d j)|} ≤ P.real {ω | K ^ 2 * C ≤ Z ω} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  refine hle.trans ?_
  rw [le_div_iff₀ (by positivity)]
  have h8 : C * (P.real {ω | K ^ 2 * C ≤ Z ω} * K ^ 2) ≤ C * 1 := by
    calc C * (P.real {ω | K ^ 2 * C ≤ Z ω} * K ^ 2)
        = K ^ 2 * C * P.real {ω | K ^ 2 * C ≤ Z ω} := by ring
      _ ≤ C * 1 := by rw [mul_one]; exact hmark.trans hZ
  exact le_of_mul_le_mul_left h8 hC

end Random

universe u

/-- **Tightness from second moments.**  For every continuous seminorm `p` there is a continuous
seminorm `q` such that every random distribution with `E (X f)² ≤ p(f)²` for all `f` satisfies
`|X f| ≤ K q(f)` for all `f` at once, outside of an event of probability at most `1 / K²`. -/
theorem strong_measure_exceed_le (p : Seminorm ℝ 𝓢(Space, ℝ)) (hp : Continuous p) :
    ∃ q : Seminorm ℝ 𝓢(Space, ℝ), Continuous q ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → StrongField),
        (∀ f, Integrable (fun ω => X ω f ^ 2) P ∧ ∫ ω, X ω f ^ 2 ∂P ≤ p f ^ 2) →
        ∀ K : ℝ, 0 < K → P.real {ω | ¬ ∀ f, |X ω f| ≤ K * q f} ≤ 1 / K ^ 2 := by
  have := secondCountable_schwartz
  obtain ⟨ι, hι, B, C, hC, h1, h2⟩ := strong_exists_hilbertSchmidt p hp
  let J := strongL2 B
  let a : NNReal := ⟨√C, Real.sqrt_nonneg C⟩
  let q₀ : Seminorm ℝ 𝓢(Space, ℝ) := (normSeminorm ℝ _).comp J.toLinearMap
  let q : Seminorm ℝ 𝓢(Space, ℝ) := a • q₀
  have hqJ : ∀ f, q f = √C * ‖J f‖ := fun f => rfl
  have hq : Continuous q := by
    have h3 : (⇑q : 𝓢(Space, ℝ) → ℝ) = fun f => √C * ‖J f‖ := funext hqJ
    rw [h3]
    exact continuous_const.mul J.continuous.norm
  refine ⟨q, hq, fun Ω _ P _ X hX K hK => ?_⟩
  let d : ℕ → 𝓢(Space, ℝ) := TopologicalSpace.denseSeq 𝓢(Space, ℝ)
  let A : ℕ → Set Ω := fun n => {ω | ∃ j : Fin n, K * (√C * ‖J (d j)‖) < |X ω (d j)|}
  have hA : ∀ n, P (A n) ≤ ENNReal.ofReal (1 / K ^ 2) := fun n =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
      (strong_finite_exceed_le J hC h1 h2 hX hK fun j : Fin n => d j)
  have hmono : Monotone A := fun m n hmn ω ⟨j, hj⟩ => ⟨Fin.castLE hmn j, hj⟩
  have hsub : {ω | ¬ ∀ f, |X ω f| ≤ K * q f} ⊆ ⋃ n, A n := by
    intro ω hω
    by_contra hnot
    refine hω fun f => ?_
    refine (TopologicalSpace.denseRange_denseSeq 𝓢(Space, ℝ)).induction_on
      (p := fun f => |X ω f| ≤ K * q f) f
      (isClosed_le (X ω).continuous.abs (continuous_const.mul hq)) fun n => ?_
    by_contra hn
    refine hnot (mem_iUnion.mpr ⟨n + 1, ⟨⟨n, Nat.lt_succ_self n⟩, ?_⟩⟩)
    exact not_le.mp hn
  have h3 : P (⋃ n, A n) ≤ ENNReal.ofReal (1 / K ^ 2) :=
    le_of_tendsto' (tendsto_measure_iUnion_atTop hmono) hA
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans h3)

/-- Laws with a common bound of second moments are tight: a polar set carries almost all of the mass of
each of them. -/
theorem strong_exists_polar_of_sq_moment (p : Seminorm ℝ 𝓢(Space, ℝ)) (hp : Continuous p) {ε : ℝ}
    (hε : 0 < ε) : ∃ q : Seminorm ℝ 𝓢(Space, ℝ), Continuous q ∧
      ∀ P : ProbabilityMeasure StrongField,
        (∀ f, Integrable (fun T : StrongField => T f ^ 2) (P : Measure StrongField) ∧
          ∫ T : StrongField, T f ^ 2 ∂(P : Measure StrongField) ≤ p f ^ 2) →
        1 - ε ≤ (P : Measure StrongField).real (strongPolar q) := by
  obtain ⟨q, hq, h⟩ := strong_measure_exceed_le p hp
  have hs : 0 < √ε := Real.sqrt_pos.mpr hε
  let K : NNReal := ⟨(√ε)⁻¹, (inv_pos.mpr hs).le⟩
  refine ⟨K • q, continuous_const.mul hq, fun P hP => ?_⟩
  have h1 := h StrongField (P : Measure StrongField) id hP (√ε)⁻¹ (inv_pos.mpr hs)
  have h2 : 1 / (√ε)⁻¹ ^ 2 = ε := by rw [inv_pow, Real.sq_sqrt hε.le, one_div, inv_inv]
  have h3 : {T : StrongField | ¬ ∀ f, |id T f| ≤ (√ε)⁻¹ * q f} = (strongPolar (K • q))ᶜ := rfl
  rw [h2, h3, probReal_compl_eq_one_sub (strong_isClosed_polar _).measurableSet] at h1
  linarith

end IsingMag
