-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Scalar.SeparatedVariable

/-!
# The density of a limit of kernels

Kernels `c i` on a measure space that are bounded on each set `S m` of an increasing sequence, uniformly in `i`, and
whose integrals converge against a total family of functions on each `S m`, have one limit function.

* `exists_weak_limit_of_total`: a bounded family in a Hilbert space that converges against a total set converges weakly.
* `exists_kernel_density`: the limit function on the union of the sets.
* `integrableOn_density`, `tendsto_weighted`: with bounds on the integrals of `|c i|` the limit function is
  integrable, and the integrals against converging bounded weights converge.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace IsingMag

theorem exists_weak_limit_of_total {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}
    {l : Filter ι} [l.NeBot] {c : ι → H} {C : ℝ} (hC : ∀ᶠ i in l, ‖c i‖ ≤ C) {D : Set H}
    (hD : ∀ u : H, (∀ F ∈ D, ⟪F, u⟫_ℝ = 0) → u = 0)
    (hlim : ∀ F ∈ D, ∃ L : ℝ, Tendsto (fun i => ⟪F, c i⟫_ℝ) l (𝓝 L)) :
    ∃ c₀ : H, ∀ F : H, Tendsto (fun i => ⟪F, c i⟫_ℝ) l (𝓝 ⟪F, c₀⟫_ℝ) := by
  let U : Submodule ℝ H :=
    { carrier := {F | ∃ L : ℝ, Tendsto (fun i => ⟪F, c i⟫_ℝ) l (𝓝 L)}
      add_mem' := by
        rintro F G ⟨L, hL⟩ ⟨L', hL'⟩
        exact ⟨L + L', by simpa only [inner_add_left] using hL.add hL'⟩
      zero_mem' := ⟨0, by simp only [inner_zero_left]; exact tendsto_const_nhds⟩
      smul_mem' := by
        rintro a F ⟨L, hL⟩
        exact ⟨a * L, by simpa only [real_inner_smul_left] using hL.const_mul a⟩ }
  have hC0 : 0 ≤ C := by
    obtain ⟨i, hi⟩ := hC.exists
    exact (norm_nonneg _).trans hi
  have horth : Uᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun u hu => hD u fun F hF => ?_
    exact (Submodule.mem_orthogonal _ _).mp hu F (hlim F hF)
  have hclos : U.topologicalClosure = ⊤ := (Submodule.topologicalClosure_eq_top_iff).mpr horth
  have hall : ∀ F : H, ∃ L : ℝ, Tendsto (fun i => ⟪F, c i⟫_ℝ) l (𝓝 L) := by
    intro F
    obtain ⟨L, hL⟩ := exists_common_limit (Z := Unit) (l := l) (a := fun _ i => ⟪F, c i⟫_ℝ) fun ε hε => by
      have hF : F ∈ closure (U : Set H) := by
        rw [← Submodule.topologicalClosure_coe, hclos]
        trivial
      obtain ⟨G, ⟨L, hL⟩, hG⟩ := Metric.mem_closure_iff.mp hF (ε / 2 / (C + 1)) (by positivity)
      refine ⟨L, fun _ => ?_⟩
      filter_upwards [hC, Metric.tendsto_nhds.mp hL (ε / 2) (by positivity)] with i h1 h2
      rw [Real.dist_eq] at h2
      have h3 : ⟪F, c i⟫_ℝ - L = ⟪F - G, c i⟫_ℝ + (⟪G, c i⟫_ℝ - L) := by rw [inner_sub_left]; ring
      have h4 : |⟪F - G, c i⟫_ℝ| ≤ ε / 2 := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [dist_eq_norm] at hG
        calc ‖F - G‖ * ‖c i‖ ≤ ε / 2 / (C + 1) * (C + 1) :=
              mul_le_mul hG.le (h1.trans (by linarith)) (norm_nonneg _) (by positivity)
          _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
      rw [h3]
      linarith [abs_add_le ⟪F - G, c i⟫_ℝ (⟪G, c i⟫_ℝ - L)]
    exact ⟨L, hL ()⟩
  choose Λ hΛ using hall
  let Λl : H →ₗ[ℝ] ℝ :=
    { toFun := Λ
      map_add' := fun F G => tendsto_nhds_unique (hΛ (F + G))
        (by simpa only [inner_add_left] using (hΛ F).add (hΛ G))
      map_smul' := fun a F => tendsto_nhds_unique (hΛ (a • F))
        (by simpa only [real_inner_smul_left, RingHom.id_apply, smul_eq_mul] using (hΛ F).const_mul a) }
  let Λc : StrongDual ℝ H := Λl.mkContinuous C fun F => by
    refine le_of_tendsto (hΛ F).norm (hC.mono fun i hi => ?_)
    refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)
  refine ⟨(InnerProductSpace.toDual ℝ H).symm Λc, fun F => ?_⟩
  have h1 : ⟪F, (InnerProductSpace.toDual ℝ H).symm Λc⟫_ℝ = Λ F := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    rfl
  rw [h1]
  exact hΛ F

section Density

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {ι : Type*} {l : Filter ι}

/-- The integral of a product as an inner product. -/
theorem inner_toLp_eq {ν : Measure Z} {F G : Z → ℝ} (hF : MemLp F 2 ν) (hG : MemLp G 2 ν) :
    ⟪hF.toLp, hG.toLp⟫_ℝ = ∫ z, F z * G z ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with z h1 h2
  rw [h1, h2]
  exact mul_comm _ _

/-- Weights that converge almost everywhere may be replaced by their limit where the kernels are bounded. -/
theorem tendsto_weight_sub [l.IsCountablyGenerated] {T : Set Z} (hT : MeasurableSet T) (hTμ : μ T ≠ ∞) {c : ι → Z → ℝ}
    (hc : ∀ i, Measurable (c i)) {C : ℝ} (hC : ∀ᶠ i in l, ∀ z ∈ T, |c i z| ≤ C) {G : ι → Z → ℝ} {F : Z → ℝ}
    (hG : ∀ i, Measurable (G i)) (hF : Measurable F) {N : ℝ} (hGN : ∀ i z, |G i z| ≤ N) (hFN : ∀ z, |F z| ≤ N)
    (hGF : ∀ᵐ z ∂μ.restrict T, Tendsto (fun i => G i z) l (𝓝 (F z))) :
    Tendsto (fun i => ∫ z in T, G i z * c i z ∂μ - ∫ z in T, F z * c i z ∂μ) l (𝓝 0) := by
  haveI : IsFiniteMeasure (μ.restrict T) := ⟨by rw [Measure.restrict_apply_univ]; exact hTμ.lt_top⟩
  have h1 : Tendsto (fun i => ∫ z in T, (G i z - F z) * c i z ∂μ) l (𝓝 (∫ z in T, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * N * C)
      (Eventually.of_forall fun i => (((hG i).sub hF).mul (hc i)).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [hC] with i hi
      filter_upwards [ae_restrict_mem hT] with z hz
      rw [Real.norm_eq_abs, abs_mul]
      have h2 : |G i z - F z| ≤ 2 * N := by linarith [abs_sub (G i z) (F z), hGN i z, hFN z]
      exact mul_le_mul h2 (hi z hz) (abs_nonneg _) ((abs_nonneg _).trans h2)
    · filter_upwards [hGF, ae_restrict_mem hT] with z h2 hz
      have h3 : Tendsto (fun i => |G i z - F z| * C) l (𝓝 0) := by
        have h4 := (h2.sub_const (F z)).abs.mul_const C
        simpa using h4
      refine squeeze_zero_norm' (hC.mono fun i hi => ?_) h3
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hi z hz) (abs_nonneg _)
  rw [integral_zero] at h1
  refine h1.congr' (hC.mono fun i hi => ?_)
  have hint : ∀ H : Z → ℝ, Measurable H → (∀ z, |H z| ≤ N) → Integrable (fun z => H z * c i z) (μ.restrict T) :=
    fun H hH hHN => Integrable.of_bound (hH.mul (hc i)).aestronglyMeasurable (N * C) (by
      filter_upwards [ae_restrict_mem hT] with z hz
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hHN z) (hi z hz) (abs_nonneg _) ((abs_nonneg _).trans (hHN z)))
  change ∫ z in T, (G i z - F z) * c i z ∂μ = ∫ z in T, G i z * c i z ∂μ - ∫ z in T, F z * c i z ∂μ
  rw [← integral_sub (hint _ (hG i) (hGN i)) (hint _ hF hFN)]
  exact integral_congr_ae (Eventually.of_forall fun z => sub_mul _ _ _)

/-- A total family of functions on `T` against which the kernels converge, possibly after a small change. -/
structure TestFamily (μ : Measure Z) (l : Filter ι) (c : ι → Z → ℝ) (T : Set Z) (D : Set (Z → ℝ)) : Prop where
  measurable : ∀ F ∈ D, Measurable F
  bounded : ∀ F ∈ D, ∃ N : ℝ, ∀ z, |F z| ≤ N
  limit : ∀ F ∈ D, ∃ (G : ι → Z → ℝ) (N L : ℝ), (∀ i, Measurable (G i)) ∧ (∀ i z, |G i z| ≤ N) ∧
    (∀ᵐ z ∂μ.restrict T, Tendsto (fun i => G i z) l (𝓝 (F z))) ∧ Tendsto (fun i => ∫ z in T, G i z * c i z ∂μ) l (𝓝 L)
  total : ∀ u : Z → ℝ, IntegrableOn u T μ → (∀ F ∈ D, ∫ z in T, F z * u z ∂μ = 0) → u =ᵐ[μ.restrict T] 0

/-- The limit function on one set. -/
theorem exists_density_on [l.NeBot] [l.IsCountablyGenerated] {T : Set Z} (hT : MeasurableSet T) (hTμ : μ T ≠ ∞)
    {c : ι → Z → ℝ} (hc : ∀ i, Measurable (c i)) {C : ℝ} (hC : ∀ᶠ i in l, ∀ z ∈ T, |c i z| ≤ C) {D : Set (Z → ℝ)}
    (hD : TestFamily μ l c T D) : ∃ u : Z → ℝ, Measurable u ∧ IntegrableOn u T μ ∧
      ∀ F : Z → ℝ, Measurable F → (∃ N : ℝ, ∀ z, |F z| ≤ N) →
        Tendsto (fun i => ∫ z in T, F z * c i z ∂μ) l (𝓝 (∫ z in T, F z * u z ∂μ)) := by
  classical
  haveI : IsFiniteMeasure (μ.restrict T) := ⟨by rw [Measure.restrict_apply_univ]; exact hTμ.lt_top⟩
  have hbd : ∀ F : Z → ℝ, Measurable F → (∃ N : ℝ, ∀ z, |F z| ≤ N) → MemLp F 2 (μ.restrict T) := by
    rintro F hF ⟨N, hN⟩
    exact MemLp.of_bound hF.aestronglyMeasurable N (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hN z)
  have hcb : ∀ᶠ i in l, MemLp (c i) 2 (μ.restrict T) := hC.mono fun i hi =>
    MemLp.of_bound (hc i).aestronglyMeasurable C (by
      filter_upwards [ae_restrict_mem hT] with z hz
      rw [Real.norm_eq_abs]
      exact hi z hz)
  let v : ι → Lp ℝ 2 (μ.restrict T) := fun i => if h : MemLp (c i) 2 (μ.restrict T) then h.toLp else 0
  have hv : ∀ᶠ i in l, ∀ (F : Z → ℝ) (hF : MemLp F 2 (μ.restrict T)), ⟪hF.toLp, v i⟫_ℝ = ∫ z in T, F z * c i z ∂μ := by
    filter_upwards [hcb] with i hi F hF
    simp only [v, dif_pos hi]
    exact inner_toLp_eq hF hi
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ᶠ i in l, ‖v i‖ ≤ B := by
    refine ⟨(measureUnivNNReal (μ.restrict T) : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ * max C 0, (hcb.and hC).mono fun i hi => ?_⟩
    refine Lp.norm_le_of_ae_bound (C := max C 0) (le_max_right _ _) ?_
    simp only [v, dif_pos hi.1]
    filter_upwards [hi.1.coeFn_toLp, ae_restrict_mem hT] with z h1 hz
    rw [h1, Real.norm_eq_abs]
    exact (hi.2 z hz).trans (le_max_left _ _)
  have htot : ∀ u : Lp ℝ 2 (μ.restrict T), (∀ f ∈ {f | ∃ F ∈ D, ∃ hF : MemLp F 2 (μ.restrict T), f = hF.toLp},
      ⟪f, u⟫_ℝ = 0) → u = 0 := by
    intro u hu
    have hum : MemLp u 2 (μ.restrict T) := Lp.memLp u
    have h1 := hD.total u (hum.integrable one_le_two) fun F hF => by
      have hF2 := hbd F (hD.measurable F hF) (hD.bounded F hF)
      have h2 := inner_toLp_eq hF2 hum
      rw [Lp.toLp_coeFn] at h2
      rw [← h2]
      exact hu _ ⟨F, hF, hF2, rfl⟩
    exact Lp.ext (h1.trans (Lp.coeFn_zero ℝ 2 _).symm)
  obtain ⟨w, hw⟩ := exists_weak_limit_of_total (c := v) hB htot (by
      rintro _ ⟨F, hF, hF2, rfl⟩
      obtain ⟨N₁, hN₁⟩ := hD.bounded F hF
      obtain ⟨G, N₂, L, hG, hGN, hGF, hL⟩ := hD.limit F hF
      have h1 := tendsto_weight_sub hT hTμ hc hC hG (hD.measurable F hF) (N := max N₁ N₂)
        (fun i z => (hGN i z).trans (le_max_right _ _)) (fun z => (hN₁ z).trans (le_max_left _ _)) hGF
      have h2 := hL.sub h1
      simp only [sub_sub_cancel] at h2
      exact ⟨L - 0, h2.congr' (hv.mono fun i hi => (hi F hF2).symm)⟩)
  have hwm : MemLp w 2 (μ.restrict T) := Lp.memLp w
  refine ⟨w, (Lp.stronglyMeasurable w).measurable, hwm.integrable one_le_two, fun F hF hN => ?_⟩
  have hF2 := hbd F hF hN
  have h1 := hw hF2.toLp
  have h2 : ⟪hF2.toLp, w⟫_ℝ = ∫ z in T, F z * w z ∂μ := by
    have h3 := inner_toLp_eq hF2 hwm
    rwa [Lp.toLp_coeFn] at h3
  rw [h2] at h1
  exact h1.congr' (hv.mono fun i hi => hi F hF2)

/-- **One limit function on all sets.** -/
theorem exists_kernel_density [l.NeBot] [l.IsCountablyGenerated] {S : ℕ → Set Z} (hS : ∀ m, MeasurableSet (S m))
    (hSμ : ∀ m, μ (S m) ≠ ∞) (hmono : Monotone S) {c : ι → Z → ℝ} (hc : ∀ i, Measurable (c i)) {C : ℕ → ℝ}
    (hC : ∀ m, ∀ᶠ i in l, ∀ z ∈ S m, |c i z| ≤ C m) {D : ℕ → Set (Z → ℝ)}
    (hD : ∀ m, TestFamily μ l c (S m) (D m)) : ∃ c₀ : Z → ℝ, Measurable c₀ ∧ ∀ m, IntegrableOn c₀ (S m) μ ∧
      ∀ F : Z → ℝ, Measurable F → (∃ N : ℝ, ∀ z, |F z| ≤ N) →
        Tendsto (fun i => ∫ z in S m, F z * c i z ∂μ) l (𝓝 (∫ z in S m, F z * c₀ z ∂μ)) := by
  classical
  choose u hum hui hu using fun m => exists_density_on (hS m) (hSμ m) hc (hC m) (hD m)
  have hglue : ∀ j m, j ≤ m → ∀ᵐ z ∂μ, z ∈ S j → u j z = u m z := by
    intro j m hjm
    have hsub := hmono hjm
    have h1 := (hD j).total (fun z => u j z - u m z) ((hui j).sub ((hui m).mono_set hsub)) fun F hF => by
      have hFm := (hD j).measurable F hF
      obtain ⟨N, hN⟩ := (hD j).bounded F hF
      have hint : ∀ w : Z → ℝ, IntegrableOn w (S j) μ → Integrable (fun z => F z * w z) (μ.restrict (S j)) :=
        fun w hw => hw.bdd_mul hFm.aestronglyMeasurable (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs]; exact hN z)
      simp only [mul_sub]
      rw [integral_sub (hint _ (hui j)) (hint _ ((hui m).mono_set hsub)), sub_eq_zero]
      have h2 := hu j F hFm ⟨N, hN⟩
      have h3 := hu m ((S j).indicator F) (hFm.indicator (hS j)) ⟨N, fun z => by
        by_cases hz : z ∈ S j
        · rw [indicator_of_mem hz]; exact hN z
        · rw [indicator_of_notMem hz, abs_zero]; exact (abs_nonneg _).trans (hN z)⟩
      have h4 : ∀ w : Z → ℝ, ∫ z in S m, (S j).indicator F z * w z ∂μ = ∫ z in S j, F z * w z ∂μ := fun w => by
        have h5 : (fun z => (S j).indicator F z * w z) = (S j).indicator fun z => F z * w z :=
          funext fun z => (indicator_mul_left _ _ _).symm
        rw [h5, setIntegral_indicator (hS j), inter_eq_self_of_subset_right hsub]
      simp only [h4] at h3
      exact tendsto_nhds_unique h2 h3
    rw [Filter.EventuallyEq, ae_restrict_iff' (hS j)] at h1
    filter_upwards [h1] with z hz hzj
    exact sub_eq_zero.mp (hz hzj)
  have hex : ∀ z : Z, ∃ n, z ∈ S n ∨ ∀ j, z ∉ S j := fun z => by
    by_cases h : ∃ n, z ∈ S n
    · exact ⟨h.choose, Or.inl h.choose_spec⟩
    · exact ⟨0, Or.inr fun j hj => h ⟨j, hj⟩⟩
  refine ⟨fun z => u (Nat.find (hex z)) z, Measurable.find hum (fun n => ?_) hex, fun m => ?_⟩
  · have h1 : {z | z ∈ S n ∨ ∀ j, z ∉ S j} = S n ∪ ⋂ j, (S j)ᶜ := by
      ext z
      simp
    rw [h1]
    exact (hS n).union (MeasurableSet.iInter fun j => (hS j).compl)
  · have h1 : (fun z => u (Nat.find (hex z)) z) =ᵐ[μ.restrict (S m)] u m := by
      rw [Filter.EventuallyEq, ae_restrict_iff' (hS m)]
      filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj : j ≤ m => hglue j m hj] with z hz hzm
      refine hz _ (Nat.find_min' (hex z) (Or.inl hzm)) ?_
      rcases Nat.find_spec (hex z) with h2 | h2
      · exact h2
      · exact absurd hzm (h2 m)
    refine ⟨(hui m).congr h1.symm, fun F hF hN => ?_⟩
    have h2 := hu m F hF hN
    have h3 : ∫ z in S m, F z * u m z ∂μ = ∫ z in S m, F z * u (Nat.find (hex z)) z ∂μ :=
      integral_congr_ae (h1.mono fun z hz => by simp only [hz])
    rwa [h3] at h2

section Weighted

variable [l.NeBot] [l.IsCountablyGenerated] {S : ℕ → Set Z} (hS : ∀ m, MeasurableSet (S m)) (hSμ : ∀ m, μ (S m) ≠ ∞)
  (hmono : Monotone S) {c : ι → Z → ℝ} (hc : ∀ i, Measurable (c i)) {C : ℕ → ℝ}
  (hC : ∀ m, ∀ᶠ i in l, ∀ z ∈ S m, |c i z| ≤ C m) {c₀ : Z → ℝ} (hc₀ : Measurable c₀)
  (hlim : ∀ m, IntegrableOn c₀ (S m) μ ∧ ∀ F : Z → ℝ, Measurable F → (∃ N : ℝ, ∀ z, |F z| ≤ N) →
    Tendsto (fun i => ∫ z in S m, F z * c i z ∂μ) l (𝓝 (∫ z in S m, F z * c₀ z ∂μ)))
  {Q : Set Z} (hQ : MeasurableSet Q) (hQS : ∀ᵐ z ∂μ.restrict Q, ∃ m, z ∈ S m)
  (hint : ∀ᶠ i in l, IntegrableOn (c i) Q μ)

include hS hmono hc hc₀ hlim hQ hQS hint in
/-- **The limit function is integrable** where the integrals of `|c i|` are bounded. -/
theorem integrableOn_density {A : ℝ} (hA : ∀ᶠ i in l, ∫ z in Q, |c i z| ∂μ ≤ A) : IntegrableOn c₀ Q μ := by
  have hcover : AECover (μ.restrict Q) atTop S := ⟨by
    filter_upwards [hQS] with z hz
    obtain ⟨m, hm⟩ := hz
    exact (eventually_ge_atTop m).mono fun n hn => hmono hn hm, hS⟩
  refine hcover.integrable_of_integral_norm_bounded A (fun m => ?_) (Eventually.of_forall fun m => ?_)
  · rw [IntegrableOn, Measure.restrict_restrict (hS m)]
    exact (hlim m).1.mono_set inter_subset_left
  · set F : Z → ℝ := Q.indicator fun z => if 0 ≤ c₀ z then 1 else -1 with hF
    have hFm : Measurable F := (Measurable.ite (measurableSet_le measurable_const hc₀) measurable_const
      measurable_const).indicator hQ
    have hF1 : ∀ z, |F z| ≤ 1 := fun z => by
      by_cases hz : z ∈ Q
      · rw [hF, indicator_of_mem hz]
        split_ifs <;> simp
      · rw [hF, indicator_of_notMem hz, abs_zero]
        exact zero_le_one
    have h1 := (hlim m).2 F hFm ⟨1, hF1⟩
    have h2 : ∫ z in S m, F z * c₀ z ∂μ = ∫ z in S m, ‖c₀ z‖ ∂μ.restrict Q := by
      rw [Measure.restrict_restrict (hS m), ← setIntegral_indicator hQ]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [hF]
      by_cases hz : z ∈ Q
      · rw [indicator_of_mem hz, indicator_of_mem hz, Real.norm_eq_abs]
        split_ifs with h3
        · rw [one_mul, abs_of_nonneg h3]
        · rw [neg_one_mul, abs_of_neg (not_le.mp h3)]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
    rw [← h2]
    refine le_of_tendsto h1 ?_
    filter_upwards [hA, hint] with i h3 h4
    refine le_trans ?_ h3
    refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
    have h5 : ∀ z, |F z * c i z| = Q.indicator (fun z => |F z * c i z|) z := fun z => by
      by_cases hz : z ∈ Q
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz, hF, indicator_of_notMem hz, zero_mul, abs_zero]
    rw [show (fun z => |F z * c i z|) = Q.indicator fun z => |F z * c i z| from funext h5, setIntegral_indicator hQ]
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      (h4.mono_set inter_subset_right).abs (Eventually.of_forall fun z => ?_))
      (setIntegral_mono_set h4.abs (Eventually.of_forall fun _ => abs_nonneg _) inter_subset_right.eventuallyLE)
    change |F z * c i z| ≤ |c i z|
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hF1 z)

include hS hSμ hc hC hlim hQ hQS hint hmono in
/-- **The integrals against converging bounded weights converge.** -/
theorem tendsto_weighted (hi₀ : IntegrableOn c₀ Q μ) {ν : ℕ → ℝ} (hν : Tendsto ν atTop (𝓝 0))
    (hnear : ∀ᶠ m in atTop, ∀ᶠ i in l, ∫ z in Q \ S m, |c i z| ∂μ ≤ ν m) {G : ι → Z → ℝ} {F : Z → ℝ}
    (hG : ∀ i, Measurable (G i)) (hF : Measurable F) {N : ℝ} (hGN : ∀ i z, |G i z| ≤ N) (hFN : ∀ z, |F z| ≤ N)
    (hGF : ∀ᵐ z ∂μ.restrict Q, Tendsto (fun i => G i z) l (𝓝 (F z))) :
    Tendsto (fun i => ∫ z in Q, G i z * c i z ∂μ) l (𝓝 (∫ z in Q, F z * c₀ z ∂μ)) := by
  have hN0 : 0 ≤ N ∨ IsEmpty Z := by
    rcases isEmpty_or_nonempty Z with h | ⟨⟨z⟩⟩
    · exact Or.inr h
    · exact Or.inl ((abs_nonneg _).trans (hFN z))
  rcases hN0 with hN0 | hE
  swap
  · have h1 : ∀ f : Z → ℝ, ∫ z in Q, f z ∂μ = 0 := fun f => by
      rw [show μ = 0 from Measure.eq_zero_of_isEmpty μ, Measure.restrict_zero, integral_zero_measure]
    simp only [h1]
    exact tendsto_const_nhds
  have hFi : IntegrableOn (fun z => F z * c₀ z) Q μ := hi₀.bdd_mul hF.aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hFN z)
  have hcover : AECover (μ.restrict Q) atTop S := ⟨by
    filter_upwards [hQS] with z hz
    obtain ⟨m, hm⟩ := hz
    exact (eventually_ge_atTop m).mono fun n hn => hmono hn hm, hS⟩
  have hlast := hcover.integral_tendsto_of_countably_generated hFi
  have hν' : Tendsto (fun m => N * ν m) atTop (𝓝 0) := by simpa using hν.const_mul N
  refine tendsto_of_approx fun ε hε => ?_
  obtain ⟨m, h1, h2, h3⟩ := ((Metric.tendsto_nhds.mp hlast ε hε).and
    ((hν'.eventually_le_const hε).and hnear)).exists
  refine ⟨fun i => ∫ z in Q ∩ S m, G i z * c i z ∂μ, ∫ z in Q ∩ S m, F z * c₀ z ∂μ, ?_, ?_, ?_⟩
  · have h4 := (hlim m).2 (Q.indicator F) (hF.indicator hQ) ⟨N, fun z => by
      by_cases hz : z ∈ Q
      · rw [indicator_of_mem hz]; exact hFN z
      · rw [indicator_of_notMem hz, abs_zero]; exact hN0⟩
    have h5 : ∀ (H w : Z → ℝ), ∫ z in S m, Q.indicator H z * w z ∂μ = ∫ z in Q ∩ S m, H z * w z ∂μ := fun H w => by
      have h6 : (fun z => Q.indicator H z * w z) = Q.indicator fun z => H z * w z :=
        funext fun z => (indicator_mul_left _ _ _).symm
      rw [h6, setIntegral_indicator hQ, inter_comm]
    simp only [h5] at h4
    have h7 := tendsto_weight_sub (T := Q ∩ S m) (hQ.inter (hS m))
      ((measure_mono inter_subset_right).trans_lt (hSμ m).lt_top).ne hc
      ((hC m).mono fun i hi z hz => hi z hz.2) hG hF hGN hFN (ae_restrict_of_ae_restrict_of_subset inter_subset_left hGF)
    have h8 := h7.add h4
    simpa using h8
  · filter_upwards [h3, hint] with i h4 h5
    have h6 : IntegrableOn (fun z => G i z * c i z) Q μ := h5.bdd_mul (hG i).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hGN i z)
    have h7 := integral_inter_add_diff (hS m) h6
    rw [← h7, add_sub_cancel_left]
    refine abs_integral_le_integral_abs.trans (le_trans ?_ h2)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 hN0)
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      ((h5.mono_set diff_subset).abs.const_mul N) (Eventually.of_forall fun z => ?_)
    change |G i z * c i z| ≤ N * |c i z|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hGN i z) (abs_nonneg _)
  · rw [Measure.restrict_restrict (hS m), inter_comm, Real.dist_eq, abs_sub_comm] at h1
    exact h1.le

end Weighted

end Density

end IsingMag
