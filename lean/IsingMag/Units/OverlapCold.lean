-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.ColdFamily
public import IsingMag.Radial.OverlapExists
public import IsingMag.Units.PairCovariance

/-!
# Overlaps of two copies close to the critical state

The mean square distance between the lattice overlap and a polynomial in smears of the two copies has the
same limit along a family close to the critical state as at the critical coupling.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E : ℝ}

/-- The law of two independent copies of the zero-field state at the coupling `β`. -/
noncomputable def pairLaw (β : ℝ) : Measure (Fin 2 → Site → Bool) :=
  Measure.pi fun _ => (fieldState β 0 : Measure (Site → Bool))

instance (β : ℝ) : IsProbabilityMeasure (pairLaw β) := by unfold pairLaw; infer_instance

/-- Relative errors of two nonnegative factors give twice the relative error for their product. -/
private theorem overlap_product_comparison
    {a b A B ε : ℝ}
    (ha0 : 0 ≤ a) (haA : a ≤ A)
    (hb0 : 0 ≤ b) (hbB : b ≤ B)
    (hAa : A - a ≤ ε * A) (hBb : B - b ≤ ε * B) :
    |a * b - A * B| ≤ 2 * ε * (A * B) := by
  have hA0 : 0 ≤ A := ha0.trans haA
  have hB0 : 0 ≤ B := hb0.trans hbB
  have hab : a * b ≤ A * B := mul_le_mul haA hbB hb0 hA0
  calc
    |a * b - A * B| = A * B - a * b := by
      rw [abs_of_nonpos (sub_nonpos.mpr hab)]
      ring
    _ = (A - a) * B + a * (B - b) := by ring
    _ ≤ (ε * A) * B + A * (ε * B) :=
      add_le_add
        (mul_le_mul_of_nonneg_right hAa hB0)
        (mul_le_mul haA hBb (sub_nonneg.mpr hbB) hA0)
    _ = 2 * ε * (A * B) := by ring

/-- The finite-sum comparison, allowing signed coefficients.

For a squared lattice expression the index set consists of pairs of terms, and `p`, `q`, `P`, `Q`
are the two thermal and the two critical pair correlations.
-/
private theorem overlap_sum_comparison
    {κ : Type*} (s : Finset κ) (w p q P Q : κ → ℝ) {ε : ℝ}
    (hp0 : ∀ j ∈ s, 0 ≤ p j)
    (hpP : ∀ j ∈ s, p j ≤ P j)
    (hq0 : ∀ j ∈ s, 0 ≤ q j)
    (hqQ : ∀ j ∈ s, q j ≤ Q j)
    (hPp : ∀ j ∈ s, P j - p j ≤ ε * P j)
    (hQq : ∀ j ∈ s, Q j - q j ≤ ε * Q j) :
    |(∑ j ∈ s, w j * (p j * q j)) -
        ∑ j ∈ s, w j * (P j * Q j)| ≤
      2 * ε * ∑ j ∈ s, |w j| * (P j * Q j) := by
  calc
    |(∑ j ∈ s, w j * (p j * q j)) -
        ∑ j ∈ s, w j * (P j * Q j)| =
        |∑ j ∈ s, w j * (p j * q j - P j * Q j)| := by
      congr 1
      simp only [mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ j ∈ s, |w j * (p j * q j - P j * Q j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, 2 * ε * (|w j| * (P j * Q j)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [abs_mul]
      calc
        |w j| * |p j * q j - P j * Q j| ≤
            |w j| * (2 * ε * (P j * Q j)) :=
          mul_le_mul_of_nonneg_left
            (overlap_product_comparison
              (hp0 j hj) (hpP j hj) (hq0 j hj) (hqQ j hj)
              (hPp j hj) (hQq j hj))
            (abs_nonneg _)
        _ = 2 * ε * (|w j| * (P j * Q j)) := by ring
    _ = 2 * ε * ∑ j ∈ s, |w j| * (P j * Q j) := by
      rw [Finset.mul_sum]

/-- Expanding the square of a finite linear combination under an integral. Only the pairwise
products need to be integrable. -/
private theorem overlap_integral_sq_sum
    {Ω κ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset κ) (k : κ → ℝ) (X : κ → Ω → ℝ)
    (hX : ∀ u ∈ s, ∀ v ∈ s, Integrable (fun ω => X u ω * X v ω) μ) :
    (∫ ω, (∑ u ∈ s, k u * X u ω) ^ 2 ∂μ) =
      ∑ u ∈ s, ∑ v ∈ s, k u * k v * (∫ ω, X u ω * X v ω ∂μ) := by
  have hterm : ∀ u ∈ s, ∀ v ∈ s,
      Integrable (fun ω => k u * k v * (X u ω * X v ω)) μ := by
    intro u hu v hv
    exact (hX u hu v hv).const_mul _
  calc
    (∫ ω, (∑ u ∈ s, k u * X u ω) ^ 2 ∂μ) =
        ∫ ω, ∑ u ∈ s, ∑ v ∈ s, k u * k v * (X u ω * X v ω) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ω => by
        change (∑ u ∈ s, k u * X u ω) ^ 2 =
          ∑ u ∈ s, ∑ v ∈ s, k u * k v * (X u ω * X v ω)
        rw [pow_two, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        ring
    _ = ∑ u ∈ s, ∑ v ∈ s,
        ∫ ω, k u * k v * (X u ω * X v ω) ∂μ := by
      rw [integral_finsetSum _ (fun u hu =>
        integrable_finset_sum _ (fun v hv => hterm u hu v hv))]
      exact Finset.sum_congr rfl fun u hu =>
        integral_finsetSum _ (fun v hv => hterm u hu v hv)
    _ = ∑ u ∈ s, ∑ v ∈ s,
        k u * k v * (∫ ω, X u ω * X v ω ∂μ) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      refine Finset.sum_congr rfl fun v hv => ?_
      exact integral_const_mul _ _

/-- The second-moment expression associated to a finite bilinear spin kernel. -/
private noncomputable def overlapKernelSquare
    (s : Finset (Site × Site)) (k : Site × Site → ℝ) (G : Site → ℝ) : ℝ :=
  ∑ u ∈ s, ∑ v ∈ s,
    k u * k v * (G (v.1 - u.1) * G (v.2 - u.2))

/-- Relative pair control on the displacements of a kernel controls its quadratic expression by
the critical quadratic expression with absolute coefficients. -/
private theorem overlap_kernel_comparison
    (s : Finset (Site × Site)) (k : Site × Site → ℝ) (g G : Site → ℝ)
    {ρ ε : ℝ}
    (hg0 : ∀ x, 0 ≤ g x)
    (hgG : ∀ x, g x ≤ G x)
    (hdiam : ∀ u ∈ s, ∀ v ∈ s,
      ‖v.1 - u.1‖ ≤ ρ ∧ ‖v.2 - u.2‖ ≤ ρ)
    (hdrop : ∀ x : Site, ‖x‖ ≤ ρ → G x - g x ≤ ε * G x) :
    |overlapKernelSquare s k g - overlapKernelSquare s k G| ≤
      2 * ε * overlapKernelSquare s (fun u => |k u|) G := by
  classical
  have hfirst : ∀ j ∈ s ×ˢ s,
      G (j.2.1 - j.1.1) - g (j.2.1 - j.1.1) ≤
        ε * G (j.2.1 - j.1.1) := by
    intro j hj
    have hj' := Finset.mem_product.mp hj
    exact hdrop _ (hdiam j.1 hj'.1 j.2 hj'.2).1
  have hsecond : ∀ j ∈ s ×ˢ s,
      G (j.2.2 - j.1.2) - g (j.2.2 - j.1.2) ≤
        ε * G (j.2.2 - j.1.2) := by
    intro j hj
    have hj' := Finset.mem_product.mp hj
    exact hdrop _ (hdiam j.1 hj'.1 j.2 hj'.2).2
  have hcmp := overlap_sum_comparison (s ×ˢ s)
    (fun j => k j.1 * k j.2)
    (fun j => g (j.2.1 - j.1.1))
    (fun j => g (j.2.2 - j.1.2))
    (fun j => G (j.2.1 - j.1.1))
    (fun j => G (j.2.2 - j.1.2))
    (fun j _ => hg0 _)
    (fun j _ => hgG _)
    (fun j _ => hg0 _)
    (fun j _ => hgG _)
    hfirst hsecond
  simpa only [overlapKernelSquare, Finset.sum_product, abs_mul] using hcmp

/-- Stability and the lower pair-average bound give a relative pair error throughout every fixed
multiple of the radius. The zero displacement is handled separately, using the exact self-pair
correlation. -/
private theorem cold_overlap_pair_drop
    (hin : ThermalInputs Δ E)
    {ι : Type} {l : Filter ι} {β R : ι → ℝ}
    (h : ColdFamily l β R) {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∀ᶠ i in l, ∀ x : Site, ‖x‖ ≤ K * R i →
      criticalCorr 2 ![0, x] - thermalPair (β i) x ≤
        ε * criticalCorr 2 ![0, x] := by
  obtain ⟨c, C, hc, hpair⟩ := hin.critical.pair
  filter_upwards [h.nonneg, (h.near hin).stable (ε * c) K (mul_pos hε hc)]
    with i hβ hi
  obtain ⟨n, hn, hs⟩ := hi
  intro x hx
  obtain ⟨r, hr⟩ := exists_norm_eq x
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · have hx0 : x = 0 := by
      apply norm_eq_zero.mp
      simpa only [hr0, Nat.cast_zero] using hr
    rw [hx0, thermalPair, pair_self hβ]
    change stateCorr criticalCoupling 2 ![0, 0] - 1 ≤
      ε * stateCorr criticalCoupling 2 ![0, 0]
    simpa only [pair_self criticalCoupling_nonneg, sub_self, mul_one] using hε.le
  · have hrn : r ≤ n := by
      have hrn' : (r : ℝ) ≤ (n : ℝ) := by
        rw [← hr]
        exact hx.trans hn
      exact_mod_cast hrn'
    have hstable := hs x r hrpos hrn hr
    have hcritical := (hpair x r hrpos hr).1
    calc
      criticalCorr 2 ![0, x] - thermalPair (β i) x ≤
          (ε * c) * cubeAverage criticalCorr r := hstable
      _ = ε * (c * cubeAverage criticalCorr r) := by ring
      _ ≤ ε * criticalCorr 2 ![0, x] :=
        mul_le_mul_of_nonneg_left hcritical hε.le

/-- Every fixed critical overlap error is eventually bounded. This also applies to a sum of an
overlap and products, by using negative coefficients in `pairPoly`. -/
private theorem overlapError_critical_eventually_bounded
    (hin : CriticalInputs Δ)
    (φ : OffTest) {N : ℕ} (a : Fin N → ℝ) (f g : Fin N → OffTest) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ r : ℝ in atTop,
        (∫ σ, (radial_latticeOverlap r φ.1 σ
          - fieldEval (pairPoly a f g) (blockPair r σ)) ^ 2 ∂pairState) ≤ C := by
  obtain ⟨c, hc⟩ := exists_pairConstant hin
  let L : ℝ := overlapError Δ c φ.1 a f g
  have hlim :
      Tendsto (fun r => ∫ σ, (radial_latticeOverlap r φ.1 σ
        - fieldEval (pairPoly a f g) (blockPair r σ)) ^ 2 ∂pairState)
        atTop (𝓝 L) :=
    IsingMag.tendsto_overlapError hin hc φ a f g
  refine ⟨max 0 (L + 1), le_max_left _ _, ?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_one L))] with r hr
  exact hr.le.trans (le_max_right _ _)

open scoped ContDiff in
/-- A smooth test off the origin that dominates the absolute value of a given one. -/
private theorem overlap_exists_majorant (φ : OffTest) : ∃ ψ : OffTest, ∀ x, |φ.1 x| ≤ ψ.1 x := by
  obtain ⟨ρ₀, hρ₀⟩ := φ.2.1.isCompact.isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := φ.1.continuous.bounded_above_of_compact_support φ.2.1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isClosed_tsupport (φ.1 : Space → ℝ)).isOpen_compl 0 φ.2.2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let b₁ : ContDiffBump (0 : Space) := ⟨|ρ₀| + 1, |ρ₀| + 2, by positivity, by linarith⟩
  let b₂ : ContDiffBump (0 : Space) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hs : ContDiff ℝ ∞ fun x => M * (b₁ x * (1 - b₂ x)) :=
    contDiff_const.mul (b₁.contDiff.mul (contDiff_const.sub b₂.contDiff))
  have hc : HasCompactSupport fun x => M * (b₁ x * (1 - b₂ x)) :=
    (b₁.hasCompactSupport.mul_right (f' := fun x => 1 - b₂ x)).mul_left (f := fun _ => M)
  have h0 : (0 : Space) ∉ tsupport fun x => M * (b₁ x * (1 - b₂ x)) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [Metric.closedBall_mem_nhds (0 : Space) (by positivity : 0 < δ / 4)] with x hx
    rw [b₂.one_of_mem_closedBall hx, sub_self, mul_zero, mul_zero]
    rfl
  refine ⟨mkOff _ hs hc h0, fun x => ?_⟩
  rw [mkOff_apply]
  by_cases hx : x ∈ tsupport (φ.1 : Space → ℝ)
  · have h1 : b₁ x = 1 := b₁.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]
      exact (hρ₀ x hx).trans ((le_abs_self ρ₀).trans (by change |ρ₀| ≤ |ρ₀| + 1; linarith)))
    have h2 : b₂ x = 0 := b₂.zero_of_le_dist (by
      by_contra h3
      have h4 : x ∈ Metric.ball (0 : Space) δ := by
        rw [Metric.mem_ball]
        exact (not_le.mp h3).trans (by change δ / 2 < δ; linarith)
      exact hball h4 hx)
    rw [h1, h2, sub_zero, mul_one, mul_one]
    exact hM x
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    exact mul_nonneg hM0 (mul_nonneg b₁.nonneg (sub_nonneg.mpr b₂.le_one))

/-- The coefficients of the products `σ_u τ_v` in a lattice overlap minus a sum of products of smears. -/
private noncomputable def overlapCoeff (r : ℝ) (φ : Space → ℝ) {N : ℕ} (a : Fin N → ℝ) (f g : Fin N → OffTest)
    (p : Site × Site) : ℝ :=
  (if p.1 = p.2 then r ^ 3 / criticalScale r ^ 2 * φ (scaled r p.1) else 0)
    - ∑ i, a i * (((criticalScale r)⁻¹ * (f i).1 (scaled r p.1)) * ((criticalScale r)⁻¹ * (g i).1 (scaled r p.2)))

private theorem overlap_expand {r : ℝ} (hr : 1 ≤ r) (φ : OffTest) {N : ℕ} (a : Fin N → ℝ) (f g : Fin N → OffTest)
    {T : Finset Site} (hφ : testSites φ.1 r ⊆ T) (hf : ∀ i, testSites (f i).1 r ⊆ T) (hg : ∀ i, testSites (g i).1 r ⊆ T)
    (σ : Fin 2 → Site → Bool) :
    radial_latticeOverlap r φ.1 σ - fieldEval (pairPoly a f g) (blockPair r σ)
      = ∑ p ∈ T ×ˢ T, overlapCoeff r φ.1 a f g p * (spin (σ 0 p.1) * spin (σ 1 p.2)) := by
  have hr0 : 0 < r := by linarith
  have h1 : radial_latticeOverlap r φ.1 σ
      = ∑ p ∈ T ×ˢ T, (if p.1 = p.2 then r ^ 3 / criticalScale r ^ 2 * φ.1 (scaled r p.1) else 0)
        * (spin (σ 0 p.1) * spin (σ 1 p.2)) := by
    rw [Finset.sum_product, radial_latticeOverlap, Finset.sum_subset hφ fun z _ hz => by
      rw [show φ.1 (scaled r z) = 0 by
        by_contra h
        exact hz ((mem_testSites φ.2.1 hr0).mpr h), mul_zero, zero_mul]]
    refine Finset.sum_congr rfl fun z hz => ?_
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq T z, if_pos hz]
  have h2 : fieldEval (pairPoly a f g) (blockPair r σ)
      = ∑ p ∈ T ×ˢ T, (∑ i, a i * (((criticalScale r)⁻¹ * (f i).1 (scaled r p.1))
        * ((criticalScale r)⁻¹ * (g i).1 (scaled r p.2)))) * (spin (σ 0 p.1) * spin (σ 1 p.2)) := by
    simp only [Finset.sum_mul]
    rw [fieldEval_pairPoly, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show blockPair r σ 0 (f i).1 = _ from blockField_eq_sum _ hr (σ 0) (f i).2.1 (hf i),
      show blockPair r σ 1 (g i).1 = _ from blockField_eq_sum _ hr (σ 1) (g i).2.1 (hg i), Finset.sum_mul_sum,
      Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [overlapCoeff]
  ring

private theorem overlap_second_moment {β : ℝ} (hβ : 0 ≤ β) {r : ℝ} (hr : 1 ≤ r) (φ : OffTest) {N : ℕ} (a : Fin N → ℝ)
    (f g : Fin N → OffTest) {T : Finset Site} (hφ : testSites φ.1 r ⊆ T) (hf : ∀ i, testSites (f i).1 r ⊆ T)
    (hg : ∀ i, testSites (g i).1 r ⊆ T) :
    ∫ σ, (radial_latticeOverlap r φ.1 σ - fieldEval (pairPoly a f g) (blockPair r σ)) ^ 2 ∂pairLaw β
      = overlapKernelSquare (T ×ˢ T) (overlapCoeff r φ.1 a f g) (thermalPair β) := by
  simp only [overlap_expand hr φ a f g hφ hf hg]
  have hcont : ∀ u : Site × Site, Continuous fun σ : Fin 2 → Site → Bool => spin (σ 0 u.1) * spin (σ 1 u.2) :=
    fun u => (continuous_pair_spin 0 u.1).mul (continuous_pair_spin 1 u.2)
  rw [overlap_integral_sq_sum (pairLaw β) (T ×ˢ T) (overlapCoeff r φ.1 a f g)
    (fun u σ => spin (σ 0 u.1) * spin (σ 1 u.2)) fun u _ v _ =>
      integrableOn_univ.mp (((hcont u).mul (hcont v)).continuousOn.integrableOn_compact isCompact_univ)]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  congr 1
  have h1 := integral_two_copies (fieldState β 0 : Measure (Site → Bool)) (bondSpin u.1 v.1) (bondSpin u.2 v.2)
  have h2 : ∀ x y : Site, ∫ σ, bondSpin x y σ ∂(fieldState β 0 : Measure (Site → Bool)) = thermalPair β (y - x) :=
    fun x y => unit71_pair_eq hβ x y
  rw [h2, h2] at h1
  rw [← h1]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [bondSpin]
  ring

private theorem overlap_support_radius (f : OffTest) : ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 0 < r →
    ∀ z ∈ testSites f.1 r, ‖z‖ ≤ B * r := by
  obtain ⟨B, hB⟩ := f.2.1.isCompact.isBounded.exists_norm_le
  refine ⟨|B|, abs_nonneg B, fun r hr z hz => ?_⟩
  have h1 := (hB _ (subset_tsupport _ ((mem_testSites f.2.1 hr).mp hz))).trans (le_abs_self B)
  have h2 : scaled 1 z = r • scaled r z := by
    ext i
    simp only [scaled, div_one, PiLp.smul_apply, smul_eq_mul]
    field_simp
  have h3 := dist_le_norm_scaled 0 z
  rw [dist_zero_right, sub_zero, h2, norm_smul, Real.norm_of_nonneg hr.le] at h3
  calc ‖z‖ ≤ r * ‖scaled r z‖ := h3
    _ ≤ r * |B| := mul_le_mul_of_nonneg_left h1 hr.le
    _ = |B| * r := mul_comm _ _

/-- The finite-kernel construction and its critical majorant.

The auxiliary tests can be chosen nonnegative and dominating the absolute values of the original
tests. The negative coefficients on the right turn subtraction into addition. Consequently the
absolute-coefficient kernel is dominated by a single critical overlap error, whose eventual
boundedness follows separately from critical convergence.
-/
private theorem overlapError_kernel_majorant
    (hin : ThermalInputs Δ E)
    (φ : OffTest) {N : ℕ} (a : Fin N → ℝ) (f g : Fin N → OffTest) :
    ∃ (ψ : OffTest) (F G : Fin N → OffTest) (K : ℝ),
      ∀ᶠ r : ℝ in atTop,
        ∃ (s : Finset (Site × Site)) (k : Site × Site → ℝ),
          (∀ u ∈ s, ∀ v ∈ s,
            ‖v.1 - u.1‖ ≤ K * r ∧ ‖v.2 - u.2‖ ≤ K * r) ∧
          (∀ β : ℝ, 0 ≤ β → β ≤ criticalCoupling →
            (∀ x : Site, 0 ≤ thermalPair β x ∧
              thermalPair β x ≤ criticalCorr 2 ![0, x]) ∧
            (∫ σ, (radial_latticeOverlap r φ.1 σ
              - fieldEval (pairPoly a f g) (blockPair r σ)) ^ 2 ∂pairLaw β) =
              overlapKernelSquare s k (thermalPair β)) ∧
          ((∫ σ, (radial_latticeOverlap r φ.1 σ
              - fieldEval (pairPoly a f g) (blockPair r σ)) ^ 2 ∂pairState) =
            overlapKernelSquare s k (fun x => criticalCorr 2 ![0, x])) ∧
          overlapKernelSquare s (fun u => |k u|)
            (fun x => criticalCorr 2 ![0, x]) ≤
              ∫ σ, (radial_latticeOverlap r ψ.1 σ
                - fieldEval (pairPoly (fun j => -|a j|) F G) (blockPair r σ)) ^ 2
                ∂pairState := by
  classical
  choose ψ hψ using overlap_exists_majorant
  choose B hB0 hB using overlap_support_radius
  set B' : ℝ := B φ + B (ψ φ) + ∑ i, (B (f i) + B (g i) + B (ψ (f i)) + B (ψ (g i))) with hB'
  have hsum0 : ∀ i ∈ Finset.univ, 0 ≤ B (f i) + B (g i) + B (ψ (f i)) + B (ψ (g i)) := fun i _ => by
    linarith [hB0 (f i), hB0 (g i), hB0 (ψ (f i)), hB0 (ψ (g i))]
  have hsum := Finset.sum_nonneg hsum0
  have hle : ∀ i, B (f i) + B (g i) + B (ψ (f i)) + B (ψ (g i)) ≤ B' := fun i => by
    have := Finset.single_le_sum hsum0 (Finset.mem_univ i)
    linarith [hB0 φ, hB0 (ψ φ)]
  have hB'0 : 0 ≤ B' := by linarith [hB0 φ, hB0 (ψ φ)]
  refine ⟨ψ φ, fun i => ψ (f i), fun i => ψ (g i), 2 * (B' + 1), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hr0 : 0 < r := by linarith
  set T : Finset Site := closedCube 0 ⌈B' * r⌉₊ with hT
  have hmem : ∀ h : OffTest, B h ≤ B' → testSites h.1 r ⊆ T := fun h hh z hz => by
    rw [hT, mem_closedCube, dist_zero_right]
    exact (hB h r hr0 z hz).trans ((mul_le_mul_of_nonneg_right hh hr0.le).trans (Nat.le_ceil _))
  have hmemf : ∀ i, testSites (f i).1 r ⊆ T := fun i =>
    hmem _ (by linarith [hle i, hB0 (f i), hB0 (g i), hB0 (ψ (f i)), hB0 (ψ (g i))])
  have hmemg : ∀ i, testSites (g i).1 r ⊆ T := fun i =>
    hmem _ (by linarith [hle i, hB0 (f i), hB0 (g i), hB0 (ψ (f i)), hB0 (ψ (g i))])
  have hmemF : ∀ i, testSites (ψ (f i)).1 r ⊆ T := fun i =>
    hmem _ (by linarith [hle i, hB0 (f i), hB0 (g i), hB0 (ψ (f i)), hB0 (ψ (g i))])
  have hmemG : ∀ i, testSites (ψ (g i)).1 r ⊆ T := fun i =>
    hmem _ (by linarith [hle i, hB0 (f i), hB0 (g i), hB0 (ψ (f i)), hB0 (ψ (g i))])
  have hmemφ : testSites φ.1 r ⊆ T := hmem _ (by linarith [hB0 (ψ φ)])
  have hmemψ : testSites (ψ φ).1 r ⊆ T := hmem _ (by linarith [hB0 φ])
  have hnorm : ∀ z ∈ T, ‖z‖ ≤ (B' + 1) * r := fun z hz => by
    rw [hT, mem_closedCube, dist_zero_right] at hz
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ B' * r)).le
    linarith
  have hcrit : (pairState : Measure (Fin 2 → Site → Bool)) = pairLaw criticalCoupling := rfl
  refine ⟨T ×ˢ T, overlapCoeff r φ.1 a f g, fun u hu v hv => ?_, fun β hβ hβc => ⟨fun x => ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp hu
    obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
    constructor
    · linarith [norm_sub_le v.1 u.1, hnorm _ hu1, hnorm _ hv1]
    · linarith [norm_sub_le v.2 u.2, hnorm _ hu2, hnorm _ hv2]
  · exact gap_thermalPair_nonneg hβ x
  · have h7 := couplingMean_prod_mono (unit71_isCoupling hβ) (unit71_isCoupling criticalCoupling_nonneg)
      (gap_coupling_mono hβc) ![0, x]
    rwa [couplingMean_coupling_prod hβ, couplingMean_coupling_prod criticalCoupling_nonneg] at h7
  · exact overlap_second_moment hβ hr φ a f g hmemφ hmemf hmemg
  · rw [hcrit]
    exact overlap_second_moment criticalCoupling_nonneg hr φ a f g hmemφ hmemf hmemg
  · rw [hcrit, overlap_second_moment criticalCoupling_nonneg hr (ψ φ) (fun j => -|a j|) (fun i => ψ (f i))
      (fun i => ψ (g i)) hmemψ hmemF hmemG]
    have hs := (criticalScale_pos hr).le
    have hk : ∀ p : Site × Site, |overlapCoeff r φ.1 a f g p|
        ≤ overlapCoeff r (ψ φ).1 (fun j => -|a j|) (fun i => ψ (f i)) (fun i => ψ (g i)) p := fun p => by
      rw [overlapCoeff, overlapCoeff]
      refine (abs_sub _ _).trans ?_
      rw [sub_eq_add_neg]
      refine add_le_add ?_ ?_
      · split_ifs
        · rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hψ φ _) (by positivity)
        · rw [abs_zero]
      · rw [← Finset.sum_neg_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [neg_mul, neg_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hs)]
        have h1 := hψ (f i) (scaled r p.1)
        have h2 := hψ (g i) (scaled r p.2)
        have h3 := (abs_nonneg _).trans h1
        have h4 := (abs_nonneg _).trans h2
        gcongr
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    have h1 := gap_thermalPair_nonneg criticalCoupling_nonneg (v.1 - u.1)
    have h2 := gap_thermalPair_nonneg criticalCoupling_nonneg (v.2 - u.2)
    have h3 := (abs_nonneg _).trans (hk u)
    change _ * (thermalPair criticalCoupling (v.1 - u.1) * thermalPair criticalCoupling (v.2 - u.2)) ≤ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hk u) (hk v) (abs_nonneg _) h3) (mul_nonneg h1 h2)

/-- The model-specific finite-kernel reduction.

The same kernel represents the second moment at every subcritical coupling and at the critical
coupling. Its displacements are controlled by a fixed multiple of the radius, and its critical
quadratic expression with absolute coefficients is eventually bounded.
-/
private theorem overlapError_kernel_control
    (hin : ThermalInputs Δ E)
    (φ : OffTest) {N : ℕ} (a : Fin N → ℝ) (f g : Fin N → OffTest) :
    ∃ K C : ℝ, 0 ≤ C ∧
      ∀ᶠ r : ℝ in atTop,
        ∃ (s : Finset (Site × Site)) (k : Site × Site → ℝ),
          (∀ u ∈ s, ∀ v ∈ s,
            ‖v.1 - u.1‖ ≤ K * r ∧ ‖v.2 - u.2‖ ≤ K * r) ∧
          (∀ β : ℝ, 0 ≤ β → β ≤ criticalCoupling →
            (∀ x : Site, 0 ≤ thermalPair β x ∧
              thermalPair β x ≤ criticalCorr 2 ![0, x]) ∧
            (∫ σ, (radial_latticeOverlap r φ.1 σ
              - fieldEval (pairPoly a f g) (blockPair r σ)) ^ 2 ∂pairLaw β) =
              overlapKernelSquare s k (thermalPair β)) ∧
          ((∫ σ, (radial_latticeOverlap r φ.1 σ
              - fieldEval (pairPoly a f g) (blockPair r σ)) ^ 2 ∂pairState) =
            overlapKernelSquare s k (fun x => criticalCorr 2 ![0, x])) ∧
          overlapKernelSquare s (fun u => |k u|)
            (fun x => criticalCorr 2 ![0, x]) ≤ C := by
  obtain ⟨ψ, F, G, K, hdata⟩ := overlapError_kernel_majorant hin φ a f g
  obtain ⟨C, hC, hbound⟩ :=
    overlapError_critical_eventually_bounded hin.critical ψ (fun j => -|a j|) F G
  refine ⟨K, C, hC, ?_⟩
  filter_upwards [hdata, hbound] with r hr hb
  obtain ⟨s, k, hdiam, hthermal, hcritical, hmajor⟩ := hr
  exact ⟨s, k, hdiam, hthermal, hcritical, hmajor.trans hb⟩

/-- Quantitative finite-support comparison. -/
private theorem overlapError_uniform_comparison
    (hin : ThermalInputs Δ E)
    (φ : OffTest) {N : ℕ} (a : Fin N → ℝ) (f g : Fin N → OffTest) :
    ∃ K C : ℝ, 0 ≤ C ∧
      ∀ᶠ r : ℝ in atTop, ∀ β ε : ℝ,
        0 ≤ β → β ≤ criticalCoupling → 0 ≤ ε →
        (∀ x : Site, ‖x‖ ≤ K * r →
          criticalCorr 2 ![0, x] - thermalPair β x ≤
            ε * criticalCorr 2 ![0, x]) →
        |(∫ σ, (radial_latticeOverlap r φ.1 σ
            - fieldEval (pairPoly a f g) (blockPair r σ)) ^ 2 ∂pairLaw β)
          - ∫ σ, (radial_latticeOverlap r φ.1 σ
            - fieldEval (pairPoly a f g) (blockPair r σ)) ^ 2 ∂pairState| ≤
          ε * C := by
  obtain ⟨K, C, hC, hdata⟩ := overlapError_kernel_control hin φ a f g
  refine ⟨K, 2 * C, mul_nonneg (by norm_num) hC, ?_⟩
  filter_upwards [hdata] with r hr
  obtain ⟨s, k, hdiam, hthermal, hcritical, hbound⟩ := hr
  intro β ε hβ hβc hε hdrop
  obtain ⟨horder, hmean⟩ := hthermal β hβ hβc
  rw [hmean, hcritical]
  calc
    |overlapKernelSquare s k (thermalPair β) -
        overlapKernelSquare s k (fun x => criticalCorr 2 ![0, x])| ≤
        2 * ε * overlapKernelSquare s (fun u => |k u|)
          (fun x => criticalCorr 2 ![0, x]) :=
      overlap_kernel_comparison s k (thermalPair β)
        (fun x => criticalCorr 2 ![0, x])
        (fun x => (horder x).1) (fun x => (horder x).2) hdiam hdrop
    _ ≤ 2 * ε * C :=
      mul_le_mul_of_nonneg_left hbound (mul_nonneg (by norm_num) hε)
    _ = ε * (2 * C) := by ring

/-- The remaining comparison with the critical state; this does not involve a choice of pair
constant or a computation of the limiting mean square. -/
private theorem cold_overlapError_comparison
    (hin : ThermalInputs Δ E)
    (φ : OffTest) {N : ℕ} (a : Fin N → ℝ) (f g : Fin N → OffTest)
    {ι : Type} {l : Filter ι} {β R : ι → ℝ}
    (h : ColdFamily l β R) :
    Tendsto (fun i =>
      (∫ σ, (radial_latticeOverlap (R i) φ.1 σ
        - fieldEval (pairPoly a f g) (blockPair (R i) σ)) ^ 2 ∂pairLaw (β i))
      - ∫ σ, (radial_latticeOverlap (R i) φ.1 σ
        - fieldEval (pairPoly a f g) (blockPair (R i) σ)) ^ 2 ∂pairState)
      l (𝓝 (0 : ℝ)) := by
  obtain ⟨K, C, hC, hbound⟩ := overlapError_uniform_comparison hin φ a f g
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let η : ℝ := ε / (C + 1)
  have hC1 : 0 < C + 1 := by linarith
  have hη : 0 < η := div_pos hε hC1
  have hηC : η * (C + 1) = ε := by
    dsimp [η]
    exact div_mul_cancel₀ ε (ne_of_gt hC1)
  have hsmall : η * C < ε := by
    nlinarith
  filter_upwards [h.scale.eventually hbound, h.nonneg, h.le,
    cold_overlap_pair_drop hin h hη K] with i hi hβ hβc hdrop
  have hle := hi (β i) η hβ hβc hη.le hdrop
  have hlt := hle.trans_lt hsmall
  simpa only [Real.dist_eq, sub_zero] using hlt

/-- The distance between a lattice overlap and a sum of products of smears of the two copies. -/
theorem ColdFamily.tendsto_overlapError (hin : ThermalInputs Δ E) {c : ℝ} (hc : IsPairConstant Δ c)
    (φ : OffTest) {N : ℕ} (a : Fin N → ℝ) (f g : Fin N → OffTest) {ι : Type} {l : Filter ι} {β R : ι → ℝ}
    (h : ColdFamily l β R) :
    Tendsto (fun i => ∫ σ, (radial_latticeOverlap (R i) φ.1 σ
      - fieldEval (pairPoly a f g) (blockPair (R i) σ)) ^ 2 ∂pairLaw (β i)) l
      (𝓝 (overlapError Δ c φ.1 a f g)) := by
  have hcritical :
      Tendsto (fun i => ∫ σ, (radial_latticeOverlap (R i) φ.1 σ
        - fieldEval (pairPoly a f g) (blockPair (R i) σ)) ^ 2 ∂pairState) l
        (𝓝 (overlapError Δ c φ.1 a f g)) :=
    (IsingMag.tendsto_overlapError hin.critical hc φ a f g).comp h.scale
  have hcomparison := cold_overlapError_comparison hin φ a f g h
  simpa only [zero_add, sub_add_cancel] using hcomparison.add hcritical

end IsingMag
