-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Scalar.SeparatedCumulant
public import IsingMag.Scalar.TensorTotal

/-!
# The kernels of the lattice cumulants

`bondKernel` is the cumulant of spins and bonds at the lattice points next to given points, in critical units.  Its
integrals against functions of the lattice points are weighted sums of cumulants.

* `cell_pair`: integrals of functions of the lattice points.
* `BondRule.exists_kernel_star`: the integrals of the absolute value over balls are bounded, and small near
  coinciding points.
* `integral_tensor_kernel`: the integral against a product of tests is an average of cumulants of smears.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace ENNReal

namespace IsingMag

variable {Δ E b c C : ℝ} {φ : CTest} {Dn : ℝ → ℝ} {p k : ℕ}

/-! ### Integrals of functions of the lattice points -/

theorem volume_latticeTuple {r : ℝ} (hr : 0 < r) (n : ℕ) (X : Fin n → Site) :
    volume ((latticeTuple r : (Fin n → Space) → Fin n → Site) ⁻¹' {X}) = ENNReal.ofReal (r ^ (3 * n))⁻¹ := by
  have hset : (latticeTuple r : (Fin n → Space) → Fin n → Site) ⁻¹' {X} = univ.pi fun i => latticePoint r ⁻¹' {X i} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_univ_pi, funext_iff (f := latticeTuple r x), latticeTuple]
  rw [hset, volume_pi_pi]
  simp only [volume_latticePoint hr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity), inv_pow, ← pow_mul]

theorem cell_pair {r : ℝ} (hr : 0 < r) {S₁ : Finset (Fin p → Site)} {S₂ : Finset (Fin k → Site)}
    {W : (Fin p → Site) → (Fin k → Site) → ℝ} (hW : ∀ X Z, ¬(X ∈ S₁ ∧ Z ∈ S₂) → W X Z = 0) :
    Integrable (fun z : Slots p k => W (latticeTuple r z.1) (latticeTuple r z.2)) ∧
      ∫ z : Slots p k, W (latticeTuple r z.1) (latticeTuple r z.2)
        = (r ^ (3 * p))⁻¹ * (r ^ (3 * k))⁻¹ * ∑ X ∈ S₁, ∑ Z ∈ S₂, W X Z := by
  classical
  let cell : (Fin p → Site) × (Fin k → Site) → Set (Slots p k) := fun q =>
    ((latticeTuple r : (Fin p → Space) → Fin p → Site) ⁻¹' {q.1}) ×ˢ ((latticeTuple r : (Fin k → Space) → Fin k → Site) ⁻¹' {q.2})
  have hmeas : ∀ q, MeasurableSet (cell q) := fun q =>
    ((measurable_latticeTuple r p) (measurableSet_singleton _)).prod ((measurable_latticeTuple r k) (measurableSet_singleton _))
  have hvol : ∀ q, volume (cell q) = ENNReal.ofReal ((r ^ (3 * p))⁻¹ * (r ^ (3 * k))⁻¹) := fun q => by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_latticeTuple hr, volume_latticeTuple hr,
      ← ENNReal.ofReal_mul (by positivity)]
  have hsum : (fun z : Slots p k => W (latticeTuple r z.1) (latticeTuple r z.2))
      = fun z => ∑ q ∈ S₁ ×ˢ S₂, (cell q).indicator (fun _ => W q.1 q.2) z := by
    funext z
    have h1 : ∀ q ∈ S₁ ×ˢ S₂, q ≠ (latticeTuple r z.1, latticeTuple r z.2) →
        (cell q).indicator (fun _ => W q.1 q.2) z = 0 := fun q _ hq => by
      refine indicator_of_notMem (fun hz => hq ?_) _
      exact Prod.ext hz.1.symm hz.2.symm
    by_cases h2 : (latticeTuple r z.1, latticeTuple r z.2) ∈ S₁ ×ˢ S₂
    · rw [Finset.sum_eq_single_of_mem _ h2 h1, indicator_of_mem]
      exact ⟨rfl, rfl⟩
    · rw [Finset.sum_eq_zero fun q hq => h1 q hq fun h3 => h2 (h3 ▸ hq)]
      exact hW _ _ fun h3 => h2 (Finset.mem_product.mpr h3)
  have hint : ∀ q ∈ S₁ ×ˢ S₂, Integrable ((cell q).indicator fun _ => W q.1 q.2) := fun q _ =>
    (integrable_indicator_iff (hmeas q)).mpr (integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top))
  rw [hsum]
  refine ⟨integrable_finset_sum _ hint, ?_⟩
  rw [integral_finset_sum _ hint, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [integral_indicator_const _ (hmeas _), Measure.real, hvol, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-! ### The kernel -/

/-- The cumulant of the spins and bonds next to the points `z`, with directions `i.2`, at the scale `i.1`. -/
noncomputable def bondKernel (Dn : ℝ → ℝ) (i : ℝ × (Fin k → Fin 3)) (z : Slots p k) : ℝ :=
  pointCumulant Dn i.1 (latticeTuple i.1 z.1) fun j => (latticeTuple i.1 z.2 j, i.2 j)

theorem measurable_latticePair (r : ℝ) :
    Measurable fun z : Slots p k => (latticeTuple r z.1, latticeTuple r z.2) :=
  ((measurable_latticeTuple r p).comp measurable_fst).prodMk ((measurable_latticeTuple r k).comp measurable_snd)

theorem measurable_bondKernel (Dn : ℝ → ℝ) (i : ℝ × (Fin k → Fin 3)) :
    Measurable (bondKernel Dn i : Slots p k → ℝ) := by
  generalize hf : (fun q : (Fin p → Site) × (Fin k → Site) => pointCumulant Dn i.1 q.1 fun j => (q.2 j, i.2 j)) = f
  have h1 : Measurable f := Measurable.of_discrete
  have h2 : (bondKernel Dn i : Slots p k → ℝ) = f ∘ fun z => (latticeTuple i.1 z.1, latticeTuple i.1 z.2) := by
    funext z
    rw [← hf, Function.comp_apply, bondKernel]
  rw [h2]
  exact h1.comp (measurable_latticePair i.1)

/-- The closed ball of radius `L` in all slots. -/
def ballSlots (p k : ℕ) (L : ℝ) : Set (Slots p k) := {z | (∀ i, ‖z.1 i‖ ≤ L) ∧ ∀ j, ‖z.2 j‖ ≤ L}

theorem ballSlots_eq (L : ℝ) :
    ballSlots p k L = (univ.pi fun _ => Metric.closedBall 0 L) ×ˢ (univ.pi fun _ => Metric.closedBall 0 L) := by
  ext z
  simp [ballSlots]

theorem isCompact_ballSlots (L : ℝ) : IsCompact (ballSlots p k L) := by
  rw [ballSlots_eq]
  exact (isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod (isCompact_univ_pi fun _ => isCompact_closedBall _ _)

/-- The slots are at mutual distances more than `η`. -/
def apartSlots (p k : ℕ) (η : ℝ) : Set (Slots p k) :=
  {z | (∀ i j, i ≠ j → η < ‖z.1 i - z.1 j‖) ∧ (∀ i j, η < ‖z.1 i - z.2 j‖) ∧ ∀ i j, i ≠ j → η < ‖z.2 i - z.2 j‖}

theorem norm_lattice_le {r L : ℝ} (hr : 1 ≤ r) {x : Space} (hx : ‖x‖ ≤ L) : ‖scaled r (latticePoint r x)‖ ≤ L + 2 := by
  have h1 := latticePoint_near (by linarith : 0 < r) x
  have h2 : 2 / r ≤ 2 := div_le_self (by norm_num) hr
  have h3 := norm_le_insert' (scaled r (latticePoint r x)) x
  linarith

theorem norm_lattice_sub {r : ℝ} (hr : 0 < r) (x x' : Space) :
    |‖scaled r (latticePoint r x) - scaled r (latticePoint r x')‖ - ‖x - x'‖| ≤ 4 / r := by
  have h1 := latticePoint_near hr x
  have h2 := latticePoint_near hr x'
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have h3 : scaled r (latticePoint r x) - scaled r (latticePoint r x') - (x - x')
      = (scaled r (latticePoint r x) - x) - (scaled r (latticePoint r x') - x') := by abel
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  have h4 : 4 / r = 2 / r + 2 / r := by ring
  linarith

theorem farSlots_of_apart {r η : ℝ} (hr : 0 < r) (hη : 8 / r ≤ η) {z : Slots p k} (hz : z ∈ apartSlots p k η)
    (d : Fin k → Fin 3) : FarSlots (η / 2) r (latticeTuple r z.1) fun j => (latticeTuple r z.2 j, d j) := by
  have key : ∀ x x' : Space, η < ‖x - x'‖ → η / 2 ≤ ‖scaled r (latticePoint r x) - scaled r (latticePoint r x')‖ := by
    intro x x' h
    have h1 := (abs_le.mp (norm_lattice_sub hr x x')).1
    have h2 : 8 / r = 2 * (4 / r) := by ring
    linarith
  exact ⟨fun i j hij => key _ _ (hz.1 i j hij), fun i j => key _ _ (hz.2.1 i j), fun i j hij => key _ _ (hz.2.2 i j hij)⟩

theorem closeSlots_of_not_apart {r η : ℝ} (hr : 0 < r) (hη : 4 / r ≤ η) {z : Slots p k} (hz : z ∉ apartSlots p k η)
    (d : Fin k → Fin 3) : CloseSlots ⌈2 * η * r⌉₊ (latticeTuple r z.1) fun j => (latticeTuple r z.2 j, d j) := by
  have key : ∀ x x' : Space, ¬η < ‖x - x'‖ → dist (latticePoint r x) (latticePoint r x') ≤ (⌈2 * η * r⌉₊ : ℝ) := by
    intro x x' h
    have h1 := (abs_le.mp (norm_lattice_sub hr x x')).2
    have h2 := dist_le_norm_scaled (latticePoint r x') (latticePoint r x)
    rw [norm_scaled_one_sub hr] at h2
    have h3 : r * ‖scaled r (latticePoint r x) - scaled r (latticePoint r x')‖ ≤ 2 * η * r := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [not_lt.mp h]) hr.le
    exact h2.trans (h3.trans (Nat.le_ceil _))
  have hz' : (∃ i j, i ≠ j ∧ ¬η < ‖z.1 i - z.1 j‖) ∨ (∃ i j, ¬η < ‖z.1 i - z.2 j‖) ∨
      ∃ i j, i ≠ j ∧ ¬η < ‖z.2 i - z.2 j‖ := by
    by_contra hcon
    push_neg at hcon
    exact hz ⟨hcon.1, hcon.2.1, hcon.2.2⟩
  rcases hz' with ⟨i, j, hij, h1⟩ | ⟨i, j, h1⟩ | ⟨i, j, hij, h1⟩
  · exact ⟨.inl i, .inl j, fun h2 => hij (Sum.inl_injective h2), _, Finset.mem_singleton_self _, _,
      Finset.mem_singleton_self _, key _ _ h1⟩
  · exact ⟨.inl i, .inr j, Sum.inl_ne_inr, _, Finset.mem_singleton_self _, _, Finset.mem_insert_self _ _, key _ _ h1⟩
  · exact ⟨.inr i, .inr j, fun h2 => hij (Sum.inr_injective h2), _, Finset.mem_insert_self _ _, _,
      Finset.mem_insert_self _ _, key _ _ h1⟩

/-! ### Bounds on the integrals -/

/-- The sum over the bonds with given directions is at most the sum over all bonds. -/
theorem sum_directions_le (S : Finset Site) (d : Fin k → Fin 3) {F : (Fin k → Site × Fin 3) → ℝ} (hF : ∀ e, 0 ≤ F e) :
    ∑ Z ∈ tuples k S, F (fun j => (Z j, d j)) ≤ ∑ e ∈ tuples k (S ×ˢ (Finset.univ : Finset (Fin 3))), F e := by
  rw [sum_bond_tuples]
  exact Finset.sum_le_sum fun Z _ => Finset.single_le_sum (f := fun d' : Fin k → Fin 3 => F fun j => (Z j, d' j))
    (fun d' _ => hF _) (Finset.mem_univ d)

open scoped Classical in
/-- A part of the integral of the absolute value of the kernel, as a sum. -/
theorem kernel_part_le {r L : ℝ} (hr : 1 ≤ r) (hD : 0 < Dn r) (d : Fin k → Fin 3) {T : Set (Slots p k)}
    (hT : MeasurableSet T) (hTL : T ⊆ ballSlots p k L) {P : (Fin p → Site) → (Fin k → Site × Fin 3) → Prop}
    (hP : ∀ z ∈ T, P (latticeTuple r z.1) fun j => (latticeTuple r z.2 j, d j)) :
    IntegrableOn (bondKernel Dn (r, d)) T ∧ ∫ z in T, |bondKernel Dn (r, d) z|
      ≤ (bondUnit Dn r)⁻¹ ^ k * ((criticalScale r)⁻¹ ^ p * ∑ X ∈ tuples p (smearBox (L + 2) r),
        ∑ e ∈ tuples k (bondBox (L + 2) r), if P X e then |bondCumulant (coupling criticalCoupling) X e| else 0) := by
  have hr0 : 0 < r := by linarith
  have hs := criticalScale_pos hr
  set W : (Fin p → Site) → (Fin k → Site) → ℝ := fun X Z =>
    if (X ∈ tuples p (smearBox (L + 2) r) ∧ Z ∈ tuples k (smearBox (L + 2) r)) ∧ P X fun j => (Z j, d j) then
      |pointCumulant Dn r X fun j => (Z j, d j)| else 0 with hW
  have hW0 : ∀ X Z, 0 ≤ W X Z := fun X Z => by
    simp only [hW]
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  obtain ⟨h1, h2⟩ := cell_pair hr0 (S₁ := tuples p (smearBox (L + 2) r)) (S₂ := tuples k (smearBox (L + 2) r)) (W := W)
    fun X Z h => if_neg fun h' => h h'.1
  have h3 : ∀ z ∈ T, |bondKernel Dn (r, d) z| = W (latticeTuple r z.1) (latticeTuple r z.2) := fun z hz => by
    have hzL := hTL hz
    simp only [hW]
    rw [if_pos]
    · rfl
    · exact ⟨⟨Fintype.mem_piFinset.mpr fun i => mem_smearBox hr0 (norm_lattice_le hr (hzL.1 i)),
        Fintype.mem_piFinset.mpr fun j => mem_smearBox hr0 (norm_lattice_le hr (hzL.2 j))⟩, hP z hz⟩
  have hia : IntegrableOn (fun z => |bondKernel Dn (r, d) z|) T :=
    (h1.integrableOn (s := T)).congr_fun (fun z hz => (h3 z hz).symm) hT
  refine ⟨(integrable_norm_iff (measurable_bondKernel Dn (r, d)).aestronglyMeasurable).mp hia, ?_⟩
  rw [setIntegral_congr_fun hT h3]
  refine (setIntegral_le_integral h1 (Eventually.of_forall fun z => hW0 _ _)).trans ?_
  rw [h2]
  have h4 : ∀ X, ∑ Z ∈ tuples k (smearBox (L + 2) r), W X Z ≤ (r ^ 3 / criticalScale r) ^ p * (Dn r)⁻¹ ^ k
      * ∑ e ∈ tuples k (bondBox (L + 2) r), if P X e then |bondCumulant (coupling criticalCoupling) X e| else 0 := by
    intro X
    rw [Finset.mul_sum, bondBox]
    refine le_trans (Finset.sum_le_sum fun Z _ => ?_) (sum_directions_le (smearBox (L + 2) r) d
      (F := fun e => (r ^ 3 / criticalScale r) ^ p * (Dn r)⁻¹ ^ k *
        if P X e then |bondCumulant (coupling criticalCoupling) X e| else 0) fun e => ?_)
    · simp only [hW]
      split_ifs with h5 h6 h6
      · rw [pointCumulant, abs_mul, abs_of_pos (by positivity)]
      · exact absurd h5.2 h6
      · positivity
      · simp
    · split_ifs <;> positivity
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun X _ => h4 X) (by positivity)).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, bondUnit]
  have h7 : (r ^ (3 * p))⁻¹ * (r ^ (3 * k))⁻¹ * ((r ^ 3 / criticalScale r) ^ p * (Dn r)⁻¹ ^ k)
      = (r ^ 3 * Dn r)⁻¹ ^ k * (criticalScale r)⁻¹ ^ p := by
    rw [pow_mul, pow_mul, div_pow, inv_pow, inv_pow, inv_pow, mul_pow]
    field_simp
  rw [← mul_assoc, h7, mul_assoc]

/-- **The integrals of the absolute value of the kernel.** -/
theorem BondRule.exists_kernel_star (h : BondRule b φ Dn c C) (hin : ThermalInputs Δ E) (p k : ℕ) (L : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ i : ℝ × (Fin k → Fin 3) in atTop ×ˢ ⊤, IntegrableOn (bondKernel Dn i) (ballSlots p k L) ∧
      ∫ z in ballSlots p k L, |bondKernel Dn i z| ≤ A ∧ ∀ η : ℝ, 0 < η → 4 / i.1 ≤ η →
        ∀ T : Set (Slots p k), MeasurableSet T → T ⊆ ballSlots p k L → (∀ z ∈ T, z ∉ apartSlots p k η) →
          ∫ z in T, |bondKernel Dn i z| ≤ A * η ^ (1 / 10 : ℝ) := by
  classical
  obtain ⟨A, hA1, hA⟩ := h.exists_star_transfer hin p (L + 2) (L + 2) (S := 0) le_rfl
  refine ⟨A ^ (k + 1) * k.factorial, by positivity, ?_⟩
  refine tendsto_prod_top (f := fun i : ℝ × (Fin k → Fin 3) => i) (m := 𝓟 {i | _}) ?_ (mem_principal_self _)
  intro d
  refine tendsto_principal.mpr ?_
  filter_upwards [hA, h.pos, eventually_ge_atTop 1] with r h1 h2 hr
  have hr0 : 0 < r := by linarith
  obtain ⟨hU, h3⟩ := h1
  obtain ⟨h4, h5⟩ := h3 (coupling criticalCoupling) (by rw [zero_div]; exact isCoupling_critical le_rfl) k
  have hcancel : ∀ u : ℝ, (bondUnit Dn r)⁻¹ ^ k * (A ^ (k + 1) * k.factorial * bondUnit Dn r ^ k * u)
      = A ^ (k + 1) * k.factorial * u := fun u => by
    rw [inv_pow]
    field_simp
  have hUk : 0 ≤ (bondUnit Dn r)⁻¹ ^ k := by positivity
  have h6 := kernel_part_le (Dn := Dn) hr h2 d (isCompact_ballSlots (p := p) (k := k) L).measurableSet Subset.rfl
    (P := fun _ _ => True) fun _ _ => trivial
  simp only [if_true] at h6
  refine ⟨h6.1, h6.2.trans ?_, fun η hη hrη T hT hTL hclose => ?_⟩
  · refine (mul_le_mul_of_nonneg_left h4 hUk).trans (le_of_eq ?_)
    have h7 := hcancel 1
    rwa [mul_one, mul_one] at h7
  · have h7 := kernel_part_le (Dn := Dn) hr h2 d hT hTL (P := CloseSlots ⌈2 * η * r⌉₊) fun z hz =>
      closeSlots_of_not_apart hr0 hrη (hclose z hz) d
    have h8 : 1 ≤ η * r := by
      rw [div_le_iff₀ hr0] at hrη
      linarith
    refine h7.2.trans ((mul_le_mul_of_nonneg_left (h5 η hη h8) hUk).trans (le_of_eq (hcancel _)))

/-! ### Products of tests -/

/-- The lattice points next to the points of `z`, seen at the scale `r`. -/
noncomputable def stepSlots (r : ℝ) (z : Slots p k) : Slots p k := (stepTuple r z.1, stepTuple r z.2)

theorem measurable_stepSlots (r : ℝ) : Measurable (stepSlots r : Slots p k → Slots p k) :=
  ((measurable_stepTuple r).comp measurable_fst).prodMk ((measurable_stepTuple r).comp measurable_snd)

theorem tendsto_stepSlots (z : Slots p k) : Tendsto (fun r => stepSlots r z) atTop (𝓝 z) :=
  (tendsto_stepTuple z.1).prodMk_nhds (tendsto_stepTuple z.2)

theorem dist_stepSlots_le {r : ℝ} (hr : 0 < r) (z : Slots p k) : dist (stepSlots r z) z ≤ 2 / r := by
  rw [Prod.dist_eq]
  exact max_le (dist_stepTuple_le hr z.1) (dist_stepTuple_le hr z.2)

/-- The product of the smears of `p` tests. -/
noncomputable def testsPoly (g : Fin p → CTest) : TestPoly := ∏ i, MvPolynomial.X (g i)

theorem polyAt_testsPoly (r : ℝ) (g : Fin p → CTest) :
    polyAt r 0 (testsPoly g) = fun σ => ∏ i, smearAt r 0 (g i).1 σ := by
  funext σ
  rw [polyAt, testsPoly, map_prod]
  exact Finset.prod_congr rfl fun i _ => MvPolynomial.eval_X _

theorem polyField_testsPoly (g : Fin p → CTest) (ω : TemperedField) : polyField (testsPoly g) ω = ∏ i, ω (g i).1 := by
  rw [polyField, testsPoly, map_prod]
  exact Finset.prod_congr rfl fun i _ => MvPolynomial.eval_X _

/-- **The integral of the kernel against a product of tests** is an average over the bonds. -/
theorem integral_tensor_kernel {r : ℝ} (hr : 1 ≤ r) (d : Fin k → Fin 3) (g : Fin p → CTest)
    {w : (Fin k → Space) → ℝ} (hw : HasCompactSupport w) :
    ∫ z : Slots p k, tensorFun g w (stepSlots r z) * bondKernel Dn (r, d) z
      = ∫ y : Fin k → Space, w (stepTuple r y) * unitCumulant Dn r (testsPoly g) fun j => (latticeTuple r y j, d j) := by
  have hr0 : 0 < r := by linarith
  have hs := criticalScale_pos hr
  obtain ⟨L, N, -, hL, -⟩ := exists_common_bounds g
  obtain ⟨L', hL'⟩ := hw.isCompact.isBounded.exists_norm_le
  have hw0 : ∀ Z : Fin k → Site, Z ∉ tuples k (smearBox L' r) → w (fun j => scaled r (Z j)) = 0 := fun Z hZ => by
    refine image_eq_zero_of_notMem_tsupport fun hmem => hZ (Fintype.mem_piFinset.mpr fun j => mem_smearBox hr0 ?_)
    exact (norm_le_pi_norm (fun j => scaled r (Z j)) j).trans (hL' _ hmem)
  have hg0 : ∀ X : Fin p → Site, X ∉ tuples p (smearBox L r) → ∏ i, (g i).1 (scaled r (X i)) = 0 := fun X hX => by
    have h1 : ¬∀ i, X i ∈ smearBox L r := fun h => hX (Fintype.mem_piFinset.mpr h)
    push_neg at h1
    obtain ⟨i, hi⟩ := h1
    refine Finset.prod_eq_zero (Finset.mem_univ i) (hL i _ ?_)
    by_contra hlt
    exact hi (mem_smearBox hr0 (not_lt.mp hlt))
  have h1 := (cell_pair hr0 (S₁ := tuples p (smearBox L r)) (S₂ := tuples k (smearBox L' r))
    (W := fun X Z => (∏ i, (g i).1 (scaled r (X i))) * w (fun j => scaled r (Z j))
      * pointCumulant Dn r X fun j => (Z j, d j)) fun X Z hXZ => by
        rcases not_and_or.mp hXZ with h2 | h2
        · rw [hg0 X h2, zero_mul, zero_mul]
        · rw [hw0 Z h2, mul_zero, zero_mul]).2
  refine Eq.trans h1 ?_
  have hout : ∀ Z ∉ tuples k (smearBox L' r), (w (fun j => scaled r (Z j))
      * unitCumulant Dn r (testsPoly g) fun j => (Z j, d j)) = 0 := fun Z hZ => by rw [hw0 Z hZ, zero_mul]
  have h3 := cell_integral k r hr (fun Z => w (fun j => scaled r (Z j))
      * unitCumulant Dn r (testsPoly g) fun j => (Z j, d j)) (summable_of_ne_finset_zero hout)
  refine Eq.trans ?_ h3.symm
  rw [tsum_eq_sum hout, div_eq_inv_mul, mul_comm (r ^ (3 * p))⁻¹, mul_assoc]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  have h4 : unitCumulant Dn r (testsPoly g) (fun j => (Z j, d j)) = (criticalScale r)⁻¹ ^ p *
      (∑ X ∈ tuples p (smearBox L r), (∏ i, (g i).1 (scaled r (X i)))
        * bondCumulant (coupling criticalCoupling) X fun j => (Z j, d j)) / Dn r ^ k := by
    rw [unitCumulant, polyAt_testsPoly, jointCumulant_smears _ hr0 g hL]
  rw [h4, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [pointCumulant, pow_mul, div_pow, inv_pow, inv_pow]
  field_simp

end IsingMag
