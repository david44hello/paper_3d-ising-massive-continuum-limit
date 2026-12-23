-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.MixingLattice
public import IsingMag.Radial.MixingCopies
public import IsingMag.Radial.MixingMeans

/-!
# Mixing for polynomials in the critical field

Polynomials in smeared spins of independent copies of the critical field with tests in two regions
are independent up to a constant factor, which depends only on the ratio of the distance of the regions
and the diameter of the first one, and on the number of copies.

* `region_mixing`: the bound for two regions, the second one may be unbounded.
* `field_mixing`: a ball and the exterior of a larger concentric ball.
* `separated_mixing`: finitely many disjoint closed balls.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ENNReal

namespace IsingMag

variable {Δ : ℝ}

/-! ### The spins that a polynomial depends on -/

/-- The sites whose points at mesh `1 / R` lie in `U`. -/
def sitesIn (R : ℝ) (U : Set Space) : Set Site := {z | scaled R z ∈ U}

open Classical in
/-- The configuration with the spins of `σ` in `B` and plus spins elsewhere. -/
noncomputable def maskSpins (B : Set Site) (σ : Site → Bool) : Site → Bool :=
  fun z => if z ∈ B then σ z else true

theorem maskSpins_of_mem {B : Set Site} {z : Site} (hz : z ∈ B) (σ : Site → Bool) :
    maskSpins B σ z = σ z := by simp only [maskSpins, hz, ite_true]

theorem maskSpins_of_notMem {B : Set Site} {z : Site} (hz : z ∉ B) (σ : Site → Bool) :
    maskSpins B σ z = true := by simp only [maskSpins, hz, ite_false]

/-- The masked configuration depends only on the spins in `B`. -/
theorem measurable_maskSpins (B : Set Site) : Measurable[cylinderEvents B] (maskSpins B) := by
  refine (@measurable_pi_iff _ _ _ (cylinderEvents B) _ _).mpr fun z => ?_
  by_cases hz : z ∈ B
  · simp only [maskSpins_of_mem hz]
    exact measurable_cylinderEvents_iff.mp (@measurable_id _ (cylinderEvents B)) hz
  · simp only [maskSpins_of_notMem hz]
    exact @measurable_const _ _ _ (cylinderEvents B) _

/-- A smear with a test in `U` depends only on the spins at the sites of `U`. -/
theorem blockField_mask {R : ℝ} (hR : 1 ≤ R) {U : Set Space} {f : 𝓢(Space, ℝ)}
    (hf : tsupport (f : Space → ℝ) ⊆ U) (σ : Site → Bool) :
    blockField (criticalScale R) R (maskSpins (sitesIn R U) σ) f
      = blockField (criticalScale R) R σ f := by
  rw [blockField_apply hR, blockField_apply hR, spinSum, spinSum]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ sitesIn R U
  · rw [maskSpins_of_mem hz]
  · have h0 : f (scaled R z) = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hf h)
    simp only [smearCoef, h0, mul_zero, zero_mul]

/-- A polynomial with tests in `U` depends only on the spins at the sites of `U`. -/
theorem fieldEval_mask {n : ℕ} {R : ℝ} (hR : 1 ≤ R) {U : Set Space} {p : FieldPoly (Fin n)}
    (hp : InRegion U p) (σ : Fin n → Site → Bool) :
    fieldEval p (copyFields R fun i => maskSpins (sitesIn R U) (σ i))
      = fieldEval p (copyFields R σ) :=
  MvPolynomial.eval₂Hom_congr' rfl
    (fun _ hx _ => blockField_mask hR (MvPolynomial.mem_supported.mp hp hx) _) rfl

/-! ### Distances of sites and of points -/

/-- The maximum distance of two sites and the Euclidean distance of their points at mesh `1 / R`. -/
theorem dist_scaled_bounds {R : ℝ} (hR : 0 < R) (z w : Site) :
    dist z w ≤ R * dist (scaled R z) (scaled R w) ∧
      R * dist (scaled R z) (scaled R w) ≤ 2 * dist z w := by
  have hcoord : ∀ i, dist (scaled R z i) (scaled R w i) = dist (z i) (w i) / R := fun i => by
    change dist ((z i : ℝ) / R) ((w i : ℝ) / R) = _
    rw [Real.dist_eq, Int.dist_eq, ← sub_div, abs_div, abs_of_pos hR]
  have hd := EuclideanSpace.dist_eq (scaled R z) (scaled R w)
  simp only [hcoord] at hd
  have hd0 : 0 ≤ dist z w := dist_nonneg
  constructor
  · refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
    rw [hd, ← div_le_iff₀' hR]
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => (dist (z j) (w j) / R) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  · rw [hd, ← le_div_iff₀' hR]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc ∑ i, (dist (z i) (w i) / R) ^ 2 ≤ ∑ _i : Fin 3, (dist z w / R) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := dist_le_pi_dist z w i
          gcongr
      _ = 3 * (dist z w / R) ^ 2 := by simp
      _ ≤ (2 * dist z w / R) ^ 2 := by
          rw [mul_div_assoc, mul_pow]
          nlinarith [sq_nonneg (dist z w / R)]

/-! ### Two regions -/

/-- The bound on the lattice, for independent copies. -/
theorem exists_latticeCopies_mixing (hin : CriticalInputs Δ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n : ℕ) (ρ R : ℝ) (U V : Set Space), 1 ≤ R → 1 ≤ R * ρ →
      (∀ x ∈ U, ∀ y ∈ U, dist x y ≤ ρ) → (∀ x ∈ U, ∀ y ∈ V, γ * ρ ≤ dist x y) →
      ∀ F G : FieldPoly (Fin n), InRegion U F → InRegion V G →
        ∫⁻ ω, ‖fieldEval F ω‖ₑ * ‖fieldEval G ω‖ₑ ∂latticeCopies n R
          ≤ ENNReal.ofReal (K ^ n) * ((∫⁻ ω, ‖fieldEval F ω‖ₑ ∂latticeCopies n R)
            * ∫⁻ ω, ‖fieldEval G ω‖ₑ ∂latticeCopies n R) := by
  obtain ⟨K, hK1, hK⟩ := exists_state_mixing criticalCoupling_nonneg (critical_plusMean hin)
    (hin.odds.critical criticalCoupling_nonneg) (by positivity : 0 < γ / 4) one_pos
  refine ⟨K, hK1, fun n ρ R U V hR hRρ hU hUV F G hF hG => ?_⟩
  have hR0 : 0 < R := by linarith
  set L : ℕ := ⌈R * ρ⌉₊ with hLdef
  have hL1 : R * ρ ≤ L := Nat.le_ceil _
  have hL2 : (L : ℝ) ≤ 2 * (R * ρ) :=
    (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have hL : 1 ≤ L := by exact_mod_cast hRρ.trans hL1
  set B := sitesIn R U with hB
  set D := sitesIn R V with hD
  have hBB : ∀ b ∈ B, ∀ b' ∈ B, dist b b' ≤ 1 * (L : ℝ) := fun b hb b' hb' => by
    rw [one_mul]
    exact (dist_scaled_bounds hR0 b b').1.trans
      ((mul_le_mul_of_nonneg_left (hU _ hb _ hb') hR0.le).trans hL1)
  have hBD : ∀ b ∈ B, ∀ d ∈ D, γ / 4 * (L : ℝ) ≤ dist b d := fun b hb d hd => by
    have h1 := (dist_scaled_bounds hR0 b d).2
    have h2 := mul_le_mul_of_nonneg_left (hUV _ hb _ hd) hR0.le
    have h3 := mul_le_mul_of_nonneg_left hL2 (by positivity : 0 ≤ γ / 4)
    nlinarith
  have hmB : Measurable (maskSpins B) := (measurable_maskSpins B).mono cylinderEvents_le_pi le_rfl
  have hmD : Measurable (maskSpins D) := (measurable_maskSpins D).mono cylinderEvents_le_pi le_rfl
  have hmeas : ∀ p : FieldPoly (Fin n), Measurable fun ω => ‖fieldEval p ω‖ₑ := fun p =>
    measurable_enorm.comp (poly_integrable hin n p).1
  rw [lintegral_latticeCopies hR (hmeas F), lintegral_latticeCopies hR (hmeas G),
    lintegral_latticeCopies hR (F := fun ω => ‖fieldEval F ω‖ₑ * ‖fieldEval G ω‖ₑ)
      ((hmeas F).mul (hmeas G)), ENNReal.ofReal_pow (by linarith)]
  have h := lintegral_copies_mul_le (scaleState R 0) hmB hmD (K := ENNReal.ofReal K)
    (fun f g hf hg => hK _ B D L hL hBB hBD (fun σ => f (maskSpins B σ))
      (fun σ => g (maskSpins D σ)) (hf.comp (measurable_maskSpins B))
      (hg.comp (measurable_maskSpins D))) n
    (fun σ => ‖fieldEval F (copyFields R σ)‖ₑ) (fun σ => ‖fieldEval G (copyFields R σ)‖ₑ)
    ((hmeas F).comp (measurable_copyFields hR)) ((hmeas G).comp (measurable_copyFields hR))
  simp only [hB, hD, fieldEval_mask hR hF, fieldEval_mask hR hG] at h
  exact h

/-- **Mixing for two regions.**  Let `U` be a region of diameter at most `ρ` and `V` a region, possibly
unbounded, at distance at least `γ ρ` from `U`.  Then `E|F G| ≤ K ^ n E|F| E|G|` for all polynomials `F`
and `G` in `n` copies of the critical field with tests in `U` and in `V`.  The constant `K` depends only
on `γ`. -/
theorem region_mixing (hin : CriticalInputs Δ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n : ℕ) (ρ : ℝ) (U V : Set Space), 0 < ρ →
      (∀ x ∈ U, ∀ y ∈ U, dist x y ≤ ρ) → (∀ x ∈ U, ∀ y ∈ V, γ * ρ ≤ dist x y) →
      ∀ F G : FieldPoly (Fin n), InRegion U F → InRegion V G →
        absMean (F * G) ≤ K ^ n * (absMean F * absMean G) := by
  obtain ⟨K, hK1, hK⟩ := exists_latticeCopies_mixing hin hγ
  refine ⟨K, hK1, fun n ρ U V hρ hU hUV F G hF hG => ?_⟩
  refine le_of_tendsto_of_tendsto (tendsto_absMean hin (F * G))
    (((tendsto_absMean hin F).mul (tendsto_absMean hin G)).const_mul (K ^ n)) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ρ⁻¹] with R hR hRρ
  have h1 : 1 ≤ R * ρ := by
    have := mul_le_mul_of_nonneg_right hRρ hρ.le
    rwa [inv_mul_cancel₀ hρ.ne'] at this
  have hint : ∀ p : FieldPoly (Fin n), Integrable (fieldEval p) (latticeCopies n R) := fun p =>
    integrable_latticeCopies hR (continuous_fieldEval p) (poly_integrable hin n p).1
  have hmul : ∀ ω : Fin n → TemperedField, fieldEval (F * G) ω = fieldEval F ω * fieldEval G ω :=
    fun ω => map_mul _ F G
  simp only [hmul]
  exact (integral_abs_mul_le_of_lintegral (by positivity) (hint F) (hint G)
    (hK n ρ R U V hR h1 hU hUV F G hF hG)).2

/-! ### Balls -/

/-- **Mixing for a ball and the exterior of a larger concentric ball.** -/
theorem field_mixing (hin : CriticalInputs Δ) : FieldMixing := by
  intro n κ hκ
  obtain ⟨K, hK1, hK⟩ := region_mixing hin (by linarith : 0 < (κ - 1) / 2)
  refine ⟨K ^ n, by positivity, fun a F G ha hF hG => ?_⟩
  rw [mul_assoc]
  refine hK n (2 * a) _ _ (by positivity) (fun x hx y hy => ?_) (fun x hx y hy => ?_) F G hF hG
  · have hx' : ‖x‖ ≤ a := hx
    have hy' : ‖y‖ ≤ a := hy
    rw [dist_eq_norm]
    linarith [norm_sub_le x y]
  · have hx' : ‖x‖ ≤ a := hx
    have hy' : κ * a ≤ ‖y‖ := hy
    rw [dist_comm, dist_eq_norm]
    nlinarith [norm_sub_norm_le y x]

theorem absMean_nonneg {ι : Type} [Fintype ι] (p : FieldPoly ι) : 0 ≤ absMean p :=
  integral_nonneg fun _ => abs_nonneg _

theorem absMean_one {ι : Type} [Fintype ι] : absMean (1 : FieldPoly ι) = 1 := by
  have h : ∀ ω : ι → TemperedField, fieldEval (1 : FieldPoly ι) ω = 1 := fun ω => map_one _
  simp only [absMean, h, abs_one, integral_const, probReal_univ, one_smul]

/-- Finitely many disjoint closed balls of the same radius have a positive distance. -/
theorem exists_ball_gap {m : ℕ} (x : Fin m → Space) {r : ℝ}
    (hdisj : ∀ i j, i ≠ j →
      Disjoint (Metric.closedBall (x i) r) (Metric.closedBall (x j) r)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i ≠ j → ∀ y ∈ Metric.closedBall (x i) r,
      ∀ z ∈ Metric.closedBall (x j) r, δ ≤ dist y z := by
  have hcentre : ∀ i j, i ≠ j → 2 * r < dist (x i) (x j) := by
    intro i j hij
    by_contra hcon
    push Not at hcon
    have h1 : midpoint ℝ (x i) (x j) ∈ Metric.closedBall (x i) r := by
      rw [Metric.mem_closedBall, dist_comm, dist_left_midpoint, Real.norm_ofNat]
      linarith
    have h2 : midpoint ℝ (x i) (x j) ∈ Metric.closedBall (x j) r := by
      rw [Metric.mem_closedBall, dist_midpoint_right, Real.norm_ofNat]
      linarith
    exact Set.disjoint_left.mp (hdisj i j hij) h1 h2
  let gap : Fin m × Fin m → ℝ := fun p => if p.1 = p.2 then 1 else dist (x p.1) (x p.2) - 2 * r
  have hgap : ∀ p, 0 < gap p := fun p => by
    by_cases h : p.1 = p.2
    · simp only [gap, h, ite_true, one_pos]
    · simp only [gap, h, ite_false]
      linarith [hcentre _ _ h]
  obtain ⟨δ, hδ, hmin⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ p, δ ≤ gap p := by
    rcases isEmpty_or_nonempty (Fin m × Fin m) with h | h
    · exact ⟨1, one_pos, fun p => h.elim p⟩
    · obtain ⟨p₀, hp₀⟩ := Finite.exists_min gap
      exact ⟨gap p₀, hgap p₀, hp₀⟩
  refine ⟨δ, hδ, fun i j hij y hy z hz => (hmin (i, j)).trans ?_⟩
  simp only [gap, hij, ite_false]
  have h1 := Metric.mem_closedBall.mp hy
  have h2 := Metric.mem_closedBall.mp hz
  have h3 := dist_triangle4 (x i) y z (x j)
  rw [dist_comm (x i) y] at h3
  linarith

/-- **Mixing for finitely many disjoint closed balls.** -/
theorem separated_mixing (hin : CriticalInputs Δ) : SeparatedMixing := by
  classical
  intro n m x r hr hdisj
  obtain ⟨δ, hδ, hgap⟩ := exists_ball_gap x hdisj
  obtain ⟨K, hK1, hK⟩ := region_mixing hin (by positivity : 0 < δ / (2 * r))
  have hKn : 0 < K ^ n := by positivity
  refine ⟨(K ^ n) ^ m, by positivity, fun F hF => ?_⟩
  have hind : ∀ s : Finset (Fin m),
      absMean (∏ j ∈ s, F j) ≤ (K ^ n) ^ s.card * ∏ j ∈ s, absMean (F j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [absMean_one]
    | insert i s hi ih =>
      let V : Set Space := {y | ∃ j ∈ s, y ∈ Metric.closedBall (x j) r}
      have hsub : ∀ j ∈ s, Metric.closedBall (x j) r ⊆ V := fun j hj y hy => ⟨j, hj, hy⟩
      have hV : InRegion V (∏ j ∈ s, F j) := by
        refine Subalgebra.prod_mem _ fun j hj => ?_
        exact MvPolynomial.supported_mono (fun v hv => Set.Subset.trans hv (hsub j hj)) (hF j)
      have h1 := hK n (2 * r) (Metric.closedBall (x i) r) V (by positivity)
        (fun y hy z hz => by
          have h2 := dist_triangle_right y z (x i)
          have h3 := Metric.mem_closedBall.mp hy
          have h4 := Metric.mem_closedBall.mp hz
          linarith)
        (fun y hy z hz => by
          obtain ⟨j, hj, hz⟩ := hz
          rw [div_mul_cancel₀ _ (by positivity)]
          exact hgap i j (fun h => hi (h ▸ hj)) y hy z hz)
        (F i) (∏ j ∈ s, F j) (hF i) hV
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      calc absMean (F i * ∏ j ∈ s, F j)
          ≤ K ^ n * (absMean (F i) * absMean (∏ j ∈ s, F j)) := h1
        _ ≤ K ^ n * (absMean (F i) * ((K ^ n) ^ s.card * ∏ j ∈ s, absMean (F j))) := by
            have := absMean_nonneg (F i)
            gcongr
        _ = _ := by rw [pow_succ]; ring
  have h := hind Finset.univ
  rwa [Finset.card_univ, Fintype.card_fin] at h

end IsingMag
