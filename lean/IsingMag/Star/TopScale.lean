-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Star.CellInduction

/-!
# The top scale

* `quotient D y`: the series `g` with `1 + y = (1 + π y) (1 + g)`, where `π` removes all sets that meet `D`.
* `CellSetup.connected`: the quotient of the moments by the moments of the bonds alone.  Its coefficients are
  the cumulants in which the product of the spins is one variable.
* `CellSetup.norm_connected_le`: its norm at the top scale is bounded, uniformly in all data.
-/

@[expose] public section

open Finset

namespace IsingMag

namespace SetSeries

section Quotient

variable {A K : Type*} [DecidableEq A] [Fintype A] [CommRing K] (D : Finset A)

/-- The series `g` with `1 + y = (1 + π y) (1 + g)`. -/
def quotient (y : SetSeries A K) : SetSeries A K := (y - awayFrom D y) * ginv (1 + awayFrom D y)

variable {D} {y : SetSeries A K}

theorem one_add_awayFrom_empty (hy : y ∅ = 0) : (1 + awayFrom D y) ∅ = 1 := by
  rw [show (1 + awayFrom D y) ∅ = (1 : SetSeries A K) ∅ + awayFrom D y ∅ from rfl, one_apply, if_pos rfl,
    awayFrom_apply, hy, ite_self, add_zero]

theorem quotient_mul (hy : y ∅ = 0) : quotient D y * (1 + awayFrom D y) = y - awayFrom D y := by
  rw [quotient, mul_assoc, mul_comm (ginv _), mul_ginv (one_add_awayFrom_empty hy), mul_one]

theorem one_add_eq (hy : y ∅ = 0) : 1 + y = (1 + awayFrom D y) * (1 + quotient D y) := by
  rw [mul_add, mul_one, mul_comm _ (quotient D y), quotient_mul hy]; ring

theorem quotient_empty (hy : y ∅ = 0) : quotient D y ∅ = 0 := by
  rw [quotient, mul_empty, show (y - awayFrom D y) ∅ = y ∅ - awayFrom D y ∅ from rfl, awayFrom_apply, hy,
    ite_self, sub_zero, zero_mul]

theorem awayFrom_awayFrom (f : SetSeries A K) : awayFrom D (awayFrom D f) = awayFrom D f := by
  funext S
  simp only [awayFrom_apply]
  split_ifs <;> rfl

/-- The quotient has no sets that avoid `D`. -/
theorem quotient_apply_of_disjoint {S : Finset A} (hS : Disjoint S D) : quotient D y S = 0 := by
  have h1 : awayFrom D (quotient D y) = 0 := by
    rw [quotient, map_mul, map_sub, awayFrom_awayFrom, sub_self, zero_mul]
  have h2 := congrFun h1 S
  rwa [awayFrom_apply, if_pos hS] at h2

theorem quotient_mem {R : Subring (SetSeries A K)} (hy : y ∈ R) (hy' : awayFrom D y ∈ R) :
    quotient D y ∈ R :=
  R.mul_mem (R.sub_mem hy hy') (ginv_mem (R.add_mem R.one_mem hy'))

theorem awayFrom_mem_supportRing {T : Finset A} (hy : y ∈ supportRing K T) :
    awayFrom D y ∈ supportRing K T := fun S hS => by
  rw [awayFrom_apply, hy S hS, ite_self]

end Quotient

end SetSeries

namespace CellSetup

open SetSeries

variable (s : CellSetup)

/-- The quotient of the moments by the moments of the bonds alone. -/
noncomputable def connected : s.Series := s.total * ginv (awayFrom (spinAtoms s.M s.p s.k) s.total)

theorem total_empty : s.total ∅ = 1 := by
  rw [total, show s.meanAll (atomProduct univ s.value) ∅
    = cellMean s.w s.box ((atomProduct univ s.value : s.Series) ∅) from seriesMean_apply _ _ _ _,
    atomProduct_apply, if_pos (empty_subset _), prod_empty, cellMean_one s.weight.pos]

theorem awayFrom_total_empty : awayFrom (spinAtoms s.M s.p s.k) s.total ∅ = 1 := by
  rw [awayFrom_apply, if_pos (disjoint_empty_left _), total_empty]

theorem connected_mul : s.connected * awayFrom (spinAtoms s.M s.p s.k) s.total = s.total := by
  rw [connected, mul_assoc, mul_comm (ginv _), mul_ginv s.awayFrom_total_empty, mul_one]

theorem shift_empty (n : ℕ) (q : Site) : s.shift n q ∅ = 0 := by
  have h1 : s.product n q ∅ = 0 := by
    rw [product_eq]
    have h2 : constHom (∏ i ∈ (gridDesc 1 q).disjSum (s.newOf n q), (1 + s.factor (n - 1) i) - 1 : s.Series)
        = 0 := by
      rw [map_sub, map_prod, map_one]
      have h3 : ∀ i, constHom (1 + s.factor (n - 1) i : s.Series) = 1 := fun i => by
        rw [map_add, map_one, show constHom (s.factor (n - 1) i) = s.factor (n - 1) i ∅ from rfl,
          factor_empty, add_zero]
      simp only [h3, prod_const_one, sub_self]
    exact h2
  rw [shift, show s.meanAll (s.product n q) ∅ = cellMean s.w s.box (s.product n q ∅) from
    seriesMean_apply _ _ _ _, h1, ← cellMeanHom_apply, map_zero]

theorem topShift_empty : s.topShift ∅ = 0 := by
  have h1 : s.topProduct ∅ = 0 := by
    rw [topProduct_eq]
    have h2 : constHom (∏ i ∈ (topCells s.M s.ω s.N).disjSum (wallAtoms s.M s.p s.k s.ω s.N),
        (1 + s.factor s.N i) - 1 : s.Series) = 0 := by
      rw [map_sub, map_prod, map_one]
      have h3 : ∀ i, constHom (1 + s.factor s.N i : s.Series) = 1 := fun i => by
        rw [map_add, map_one, show constHom (s.factor s.N i) = s.factor s.N i ∅ from rfl,
          factor_empty, add_zero]
      simp only [h3, prod_const_one, sub_self]
    exact h2
  rw [topShift, show s.meanAll s.topProduct ∅ = cellMean s.w s.box (s.topProduct ∅) from
    seriesMean_apply _ _ _ _, h1, ← cellMeanHom_apply, map_zero]

theorem flipHom_meanAll (f : s.Series) (S : Finset (Atom s.M s.p s.k)) :
    flipHom s.box (s.meanAll f S) = s.meanAll f S := by
  have h1 : s.meanAll f S ∈ localRing s.box ∅ := seriesMean_full_mem s.w f S
  funext σ
  rw [flipHom_apply]
  exact mem_localRing.mp h1 _ _ fun v hv => absurd hv (notMem_empty _)

/-- Full means of series with parity have no sets with an odd number of spin atoms. -/
theorem twist_meanAll {f : s.Series} (hf : s.parity f = f) :
    twist (spinAtoms s.M s.p s.k) (RingHom.id s.Fn) (s.meanAll f) = s.meanAll f := by
  have h1 : s.parity (s.meanAll f) = s.meanAll f := by
    have h2 := seriesMean_twist s.weight.flip s.box (spinAtoms s.M s.p s.k) f
    rw [show twist (spinAtoms s.M s.p s.k) (flipHom s.box) f = f from hf] at h2
    exact h2.symm
  funext S
  have h2 := congrFun h1 S
  rw [show s.parity (s.meanAll f) S = (-1) ^ (S ∩ spinAtoms s.M s.p s.k).card
    * flipHom s.box (s.meanAll f S) from rfl, flipHom_meanAll] at h2
  rw [twist_apply, RingHom.id_apply]
  exact h2

theorem parity_atom_deviation (x : Atom s.M s.p s.k) :
    s.parity (atom x (s.deviation x)) = (atom x (s.deviation x) : s.Series) := by
  funext S
  rw [show s.parity (atom x (s.deviation x)) S = (-1) ^ (S ∩ spinAtoms s.M s.p s.k).card
    * flipHom s.box ((atom x (s.deviation x) : s.Series) S) from rfl]
  by_cases hS : S = {x}
  swap
  · simp only [atom, if_neg hS, map_zero, mul_zero]
  simp only [atom, if_pos hS]
  have h1 : flipHom s.box (s.average x) = s.average x := by
    have h2 : s.average x ∈ localRing s.box ∅ := cellMean_full_mem s.w (s.value x)
    funext σ
    rw [flipHom_apply]
    exact mem_localRing.mp h2 _ _ fun v hv => absurd hv (notMem_empty _)
  rw [hS, deviation, map_sub, h1, flipHom_value]
  by_cases hx : x ∈ spinAtoms s.M s.p s.k
  · rw [if_pos hx, singleton_inter_of_mem hx, card_singleton, pow_one, average_of_spin s hx]; ring
  · rw [if_neg hx, singleton_inter_of_notMem hx, card_empty, pow_zero, one_mul]

theorem twist_topShift : twist (spinAtoms s.M s.p s.k) (RingHom.id s.Fn) s.topShift = s.topShift := by
  refine twist_meanAll s ?_
  rw [topProduct_eq, map_sub, map_one, map_prod]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [map_add, map_one]
  congr 1
  rcases i with q | x
  · exact parity_part s s.N q
  · exact parity_atom_deviation s x

theorem twist_shift (n : ℕ) (q : Site) :
    twist (spinAtoms s.M s.p s.k) (RingHom.id s.Fn) (s.shift n q) = s.shift n q := by
  have h1 := parity_shift s n q
  funext S
  have h2 := congrFun h1 S
  rw [show s.parity (s.shift n q) S = (-1) ^ (S ∩ spinAtoms s.M s.p s.k).card
    * flipHom s.box (s.shift n q S) from rfl, shift, flipHom_meanAll] at h2
  rw [twist_apply, RingHom.id_apply, shift]
  exact h2

/-- The connected series is a product over the cells: every constant of the bonds alone has cancelled. -/
theorem connected_eq :
    s.connected = (∏ i ∈ Icc 1 s.N, ∏ q ∈ allCells s.M s.ω s.N i,
        (1 + quotient (spinAtoms s.M s.p s.k) (s.shift i q)))
      * (1 + quotient (spinAtoms s.M s.p s.k) s.topShift) := by
  set D := spinAtoms s.M s.p s.k with hD
  have havg : awayFrom D (atomProduct univ s.average : s.Series) = atomProduct univ s.average := by
    rw [atomProduct, map_prod]
    refine prod_congr rfl fun x _ => ?_
    rw [map_add, map_one]
    congr 1
    funext S
    rw [awayFrom_apply]
    split_ifs with h
    · rfl
    · by_cases hS : S = {x}
      · have hx : x ∈ D := by
          by_contra hx
          exact h (by rw [hS]; exact disjoint_singleton_left.mpr hx)
        simp only [atom, if_pos hS, average_of_spin s hx]
      · simp only [atom, if_neg hS]
  have h1 := total_eq s
  have h2 : s.total = awayFrom D s.total * ((∏ i ∈ Icc 1 s.N, ∏ q ∈ allCells s.M s.ω s.N i,
      (1 + quotient D (s.shift i q))) * (1 + quotient D s.topShift)) := by
    have h3 : ∀ i q, (1 + s.shift i q : s.Series)
        = (1 + awayFrom D (s.shift i q)) * (1 + quotient D (s.shift i q)) := fun i q =>
      one_add_eq (shift_empty s i q)
    conv_rhs => rw [h1]
    simp only [map_mul, map_prod, map_add, map_one, havg]
    conv_lhs => rw [h1]
    rw [one_add_eq (D := D) (topShift_empty s)]
    simp only [h3, prod_mul_distrib]
    ring
  rw [connected]
  conv_lhs => rw [h2]
  rw [mul_right_comm]
  have h4 : awayFrom D (awayFrom D s.total * ((∏ i ∈ Icc 1 s.N, ∏ q ∈ allCells s.M s.ω s.N i,
      (1 + quotient D (s.shift i q))) * (1 + quotient D s.topShift))) = awayFrom D s.total := by
    rw [← h2]
  rw [h4, mul_ginv s.awayFrom_total_empty, one_mul]

variable {s} {c : CellScales} {Cg CH CM B₅ : ℝ}

/-- The weight for the norm at the top. -/
noncomputable def topWeight (s : CellSetup) (c : CellScales) (S : Finset (Atom s.M s.p s.k)) : ℝ :=
  markFactor (s.N - c.ν) (S ∩ s.atomsOf c.ν c.q₀).card * ∏ x ∈ S, s.radius c s.N x

theorem topWeight_nonneg (hg : ScaleGrowth c.d c.a Cg) (hlam : 0 ≤ c.lam) (S : Finset (Atom s.M s.p s.k)) :
    0 ≤ s.topWeight c S :=
  mul_nonneg (markFactor_pos _ _).le (prod_nonneg fun x _ => radius_nonneg hg hlam _ x)

theorem topWeight_union_le (hg : ScaleGrowth c.d c.a Cg) (hlam : 0 ≤ c.lam)
    {S T : Finset (Atom s.M s.p s.k)} (h : Disjoint S T) :
    s.topWeight c (S ∪ T) ≤ s.topWeight c S * s.topWeight c T := by
  rw [topWeight, topWeight, topWeight, prod_union h, union_inter_distrib_right,
    card_union_of_disjoint (h.mono inter_subset_left inter_subset_left)]
  have h1 : 0 ≤ (∏ x ∈ S, s.radius c s.N x) * ∏ x ∈ T, s.radius c s.N x :=
    mul_nonneg (prod_nonneg fun x _ => radius_nonneg hg hlam _ x)
      (prod_nonneg fun x _ => radius_nonneg hg hlam _ x)
  calc _ ≤ markFactor (s.N - c.ν) (S ∩ s.atomsOf c.ν c.q₀).card
        * markFactor (s.N - c.ν) (T ∩ s.atomsOf c.ν c.q₀).card
        * ((∏ x ∈ S, s.radius c s.N x) * ∏ x ∈ T, s.radius c s.N x) :=
        mul_le_mul_of_nonneg_right (markFactor_add_le _ _ _) h1
    _ = _ := by ring

/-- A series with at least two spin atoms in each set gains a factor when it is moved to the top scale. -/
theorem norm_top_le (hg : ScaleGrowth c.d c.a Cg) (hlam : 0 ≤ c.lam) {i : ℕ} (hi : i ≤ s.N) {ζ : ℝ}
    (hζ : 0 ≤ ζ) {g : s.Series} (hodd : ∀ S, Odd (S ∩ spinAtoms s.M s.p s.k).card → g S = 0)
    (haway : ∀ S, Disjoint S (spinAtoms s.M s.p s.k) → g S = 0)
    (hmark : ∀ S, g S ≠ 0 → markFactor (s.N - c.ν) (S ∩ s.atomsOf c.ν c.q₀).card
      ≤ ζ * markFactor (i - c.ν) (S ∩ s.atomsOf c.ν c.q₀).card) :
    weightedNorm (s.topWeight c) g
      ≤ ζ * (2 * Cg ^ 2 * (fineBase ^ (444 * (s.N - i)))⁻¹) * weightedNorm (s.weightOf' c i) g := by
  rw [weightedNorm, weightedNorm, mul_sum]
  refine sum_le_sum fun S _ => ?_
  by_cases h0 : g S = 0
  · rw [h0]; simp
  have hR := scaleRatios hg s.N
  have hL := scaleLoss_pos s.N i
  have hγ := hR.gamma_pos i hi
  have hloss := scaleLoss_sq_mul_gamma_sq_le hR hi
  have hcard0 : (S ∩ spinAtoms s.M s.p s.k).card ≠ 0 := fun h => h0 (haway S
    (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h)))
  have hcard1 : ¬ Odd (S ∩ spinAtoms s.M s.p s.k).card := fun h => h0 (hodd S h)
  have hP : 0 ≤ ∏ x ∈ S, s.radius c i x := prod_nonneg fun x _ => radius_nonneg hg hlam _ x
  have hm := (markFactor_pos (i - c.ν) (S ∩ s.atomsOf c.ν c.q₀).card).le
  have h1 : s.weightOf' c i S = (scaleLoss s.N i ^ 2 * topRatio (spinScale c.a) s.N i ^ 2)⁻¹
      * markFactor (i - c.ν) (S ∩ s.atomsOf c.ν c.q₀).card * ∏ x ∈ S, s.radius c i x := by
    rw [weightOf', scaleWeight', spinFactor', if_neg hcard0, if_neg hcard1]
  have h2 : s.topWeight c S ≤ ζ * (scaleLoss s.N i ^ 2 * topRatio (spinScale c.a) s.N i ^ 2)
      * s.weightOf' c i S := by
    rw [h1, topWeight]
    calc _ ≤ ζ * markFactor (i - c.ν) (S ∩ s.atomsOf c.ν c.q₀).card * ∏ x ∈ S, s.radius c i x := by
          refine mul_le_mul (hmark S h0) (Finset.prod_le_prod₀ (fun x _ => radius_nonneg hg hlam _ x)
            fun x _ => radius_anti hg hlam hi x) (prod_nonneg fun x _ => radius_nonneg hg hlam _ x)
            (mul_nonneg hζ hm)
      _ = _ := by field_simp
  have h3 : 0 ≤ s.weightOf' c i S := (twoWeight hg hlam hi).nonneg' S
  calc ‖g S‖ * s.topWeight c S ≤ ‖g S‖ * (ζ * (scaleLoss s.N i ^ 2 * topRatio (spinScale c.a) s.N i ^ 2)
        * s.weightOf' c i S) := by gcongr
    _ ≤ ‖g S‖ * (ζ * (2 * Cg ^ 2 * (fineBase ^ (444 * (s.N - i)))⁻¹) * s.weightOf' c i S) := by gcongr
    _ = _ := by ring

/-- The bound for the connected series. -/
noncomputable def connectedConst (Cg CM : ℝ) : ℝ :=
  Real.exp (4 * (2 * CM + 4) ^ 3 * Cg ^ 2 * (1 + (fineBase ^ 12 - 1)⁻¹) + 2 * Cg ^ 2)

/-- The norm of the connected series at the top scale. -/
theorem norm_connected_le (hg : ScaleGrowth c.d c.a Cg)
    (hc : CellContraction s.box s.w c.d c.a CH (2 ^ (s.N - 1))) (hr : SmallRadius c Cg CH CM B₅)
    (hν : c.ν ≤ s.N) (hM : (s.M : ℝ) + 1 ≤ CM * 2 ^ s.N) :
    weightedNorm (s.topWeight c) s.connected ≤ connectedConst Cg CM := by
  have hCg := hg.one_le
  have hlam := hr.nonneg
  have hCM : 0 ≤ CM := by
    by_contra h
    have h1 : CM * 2 ^ s.N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.mp h).le (by positivity)
    have h2 : (0 : ℝ) ≤ s.M := Nat.cast_nonneg _
    linarith
  have hΩ := topWeight_nonneg (s := s) hg hlam
  have hempty : s.topWeight c ∅ = 1 := by
    rw [topWeight, prod_empty, empty_inter, card_empty, markFactor, if_pos rfl, mul_one]
  have hB1 : 1 ≤ pairConst Cg := by
    have : 1 ≤ Cg ^ 6 := one_le_pow₀ hCg
    unfold pairConst; linarith
  set X := B₅ * linearConst c Cg CH * c.lam with hX
  have hsmall : 8 * pairConst Cg ^ 2 * X ≤ 1 := hr.small
  have hC0 := atomConst_pos hg
  have hX0 : 0 ≤ X := by
    have h1 := hr.one_le
    have h2 := hc.one_le
    have h3 : 0 ≤ linearConst c Cg CH := by unfold linearConst; positivity
    positivity
  have hone : 2 * pairConst Cg * X ^ 2 ≤ 1 := by
    have h1 : pairConst Cg * X ≤ pairConst Cg ^ 2 * X := by
      rw [sq]; gcongr; exact le_mul_of_one_le_left (by linarith) hB1
    have h2 : X ≤ pairConst Cg * X := le_mul_of_one_le_left hX0 hB1
    nlinarith
  -- one factor
  have hfactor : ∀ i ≤ s.N, ∀ y : s.Series, y ∅ = 0 →
      twist (spinAtoms s.M s.p s.k) (RingHom.id s.Fn) y = y →
      weightedNorm (s.weightOf' c i) y ≤ pairConst Cg * X ^ 2 → ∀ ζ : ℝ, 0 ≤ ζ →
      (∀ S, quotient (spinAtoms s.M s.p s.k) y S ≠ 0 →
        markFactor (s.N - c.ν) (S ∩ s.atomsOf c.ν c.q₀).card
          ≤ ζ * markFactor (i - c.ν) (S ∩ s.atomsOf c.ν c.q₀).card) →
      weightedNorm (s.topWeight c) (quotient (spinAtoms s.M s.p s.k) y)
        ≤ ζ * (2 * Cg ^ 2 * (fineBase ^ (444 * (s.N - i)))⁻¹) := by
    intro i hi y hy0 hy1 hy2 ζ hζ hmark
    have h1 := (twoWeight (s := s) hg hlam hi).quotient_bound (spinAtoms s.M s.p s.k) hX0 hsmall hy0
      (quotient_empty hy0) hy2 (quotient_mul hy0)
    have hq := fineBase_pos
    have hodd : ∀ S, Odd (S ∩ spinAtoms s.M s.p s.k).card
        → quotient (spinAtoms s.M s.p s.k) y S = 0 := fun S hS => by
      have h2 : quotient (spinAtoms s.M s.p s.k) y ∈ RingHom.eqLocus
          (twist (spinAtoms s.M s.p s.k) (RingHom.id s.Fn)) (RingHom.id _) := by
        refine quotient_mem hy1 ?_
        change twist _ (RingHom.id s.Fn) (awayFrom _ y) = awayFrom _ y
        funext U
        rw [twist_apply, awayFrom_apply]
        split_ifs with h
        · rw [disjoint_iff_inter_eq_empty.mp h, card_empty, pow_zero, one_mul]; rfl
        · rw [map_zero, mul_zero]
      have h3 := congrFun (show twist (spinAtoms s.M s.p s.k) (RingHom.id s.Fn)
        (quotient (spinAtoms s.M s.p s.k) y) = quotient (spinAtoms s.M s.p s.k) y from h2) S
      rw [twist_apply, hS.neg_one_pow, RingHom.id_apply, neg_one_mul] at h3
      funext σ
      have h4 := congrFun h3 σ
      rw [Pi.neg_apply] at h4
      rw [Pi.zero_apply]; linarith
    refine (norm_top_le hg hlam hi hζ hodd (fun S hS => quotient_apply_of_disjoint hS) hmark).trans ?_
    calc _ ≤ ζ * (2 * Cg ^ 2 * (fineBase ^ (444 * (s.N - i)))⁻¹) * 1 := by
          gcongr
          exact h1.trans hone
      _ = _ := mul_one _
  have hcells : ∀ i ∈ Icc 1 s.N, ∀ q ∈ allCells s.M s.ω s.N i,
      weightedNorm (s.topWeight c) (quotient (spinAtoms s.M s.p s.k) (s.shift i q))
        ≤ markRatio s.ω c.ν c.q₀ i s.N q * (2 * Cg ^ 2 * (fineBase ^ (444 * (s.N - i)))⁻¹) := by
    intro i hi q hq
    obtain ⟨hi1, hi2⟩ := mem_Icc.mp hi
    refine hfactor i hi2 _ (shift_empty s i q) (twist_shift s i q)
      ((cell_bounds hg hc hr i hi2 q (gridClosure_subset_box s hi2 hq)).2 hi1).2 _
      (markRatio_pos _ _ _ _ _ _).le fun S hS => ?_
    refine markFactor_le_markRatio_mul s.ω c.ν c.q₀ hi2 ?_
    by_contra hsub
    have h1 := shift_mem_supportRing s hi1 q
    exact hS (quotient_mem h1 (awayFrom_mem_supportRing h1) S hsub)
  have htop : weightedNorm (s.topWeight c) (quotient (spinAtoms s.M s.p s.k) s.topShift) ≤ 2 * Cg ^ 2 := by
    refine (hfactor s.N le_rfl _ (topShift_empty s) (twist_topShift s) (norm_topShift_le hg hc hr hν hM) 1
      zero_le_one fun S _ => by rw [one_mul]).trans (le_of_eq ?_)
    rw [Nat.sub_self, mul_zero, pow_zero, inv_one, mul_one, one_mul]
  -- one scale
  have hscale : ∀ i ∈ Icc 1 s.N, ∑ q ∈ allCells s.M s.ω s.N i,
      weightedNorm (s.topWeight c) (quotient (spinAtoms s.M s.p s.k) (s.shift i q))
        ≤ 4 * (2 * CM + 4) ^ 3 * Cg ^ 2 * (fineBase ^ (134 * (s.N - i)))⁻¹ := by
    intro i hi
    have hi2 := (mem_Icc.mp hi).2
    have hq := fineBase_pos
    refine (sum_le_sum (hcells i hi)).trans ?_
    rw [← sum_mul]
    have h1 : ∑ q ∈ allCells s.M s.ω s.N i, markRatio s.ω c.ν c.q₀ i s.N q
        ≤ (2 * CM + 4) ^ 3 * (2 * 8 ^ (s.N - i) * fineBase ^ (10 * (s.N - i))) := by
      have h2 : ∑ q ∈ allCells s.M s.ω s.N i, markRatio s.ω c.ν c.q₀ i s.N q
          ≤ ∑ q ∈ topCells s.M s.ω s.N, ∑ q' ∈ gridDesc (s.N - i) q, markRatio s.ω c.ν c.q₀ i s.N q' := by
        rw [allCells]
        exact le_of_eq (sum_biUnion fun q _ q' _ hne => gridDesc_disjoint _ hne)
      refine h2.trans ((sum_le_card_nsmul _ _ _ fun q _ => sum_markRatio_le s.ω c.ν c.q₀ hi2 q).trans ?_)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_topCells_le s.ω hM) (by positivity)
    have h3 : fineBase ^ (444 * (s.N - i))
        = 8 ^ (s.N - i) * fineBase ^ (10 * (s.N - i)) * fineBase ^ (134 * (s.N - i)) := by
      rw [← fineBase_pow_three_hundred, ← pow_add, ← pow_add]; congr 1; ring
    calc _ ≤ (2 * CM + 4) ^ 3 * (2 * 8 ^ (s.N - i) * fineBase ^ (10 * (s.N - i)))
          * (2 * Cg ^ 2 * (fineBase ^ (444 * (s.N - i)))⁻¹) := by gcongr
      _ = _ := by rw [h3]; field_simp; ring
  have hall : ∑ i ∈ Icc 1 s.N, ∑ q ∈ allCells s.M s.ω s.N i,
      weightedNorm (s.topWeight c) (quotient (spinAtoms s.M s.p s.k) (s.shift i q))
        ≤ 4 * (2 * CM + 4) ^ 3 * Cg ^ 2 * (1 + (fineBase ^ 12 - 1)⁻¹) := by
    refine (sum_le_sum hscale).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hq := fineBase_pos
    have h1 : ∑ i ∈ Icc 1 s.N, (fineBase ^ (134 * (s.N - i)))⁻¹
        = ∑ l ∈ range s.N, (fineBase ^ (134 * l))⁻¹ :=
      sum_nbij' (fun i => s.N - i) (fun l => s.N - l)
        (fun i hi => by rw [mem_Icc] at hi; rw [mem_range]; omega)
        (fun l hl => by rw [mem_range] at hl; rw [mem_Icc]; omega)
        (fun i hi => by rw [mem_Icc] at hi; omega) (fun l hl => by rw [mem_range] at hl; omega)
        fun i _ => rfl
    have h2 : ∑ l ∈ range s.N, (fineBase ^ (134 * l))⁻¹
        ≤ ∑ l ∈ insert 0 (Icc 1 s.N), (fineBase ^ (134 * l))⁻¹ := by
      refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ => by positivity
      rw [mem_range] at hl; rw [mem_insert, mem_Icc]; omega
    rw [h1]
    refine h2.trans ?_
    rw [sum_insert (by simp), mul_zero, pow_zero, inv_one]
    linarith [sum_fineBase_le s.N]
  -- the product
  rw [connected_eq]
  have hsub : ∀ S T : Finset (Atom s.M s.p s.k), Disjoint S T →
      s.topWeight c (S ∪ T) ≤ s.topWeight c S * s.topWeight c T := fun S T h => topWeight_union_le hg hlam h
  have hmul : ∀ f g : s.Series, weightedNorm (s.topWeight c) (f * g)
      ≤ weightedNorm (s.topWeight c) f * weightedNorm (s.topWeight c) g :=
    weightedNorm_mul_le_mul hΩ hsub
  have hprod : weightedNorm (s.topWeight c) (∏ i ∈ Icc 1 s.N, ∏ q ∈ allCells s.M s.ω s.N i,
      (1 + quotient (spinAtoms s.M s.p s.k) (s.shift i q)))
      ≤ Real.exp (∑ i ∈ Icc 1 s.N, ∑ q ∈ allCells s.M s.ω s.N i,
        weightedNorm (s.topWeight c) (quotient (spinAtoms s.M s.p s.k) (s.shift i q))) := by
    rw [prod_sigma', sum_sigma']
    exact weightedNorm_prod_one_add_le hΩ hempty hsub _ fun x : Σ _ : ℕ, Site =>
      quotient (spinAtoms s.M s.p s.k) (s.shift x.1 x.2)
  have hlast : weightedNorm (s.topWeight c) (1 + quotient (spinAtoms s.M s.p s.k) s.topShift)
      ≤ Real.exp (weightedNorm (s.topWeight c) (quotient (spinAtoms s.M s.p s.k) s.topShift)) := by
    have h1 := weightedNorm_prod_one_add_le hΩ hempty hsub (univ : Finset Unit)
      fun _ => quotient (spinAtoms s.M s.p s.k) s.topShift
    simpa using h1
  refine (hmul _ _).trans ((mul_le_mul hprod hlast
    (sum_nonneg fun S _ => mul_nonneg (norm_nonneg _) (hΩ S)) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add, connectedConst]
  exact Real.exp_le_exp.mpr (add_le_add hall htop)

end CellSetup

end IsingMag
