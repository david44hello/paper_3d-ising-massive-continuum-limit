-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Star.CellSetup
public import IsingMag.Star.ScaleData

/-!
# The norms of the recursion over the cells

* `CellScales`: the two scale functions, the radius `lam`, and the marked cell.
* `CellSetup.radius`, `CellSetup.weightOf`, `CellSetup.weightOf'`: radii of the atoms and the two weights.
* `CellSetup.transfer`: the mean over a larger cell of a series of a smaller cell.
* `CellSetup.norm_linear_le`: the atoms of a cell, `CellSetup.norm_new_le` and `CellSetup.norm_wall_le`: the
  atoms on the walls.
-/

@[expose] public section

open Finset

namespace IsingMag

/-- The scale functions `d`, `a`, the radius `lam`, and the marked cell `q₀` of the scale `ν`. -/
structure CellScales where
  /-- the response of a bond -/
  d : ℕ → ℝ
  /-- the averages of the pair function -/
  a : ℕ → ℝ
  /-- the radius -/
  lam : ℝ
  /-- the scale of the marked cell -/
  ν : ℕ
  /-- the marked cell -/
  q₀ : Site

theorem fineBase_pos : 0 < fineBase := by linarith [one_lt_fineBase]

theorem scaleLoss_pos (N n : ℕ) : 0 < scaleLoss N n := pow_pos fineBase_pos _

theorem fineBase_pow_three_hundred (e : ℕ) : fineBase ^ (300 * e) = 8 ^ e := by
  rw [pow_mul]
  congr 1
  calc fineBase ^ 300 = (fineBase ^ 100) ^ 3 := by rw [← pow_mul]
    _ = 8 := by rw [fineBase_pow_hundred]; norm_num

namespace CellSetup

open SetSeries

variable (s : CellSetup) (c : CellScales)

/-- The radius of an atom before the random shift. -/
noncomputable def baseRadius : Atom s.M s.p s.k → ℝ
  | .inl _ => c.lam / (s.p * spinScale c.a (2 ^ s.N))
  | .inr _ => c.lam / (s.k * bondScale c.d (2 ^ s.N))

/-- The radius of an atom at the scale `n`. -/
noncomputable def radius (n : ℕ) (x : Atom s.M s.p s.k) : ℝ :=
  s.baseRadius c x * ∏ l ∈ range (n + 1), shiftFactor s.ω s.N l (atomBase x)

/-- The weight for the norm at the scale `n`. -/
noncomputable def weightOf (n : ℕ) : Finset (Atom s.M s.p s.k) → ℝ :=
  scaleWeight s.N (topRatio (bondScale c.d) s.N) (topRatio (spinScale c.a) s.N) (spinAtoms s.M s.p s.k)
    (s.atomsOf c.ν c.q₀) c.ν (s.radius c) n

/-- The weight for the norm of the nonlinear terms at the scale `n`. -/
noncomputable def weightOf' (n : ℕ) : Finset (Atom s.M s.p s.k) → ℝ :=
  scaleWeight' s.N (topRatio (bondScale c.d) s.N) (topRatio (spinScale c.a) s.N) (spinAtoms s.M s.p s.k)
    (s.atomsOf c.ν c.q₀) c.ν (s.radius c) n

variable {s c} {Cg CH : ℝ}

theorem baseRadius_nonneg (hg : ScaleGrowth c.d c.a Cg) (hlam : 0 ≤ c.lam) (x : Atom s.M s.p s.k) :
    0 ≤ s.baseRadius c x := by
  have h1 := (hg.spin_pos (Nat.one_le_two_pow (n := s.N))).le
  have h2 := (hg.bond_pos (Nat.one_le_two_pow (n := s.N))).le
  cases x <;> simp only [baseRadius] <;> positivity

theorem radius_nonneg (hg : ScaleGrowth c.d c.a Cg) (hlam : 0 ≤ c.lam) (n : ℕ) (x : Atom s.M s.p s.k) :
    0 ≤ s.radius c n x :=
  mul_nonneg (baseRadius_nonneg hg hlam x) (prod_nonneg fun _ _ => (shiftFactor_pos _ _ _ _).le)

/-- The radii decrease with the scale, and the last factor can be kept. -/
theorem radius_le_mul (hg : ScaleGrowth c.d c.a Cg) (hlam : 0 ≤ c.lam) {i n : ℕ} (hin : i < n)
    (x : Atom s.M s.p s.k) :
    s.radius c n x ≤ shiftFactor s.ω s.N n (atomBase x) * s.radius c i x := by
  have hb := baseRadius_nonneg hg hlam x
  have hf : ∀ l, 0 ≤ shiftFactor s.ω s.N l (atomBase x) := fun l => (shiftFactor_pos _ _ _ _).le
  have h1 : ∏ l ∈ range n, shiftFactor s.ω s.N l (atomBase x)
      ≤ ∏ l ∈ range (i + 1), shiftFactor s.ω s.N l (atomBase x) := by
    rw [← prod_range_mul_prod_Ico _ (by omega : i + 1 ≤ n)]
    exact mul_le_of_le_one_right (prod_nonneg fun l _ => hf l)
      (Finset.prod_le_one₀ (fun l _ => hf l) fun l _ => shiftFactor_le_one _ _ _ _)
  rw [radius, radius, prod_range_succ]
  calc s.baseRadius c x * ((∏ l ∈ range n, shiftFactor s.ω s.N l (atomBase x))
        * shiftFactor s.ω s.N n (atomBase x))
      ≤ s.baseRadius c x * ((∏ l ∈ range (i + 1), shiftFactor s.ω s.N l (atomBase x))
        * shiftFactor s.ω s.N n (atomBase x)) := by gcongr; exact hf n
    _ = _ := by ring

theorem radius_anti (hg : ScaleGrowth c.d c.a Cg) (hlam : 0 ≤ c.lam) {i n : ℕ} (hin : i ≤ n)
    (x : Atom s.M s.p s.k) : s.radius c n x ≤ s.radius c i x := by
  rcases hin.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (radius_le_mul hg hlam h x).trans
      (mul_le_of_le_one_left (radius_nonneg hg hlam i x) (shiftFactor_le_one _ _ _ _))

/-- One factor of the random shift bounds the radius. -/
theorem radius_le_base (hg : ScaleGrowth c.d c.a Cg) (hlam : 0 ≤ c.lam) {l n : ℕ} (hl : l ≤ n)
    (x : Atom s.M s.p s.k) :
    s.radius c n x ≤ s.baseRadius c x * shiftFactor s.ω s.N l (atomBase x) := by
  refine mul_le_mul_of_nonneg_left ?_ (baseRadius_nonneg hg hlam x)
  rw [← mul_prod_erase _ _ (mem_range.mpr (by omega : l < n + 1))]
  exact mul_le_of_le_one_right (shiftFactor_pos _ _ _ _).le
    (Finset.prod_le_one₀ (fun _ _ => (shiftFactor_pos _ _ _ _).le) fun _ _ => shiftFactor_le_one _ _ _ _)

theorem twoWeight (hg : ScaleGrowth c.d c.a Cg) (hlam : 0 ≤ c.lam) {n : ℕ} (hn : n ≤ s.N) :
    SetSeries.TwoWeight (s.weightOf c n) (s.weightOf' c n) (4 * Cg ^ 6) :=
  twoWeight_scaleWeight (scaleRatios hg s.N) _ _ _ _ hn (radius_nonneg hg hlam n)

theorem norm_succ_le (hg : ScaleGrowth c.d c.a Cg) (hlam : 0 ≤ c.lam) {n : ℕ} (hn : n + 1 ≤ s.N)
    (f : s.Series) :
    weightedNorm (s.weightOf c (n + 1)) f ≤ 32 * Cg ^ 2 * weightedNorm (s.weightOf c n) f := by
  rw [weightedNorm, weightedNorm, mul_sum]
  refine sum_le_sum fun S _ => ?_
  have h1 : s.weightOf c (n + 1) S ≤ 32 * Cg ^ 2 * s.weightOf c n S :=
    scaleWeight_succ_le (scaleRatios hg s.N) _ _ _ _ hn (radius_nonneg hg hlam (n + 1))
      (radius_anti hg hlam (Nat.le_succ n)) S
  calc ‖f S‖ * s.weightOf c (n + 1) S ≤ ‖f S‖ * (32 * Cg ^ 2 * s.weightOf c n S) := by gcongr
    _ = _ := by ring

/-! ### Transfer to a larger cell -/

/-- The mean over the cell `q` of a centred series of a smaller cell `q'`. -/
theorem transfer (hg : ScaleGrowth c.d c.a Cg)
    (hc : CellContraction s.box s.w c.d c.a CH (2 ^ (s.N - 1))) (hlam : 0 ≤ c.lam) {i n : ℕ}
    (hi : 1 ≤ i) (hin : i < n) (hn : n ≤ s.N) {q q' : Site} (hq : q' ∈ gridDesc (n - i) q)
    (hQ : gridClosure s.ω n q ⊆ s.box) {f : s.Series}
    (hsupp : f ∈ supportRing s.Fn (s.atomsOf i q'))
    (hloc : f ∈ localSeries (Atom s.M s.p s.k) s.box (outerShell (gridCell s.ω i q')))
    (hpar : s.parity f = f) (hempty : f ∅ = 0) (hmean : s.meanAll f = 0) :
    weightedNorm (s.weightOf c n) (s.meanCell n q f)
      ≤ 2 * Cg ^ 3 * (8 * CH * Cg ^ 2) * ((8 : ℝ) ^ (n - i))⁻¹ * (fineBase ^ (22 * (n - i)))⁻¹
        * markRatio s.ω c.ν c.q₀ i n q' * weightedNorm (s.weightOf' c i) f := by
  have hCH := hc.one_le
  have hCg := hg.one_le
  rw [weightedNorm, weightedNorm, mul_sum]
  refine sum_le_sum fun S _ => ?_
  have hval : s.meanCell n q f S = cellMean s.w (gridCell s.ω n q) (f S) := seriesMean_apply _ _ _ _
  have hzero : f S = 0 → ‖s.meanCell n q f S‖ * s.weightOf c n S
      ≤ 2 * Cg ^ 3 * (8 * CH * Cg ^ 2) * ((8 : ℝ) ^ (n - i))⁻¹ * (fineBase ^ (22 * (n - i)))⁻¹
        * markRatio s.ω c.ν c.q₀ i n q' * (‖f S‖ * s.weightOf' c i S) := fun h => by
    rw [hval, h, ← cellMeanHom_apply, map_zero]; simp
  by_cases hS0 : S = ∅
  · exact hzero (by rw [hS0]; exact hempty)
  by_cases hSsub : S ⊆ s.atomsOf i q'
  swap
  · exact hzero (hsupp S hSsub)
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hS0
  have hfl : f S ∈ localRing s.box (outerShell (gridCell s.ω i q')) := hloc S
  have hf0 : cellMean s.w s.box (f S) = 0 := by
    have h1 := congrFun hmean S
    rwa [show s.meanAll f S = cellMean s.w s.box (f S) from seriesMean_apply _ _ _ _] at h1
  have hflip : (-1 : s.Fn) ^ (S ∩ spinAtoms s.M s.p s.k).card * flipHom s.box (f S) = f S := congrFun hpar S
  obtain ⟨hodd, heven⟩ := norm_cellMean_child_le s.weight.pos hc hi hin hn hq hQ hfl hf0
  set D := wallDist s.ω n (cellCentre s.ω i q') with hD
  have hD1 : 2 ^ (i - 1) ≤ D := le_wallDist_cellCentre s.ω hi hin.le q'
  have hD2 : D ≤ 2 ^ (n - 1) := wallDist_le_half (hi.trans hin.le) _
  have hxD : wallDist s.ω n (atomBase x) ≤ 2 * D := wallDist_le_two_mul_cellCentre s.ω hi hin.le
    (atomSupport_subset s.ω i q' (hSsub hx) (atomBase_mem_support x)).1
  have hd1 := hg.d_pos (2 ^ (i - 1)) Nat.one_le_two_pow
  have hdD := hg.d_pos D (Nat.one_le_two_pow.trans hD1)
  -- the factor of the contraction
  set κ : ℝ := if Even (S ∩ spinAtoms s.M s.p s.k).card then CH * (c.d D / c.d (2 ^ (i - 1)))
    else CH * (√(c.a D) / √(c.a (2 ^ (i - 1)))) with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ]; split_ifs <;> positivity
  have hnorm : ‖s.meanCell n q f S‖ ≤ κ * ‖f S‖ := by
    rw [hval, hκ]
    split_ifs with h
    · refine heven ?_
      rw [h.neg_one_pow, one_mul] at hflip
      exact hflip
    · exact hodd
  have hweight := contraction_weight (scaleRatios hg s.N) (spinAtoms s.M s.p s.k) (s.atomsOf c.ν c.q₀) c.ν
    (s.radius c) hin hn (C₅ := 8 * CH * Cg ^ 2) (κ := κ) (θ := shiftFactor s.ω s.N n (atomBase x))
    (ζ := markRatio s.ω c.ν c.q₀ i n q') (by positivity) hκ0 (shiftFactor_pos _ _ _ _).le
    (radius_nonneg hg hlam n) (radius_anti hg hlam hin.le) hx (radius_le_mul hg hlam hin x)
    (fun h => by
      rw [hκ, if_pos h]
      exact bond_gain_le hg (by linarith) s.ω hi hin hD1 hD2 hxD)
    (fun h => by
      rw [hκ, if_neg (Nat.not_even_iff_odd.mpr h)]
      exact spin_gain_le hg (by linarith) s.ω hi hin hD1 hD2 hxD)
    (markFactor_le_markRatio_mul s.ω c.ν c.q₀ hin.le hSsub)
  have hΩ : 0 ≤ s.weightOf c n S := (twoWeight hg hlam hn).nonneg S
  calc ‖s.meanCell n q f S‖ * s.weightOf c n S ≤ κ * ‖f S‖ * s.weightOf c n S := by gcongr
    _ = ‖f S‖ * (κ * s.weightOf c n S) := by ring
    _ ≤ ‖f S‖ * (2 * Cg ^ 3 * (8 * CH * Cg ^ 2) * ((8 : ℝ) ^ (n - i))⁻¹ * (fineBase ^ (22 * (n - i)))⁻¹
        * markRatio s.ω c.ν c.q₀ i n q' * s.weightOf' c i S) :=
      mul_le_mul_of_nonneg_left hweight (norm_nonneg _)
    _ = _ := by ring

/-! ### Sums over atoms -/

theorem weightedNorm_atom (Ω : Finset (Atom s.M s.p s.k) → ℝ) (x : Atom s.M s.p s.k) (g : s.Fn) :
    weightedNorm Ω (atom x g : s.Series) = ‖g‖ * Ω {x} := by
  rw [weightedNorm, Finset.sum_eq_single {x}]
  · simp [atom]
  · intro S _ hS
    simp [atom, hS]
  · simp

/-- The mark of one atom at the scale `n`. -/
noncomputable def markOf (s : CellSetup) (c : CellScales) (n : ℕ) (x : Atom s.M s.p s.k) : ℝ :=
  if x ∈ s.atomsOf c.ν c.q₀ then 8 ^ (n - c.ν) else 1

theorem markOf_nonneg (n : ℕ) (x : Atom s.M s.p s.k) : 0 ≤ markOf s c n x := by
  unfold markOf; split_ifs <;> positivity

theorem weightOf_inl (n : ℕ) (x : cube s.M × Fin s.p) :
    s.weightOf c n {.inl x} = (scaleLoss s.N n * topRatio (spinScale c.a) s.N n)⁻¹
      * markOf s c n (.inl x) * s.radius c n (.inl x) := by
  have h1 : ({.inl x} : Finset (Atom s.M s.p s.k)) ∩ spinAtoms s.M s.p s.k = {.inl x} := by
    rw [inter_eq_left, singleton_subset_iff]; simp [spinAtoms]
  rw [weightOf, scaleWeight, h1, card_singleton, spinFactor, if_neg one_ne_zero, if_pos odd_one,
    prod_singleton]
  congr 2
  rw [markOf]
  split_ifs with h
  · rw [singleton_inter_of_mem h, card_singleton, markFactor, if_neg one_ne_zero, if_pos rfl,
      fineBase_pow_three_hundred]
  · rw [singleton_inter_of_notMem h, card_empty, markFactor, if_pos rfl]

theorem weightOf_inr (n : ℕ) (x : boxBonds s.M × Fin s.k) :
    s.weightOf c n {.inr x} = (scaleLoss s.N n * topRatio (bondScale c.d) s.N n)⁻¹
      * markOf s c n (.inr x) * s.radius c n (.inr x) := by
  have h1 : ({.inr x} : Finset (Atom s.M s.p s.k)) ∩ spinAtoms s.M s.p s.k = ∅ := by
    rw [singleton_inter_of_notMem]; simp [spinAtoms]
  rw [weightOf, scaleWeight, h1, card_empty, spinFactor, if_pos rfl, prod_singleton]
  congr 2
  rw [markOf]
  split_ifs with h
  · rw [singleton_inter_of_mem h, card_singleton, markFactor, if_neg one_ne_zero, if_pos rfl,
      fineBase_pow_three_hundred]
  · rw [singleton_inter_of_notMem h, card_empty, markFactor, if_pos rfl]

/-- A sum over atoms with a bound for each kind. -/
theorem sum_atoms_le {T : Finset (Atom s.M s.p s.k)} {F z : Atom s.M s.p s.k → ℝ} {A B c₁ c₂ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hbond : ∀ x ∈ T, x ∉ spinAtoms s.M s.p s.k → F x ≤ A / s.k * z x)
    (hspin : ∀ x ∈ T, x ∈ spinAtoms s.M s.p s.k → F x ≤ B / s.p * z x)
    (h1 : ∑ x ∈ T \ spinAtoms s.M s.p s.k, z x ≤ c₁ * s.k)
    (h2 : ∑ x ∈ T ∩ spinAtoms s.M s.p s.k, z x ≤ c₂ * s.p) : ∑ x ∈ T, F x ≤ c₁ * A + c₂ * B := by
  have key : ∀ (m : ℕ) (y c' : ℝ), 0 ≤ y → 0 ≤ c' → y / m * (c' * m) ≤ c' * y := by
    intro m y c' hy hc'
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Nat.cast_zero, mul_zero]; positivity
    · have : (0 : ℝ) < m := by exact_mod_cast hm
      exact le_of_eq (by field_simp)
  rw [← sum_sdiff (inter_subset_left : T ∩ spinAtoms s.M s.p s.k ⊆ T), sdiff_inter_self_left]
  refine add_le_add ?_ ?_
  · refine (sum_le_sum fun x hx => hbond x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2).trans ?_
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (key _ _ _ hA hc₁)
  · refine (sum_le_sum fun x hx => hspin x (mem_inter.mp hx).1 (mem_inter.mp hx).2).trans ?_
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (key _ _ _ hB hc₂)

/-- The marks of the atoms of a cell. -/
theorem sum_markOf_le {n : ℕ} (T P : Finset (Atom s.M s.p s.k)) {y : ℝ} (hy : 0 ≤ y)
    (hTP : ∀ x ∈ T, x ∈ s.atomsOf c.ν c.q₀ → x ∈ P)
    (hT : (T.card : ℝ) ≤ y * 8 ^ n) (hP : (P.card : ℝ) ≤ y * 8 ^ c.ν) :
    ∑ x ∈ T, markOf s c n x ≤ 2 * (y * 8 ^ n) := by
  rcases le_total n c.ν with h | h
  · have h1 : ∀ x, markOf s c n x = 1 := fun x => by
      rw [markOf, Nat.sub_eq_zero_of_le h, pow_zero, ite_self]
    simp only [h1, sum_const, nsmul_eq_mul, mul_one]
    have : 0 ≤ y * (8 : ℝ) ^ n := by positivity
    linarith
  · have h1 : ∀ x ∈ T, markOf s c n x ≤ 1 + if x ∈ P then (8 : ℝ) ^ (n - c.ν) else 0 := fun x hx => by
      rw [markOf]
      have h4 : (0 : ℝ) ≤ if x ∈ P then (8 : ℝ) ^ (n - c.ν) else 0 := by split_ifs <;> positivity
      by_cases h2 : x ∈ s.atomsOf c.ν c.q₀
      · rw [if_pos h2, if_pos (hTP x hx h2)]; linarith
      · rw [if_neg h2]; linarith
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, sum_ite_mem]
    have h2 : ∑ x ∈ T ∩ P, (8 : ℝ) ^ (n - c.ν) ≤ y * 8 ^ n := by
      rw [sum_const, nsmul_eq_mul]
      have h3 : ((T ∩ P).card : ℝ) ≤ y * 8 ^ c.ν :=
        (by exact_mod_cast card_le_card inter_subset_right : ((T ∩ P).card : ℝ) ≤ (P.card : ℝ)).trans hP
      calc _ ≤ y * 8 ^ c.ν * 8 ^ (n - c.ν) := by gcongr
        _ = y * 8 ^ n := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' h]
    linarith

/-- The constant of the atoms. -/
noncomputable def atomConst (c : CellScales) (Cg : ℝ) : ℝ := Cg * (1 / c.d 1 + 1 / √(c.a 1))

theorem atomConst_pos (hg : ScaleGrowth c.d c.a Cg) : 0 < atomConst c Cg := by
  have h1 := hg.d_pos 1 le_rfl
  have h2 := Real.sqrt_pos.mpr (hg.a_pos 1 le_rfl)
  have h3 := hg.one_le
  unfold atomConst; positivity

/-- The atoms of a cell that lie on given walls. -/
theorem norm_wall_atoms_le (hg : ScaleGrowth c.d c.a Cg) (hlam : 0 ≤ c.lam) {l n : ℕ} (hl : l ≤ n)
    (hn : n ≤ s.N) {T : Finset (Atom s.M s.p s.k)} {G : ℝ} (hG : 0 ≤ G)
    (hloss : scaleLoss s.N l / 8 ^ l ≤ G * (scaleLoss s.N n / 8 ^ n))
    (hT : ∀ x ∈ T, wallDist s.ω l (atomBase x) = 0) (hz : ∀ x ∈ T, markOf s c n x = 1) {y₁ y₂ : ℝ}
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (h1 : ((T \ spinAtoms s.M s.p s.k).card : ℝ) ≤ y₁ * 8 ^ n * s.k)
    (h2 : ((T ∩ spinAtoms s.M s.p s.k).card : ℝ) ≤ y₂ * 8 ^ n * s.p) (hy : y₂ ≤ y₁) :
    ∑ x ∈ T, weightedNorm (s.weightOf c n) (atom x (s.deviation x) : s.Series)
      ≤ 2 * G * y₁ * atomConst c Cg * c.lam := by
  have hCg := hg.one_le
  have hd := hg.d_pos 1 le_rfl
  have ha := Real.sqrt_pos.mpr (hg.a_pos 1 le_rfl)
  have hL := scaleLoss_pos s.N n
  have hWn := hg.bond_pos (Nat.one_le_two_pow (n := n))
  have hVn := hg.spin_pos (Nat.one_le_two_pow (n := n))
  have hWN := hg.bond_pos (Nat.one_le_two_pow (n := s.N))
  have hVN := hg.spin_pos (Nat.one_le_two_pow (n := s.N))
  have hW1 : c.d 1 ≤ Cg * bondScale c.d (2 ^ n) := by
    have := hg.bond_mono le_rfl (Nat.one_le_two_pow (n := n))
    simpa [bondScale] using this
  have hV1 : √(c.a 1) ≤ Cg * spinScale c.a (2 ^ n) := by
    have := hg.spin_mono le_rfl (Nat.one_le_two_pow (n := n))
    simpa [spinScale] using this
  have hshift : ∀ x ∈ T, shiftFactor s.ω s.N l (atomBase x) ≤ G * (scaleLoss s.N n / 8 ^ n) :=
    fun x hx => by
      refine le_trans ?_ hloss
      have h3 := shiftFactor_le s.ω s.N l (atomBase x)
      rw [hT x hx] at h3
      simpa using h3
  have hrad : ∀ x ∈ T, s.radius c n x ≤ s.baseRadius c x * (G * (scaleLoss s.N n / 8 ^ n)) := fun x hx =>
    (radius_le_base hg hlam hl x).trans
      (mul_le_mul_of_nonneg_left (hshift x hx) (baseRadius_nonneg hg hlam x))
  -- the general estimate for one atom
  have hone : ∀ (m : ℕ) (Wn WN e₁ : ℝ), 0 < Wn → 0 < WN → 0 < e₁ → e₁ ≤ Cg * Wn →
      2 * ((scaleLoss s.N n * (Wn / WN))⁻¹ * 1 * (c.lam / (m * WN) * (G * (scaleLoss s.N n / 8 ^ n))))
        ≤ 2 * G * Cg * c.lam / e₁ / 8 ^ n / m * 1 := by
    intro m Wn WN e₁ hWn' hWN' he hle
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have e1 : 2 * ((scaleLoss s.N n * (Wn / WN))⁻¹ * 1 * (c.lam / (m * WN) * (G * (scaleLoss s.N n / 8 ^ n))))
        = 2 * G * c.lam / 8 ^ n / m * (1 / Wn) := by field_simp
    have e2 : 1 / Wn ≤ Cg / e₁ := by rw [div_le_div_iff₀ hWn' he]; linarith
    rw [e1]
    calc 2 * G * c.lam / 8 ^ n / m * (1 / Wn) ≤ 2 * G * c.lam / 8 ^ n / m * (Cg / e₁) := by gcongr
      _ = _ := by ring
  have hmain := sum_atoms_le (T := T)
    (F := fun x => weightedNorm (s.weightOf c n) (atom x (s.deviation x) : s.Series)) (z := fun _ => 1)
    (A := 2 * G * Cg * c.lam / c.d 1 / 8 ^ n) (B := 2 * G * Cg * c.lam / √(c.a 1) / 8 ^ n)
    (c₁ := y₁ * 8 ^ n) (c₂ := y₂ * 8 ^ n) (by positivity) (by positivity) (by positivity) (by positivity)
    (fun x hx hxs => by
      rcases x with x | x
      · exact absurd (by simp [spinAtoms]) hxs
      change weightedNorm _ _ ≤ _
      rw [weightedNorm_atom, weightOf_inr, hz _ hx]
      refine le_trans ?_ (hone s.k _ _ _ hWn hWN hd hW1)
      have h3 := hrad _ hx
      have h4 := norm_deviation_le s (.inr x)
      have h5 := radius_nonneg hg hlam n (.inr x : Atom s.M s.p s.k)
      have h6 : 0 < topRatio (bondScale c.d) s.N n := div_pos hWn hWN
      exact mul_le_mul h4 (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity) (by norm_num))
    (fun x hx hxs => by
      rcases x with x | x
      swap
      · exact absurd hxs (by simp [spinAtoms])
      change weightedNorm _ _ ≤ _
      rw [weightedNorm_atom, weightOf_inl, hz _ hx]
      refine le_trans ?_ (hone s.p _ _ _ hVn hVN ha hV1)
      have h3 := hrad _ hx
      have h4 := norm_deviation_le s (.inl x)
      have h5 := radius_nonneg hg hlam n (.inl x : Atom s.M s.p s.k)
      have h6 : 0 < topRatio (spinScale c.a) s.N n := div_pos hVn hVN
      exact mul_le_mul h4 (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity) (by norm_num))
    (by simpa using h1) (by simpa using h2)
  refine hmain.trans ?_
  have h8 : (0 : ℝ) < 8 ^ n := by positivity
  calc y₁ * 8 ^ n * (2 * G * Cg * c.lam / c.d 1 / 8 ^ n)
        + y₂ * 8 ^ n * (2 * G * Cg * c.lam / √(c.a 1) / 8 ^ n)
      = 2 * G * Cg * c.lam * (y₁ / c.d 1 + y₂ / √(c.a 1)) := by field_simp
    _ ≤ 2 * G * Cg * c.lam * (y₁ / c.d 1 + y₁ / √(c.a 1)) := by gcongr
    _ = _ := by rw [atomConst]; ring

theorem scaleLoss_pred {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ s.N) :
    scaleLoss s.N (n - 1) / 8 ^ (n - 1) ≤ 16 * (scaleLoss s.N n / 8 ^ n) := by
  have h1 : scaleLoss s.N (n - 1) = scaleLoss s.N n * fineBase ^ 3 := by
    rw [scaleLoss, scaleLoss, ← pow_add]; congr 1; omega
  have h2 : (8 : ℝ) ^ n = 8 ^ (n - 1) * 8 := by rw [← pow_succ]; congr 1; omega
  have h3 : fineBase ^ 3 ≤ 2 := by
    rw [← fineBase_pow_hundred]; exact pow_le_pow_right₀ one_lt_fineBase.le (by norm_num)
  have hL := scaleLoss_pos s.N n
  rw [h1, h2]
  calc scaleLoss s.N n * fineBase ^ 3 / 8 ^ (n - 1) ≤ scaleLoss s.N n * 2 / 8 ^ (n - 1) := by gcongr
    _ = _ := by field_simp; norm_num

theorem wallDist_eq_zero_of_mem_wallAtoms {l : ℕ} {x : Atom s.M s.p s.k}
    (hx : x ∈ wallAtoms s.M s.p s.k s.ω l) : wallDist s.ω l (atomBase x) = 0 := by
  rw [wallDist_eq_zero_iff]
  have h1 := atomBase_mem_support x
  simp only [wallAtoms, mem_filter] at hx
  exact hx.2 _ h1

theorem markOf_eq_one_of_wall {l n : ℕ} (hν : c.ν ≤ l ∨ n ≤ c.ν) {x : Atom s.M s.p s.k}
    (hx : x ∈ wallAtoms s.M s.p s.k s.ω l) : markOf s c n x = 1 := by
  rw [markOf]
  split_ifs with h
  · rcases hν with h1 | h1
    · exact absurd hx (disjoint_left.mp (cellAtoms_wallAtoms_disjoint s.ω h1 c.q₀) h)
    · rw [Nat.sub_eq_zero_of_le h1, pow_zero]
  · rfl

/-- The atoms on the walls between the children of a cell. -/
theorem norm_new_le (hg : ScaleGrowth c.d c.a Cg) (hlam : 0 ≤ c.lam) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ s.N)
    (q : Site) :
    ∑ x ∈ s.newOf n q, weightedNorm (s.weightOf c n) (atom x (s.deviation x) : s.Series)
      ≤ 192 * atomConst c Cg * c.lam := by
  have hwall : ∀ x ∈ s.newOf n q, x ∈ wallAtoms s.M s.p s.k s.ω (n - 1) := fun x hx => (mem_inter.mp hx).2
  have hcell : s.newOf n q ⊆ s.atomsOf n q := inter_subset_left
  refine (norm_wall_atoms_le hg hlam (Nat.sub_le n 1) hn (G := 16) (by norm_num) (scaleLoss_pred hn1 hn)
    (fun x hx => wallDist_eq_zero_of_mem_wallAtoms (hwall x hx))
    (fun x hx => markOf_eq_one_of_wall (by omega) (hwall x hx)) (y₁ := 6) (y₂ := 1) (by norm_num)
    (by norm_num) ?_ ?_ (by norm_num)).trans (le_of_eq (by ring))
  · exact_mod_cast (card_le_card (sdiff_subset_sdiff hcell subset_rfl)).trans (card_bond_cellAtoms_le s.ω n q)
  · rw [one_mul]
    exact_mod_cast (card_le_card (inter_subset_inter hcell subset_rfl)).trans (card_spin_cellAtoms_le s.ω n q)

/-- The atoms on the walls of the top scale. -/
theorem norm_wall_le (hg : ScaleGrowth c.d c.a Cg) (hlam : 0 ≤ c.lam) (hν : c.ν ≤ s.N) {CM : ℝ}
    (hM : (s.M : ℝ) + 1 ≤ CM * 2 ^ s.N) :
    ∑ x ∈ wallAtoms s.M s.p s.k s.ω s.N, weightedNorm (s.weightOf c s.N) (atom x (s.deviation x) : s.Series)
      ≤ 48 * CM ^ 3 * atomConst c Cg * c.lam := by
  have hM0 : (0 : ℝ) ≤ s.M := Nat.cast_nonneg _
  have hCM : 0 ≤ CM := by
    by_contra h
    have : CM * 2 ^ s.N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.mp h).le (by positivity)
    linarith
  have hcube : ((cube s.M).card : ℝ) ≤ 8 * CM ^ 3 * 8 ^ s.N := by
    have h1 : (cube s.M).card = (2 * s.M + 1) ^ 3 := by
      rw [cube, Fintype.card_piFinset]
      simp only [Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
      congr 1; omega
    rw [h1]
    push_cast
    calc (2 * (s.M : ℝ) + 1) ^ 3 ≤ (2 * (CM * 2 ^ s.N)) ^ 3 := by gcongr; linarith
      _ = 8 * CM ^ 3 * ((2 : ℝ) ^ s.N) ^ 3 := by ring
      _ = 8 * CM ^ 3 * 8 ^ s.N := by rw [← pow_mul, mul_comm s.N 3, pow_mul]; norm_num
  refine (norm_wall_atoms_le hg hlam le_rfl le_rfl (G := 1) zero_le_one (by rw [one_mul])
    (fun x hx => wallDist_eq_zero_of_mem_wallAtoms hx)
    (fun x hx => markOf_eq_one_of_wall (Or.inl hν) hx) (y₁ := 24 * CM ^ 3) (y₂ := 8 * CM ^ 3)
    (by positivity) (by positivity) ?_ ?_ (by nlinarith [pow_nonneg hCM 3])).trans (le_of_eq (by ring))
  · have h1 : (wallAtoms s.M s.p s.k s.ω s.N \ spinAtoms s.M s.p s.k).card ≤ 3 * (cube s.M).card * s.k := by
      have h2 : wallAtoms s.M s.p s.k s.ω s.N \ spinAtoms s.M s.p s.k
          ⊆ (univ : Finset (boxBonds s.M × Fin s.k)).map ⟨Sum.inr, Sum.inr_injective⟩ := fun x hx => by
        rcases x with x | x
        · exact absurd (by simp [spinAtoms]) (mem_sdiff.mp hx).2
        · simp
      refine (card_le_card h2).trans ?_
      rw [card_map, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_)
      rw [card_product, card_univ, Fintype.card_fin, mul_comm]
    calc ((wallAtoms s.M s.p s.k s.ω s.N \ spinAtoms s.M s.p s.k).card : ℝ) ≤ 3 * (cube s.M).card * s.k := by
          exact_mod_cast h1
      _ ≤ 3 * (8 * CM ^ 3 * 8 ^ s.N) * s.k := by gcongr
      _ = _ := by ring
  · have h1 : (wallAtoms s.M s.p s.k s.ω s.N ∩ spinAtoms s.M s.p s.k).card ≤ (cube s.M).card * s.p := by
      have h2 : wallAtoms s.M s.p s.k s.ω s.N ∩ spinAtoms s.M s.p s.k
          ⊆ (univ : Finset (cube s.M × Fin s.p)).map ⟨Sum.inl, Sum.inl_injective⟩ := fun x hx => by
        rcases x with x | x
        · simp
        · exact absurd (mem_inter.mp hx).2 (by simp [spinAtoms])
      refine (card_le_card h2).trans ?_
      rw [card_map, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    calc ((wallAtoms s.M s.p s.k s.ω s.N ∩ spinAtoms s.M s.p s.k).card : ℝ) ≤ (cube s.M).card * s.p := by
          exact_mod_cast h1
      _ ≤ 8 * CM ^ 3 * 8 ^ s.N * s.p := by gcongr

/-! ### The linear terms -/

/-- The mean over a cell of the deviation of one of its atoms. -/
theorem norm_mean_deviation_le (hc : CellContraction s.box s.w c.d c.a CH (2 ^ (s.N - 1)))
    (hg : ScaleGrowth c.d c.a Cg) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ s.N) {q : Site}
    (hQ : gridClosure s.ω n q ⊆ s.box) {x : Atom s.M s.p s.k} (hx : x ∈ s.atomsOf n q) :
    ‖cellMean s.w (gridCell s.ω n q) (s.deviation x)‖
        ≤ 2 * CH * (√(c.a (max 1 (wallDist s.ω n (atomBase x)))) / √(c.a 1)) ∧
      (x ∉ spinAtoms s.M s.p s.k → ‖cellMean s.w (gridCell s.ω n q) (s.deviation x)‖
        ≤ 2 * CH * (c.d (max 1 (wallDist s.ω n (atomBase x))) / c.d 1)) := by
  have hCH := hc.one_le
  have hd := hg.d_pos 1 le_rfl
  have ha := Real.sqrt_pos.mpr (hg.a_pos 1 le_rfl)
  have hdev := norm_deviation_le s x
  have hle := norm_cellMean_le s.weight.pos (gridCell s.ω n q) (s.deviation x)
  set D := wallDist s.ω n (atomBase x) with hD
  rcases Nat.eq_zero_or_pos D with h0 | h0
  · rw [h0, max_eq_left (Nat.zero_le 1), div_self ha.ne', div_self hd.ne', mul_one]
    exact ⟨by linarith, fun _ => by linarith⟩
  rw [max_eq_right h0]
  have hbase : atomBase x ∈ gridCell s.ω n q := by
    rcases (atomSupport_subset s.ω n q hx (atomBase_mem_support x)).2 with h1 | h1
    · exact h1
    · exact absurd ((wallDist_eq_zero_iff s.ω n _).mpr h1.1) (by omega)
  have hDtop : D ≤ 2 ^ (s.N - 1) := (wallDist_le_half hn1 _).trans
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hsub : closedCube (atomBase x) D ⊆ s.box := (closedCube_wallDist_subset hbase).trans hQ
  have htower : cellMean s.w (gridCell s.ω n q) (s.deviation x)
      = cellMean s.w (gridCell s.ω n q) (cellMean s.w (openCube (atomBase x) D) (s.deviation x)) :=
    (cellMean_cellMean s.weight.pos (openCube_wallDist_subset hbase) _).symm
  have hsupp : atomSupport x ⊆ closedCube (atomBase x) 1 := fun y hy => by
    rw [mem_closedCube, Nat.cast_one]
    rcases x with x | x
    · simp only [atomSupport, mem_singleton] at hy
      rw [hy]; simp [atomBase]
    · simp only [atomSupport, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · simp [atomBase]
      · rw [atomBase, bondEnd, dist_eq_norm, add_sub_cancel_left, pi_norm_le_iff_of_nonneg zero_le_one]
        intro j
        rcases eq_or_ne j (x.1 : Site × Fin 3).2 with rfl | hj
        · simp
        · simp [Pi.single_eq_of_ne hj]
  have hloc : s.deviation x ∈ localRing s.box (closedCube (atomBase x) 1) :=
    Subring.sub_mem _ (localRing_mono hsupp (value_mem s x))
      (localRing_mono (empty_subset _) (cellMean_full_mem s.w (s.value x)))
  have hdev0 := cellMean_deviation s x
  rw [htower]
  constructor
  · refine (norm_cellMean_le s.weight.pos _ _).trans ((hc.odd _ 1 D le_rfl h0 hDtop hsub _ hloc hdev0).trans ?_)
    calc CH * (√(c.a D) / √(c.a 1)) * ‖s.deviation x‖ ≤ CH * (√(c.a D) / √(c.a 1)) * 2 := by gcongr
      _ = _ := by ring
  · intro hxs
    have heven : flipHom s.box (s.deviation x) = s.deviation x := by
      have h1 : flipHom s.box (s.value x) = s.value x := by rw [flipHom_value, if_neg hxs]
      rw [deviation, map_sub, h1, average, ← cellMean_flipHom s.weight.flip, h1]
    have hdD := hg.d_pos D h0
    refine (norm_cellMean_le s.weight.pos _ _).trans
      ((hc.even _ 1 D le_rfl h0 hDtop hsub _ hloc hdev0 heven).trans ?_)
    calc CH * (c.d D / c.d 1) * ‖s.deviation x‖ ≤ CH * (c.d D / c.d 1) * 2 := by gcongr
      _ = _ := by ring

/-- The linear terms of the atoms of a cell. -/
theorem norm_linear_le (hg : ScaleGrowth c.d c.a Cg)
    (hc : CellContraction s.box s.w c.d c.a CH (2 ^ (s.N - 1))) (hlam : 0 ≤ c.lam) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n ≤ s.N) {q : Site} (hQ : gridClosure s.ω n q ⊆ s.box) :
    ∑ x ∈ s.atomsOf n q, weightedNorm (s.weightOf c n) (s.meanCell n q (atom x (s.deviation x)))
      ≤ 24 * CH * atomConst c Cg * c.lam := by
  have hCg := hg.one_le
  have hCH := hc.one_le
  have hd := hg.d_pos 1 le_rfl
  have ha := Real.sqrt_pos.mpr (hg.a_pos 1 le_rfl)
  have hL := scaleLoss_pos s.N n
  have hWn := hg.bond_pos (Nat.one_le_two_pow (n := n))
  have hVn := hg.spin_pos (Nat.one_le_two_pow (n := n))
  have hWN := hg.bond_pos (Nat.one_le_two_pow (n := s.N))
  have hVN := hg.spin_pos (Nat.one_le_two_pow (n := s.N))
  have hatom : ∀ x, s.meanCell n q (atom x (s.deviation x))
      = atom x (cellMean s.w (gridCell s.ω n q) (s.deviation x)) := fun x => by
    funext S
    rw [show s.meanCell n q (atom x (s.deviation x)) S
      = cellMean s.w (gridCell s.ω n q) ((atom x (s.deviation x) : s.Series) S) from seriesMean_apply _ _ _ _]
    by_cases hS : S = {x}
    · simp [atom, hS]
    · simp only [atom, if_neg hS]
      rw [← cellMeanHom_apply, map_zero]
  -- the general estimate for one atom, for a scale function `W ρ = ρ³ g ρ`
  have hone : ∀ (m D : ℕ) (W g : ℕ → ℝ) (z y ρ : ℝ), (∀ r, W r = (r : ℝ) ^ 3 * g r) → 1 ≤ D →
      0 < g 1 → 0 ≤ g D → 0 < W (2 ^ n) → 0 < W (2 ^ s.N) → W D ≤ Cg * W (2 ^ n) → 0 ≤ z → 0 ≤ ρ → 0 ≤ y →
      y ≤ 2 * CH * (g D / g 1) → ρ ≤ c.lam / (m * W (2 ^ s.N)) * (scaleLoss s.N n * (D : ℝ) ^ 3 / 8 ^ n) →
      y * ((scaleLoss s.N n * topRatio W s.N n)⁻¹ * z * ρ)
        ≤ 2 * CH * Cg * c.lam / g 1 / 8 ^ n / m * z := by
    intro m D W g z y ρ hW hD hg1 hgD hWn' hWN' hWD hz hρ hy hy' hρ'
    have h6 : 0 < topRatio W s.N n := div_pos hWn' hWN'
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have : ρ = 0 := le_antisymm (by simpa using hρ') hρ
      rw [this]; simp
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    calc y * ((scaleLoss s.N n * topRatio W s.N n)⁻¹ * z * ρ)
        ≤ 2 * CH * (g D / g 1) * ((scaleLoss s.N n * topRatio W s.N n)⁻¹ * z
          * (c.lam / (m * W (2 ^ s.N)) * (scaleLoss s.N n * (D : ℝ) ^ 3 / 8 ^ n))) := by gcongr
      _ = 2 * CH * c.lam / g 1 / 8 ^ n / m * z * (((D : ℝ) ^ 3 * g D) / W (2 ^ n)) := by
          rw [topRatio]; field_simp
      _ ≤ 2 * CH * c.lam / g 1 / 8 ^ n / m * z * Cg := by
          have : ((D : ℝ) ^ 3 * g D) / W (2 ^ n) ≤ Cg := by rw [← hW, div_le_iff₀ hWn']; exact hWD
          gcongr
      _ = _ := by ring
  have hD2 : ∀ x : Atom s.M s.p s.k, max 1 (wallDist s.ω n (atomBase x)) ≤ 2 ^ n := fun x =>
    max_le Nat.one_le_two_pow ((wallDist_le_half hn1 _).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n 1)))
  have hrad : ∀ x : Atom s.M s.p s.k, s.radius c n x ≤ s.baseRadius c x
      * (scaleLoss s.N n * ((max 1 (wallDist s.ω n (atomBase x)) : ℕ) : ℝ) ^ 3 / 8 ^ n) := fun x => by
    refine (radius_le_base hg hlam le_rfl x).trans
      (mul_le_mul_of_nonneg_left ?_ (baseRadius_nonneg hg hlam x))
    have := shiftFactor_le s.ω s.N n (atomBase x)
    push_cast
    exact this
  have hmain := sum_atoms_le (T := s.atomsOf n q)
    (F := fun x => weightedNorm (s.weightOf c n) (s.meanCell n q (atom x (s.deviation x))))
    (z := markOf s c n)
    (A := 2 * CH * Cg * c.lam / c.d 1 / 8 ^ n) (B := 2 * CH * Cg * c.lam / √(c.a 1) / 8 ^ n)
    (c₁ := 12 * 8 ^ n) (c₂ := 2 * 8 ^ n) (by positivity) (by positivity) (by positivity) (by positivity)
    (fun x hx hxs => by
      have h7 := (norm_mean_deviation_le hc hg hn1 hn hQ hx).2 hxs
      rcases x with x | x
      · exact absurd (by simp [spinAtoms]) hxs
      change weightedNorm _ _ ≤ _
      rw [hatom, weightedNorm_atom, weightOf_inr]
      exact hone s.k _ (bondScale c.d) c.d _ _ _ (fun _ => rfl) (le_max_left _ _) hd
        (hg.d_pos _ (le_max_left _ _)).le hWn hWN (hg.bond_mono (le_max_left _ _) (hD2 _))
        (markOf_nonneg n _) (radius_nonneg hg hlam n _) (norm_nonneg _) h7 (hrad _))
    (fun x hx hxs => by
      have h7 := (norm_mean_deviation_le hc hg hn1 hn hQ hx).1
      rcases x with x | x
      swap
      · exact absurd hxs (by simp [spinAtoms])
      change weightedNorm _ _ ≤ _
      rw [hatom, weightedNorm_atom, weightOf_inl]
      exact hone s.p _ (spinScale c.a) (fun r => √(c.a r)) _ _ _ (fun _ => rfl) (le_max_left _ _) ha
        (Real.sqrt_nonneg _) hVn hVN (hg.spin_mono (le_max_left _ _) (hD2 _))
        (markOf_nonneg n _) (radius_nonneg hg hlam n _) (norm_nonneg _) h7 (hrad _))
    (by
      refine (sum_markOf_le (y := 6 * s.k) _ (s.atomsOf c.ν c.q₀ \ spinAtoms s.M s.p s.k) (by positivity)
        (fun x hx h => mem_sdiff.mpr ⟨h, (mem_sdiff.mp hx).2⟩) ?_ ?_).trans (le_of_eq (by ring))
      · calc _ ≤ ((6 * 8 ^ n * s.k : ℕ) : ℝ) := by exact_mod_cast card_bond_cellAtoms_le s.ω n q
          _ = _ := by push_cast; ring
      · calc _ ≤ ((6 * 8 ^ c.ν * s.k : ℕ) : ℝ) := by exact_mod_cast card_bond_cellAtoms_le s.ω c.ν c.q₀
          _ = _ := by push_cast; ring)
    (by
      refine (sum_markOf_le (y := s.p) _ (s.atomsOf c.ν c.q₀ ∩ spinAtoms s.M s.p s.k) (by positivity)
        (fun x hx h => mem_inter.mpr ⟨h, (mem_inter.mp hx).2⟩) ?_ ?_).trans (le_of_eq (by ring))
      · calc _ ≤ ((8 ^ n * s.p : ℕ) : ℝ) := by exact_mod_cast card_spin_cellAtoms_le s.ω n q
          _ = _ := by push_cast; ring
      · calc _ ≤ ((8 ^ c.ν * s.p : ℕ) : ℝ) := by exact_mod_cast card_spin_cellAtoms_le s.ω c.ν c.q₀
          _ = _ := by push_cast; ring)
  refine hmain.trans ?_
  have h8 : (0 : ℝ) < 8 ^ n := by positivity
  calc 12 * 8 ^ n * (2 * CH * Cg * c.lam / c.d 1 / 8 ^ n) + 2 * 8 ^ n * (2 * CH * Cg * c.lam / √(c.a 1) / 8 ^ n)
      = 24 * CH * Cg * c.lam * (1 / c.d 1) + 4 * CH * Cg * c.lam * (1 / √(c.a 1)) := by field_simp; ring
    _ ≤ 24 * CH * Cg * c.lam * (1 / c.d 1) + 24 * CH * Cg * c.lam * (1 / √(c.a 1)) := by gcongr; norm_num
    _ = _ := by rw [atomConst]; ring

end CellSetup

end IsingMag
