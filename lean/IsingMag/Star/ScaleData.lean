-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Star.CellMean
public import IsingMag.Star.GridCubes
public import IsingMag.Star.RandomShift
public import IsingMag.Star.Weights

/-!
# The scales of the recursion and one contraction step

* `ScaleGrowth d a Cg`: the growth of `ρ³ d ρ` and `ρ³ √(a ρ)`.
* `CellContraction Λ w d a CH top`: the mean over a cube of radius `ρ` contracts centred functions of the
  spins in a cube of radius `u` by `√(a ρ / a u)`, and even ones by `d ρ / d u`.
* `scaleRatios`: the numbers `alpha`, `gamma` of the weights.
* `norm_cellMean_child_le`: the contraction from a cell to a larger one, and `gain_le`: the weights.
-/

@[expose] public section

open Finset

namespace IsingMag

/-- `ρ³ d ρ`. -/
noncomputable def bondScale (d : ℕ → ℝ) (ρ : ℕ) : ℝ := (ρ : ℝ) ^ 3 * d ρ

/-- `ρ³ √(a ρ)`. -/
noncomputable def spinScale (a : ℕ → ℝ) (ρ : ℕ) : ℝ := (ρ : ℝ) ^ 3 * √(a ρ)

/-- The growth of the two scale functions. -/
structure ScaleGrowth (d a : ℕ → ℝ) (Cg : ℝ) : Prop where
  one_le : 1 ≤ Cg
  d_pos : ∀ ρ, 1 ≤ ρ → 0 < d ρ
  a_pos : ∀ ρ, 1 ≤ ρ → 0 < a ρ
  bond_lower : ∀ u ρ : ℕ, 1 ≤ u → u ≤ ρ →
    bondScale d u ≤ Cg * ((u : ℝ) / ρ) ^ (28 / 100 : ℝ) * bondScale d ρ
  bond_upper : ∀ u ρ : ℕ, 1 ≤ u → u ≤ ρ →
    bondScale d ρ ≤ Cg * ((ρ : ℝ) / u) ^ (201 / 100 : ℝ) * bondScale d u
  spin_lower : ∀ u ρ : ℕ, 1 ≤ u → u ≤ ρ →
    spinScale a u ≤ Cg * ((u : ℝ) / ρ) ^ (225 / 100 : ℝ) * spinScale a ρ
  spin_upper : ∀ u ρ : ℕ, 1 ≤ u → u ≤ ρ →
    spinScale a ρ ≤ Cg * ((ρ : ℝ) / u) ^ (300 / 100 : ℝ) * spinScale a u

/-- The contraction of the means over cubes. -/
structure CellContraction (Λ : Finset Site) (w : (Λ → Bool) → ℝ) (d a : ℕ → ℝ) (CH : ℝ) (top : ℕ) :
    Prop where
  one_le : 1 ≤ CH
  odd : ∀ (x : Site) (u ρ : ℕ), 1 ≤ u → u ≤ ρ → ρ ≤ top → closedCube x ρ ⊆ Λ →
    ∀ f ∈ localRing Λ (closedCube x u), cellMean w Λ f = 0 →
      ‖cellMean w (openCube x ρ) f‖ ≤ CH * (√(a ρ) / √(a u)) * ‖f‖
  even : ∀ (x : Site) (u ρ : ℕ), 1 ≤ u → u ≤ ρ → ρ ≤ top → closedCube x ρ ⊆ Λ →
    ∀ f ∈ localRing Λ (closedCube x u), cellMean w Λ f = 0 → flipHom Λ f = f →
      ‖cellMean w (openCube x ρ) f‖ ≤ CH * (d ρ / d u) * ‖f‖

variable {d a : ℕ → ℝ} {Cg CH : ℝ}

theorem ScaleGrowth.bond_pos (hg : ScaleGrowth d a Cg) {ρ : ℕ} (hρ : 1 ≤ ρ) : 0 < bondScale d ρ := by
  have h1 := hg.d_pos ρ hρ
  have h2 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  unfold bondScale; positivity

theorem ScaleGrowth.spin_pos (hg : ScaleGrowth d a Cg) {ρ : ℕ} (hρ : 1 ≤ ρ) : 0 < spinScale a ρ := by
  have h1 := Real.sqrt_pos.mpr (hg.a_pos ρ hρ)
  have h2 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  unfold spinScale; positivity

private theorem ratio_rpow_le_one {u ρ : ℕ} (hu : 1 ≤ u) (h : u ≤ ρ) {y : ℝ} (hy : 0 ≤ y) :
    ((u : ℝ) / ρ) ^ y ≤ 1 := by
  have h1 : (0 : ℝ) < ρ := by exact_mod_cast hu.trans h
  exact Real.rpow_le_one (by positivity) (by rw [div_le_one h1]; exact_mod_cast h) hy

theorem ScaleGrowth.bond_mono (hg : ScaleGrowth d a Cg) {u ρ : ℕ} (hu : 1 ≤ u) (h : u ≤ ρ) :
    bondScale d u ≤ Cg * bondScale d ρ := by
  have h0 := hg.one_le
  have h1 := (hg.bond_pos (hu.trans h)).le
  calc bondScale d u ≤ Cg * ((u : ℝ) / ρ) ^ (28 / 100 : ℝ) * bondScale d ρ := hg.bond_lower u ρ hu h
    _ ≤ Cg * 1 * bondScale d ρ := by gcongr; exact ratio_rpow_le_one hu h (by norm_num)
    _ = _ := by ring

theorem ScaleGrowth.spin_mono (hg : ScaleGrowth d a Cg) {u ρ : ℕ} (hu : 1 ≤ u) (h : u ≤ ρ) :
    spinScale a u ≤ Cg * spinScale a ρ := by
  have h0 := hg.one_le
  have h1 := (hg.spin_pos (hu.trans h)).le
  calc spinScale a u ≤ Cg * ((u : ℝ) / ρ) ^ (225 / 100 : ℝ) * spinScale a ρ := hg.spin_lower u ρ hu h
    _ ≤ Cg * 1 * spinScale a ρ := by gcongr; exact ratio_rpow_le_one hu h (by norm_num)
    _ = _ := by ring

private theorem two_ratio {u : ℕ} (hu : 1 ≤ u) {y : ℝ} (hy : y ≤ 3) :
    (((2 * u : ℕ) : ℝ) / u) ^ y ≤ 8 := by
  have h1 : (0 : ℝ) < u := by exact_mod_cast hu
  have h2 : ((2 * u : ℕ) : ℝ) / u = 2 := by push_cast; field_simp
  rw [h2]
  calc (2 : ℝ) ^ y ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hy
    _ = 8 := by norm_num

theorem ScaleGrowth.bond_double (hg : ScaleGrowth d a Cg) {u : ℕ} (hu : 1 ≤ u) :
    bondScale d (2 * u) ≤ 8 * Cg * bondScale d u := by
  have h0 := hg.one_le
  have h1 := (hg.bond_pos hu).le
  calc bondScale d (2 * u) ≤ Cg * (((2 * u : ℕ) : ℝ) / u) ^ (201 / 100 : ℝ) * bondScale d u :=
        hg.bond_upper u (2 * u) hu (by omega)
    _ ≤ Cg * 8 * bondScale d u := by gcongr; exact two_ratio hu (by norm_num)
    _ = _ := by ring

theorem ScaleGrowth.spin_double (hg : ScaleGrowth d a Cg) {u : ℕ} (hu : 1 ≤ u) :
    spinScale a (2 * u) ≤ 8 * Cg * spinScale a u := by
  have h0 := hg.one_le
  have h1 := (hg.spin_pos hu).le
  calc spinScale a (2 * u) ≤ Cg * (((2 * u : ℕ) : ℝ) / u) ^ (300 / 100 : ℝ) * spinScale a u :=
        hg.spin_upper u (2 * u) hu (by omega)
    _ ≤ Cg * 8 * spinScale a u := by gcongr; exact two_ratio hu (by norm_num)
    _ = _ := by ring

/-! ### The ratios of the scales -/

/-- The scale function at `2 ^ n` relative to the top scale. -/
noncomputable def topRatio (W : ℕ → ℝ) (N n : ℕ) : ℝ := W (2 ^ n) / W (2 ^ N)

theorem fineBase_pow_mul (k m : ℕ) : fineBase ^ (k * m) = ((2 : ℝ) ^ m) ^ ((k : ℝ) / 100) := by
  rw [fineBase, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) m,
    ← Real.rpow_mul (by norm_num)]
  congr 1
  push_cast
  ring

private theorem pow_ratio_up {i n : ℕ} (h : i ≤ n) (k : ℕ) :
    (((2 ^ n : ℕ) : ℝ) / ((2 ^ i : ℕ) : ℝ)) ^ ((k : ℝ) / 100) = fineBase ^ (k * (n - i)) := by
  rw [fineBase_pow_mul]
  congr 1
  push_cast
  rw [div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel h]

private theorem pow_ratio_down {i n : ℕ} (h : i ≤ n) (k : ℕ) :
    (((2 ^ i : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) ^ ((k : ℝ) / 100) = (fineBase ^ (k * (n - i)))⁻¹ := by
  rw [← pow_ratio_up h, ← Real.inv_rpow (by positivity), inv_div]

theorem scaleRatios (hg : ScaleGrowth d a Cg) (N : ℕ) :
    ScaleRatios N Cg (topRatio (bondScale d) N) (topRatio (spinScale a) N) := by
  have h2 : ∀ n : ℕ, 1 ≤ 2 ^ n := fun n => Nat.one_le_two_pow
  have hb : ∀ n : ℕ, 0 < bondScale d (2 ^ n) := fun n => hg.bond_pos (h2 n)
  have hs : ∀ n : ℕ, 0 < spinScale a (2 ^ n) := fun n => hg.spin_pos (h2 n)
  have hle : ∀ {i n : ℕ}, i ≤ n → 2 ^ i ≤ 2 ^ n := fun h => Nat.pow_le_pow_right (by norm_num) h
  have hdiv : ∀ {x y z c : ℝ}, 0 < z → x ≤ c * y → x / z ≤ c * (y / z) := fun {x y z c} hz h => by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h hz.le
  refine ⟨hg.one_le, fun n _ => div_pos (hb n) (hb N), fun n _ => div_pos (hs n) (hs N),
    div_self (hb N).ne', div_self (hs N).ne', fun i n hin _ => ?_, fun i n hin _ => ?_,
    fun i n hin _ => ?_, fun i n hin _ => ?_⟩
  · have h1 := hg.bond_lower _ _ (h2 i) (hle hin)
    have h3 := pow_ratio_down hin 28
    push_cast at h1 h3
    rw [h3] at h1
    exact hdiv (hb N) h1
  · have h1 := hg.bond_upper _ _ (h2 i) (hle hin)
    have h3 := pow_ratio_up hin 201
    push_cast at h1 h3
    rw [h3] at h1
    exact hdiv (hb N) h1
  · have h1 := hg.spin_lower _ _ (h2 i) (hle hin)
    have h3 := pow_ratio_down hin 225
    push_cast at h1 h3
    rw [h3] at h1
    exact hdiv (hs N) h1
  · have h1 := hg.spin_upper _ _ (h2 i) (hle hin)
    have h3 := pow_ratio_up hin 300
    push_cast at h1 h3
    rw [h3] at h1
    exact hdiv (hs N) h1

/-! ### One contraction step -/

theorem cell_union_outerShell_subset (ω : Site) (n : ℕ) (q : Site) :
    gridCell ω n q ∪ outerShell (gridCell ω n q) ⊆ gridClosure ω n q := by
  refine union_subset (gridCell_subset_gridClosure ω n q) fun y hy => ?_
  obtain ⟨x, hx, hxy⟩ := mem_biUnion.mp (mem_sdiff.mp hy).1
  exact mem_gridClosure_of_adjacent hx (mem_neighbours.mp hxy)

/-- The mean over a cell `q` of a centred function of the spins on the boundary of a smaller cell `q'`. -/
theorem norm_cellMean_child_le {Λ : Finset Site} {w : (Λ → Bool) → ℝ} (hw : ∀ σ, 0 < w σ) {N : ℕ}
    (hc : CellContraction Λ w d a CH (2 ^ (N - 1))) {ω : Site} {i n : ℕ} (hi : 1 ≤ i) (hin : i < n)
    (hn : n ≤ N) {q q' : Site} (hq : q' ∈ gridDesc (n - i) q) (hQ : gridClosure ω n q ⊆ Λ)
    {f : (Λ → Bool) → ℝ} (hf : f ∈ localRing Λ (outerShell (gridCell ω i q'))) (h0 : cellMean w Λ f = 0) :
    ‖cellMean w (gridCell ω n q) f‖ ≤ CH * (√(a (wallDist ω n (cellCentre ω i q')))
        / √(a (2 ^ (i - 1)))) * ‖f‖ ∧
      (flipHom Λ f = f → ‖cellMean w (gridCell ω n q) f‖
        ≤ CH * (d (wallDist ω n (cellCentre ω i q')) / d (2 ^ (i - 1))) * ‖f‖) := by
  set c := cellCentre ω i q' with hcdef
  set D := wallDist ω n c with hD
  have hcQ : c ∈ gridCell ω n q := gridCell_subset_of_mem_gridDesc ω hin.le hq (cellCentre_mem ω hi q')
  have hDtop : D ≤ 2 ^ (N - 1) := (wallDist_le_half (hi.trans hin.le) c).trans
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have huD : 2 ^ (i - 1) ≤ D := le_wallDist_cellCentre ω hi hin.le q'
  have hsub : closedCube c D ⊆ Λ := (closedCube_wallDist_subset hcQ).trans hQ
  have hf' : f ∈ localRing Λ (closedCube c (2 ^ (i - 1))) := by
    refine localRing_mono ?_ hf
    rw [closedCube_cellCentre ω hi q']
    exact subset_union_right.trans (cell_union_outerShell_subset ω i q')
  have htower : cellMean w (gridCell ω n q) f
      = cellMean w (gridCell ω n q) (cellMean w (openCube c D) f) :=
    (cellMean_cellMean hw (openCube_wallDist_subset hcQ) f).symm
  rw [htower]
  exact ⟨(norm_cellMean_le hw _ _).trans (hc.odd c _ D Nat.one_le_two_pow huD hDtop hsub f hf' h0),
    fun he => (norm_cellMean_le hw _ _).trans (hc.even c _ D Nat.one_le_two_pow huD hDtop hsub f hf' h0 he)⟩

/-- The factor of the random shift at a site at distance at most `2 D` from the walls. -/
theorem shiftFactor_le_of_le (ω : Site) (N n : ℕ) {x : Site} {D : ℕ} (hD : 1 ≤ D)
    (hx : wallDist ω n x ≤ 2 * D) : shiftFactor ω N n x ≤ scaleLoss N n * (8 * (D : ℝ) ^ 3) / 8 ^ n := by
  refine (shiftFactor_le ω N n x).trans ?_
  have hL : 0 < scaleLoss N n := pow_pos (by linarith [one_lt_fineBase]) _
  have h1 : max 1 (wallDist ω n x : ℝ) ≤ 2 * D := by
    refine max_le ?_ (by exact_mod_cast hx)
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have h2 : max 1 (wallDist ω n x : ℝ) ^ 3 ≤ 8 * (D : ℝ) ^ 3 := by
    calc max 1 (wallDist ω n x : ℝ) ^ 3 ≤ (2 * (D : ℝ)) ^ 3 := by gcongr
      _ = _ := by ring
  gcongr

/-- The gain of the weights, for a scale function `W ρ = ρ³ g ρ`. -/
theorem gain_le {W g : ℕ → ℝ} (hW : ∀ ρ, W ρ = (ρ : ℝ) ^ 3 * g ρ) (hg : ∀ ρ, 1 ≤ ρ → 0 < g ρ)
    (hCg : 1 ≤ Cg) (hCH : 0 ≤ CH) (hmono : ∀ u ρ, 1 ≤ u → u ≤ ρ → W u ≤ Cg * W ρ)
    (hdouble : ∀ u, 1 ≤ u → W (2 * u) ≤ 8 * Cg * W u) (ω : Site) {N i n : ℕ} (hi : 1 ≤ i) (hin : i < n)
    {x : Site} {D : ℕ} (hD : 2 ^ (i - 1) ≤ D) (hDn : D ≤ 2 ^ (n - 1)) (hx : wallDist ω n x ≤ 2 * D) :
    shiftFactor ω N n x * (CH * (g D / g (2 ^ (i - 1)))) * topRatio W N i
      ≤ 8 * CH * Cg ^ 2 * scaleLoss N n * ((8 : ℝ) ^ (n - i))⁻¹ * topRatio W N n := by
  set u := 2 ^ (i - 1) with hu
  have hu1 : 1 ≤ u := Nat.one_le_two_pow
  have hD1 : 1 ≤ D := hu1.trans hD
  have hWpos : ∀ ρ, 1 ≤ ρ → 0 < W ρ := fun ρ hρ => by
    have h1 := hg ρ hρ
    have h2 : (0 : ℝ) < ρ := by exact_mod_cast hρ
    rw [hW]; positivity
  have hL : 0 < scaleLoss N n := pow_pos (by linarith [one_lt_fineBase]) _
  have h2u : 2 * u = 2 ^ i := by rw [hu, ← pow_succ']; congr 1; omega
  have hgu := hg u hu1
  have hgD := hg D hD1
  have hWN := hWpos (2 ^ N) Nat.one_le_two_pow
  have h1 : W (2 ^ i) ≤ 8 * Cg * ((u : ℝ) ^ 3 * g u) := by
    rw [← h2u, ← hW]; exact hdouble u hu1
  have h2 : (D : ℝ) ^ 3 * g D ≤ Cg * W (2 ^ n) := by
    rw [← hW]
    exact hmono D _ hD1 (hDn.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have h3 : 8 * (u : ℝ) ^ 3 = 8 ^ i := by
    have : (8 : ℝ) ^ i = ((2 * u : ℕ) : ℝ) ^ 3 := by
      rw [h2u]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]; push_cast; ring
  have h4 : ((8 : ℝ) ^ (n - i))⁻¹ = 8 ^ i / 8 ^ n := by
    rw [inv_eq_one_div, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
    congr 1; omega
  have hWi := (hWpos (2 ^ i) Nat.one_le_two_pow).le
  unfold topRatio
  calc shiftFactor ω N n x * (CH * (g D / g u)) * (W (2 ^ i) / W (2 ^ N))
      ≤ scaleLoss N n * (8 * (D : ℝ) ^ 3) / 8 ^ n * (CH * (g D / g u))
          * (8 * Cg * ((u : ℝ) ^ 3 * g u) / W (2 ^ N)) := by
        gcongr
        exact shiftFactor_le_of_le ω N n hD1 hx
    _ = 8 * CH * Cg * scaleLoss N n * (8 * (u : ℝ) ^ 3) / 8 ^ n * ((D : ℝ) ^ 3 * g D) / W (2 ^ N) := by
        field_simp
    _ ≤ 8 * CH * Cg * scaleLoss N n * (8 * (u : ℝ) ^ 3) / 8 ^ n * (Cg * W (2 ^ n)) / W (2 ^ N) := by
        gcongr
    _ = _ := by rw [h3, h4]; ring

theorem bond_gain_le (hg : ScaleGrowth d a Cg) (hCH : 0 ≤ CH) (ω : Site) {N i n : ℕ} (hi : 1 ≤ i)
    (hin : i < n) {x : Site} {D : ℕ} (hD : 2 ^ (i - 1) ≤ D) (hDn : D ≤ 2 ^ (n - 1))
    (hx : wallDist ω n x ≤ 2 * D) :
    shiftFactor ω N n x * (CH * (d D / d (2 ^ (i - 1)))) * topRatio (bondScale d) N i
      ≤ 8 * CH * Cg ^ 2 * scaleLoss N n * ((8 : ℝ) ^ (n - i))⁻¹ * topRatio (bondScale d) N n :=
  gain_le (fun _ => rfl) hg.d_pos hg.one_le hCH (fun _ _ h1 h2 => hg.bond_mono h1 h2)
    (fun _ h => hg.bond_double h) ω hi hin hD hDn hx

theorem spin_gain_le (hg : ScaleGrowth d a Cg) (hCH : 0 ≤ CH) (ω : Site) {N i n : ℕ} (hi : 1 ≤ i)
    (hin : i < n) {x : Site} {D : ℕ} (hD : 2 ^ (i - 1) ≤ D) (hDn : D ≤ 2 ^ (n - 1))
    (hx : wallDist ω n x ≤ 2 * D) :
    shiftFactor ω N n x * (CH * (√(a D) / √(a (2 ^ (i - 1))))) * topRatio (spinScale a) N i
      ≤ 8 * CH * Cg ^ 2 * scaleLoss N n * ((8 : ℝ) ^ (n - i))⁻¹ * topRatio (spinScale a) N n :=
  gain_le (g := fun ρ => √(a ρ)) (fun _ => rfl) (fun ρ hρ => Real.sqrt_pos.mpr (hg.a_pos ρ hρ)) hg.one_le
    hCH (fun _ _ h1 h2 => hg.spin_mono h1 h2) (fun _ h => hg.spin_double h) ω hi hin hD hDn hx

end IsingMag
