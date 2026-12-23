-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.ResponseBounds

/-!
# Every even function responds like a multiple of a bond

* `ResponseLine`: far from `x`, a centred even function `f` of the spins near `x` has the same correlations
  as a multiple of one bond at `x`, up to a relative error that is a power of the ratio of the radii.  The
  multiple that belongs to the radius `r` serves all larger radii.
* `Reaches.abs_pair_le_of_part_zero`: a function without a part on the line at the level of `r` decays
  faster from there on.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {Δ E : ℝ}

/-- For admissible `(t, R)` and couplings in `[β_c - t, β_c]`, a centred even function near `x` responds
like a multiple of a bond at `x`, with a power error. -/
structure ResponseLine (δ₀ t₁ : ℝ) (R₁ : ℕ) (C ω : ℝ) : Prop where
  rate_pos : 0 < ω
  one_le : 1 ≤ C
  multiple : ∀ t R, Admissible δ₀ t₁ R₁ t R → ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J →
    ∀ x x', Adjacent x x' → ∀ u r : ℝ, 4 ≤ u → u ≤ r → C * r ≤ R → ∀ f : (Site → Bool) → ℝ,
      IsCentredEven (couplingState J : Measure (Site → Bool)) {y | ‖scaled 1 (y - x)‖ ≤ u} f →
        ∃ b : ℝ, |b| * predNorm J x x' u ≤ C * couplingNorm J f ∧
          ∀ r' : ℝ, r ≤ r' → C * r' ≤ R → ∀ g : (Site → Bool) → ℝ, IsLocal g →
            DependsOn g {y | r' ≤ ‖scaled 1 (y - x)‖} →
              |couplingMean J fun σ => (f σ - b * centred J (bondSpin x x') σ) * g σ|
                ≤ C * (u / r) ^ ω * (predNorm J x x' r' / predNorm J x x' u) * couplingNorm J f
                  * couplingNorm J g

theorem one_le_mul_inv_rpow {u r ω T : ℝ} (hu : 0 < u) (hr : 0 < r) (h : (r / u) ^ ω ≤ T) :
    1 ≤ T * (u / r) ^ ω := by
  have h1 : (r / u) ^ ω * (u / r) ^ ω = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_div_comm, mul_comm r u,
      div_self (by positivity), Real.one_rpow]
  rw [← h1]
  exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by positivity) _)

namespace RingData

variable {D : RingData} {J : Site → Site → ℝ} {x x' : Site} {m₁ : ℕ} {c : ℝ}

theorem predict_add_mul (J : Site → Site → ℝ) (S : Finset Site) {f g : (Site → Bool) → ℝ}
    (hf : IsLocal f) (hg : IsLocal g) (b : ℝ) :
    predict J S (fun σ => f σ + b * g σ) = fun σ => predict J S f σ + b * predict J S g σ := by
  funext τ
  rw [predict_add J S hf (hg.const_mul b), predict_const_mul]

theorem part_add_mul (h : D.Shape) (J : Site → Site → ℝ) (x : Site) (k : ℕ)
    {f g : (Site → Bool) → ℝ} (hf : IsLocal f) (hg : IsLocal g) (b : ℝ) :
    D.part J x k (fun σ => f σ + b * g σ) = D.part J x k f + b * D.part J x k g := by
  have hu := (h.isCentredEven_unit J x k).isLocal
  have h1 := ((isLocal_of_dependsOn (dependsOn_predict J (D.ring k x) f)).prod_mul hu).integrable
    (couplingState J : Measure (Site → Bool))
  have h2 := ((isLocal_of_dependsOn (dependsOn_predict J (D.ring k x) g)).prod_mul hu).integrable
    (couplingState J : Measure (Site → Bool))
  rw [part, part, part, predict_add_mul J _ hf hg, couplingMean, couplingMean, couplingMean,
    ← integral_const_mul, ← integral_add h1 (h2.const_mul b)]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  change (_ + _) * _ = _ * _ + _ * (_ * _)
  ring

theorem size_add_mul_le (J : Site → Site → ℝ) (x : Site) (k : ℕ) {f g : (Site → Bool) → ℝ}
    (hf : IsLocal f) (hg : IsLocal g) (b : ℝ) :
    D.size J x k (fun σ => f σ + b * g σ) ≤ D.size J x k f + |b| * D.size J x k g := by
  have h1 := isLocal_of_dependsOn (dependsOn_predict J (D.ring k x) f)
  have h2 := isLocal_of_dependsOn (dependsOn_predict J (D.ring k x) g)
  rw [size, size, size, predict_add_mul J _ hf hg, couplingNorm, couplingNorm, couplingNorm,
    ← stateNorm_const_mul]
  exact stateNorm_add_le h1 (h2.const_mul b)

/-- The ratio of the main line is bounded by the ratio of the predictions. -/
theorem Reaches.line_quot_le (h : D.Shape) (hJ : IsCoupling 0 criticalCoupling J) (hc : 0 < c)
    {u r : ℝ} (hu4 : 4 ≤ u) (hur : u ≤ r) (hr : D.Reaches E J x m₁ c r) (hx : Adjacent x x') :
    D.line J x (D.level r) / D.line J x (D.level u)
      ≤ 8 / (c * D.rho E ^ 2) * (predNorm J x x' r / predNorm J x x' u) := by
  have hu := hr.anti h hur
  have h1 := hu.predNorm_le h hJ hu4 hx
  have h2 := hr.le_predNorm h hJ hc (hu4.trans hur) hx
  have hDu := hu.predNorm_pos h hJ hc hu4 hx
  have hlu := hu.line_pos (k := D.level u) (by omega)
  have hlr := hr.line_pos (k := D.level r) (by omega)
  have hc0 : 0 < c * D.rho E ^ 2 := mul_pos hc (pow_pos h.rho_pos 2)
  rw [div_mul_div_comm, div_le_div_iff₀ hlu (mul_pos hc0 hDu)]
  have g1 := mul_le_mul h2 h1 hDu.le (le_trans (mul_nonneg hc0.le hlr.le) h2)
  linarith

/-- The exponent `log_L (3 / 2)` of the error. -/
noncomputable def lineExp (D : RingData) : ℝ := Real.log (3 / 2) / Real.log (D.ratio : ℝ)

theorem Shape.lineExp_pos (h : D.Shape) : 0 < D.lineExp :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by linarith [h.ratio_ge']))

theorem Shape.pow_lineExp (h : D.Shape) (j : ℕ) :
    ((D.ratio : ℝ) ^ j) ^ D.lineExp = (3 / 2 : ℝ) ^ j := by
  have hr := h.ratio_ge'
  rw [← Real.rpow_pow_comm (by linarith), Real.rpow_def_of_pos (by linarith), lineExp,
    mul_div_cancel₀ _ (Real.log_pos (by linarith)).ne', Real.exp_log (by norm_num)]

/-- The rate `2 / 3` per ring as a power of the ratio of the radii. -/
theorem Shape.two_thirds_pow_le (h : D.Shape) {u r : ℝ} (hu : 1 ≤ u) (hur : u ≤ r) :
    (2 / 3 : ℝ) ^ (D.level r - D.level u) ≤ D.spread ^ D.lineExp * (u / r) ^ D.lineExp := by
  have hsp := h.one_le_spread
  have h1 := Real.rpow_le_rpow (div_nonneg (by linarith) (by linarith))
    (h.ratio_le_pow_level hu hur) h.lineExp_pos.le
  rw [Real.mul_rpow (by linarith) (pow_nonneg (Nat.cast_nonneg _) _), h.pow_lineExp] at h1
  have h2 := one_le_mul_inv_rpow (by linarith) (by linarith) h1
  have h3 : (2 / 3 : ℝ) ^ (D.level r - D.level u) * (3 / 2) ^ (D.level r - D.level u) = 1 := by
    rw [← mul_pow]
    norm_num
  calc (2 / 3 : ℝ) ^ (D.level r - D.level u)
      ≤ (2 / 3 : ℝ) ^ (D.level r - D.level u)
        * (D.spread ^ D.lineExp * (3 / 2) ^ (D.level r - D.level u) * (u / r) ^ D.lineExp) :=
        le_mul_of_one_le_right (by positivity) h2
    _ = (2 / 3 : ℝ) ^ (D.level r - D.level u) * (3 / 2) ^ (D.level r - D.level u)
        * (D.spread ^ D.lineExp * (u / r) ^ D.lineExp) := by ring
    _ = _ := by rw [h3, one_mul]

/-- The constant in the approximation by a multiple of a bond. -/
noncomputable def lineConst (D : RingData) (E c : ℝ) (m₁ : ℕ) : ℝ :=
  32 / (c * D.rho E ^ 2)
    + 18 * D.spread ^ D.lineExp * (1 + 32 / c) * (8 / (c * D.rho E ^ 2) / D.rho E ^ 2)
    + D.pairConst E c * (D.spread * (D.ratio : ℝ) ^ (m₁ + 2)) ^ D.lineExp

theorem Shape.lineConst_parts (h : D.Shape) (hc : 0 < c) (m₁ : ℕ) :
    0 ≤ 32 / (c * D.rho E ^ 2) ∧
    0 ≤ 18 * D.spread ^ D.lineExp * (1 + 32 / c) * (8 / (c * D.rho E ^ 2) / D.rho E ^ 2) ∧
    0 ≤ D.pairConst E c * (D.spread * (D.ratio : ℝ) ^ (m₁ + 2)) ^ D.lineExp := by
  have hρ := h.rho_pos (E := E)
  have hsp : 0 < D.spread := by linarith [h.one_le_spread]
  have hP := h.pairConst_nonneg (E := E) hc
  refine ⟨by positivity, by positivity, by positivity⟩

/-- A function whose conditional mean has no part on the line at the level of `r` decays faster from
there on. -/
theorem Reaches.abs_pair_le_of_part_zero (h : D.Valid E) (hJ : IsCoupling 0 criticalCoupling J)
    (hc : 0 < c) {u r r' M : ℝ} (hu4 : 4 ≤ u) (hur : u ≤ r) (hr : r ≤ r')
    (hr' : D.Reaches E J x m₁ c r') (hx : Adjacent x x') (hlev : D.level u + 2 ≤ D.level r)
    {w g : (Site → Bool) → ℝ} (hw : IsCentredEven (couplingState J : Measure (Site → Bool))
      ((D.core (D.level u + 2) x ∪ D.ring (D.level u + 2) x : Finset Site) : Set Site) w)
    (hzero : D.part J x (D.level r) w = 0) (hM : D.size J x (D.level u + 2) w ≤ M)
    (hg : IsLocal g) (hg' : DependsOn g {y | r' ≤ ‖scaled 1 (y - x)‖}) :
    |couplingMean J fun σ => w σ * g σ|
      ≤ 18 * D.spread ^ D.lineExp * (8 / (c * D.rho E ^ 2) / D.rho E ^ 2) * (u / r) ^ D.lineExp
        * (predNorm J x x' r' / predNorm J x x' u) * M * couplingNorm J g := by
  have hs := h.toShape
  have hρ := hs.rho_pos (E := E)
  have hquot := hr'.line_quot_le hs hJ hc hu4 (hur.trans hr) hx
  have hlev' := hs.level_mono hr
  have hrate := hs.two_thirds_pow_le (show 1 ≤ u by linarith) hur
  have hng := stateNorm_nonneg (couplingState J : Measure (Site → Bool)) g
  obtain ⟨m, hm, -, hn, -⟩ := hr'
  have hlu := hn.line_pos (D.level u) (by omega)
  have hli := hn.line_pos (D.level u + 2) (by omega)
  have hll := hn.line_pos (D.level r) (by omega)
  have hll' := hn.line_pos (D.level r') (by omega)
  have hw' : IsCentredEven (couplingState J : Measure (Site → Bool))
      ((D.core (D.level r) x ∪ D.ring (D.level r) x : Finset Site) : Set Site) w :=
    hw.mono fun y hy => Finset.mem_coe.mpr (hs.subset hlev (Finset.mem_coe.mp hy))
  have h1 := hs.abs_couplingMean_mul_le hJ (hs.dependsOn hlev' hw'.dep) hg
    (hs.dependsOn_compl_core (by linarith) (by omega) hg')
  have h2 := hn.size_le (D.level r) (D.level r') hlev' (by omega) w hw'
  have h3 := hn.size_of_part_zero (D.level u + 2) (D.level r) hlev (by omega) w hw hzero
  have h4 := hn.pow_le_line hs (k := D.level u) 2 (by omega)
  have hM0 : 0 ≤ M := (size_nonneg _ _ _ _ _).trans hM
  -- the rate in terms of the radii
  have h5 : (2 / 3 : ℝ) ^ (D.level r - (D.level u + 2))
      ≤ 9 / 4 * (D.spread ^ D.lineExp * (u / r) ^ D.lineExp) := by
    have g1 : D.level r - D.level u = (D.level r - (D.level u + 2)) + 2 := by omega
    rw [g1, pow_add] at hrate
    linarith
  -- the main line from the ring of `f` to the last ring
  have h6 : D.line J x (D.level r') / D.line J x (D.level u + 2)
      ≤ 8 / (c * D.rho E ^ 2) / D.rho E ^ 2 * (predNorm J x x' r' / predNorm J x x' u) := by
    have g1 : D.line J x (D.level r') / D.line J x (D.level u + 2)
        ≤ D.line J x (D.level r') / (D.rho E ^ 2 * D.line J x (D.level u)) :=
      div_le_div_of_nonneg_left hll'.le (by positivity) h4
    have g2 : D.line J x (D.level r') / (D.rho E ^ 2 * D.line J x (D.level u))
        = D.line J x (D.level r') / D.line J x (D.level u) / D.rho E ^ 2 := by
      field_simp
    have g3 := div_le_div_of_nonneg_right hquot (show 0 ≤ D.rho E ^ 2 by positivity)
    rw [g2] at g1
    refine (g1.trans g3).trans (le_of_eq ?_)
    ring
  have hur0 : 0 ≤ (u / r) ^ D.lineExp :=
    Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
  have hsp0 : 0 ≤ D.spread ^ D.lineExp := Real.rpow_nonneg (by linarith [hs.one_le_spread]) _
  have h7 : D.size J x (D.level r') w
      ≤ 8 * (2 / 3) ^ (D.level r - (D.level u + 2))
        * (D.line J x (D.level r') / D.line J x (D.level u + 2)) * M := by
    calc D.size J x (D.level r') w
        ≤ 4 * (D.line J x (D.level r') / D.line J x (D.level r))
          * (2 * (2 / 3) ^ (D.level r - (D.level u + 2))
            * (D.line J x (D.level r) / D.line J x (D.level u + 2)) * M) := by
          refine h2.trans (mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity))
          exact mul_le_mul_of_nonneg_left hM (by positivity)
      _ = _ := by
          field_simp
          ring
  refine h1.trans (mul_le_mul_of_nonneg_right (h7.trans (mul_le_mul_of_nonneg_right ?_ hM0)) hng)
  have h8 := mul_le_mul h5 h6 (by positivity) (by positivity)
  calc 8 * (2 / 3 : ℝ) ^ (D.level r - (D.level u + 2))
        * (D.line J x (D.level r') / D.line J x (D.level u + 2))
      = 8 * ((2 / 3 : ℝ) ^ (D.level r - (D.level u + 2))
        * (D.line J x (D.level r') / D.line J x (D.level u + 2))) := by ring
    _ ≤ 8 * (9 / 4 * (D.spread ^ D.lineExp * (u / r) ^ D.lineExp)
        * (8 / (c * D.rho E ^ 2) / D.rho E ^ 2 * (predNorm J x x' r' / predNorm J x x' u))) :=
        mul_le_mul_of_nonneg_left h8 (by norm_num)
    _ = _ := by ring

/-- A centred even function near `x` responds like a multiple of a bond at `x`. -/
theorem Reaches.exists_multiple (h : D.Valid E) (hE : 0 < E) (hJ : IsCoupling 0 criticalCoupling J)
    (hc : 0 < c) {u r : ℝ} (hu4 : 4 ≤ u) (hur : u ≤ r) (hr : D.Reaches E J x m₁ c r)
    (hx : Adjacent x x') {f : (Site → Bool) → ℝ}
    (hf : IsCentredEven (couplingState J : Measure (Site → Bool)) {y | ‖scaled 1 (y - x)‖ ≤ u} f) :
    ∃ b : ℝ, |b| * predNorm J x x' u ≤ D.lineConst E c m₁ * couplingNorm J f ∧
      ∀ r' : ℝ, r ≤ r' → D.Reaches E J x m₁ c r' → ∀ g : (Site → Bool) → ℝ, IsLocal g →
        DependsOn g {y | r' ≤ ‖scaled 1 (y - x)‖} →
          |couplingMean J fun σ => (f σ - b * centred J (bondSpin x x') σ) * g σ|
            ≤ D.lineConst E c m₁ * (u / r) ^ D.lineExp * (predNorm J x x' r' / predNorm J x x' u)
              * couplingNorm J f * couplingNorm J g := by
  have hs := h.toShape
  have hρ := hs.rho_pos (E := E)
  have hnf := stateNorm_nonneg (couplingState J : Measure (Site → Bool)) f
  obtain ⟨hA, hB, hC⟩ := hs.lineConst_parts (E := E) hc m₁
  have hur0 : 0 ≤ (u / r) ^ D.lineExp :=
    Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
  have hf2 := hs.ball_mem (by linarith) le_rfl hf
  have hfl := hf2.isLocal
  have hb2 := hs.bond_mem J hx (D.level u + 2)
  have hDu := (hr.anti hs hur).predNorm_le hs hJ hu4 hx
  rcases le_or_gt (max (D.level u + 2) m₁) (D.level r) with hcase | hcase
  · have hc1 : D.level u + 2 ≤ D.level r := (le_max_left _ _).trans hcase
    have hc2 : m₁ ≤ D.level r := (le_max_right _ _).trans hcase
    obtain ⟨m, hm, -, hn, hb⟩ := hr
    have hli := hn.line_pos (D.level u + 2) (by omega)
    have hll := hn.line_pos (D.level r) (by omega)
    have hlu := hn.line_pos (D.level u) (by omega)
    have hpb := hb.part_lower (D.level r) hc2 (by omega) x' hx
    have hpos : 0 < |D.part J x (D.level r) (centred J (bondSpin x x'))| :=
      lt_of_lt_of_le (mul_pos hc hll) hpb
    obtain ⟨b, hbdef⟩ : ∃ b, b = D.part J x (D.level r) f
        / D.part J x (D.level r) (centred J (bondSpin x x')) := ⟨_, rfl⟩
    have hbl : |b| * (c * D.line J x (D.level u + 2)) ≤ 4 * couplingNorm J f := by
      have g1 := hn.abs_part_le (D.level u + 2) (D.level r) (by omega) f hf2
      have g2 := hn.size_le (D.level u + 2) (D.level r) hc1 (by omega) f hf2
      have g3 := size_le_norm (D := D) (x := x) hJ (D.level u + 2) hfl
      have g4 : |b| * |D.part J x (D.level r) (centred J (bondSpin x x'))|
          = |D.part J x (D.level r) f| := by
        rw [hbdef, abs_div, div_mul_cancel₀ _ hpos.ne']
      have g5 : |b| * (c * D.line J x (D.level r))
          ≤ 4 * (D.line J x (D.level r) / D.line J x (D.level u + 2)) * couplingNorm J f :=
        ((mul_le_mul_of_nonneg_left hpb (abs_nonneg b)).trans (g4.le.trans (g1.trans g2))).trans
          (mul_le_mul_of_nonneg_left g3 (by positivity))
      have g6 : 4 * (D.line J x (D.level r) / D.line J x (D.level u + 2)) * couplingNorm J f
          = 4 * couplingNorm J f / D.line J x (D.level u + 2) * D.line J x (D.level r) := by
        ring
      rw [g6, ← mul_assoc] at g5
      have g7 := le_of_mul_le_mul_right g5 hll
      rw [le_div_iff₀ hli] at g7
      linarith
    refine ⟨b, ?_, fun r' hrr hr' g hg hg' => ?_⟩
    · have g1 := hn.pow_le_line hs (k := D.level u) 2 (by omega)
      have g2 : |b| * predNorm J x x' u * (c * D.rho E ^ 2) ≤ 32 * couplingNorm J f := by
        have g3 : |b| * predNorm J x x' u ≤ |b| * (8 * D.line J x (D.level u)) :=
          mul_le_mul_of_nonneg_left hDu (abs_nonneg b)
        have g4 : |b| * (c * (D.rho E ^ 2 * D.line J x (D.level u)))
            ≤ |b| * (c * D.line J x (D.level u + 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g1 hc.le) (abs_nonneg b)
        have g5 := mul_le_mul_of_nonneg_right g3 (show 0 ≤ c * D.rho E ^ 2 by positivity)
        linarith
      rw [← le_div_iff₀ (by positivity)] at g2
      refine g2.trans ?_
      rw [mul_div_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ hnf
      rw [lineConst]
      linarith
    · have hbloc := hb2.isLocal
      have hwfun : (fun σ => (f σ - b * centred J (bondSpin x x') σ) * g σ)
          = fun σ => (f σ + -b * centred J (bondSpin x x') σ) * g σ := by
        funext σ
        ring
      have hw := hf2.add (hb2.const_mul (-b))
      have hzero : D.part J x (D.level r) (fun σ => f σ + -b * centred J (bondSpin x x') σ) = 0 := by
        rw [part_add_mul hs J x _ hfl hbloc, hbdef]
        have g1 : D.part J x (D.level r) (centred J (bondSpin x x')) ≠ 0 := abs_pos.mp hpos
        field_simp
        ring
      have hM : D.size J x (D.level u + 2) (fun σ => f σ + -b * centred J (bondSpin x x') σ)
          ≤ (1 + 32 / c) * couplingNorm J f := by
        have g1 := size_add_mul_le (D := D) J x (D.level u + 2) hfl hbloc (-b)
        have g2 := size_le_norm (D := D) (x := x) hJ (D.level u + 2) hfl
        have g3 := hb.upper (D.level u + 2) (by omega) x' hx
        rw [abs_neg] at g1
        have g4 := mul_le_mul_of_nonneg_left g3 (abs_nonneg b)
        have g5 : |b| * (8 * D.line J x (D.level u + 2)) ≤ 32 / c * couplingNorm J f := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc]
          linarith
        linarith
      have h1 := hr'.abs_pair_le_of_part_zero h hJ hc hu4 hur hrr hx hc1 hw hzero hM hg hg'
      rw [hwfun]
      refine h1.trans ?_
      have hq := predNorm_ratio_nonneg J x x' r' u
      have hng := stateNorm_nonneg (couplingState J : Measure (Site → Bool)) g
      have g1 : 18 * D.spread ^ D.lineExp * (8 / (c * D.rho E ^ 2) / D.rho E ^ 2)
          * (u / r) ^ D.lineExp * (predNorm J x x' r' / predNorm J x x' u)
          * ((1 + 32 / c) * couplingNorm J f) * couplingNorm J g
          = 18 * D.spread ^ D.lineExp * (1 + 32 / c) * (8 / (c * D.rho E ^ 2) / D.rho E ^ 2)
            * ((u / r) ^ D.lineExp * (predNorm J x x' r' / predNorm J x x' u) * couplingNorm J f
              * couplingNorm J g) := by ring
      have g2 : D.lineConst E c m₁ * (u / r) ^ D.lineExp
          * (predNorm J x x' r' / predNorm J x x' u) * couplingNorm J f * couplingNorm J g
          = D.lineConst E c m₁
            * ((u / r) ^ D.lineExp * (predNorm J x x' r' / predNorm J x x' u) * couplingNorm J f
              * couplingNorm J g) := by ring
      rw [g1, g2]
      refine mul_le_mul_of_nonneg_right ?_
        (mul_nonneg (mul_nonneg (mul_nonneg hur0 hq) hnf) hng)
      rw [lineConst]
      linarith
  · refine ⟨0, ?_, fun r' hrr hr' g hg hg' => ?_⟩
    · rw [abs_zero, zero_mul]
      refine mul_nonneg ?_ hnf
      rw [lineConst]
      linarith
    · have h1 := hr'.abs_pair_le h hE hJ hc hu4 (hur.trans hrr) hx hf hg hg'
      simp only [zero_mul, sub_zero]
      refine h1.trans ?_
      have hq := predNorm_ratio_nonneg J x x' r' u
      have hng := stateNorm_nonneg (couplingState J : Measure (Site → Bool)) g
      have hsp := hs.one_le_spread
      have hL := hs.ratio_ge'
      have h2 : (r / u) ^ D.lineExp ≤ (D.spread * (D.ratio : ℝ) ^ (m₁ + 2)) ^ D.lineExp := by
        refine Real.rpow_le_rpow (div_nonneg (by linarith) (by linarith))
          ((hs.ratio_le_pow_level (by linarith) hur).trans ?_) hs.lineExp_pos.le
        refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) ?_) (by linarith)
        have h3 := hs.level_mono hur
        rcases lt_max_iff.mp hcase with h4 | h4 <;> omega
      have h3 := one_le_mul_inv_rpow (by linarith) (by linarith) h2
      have hP := hs.pairConst_nonneg (E := E) hc
      have h4 : D.pairConst E c ≤ D.lineConst E c m₁ * (u / r) ^ D.lineExp := by
        have g1 := mul_le_mul_of_nonneg_left h3 hP
        rw [mul_one, ← mul_assoc] at g1
        refine g1.trans (mul_le_mul_of_nonneg_right ?_ hur0)
        rw [lineConst]
        linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h4 hq) hnf) hng

/-- The approximation by a multiple of a bond for the common choices, for every large constant. -/
theorem Setup.responseLine {t₁ : ℝ} {R₁ : ℕ} (h : D.Setup E t₁ R₁ m₁ c) (hE : 0 < E) :
    ∃ C₀ : ℝ, ∀ C, C₀ ≤ C → ResponseLine D.delta t₁ R₁ C D.lineExp := by
  have hv := h.valid
  have hs := hv.toShape
  have hc := h.const_pos
  obtain ⟨hA, hB, hP⟩ := hs.lineConst_parts (E := E) hc m₁
  have hQ := hs.reachConst_nonneg
  have hK : 0 ≤ D.lineConst E c m₁ := by
    rw [lineConst]
    linarith
  refine ⟨1 + D.lineConst E c m₁ + D.reachConst, fun C hC => ⟨hs.lineExp_pos, by linarith,
    fun t R ht J hJ x x' hx u r hu hur hr f hf => ?_⟩⟩
  have hrad {r : ℝ} (hr : 0 ≤ r) (h1 : C * r ≤ R) : D.reachConst * r ≤ R :=
    (mul_le_mul_of_nonneg_right (by linarith) hr).trans h1
  have h1 := h.reaches t R ht J hJ x r (by linarith) (hrad (by linarith) hr)
  obtain ⟨b, hb, h2⟩ := h1.exists_multiple hv hE (h.coupling ht hJ) hc hu hur hx hf
  refine ⟨b, hb.trans (mul_le_mul_of_nonneg_right (by linarith) (stateNorm_nonneg _ _)),
    fun r' hrr hr' g hg hg' => ?_⟩
  refine (h2 r' hrr (h.reaches t R ht J hJ x r' (by linarith) (hrad (by linarith) hr')) g hg hg').trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _))
    (predNorm_ratio_nonneg _ _ _ _ _)) (stateNorm_nonneg _ _)) (stateNorm_nonneg _ _)

end RingData

end IsingMag
