-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.StateMoments
public import IsingMag.Lattice.Amplitude

/-!
# From averages to single points

Let `T R z` be a function of the scale `R` and of tuples `z` of `k` sites.  Assume

* its averages against products of Schwartz functions converge as `R → ∞`,
* near a tuple of distinct points that a plane splits into two groups, a small shift of the group
  beyond the plane by `m` steps changes `T R` by at most a constant times `m / R`.  The planes are
  orthogonal to a coordinate axis or to the sum of two of them, and the shift is along the same
  vector.

Then `T R ⌊R x⌋` converges locally uniformly on tuples of distinct points (`settled`, `exists_limit_near`).
If no two points agree in a coordinate, every point can be moved alone, so `T R` is nearly constant
near the tuple and its averages determine the limit.  If two points agree in a coordinate, a shift
along a diagonal removes the tie, and one argues by induction on the number of ties.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ContDiff

namespace IsingMag

variable {k : ℕ}

/-! ### The hypotheses -/

/-- The sites `z i` differ from `R y i` by at most `η R` in every coordinate. -/
def Near (η R : ℝ) (y : Fin k → Fin 3 → ℝ) (z : Fin k → Site) : Prop :=
  ∀ i c, |(z i c : ℝ) - R * y i c| ≤ η * R

/-- The tuple in which the sites with index in `B` are moved by `m` in the coordinates of `D`. -/
def shiftGroup (B : Finset (Fin k)) (D : Finset (Fin 3)) (m : ℤ) (z : Fin k → Site) :
    Fin k → Site :=
  fun i c => z i c + if i ∈ B ∧ c ∈ D then m else 0

/-- The same for points. -/
def shiftPoints (B : Finset (Fin k)) (D : Finset (Fin 3)) (u : ℝ) (y : Fin k → Fin 3 → ℝ) :
    Fin k → Fin 3 → ℝ :=
  fun i c => y i c + if i ∈ B ∧ c ∈ D then u else 0

/-- The indices of the points at which the sum of the coordinates in `D` is larger than `a`. -/
noncomputable def beyond (y : Fin k → Fin 3 → ℝ) (D : Finset (Fin 3)) (a : ℝ) : Finset (Fin k) :=
  Finset.univ.filter fun i => a < ∑ c ∈ D, y i c

/-- Near the tuple `y` a shift of the group beyond a plane by `m` steps costs at most `C m / R`. -/
def ShiftBound (T : ℝ → (Fin k → Site) → ℝ) (y : Fin k → Fin 3 → ℝ) (D : Finset (Fin 3))
    (a : ℝ) : Prop :=
  ∃ C η R₀ : ℝ, 0 < C ∧ 0 < η ∧ 0 < R₀ ∧ ∀ R, R₀ ≤ R → ∀ z, Near η R y z →
    ∀ m : ℕ, (m : ℝ) ≤ η * R →
      |T R (shiftGroup (beyond y D a) D m z) - T R z| ≤ C * (m / R)

/-- The two hypotheses of this file. -/
structure ShiftFamily (T : ℝ → (Fin k → Site) → ℝ) : Prop where
  shift : ∀ y : Fin k → Fin 3 → ℝ, Function.Injective y → ∀ D : Finset (Fin 3), D.Nonempty →
    D.card ≤ 2 → ∀ a : ℝ, (∀ i, ∑ c ∈ D, y i c ≠ a) → ShiftBound T y D a
  average : ∀ f : Fin k → 𝓢(Space, ℝ), ∃ L : ℝ, Tendsto (fun R : ℝ =>
    (∑' z : Fin k → Site, (∏ i, f i (scaled R (z i))) * T R z) / R ^ (3 * k)) atTop (𝓝 L)

/-- Near `y` and for large `R` the function is constant up to `ε`. -/
def Settled (T : ℝ → (Fin k → Site) → ℝ) (y : Fin k → Fin 3 → ℝ) (ε : ℝ) : Prop :=
  ∃ L η R₀ : ℝ, 0 < η ∧ 0 < R₀ ∧ ∀ R, R₀ ≤ R → ∀ z, Near η R y z → |T R z - L| ≤ ε

theorem Near.mono {η η' R : ℝ} (hR : 0 ≤ R) (h : η ≤ η') {y : Fin k → Fin 3 → ℝ}
    {z : Fin k → Site} (hz : Near η R y z) : Near η' R y z := fun i c =>
  (hz i c).trans (mul_le_mul_of_nonneg_right h hR)

/-! ### A single point without ties moves alone -/

theorem exists_cuts (y : Fin k → Fin 3 → ℝ) (i : Fin k) (c : Fin 3) :
    ∃ a b : ℝ, a < y i c ∧ y i c < b ∧ ∀ j, (y j c < y i c → y j c < a) ∧ (y i c < y j c → b < y j c) := by
  have hlow : ∀ᶠ a in 𝓝[<] (y i c), a < y i c ∧ ∀ j, y j c < y i c → y j c < a := by
    refine (eventually_mem_nhdsWithin).and (eventually_all.mpr fun j => ?_)
    by_cases h : y j c < y i c
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds h)).mono fun a ha _ => ha
    · exact Eventually.of_forall fun a h' => absurd h' h
  have hhigh : ∀ᶠ b in 𝓝[>] (y i c), y i c < b ∧ ∀ j, y i c < y j c → b < y j c := by
    refine (eventually_mem_nhdsWithin).and (eventually_all.mpr fun j => ?_)
    by_cases h : y i c < y j c
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds h)).mono fun a ha _ => ha
    · exact Eventually.of_forall fun a h' => absurd h' h
  obtain ⟨a, ha, ha'⟩ := hlow.exists
  obtain ⟨b, hb, hb'⟩ := hhigh.exists
  exact ⟨a, b, ha, hb, fun j => ⟨ha' j, hb' j⟩⟩

variable {T : ℝ → (Fin k → Site) → ℝ}

theorem move_one (hT : ShiftFamily T) {y : Fin k → Fin 3 → ℝ} (hy : Function.Injective y)
    {i : Fin k} {c : Fin 3} (hi : ∀ j, j ≠ i → y j c ≠ y i c) :
    ∃ C η R₀ : ℝ, 0 < C ∧ 0 < η ∧ 0 < R₀ ∧ ∀ R, R₀ ≤ R → ∀ z z', Near η R y z → Near η R y z' →
      (∀ j d, (j, d) ≠ (i, c) → z j d = z' j d) →
        |T R z - T R z'| ≤ C * (|(z i c : ℝ) - z' i c| / R) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_cuts y i c
  have hne : ({c} : Finset (Fin 3)).Nonempty := Finset.singleton_nonempty c
  have hcard : ({c} : Finset (Fin 3)).card ≤ 2 := by simp
  have hside : ∀ j, j ≠ i → (y j c < a ∧ y j c < b) ∨ (a < y j c ∧ b < y j c) := fun j hj => by
    rcases lt_or_gt_of_ne (hi j hj) with h | h
    · exact Or.inl ⟨(hab j).1 h, by linarith⟩
    · exact Or.inr ⟨by linarith, (hab j).2 h⟩
  obtain ⟨C₁, η₁, R₁, hC₁, hη₁, hR₁, h₁⟩ := hT.shift y hy {c} hne hcard a fun j => by
    rw [Finset.sum_singleton]
    rcases eq_or_ne j i with rfl | hj
    · exact ha.ne'
    · rcases hside j hj with h | h
      · exact h.1.ne
      · exact h.1.ne'
  obtain ⟨C₂, η₂, R₂, hC₂, hη₂, hR₂, h₂⟩ := hT.shift y hy {c} hne hcard b fun j => by
    rw [Finset.sum_singleton]
    rcases eq_or_ne j i with rfl | hj
    · exact hb.ne
    · rcases hside j hj with h | h
      · exact h.2.ne
      · exact h.2.ne'
  have hmema : ∀ j, j ∈ beyond y {c} a ↔ a < y j c := fun j => by simp [beyond]
  have hmemb : ∀ j, j ∈ beyond y {c} b ↔ b < y j c := fun j => by simp [beyond]
  -- the move by a nonnegative number of steps
  have key : ∀ R, max R₁ R₂ ≤ R → ∀ z z', Near (min η₁ η₂ / 2) R y z → Near (min η₁ η₂ / 2) R y z' →
      (∀ j d, (j, d) ≠ (i, c) → z j d = z' j d) → z i c ≤ z' i c →
        |T R z - T R z'| ≤ (C₁ + C₂) * (|(z i c : ℝ) - z' i c| / R) := by
    intro R hR z z' hz hz' hzz hle
    have hR0 : 0 < R := hR₁.trans_le ((le_max_left _ _).trans hR)
    have hmin : 0 < min η₁ η₂ := lt_min hη₁ hη₂
    obtain ⟨m, hm⟩ : ∃ m : ℕ, z' i c = z i c + m := ⟨(z' i c - z i c).toNat, by omega⟩
    have hmR : (z' i c : ℝ) = z i c + m := by exact_mod_cast hm
    have habs : |(z i c : ℝ) - z' i c| = m := by
      rw [hmR, show (z i c : ℝ) - (z i c + m) = -m by ring, abs_neg, abs_of_nonneg (Nat.cast_nonneg m)]
    have hmle : (m : ℝ) ≤ min η₁ η₂ * R := by
      have h1 := abs_le.mp (hz i c)
      have h2 := abs_le.mp (hz' i c)
      rw [hmR] at h2
      linarith [h1.1, h1.2, h2.1, h2.2]
    have hsame : shiftGroup (beyond y {c} a) {c} m z = shiftGroup (beyond y {c} b) {c} m z' := by
      funext j d
      simp only [shiftGroup, hmema, hmemb, Finset.mem_singleton]
      by_cases hd : d = c
      · subst hd
        by_cases hj : j = i
        · subst hj
          simp [ha, hb.le, hm]
        · have hz1 := hzz j d (by simp [hj])
          rcases hside j hj with h | h
          · simp [not_lt.mpr h.1.le, not_lt.mpr h.2.le, hz1]
          · simp [h.1, h.2, hz1]
      · have hz1 := hzz j d (by simp [hd])
        simp [hd, hz1]
    have hη1 : min η₁ η₂ / 2 ≤ η₁ := by linarith [min_le_left η₁ η₂]
    have hη2 : min η₁ η₂ / 2 ≤ η₂ := by linarith [min_le_right η₁ η₂]
    have e₁ := h₁ R ((le_max_left _ _).trans hR) z (hz.mono hR0.le hη1) m
      (hmle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR0.le))
    have e₂ := h₂ R ((le_max_right _ _).trans hR) z' (hz'.mono hR0.le hη2) m
      (hmle.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hR0.le))
    rw [hsame] at e₁
    rw [habs]
    rw [abs_le] at e₁ e₂ ⊢
    constructor <;> nlinarith [e₁.1, e₁.2, e₂.1, e₂.2]
  refine ⟨C₁ + C₂, min η₁ η₂ / 2, max R₁ R₂, by positivity, by have := lt_min hη₁ hη₂; positivity,
    lt_max_of_lt_left hR₁, fun R hR z z' hz hz' hzz => ?_⟩
  rcases le_total (z i c) (z' i c) with h | h
  · exact key R hR z z' hz hz' hzz h
  · rw [abs_sub_comm, abs_sub_comm (z i c : ℝ)]
    exact key R hR z' z hz' hz (fun j d hjd => (hzz j d hjd).symm) h

/-! ### Tuples without ties -/

theorem nearly_constant (hT : ShiftFamily T) {y : Fin k → Fin 3 → ℝ} (hy : Function.Injective y)
    (hties : ∀ c, Function.Injective fun i => y i c) {ε : ℝ} (hε : 0 < ε) :
    ∃ η R₀ : ℝ, 0 < η ∧ 0 < R₀ ∧ ∀ R, R₀ ≤ R → ∀ z z', Near η R y z → Near η R y z' →
      |T R z - T R z'| ≤ ε := by
  have hone := fun p : Fin k × Fin 3 => move_one hT hy (i := p.1) (c := p.2)
    fun j hj h => hj (hties p.2 h)
  choose C η R₀ hC hη hR₀ hmove using hone
  have hsumη : 0 ≤ ∑ p, (η p)⁻¹ := Finset.sum_nonneg fun p _ => (inv_pos.mpr (hη p)).le
  have hsumC : 0 ≤ ∑ p, C p := Finset.sum_nonneg fun p _ => (hC p).le
  have hsumR : 0 ≤ ∑ p, R₀ p := Finset.sum_nonneg fun p _ => (hR₀ p).le
  set η₀ : ℝ := (1 + ∑ p, (η p)⁻¹)⁻¹ with hη₀
  have hη₀pos : 0 < η₀ := by positivity
  have hη₀le : ∀ p, η₀ ≤ η p := fun p => by
    refine inv_le_of_inv_le₀ (hη p) ?_
    linarith [Finset.single_le_sum (f := fun p => (η p)⁻¹)
      (fun p _ => (inv_pos.mpr (hη p)).le) (Finset.mem_univ p)]
  have hR₀le : ∀ p, R₀ p ≤ 1 + ∑ p, R₀ p := fun p => by
    linarith [Finset.single_le_sum (f := R₀) (fun p _ => (hR₀ p).le) (Finset.mem_univ p)]
  -- move the coordinates one after the other
  have key : ∀ R, 1 + ∑ p, R₀ p ≤ R → ∀ δ, δ ≤ η₀ → ∀ s : Finset (Fin k × Fin 3), ∀ z z',
      Near δ R y z → Near δ R y z' → (∀ p, p ∉ s → z p.1 p.2 = z' p.1 p.2) →
        |T R z - T R z'| ≤ ∑ p ∈ s, C p * (2 * δ) := by
    intro R hR δ hδ s
    have hR0 : 0 < R := by linarith
    induction s using Finset.induction_on with
    | empty =>
      intro z z' _ _ h
      have : z = z' := funext fun j => funext fun d => h (j, d) (Finset.notMem_empty _)
      simp [this]
    | insert p s hp ih =>
      intro z z' hz hz' h
      let w : Fin k → Site := fun j d => if (j, d) = p then z' j d else z j d
      have hw : Near δ R y w := fun j d => by
        by_cases hjd : (j, d) = p
        · simpa only [w, if_pos hjd] using hz' j d
        · simpa only [w, if_neg hjd] using hz j d
      have hstep := hmove p R ((hR₀le p).trans hR) z w (hz.mono hR0.le (hδ.trans (hη₀le p)))
        (hw.mono hR0.le (hδ.trans (hη₀le p))) fun j d hjd => by
          simp only [w, if_neg hjd]
      have hwp : w p.1 p.2 = z' p.1 p.2 := by simp only [w, if_pos]
      have hrest := ih w z' hw hz' fun q hq => by
        by_cases hqp : q = p
        · rw [hqp, hwp]
        · have : ¬ ((q.1, q.2) = p) := hqp
          simp only [w, if_neg this]
          exact h q (by simp [hqp, hq])
      have hdist : |(z p.1 p.2 : ℝ) - w p.1 p.2| / R ≤ 2 * δ := by
        rw [hwp, div_le_iff₀ hR0]
        have h1 := abs_le.mp (hz p.1 p.2)
        have h2 := abs_le.mp (hz' p.1 p.2)
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      rw [Finset.sum_insert hp]
      calc |T R z - T R z'| ≤ |T R z - T R w| + |T R w - T R z'| := abs_sub_le _ _ _
        _ ≤ C p * (2 * δ) + ∑ q ∈ s, C q * (2 * δ) :=
          add_le_add (hstep.trans (mul_le_mul_of_nonneg_left hdist (hC p).le)) hrest
  refine ⟨min η₀ (ε / (2 * (1 + ∑ p, C p))), 1 + ∑ p, R₀ p, lt_min hη₀pos (by positivity),
    by positivity, fun R hR z z' hz hz' => ?_⟩
  refine (key R hR _ (min_le_left _ _) Finset.univ z z' hz hz' fun p hp =>
    absurd (Finset.mem_univ p) hp).trans ?_
  rw [← Finset.sum_mul]
  have hle := min_le_right η₀ (ε / (2 * (1 + ∑ p, C p)))
  rw [le_div_iff₀ (by positivity)] at hle
  have hmin : 0 ≤ min η₀ (ε / (2 * (1 + ∑ p, C p))) := le_min hη₀pos.le (by positivity)
  nlinarith

/-- The sum of a product over all tuples is the product of the sums. -/
theorem hasSum_prod_tuple {c : Fin k → Site → ℝ} (hc : ∀ i, Summable (c i)) :
    HasSum (fun z : Fin k → Site => ∏ i, c i (z i)) (∏ i, ∑' z, c i z) := by
  have hsum : Summable fun z : Fin k → Site => ∏ i, c i (z i) :=
    Summable.of_norm_bounded (summable_prod_abs hc) fun z => by
      rw [Real.norm_eq_abs, Finset.abs_prod]
  have h1 := hsum.hasSum.comp (tendsto_piCube k)
  have h2 : Tendsto (fun n => ∏ i, ∑ z ∈ cube n, c i z) atTop (𝓝 (∏ i, ∑' z, c i z)) :=
    tendsto_finsetProd _ fun i _ => (hc i).hasSum.comp tendsto_cube_atTop
  have h3 : ∑' z : Fin k → Site, ∏ i, c i (z i) = ∏ i, ∑' z, c i z := by
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    simp only [Function.comp_apply, Finset.prod_univ_sum]
  exact h3 ▸ hsum.hasSum

/-- A nonnegative Schwartz function with positive integral and support in a small ball. -/
theorem exists_small_test (x : Space) {η : ℝ} (hη : 0 < η) :
    ∃ f : 𝓢(Space, ℝ), (∀ p, 0 ≤ f p) ∧ (∀ p, f p ≠ 0 → ‖p - x‖ ≤ η) ∧ 0 < ∫ p, f p := by
  let φ : ContDiffBump x := ⟨η / 2, η, by positivity, by linarith⟩
  let f : 𝓢(Space, ℝ) := HasCompactSupport.toSchwartzMap (f := fun p => φ p) φ.hasCompactSupport
    φ.contDiff
  have hf : ∀ p, f p = φ p := fun _ => rfl
  refine ⟨f, fun p => φ.nonneg, fun p hp => ?_, ?_⟩
  · by_contra hlt
    exact hp (φ.zero_of_le_dist (by rw [dist_eq_norm]; exact (not_le.mp hlt).le))
  · exact φ.integral_pos

theorem settled_of_nearly_constant (hT : ShiftFamily T) {y : Fin k → Fin 3 → ℝ}
    (hy : ∀ ε, 0 < ε → ∃ η R₀ : ℝ, 0 < η ∧ 0 < R₀ ∧ ∀ R, R₀ ≤ R → ∀ z z', Near η R y z →
      Near η R y z' → |T R z - T R z'| ≤ ε) {ε : ℝ} (hε : 0 < ε) : Settled T y ε := by
  obtain ⟨η, R₀, hη, hR₀, hconst⟩ := hy (ε / 2) (by positivity)
  choose f hf0 hfsupp hfint using fun i => exists_small_test (WithLp.toLp 2 (y i)) hη
  obtain ⟨A, hA⟩ := hT.average f
  set ρ : ℝ := ∏ i, ∫ p, f i p
  have hρ : 0 < ρ := Finset.prod_pos fun i _ => hfint i
  have hsum : ∀ R : ℝ, 1 ≤ R → HasSum (fun z : Fin k → Site => ∏ i, f i (scaled R (z i)))
      (∏ i, ∑' z, f i (scaled R z)) := fun R hR =>
    hasSum_prod_tuple (c := fun i z => f i (scaled R z)) fun i =>
      (hasSum_scaled (test_schwartz (f i)) hR).summable
  set r : ℝ → ℝ := fun R => (∏ i, ∑' z, f i (scaled R z)) / R ^ (3 * k)
  have hr : Tendsto r atTop (𝓝 ρ) := by
    have h : Tendsto (fun R : ℝ => ∏ i, (∑' z, f i (scaled R z)) / R ^ 3) atTop (𝓝 ρ) :=
      tendsto_finsetProd _ fun i _ => tendsto_riemann (test_schwartz (f i))
    refine h.congr fun R => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  set F : ℝ → ℝ := fun R =>
    (∑' z : Fin k → Site, (∏ i, f i (scaled R (z i))) * T R z) / R ^ (3 * k)
  have hquot : Tendsto (fun R => F R / r R) atTop (𝓝 (A / ρ)) := hA.div hr hρ.ne'
  have hev : ∀ᶠ R in atTop, 0 < r R ∧ |F R / r R - A / ρ| ≤ ε / 2 := by
    refine (hr.eventually (lt_mem_nhds hρ)).and ?_
    have := (Metric.tendsto_nhds.mp hquot) (ε / 2) (by positivity)
    exact this.mono fun R hR => by rw [Real.dist_eq] at hR; exact hR.le
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hev
  refine ⟨A / ρ, η, max (max R₀ 1) R₁, hη, by positivity, fun R hR z₀ hz₀ => ?_⟩
  have hR0 : R₀ ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hR1 : 1 ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hRpos : 0 < R := by linarith
  obtain ⟨hrpos, hclose⟩ := hR₁ R ((le_max_right _ _).trans hR)
  -- the weight of the average lives on tuples near `y`
  let w : (Fin k → Site) → ℝ := fun z => ∏ i, f i (scaled R (z i))
  have hw0 : ∀ z, 0 ≤ w z := fun z => Finset.prod_nonneg fun i _ => hf0 i _
  have hwnear : ∀ z, w z ≠ 0 → Near η R y z := by
    intro z hz i c
    have hi : f i (scaled R (z i)) ≠ 0 := fun h => hz (Finset.prod_eq_zero (Finset.mem_univ i) h)
    have h1 := (abs_apply_le_norm (scaled R (z i) - WithLp.toLp 2 (y i)) c).trans (hfsupp i _ hi)
    have h2 : (scaled R (z i) - WithLp.toLp 2 (y i)) c = ((z i c : ℝ) - R * y i c) / R := by
      change (z i c : ℝ) / R - y i c = _
      field_simp
    rwa [h2, abs_div, abs_of_pos hRpos, div_le_iff₀ hRpos] at h1
  have hbound : ∀ z, ‖w z * (T R z - T R z₀)‖ ≤ w z * (ε / 2) := by
    intro z
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hw0 z)]
    by_cases hz : w z = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_left (hconst R hR0 z z₀ (hwnear z hz) hz₀) (hw0 z)
  have hwsum := hsum R hR1
  have hdiff : Summable fun z => w z * (T R z - T R z₀) :=
    Summable.of_norm_bounded (hwsum.summable.mul_right (ε / 2)) hbound
  have hsplit : ∑' z, w z * T R z
      = ∑' z, w z * (T R z - T R z₀) + (∏ i, ∑' z, f i (scaled R z)) * T R z₀ := by
    rw [← hwsum.tsum_eq, ← tsum_mul_right, ← hdiff.tsum_add (hwsum.summable.mul_right _)]
    exact tsum_congr fun z => by ring
  have hnorm : ‖∑' z, w z * (T R z - T R z₀)‖ ≤ (∏ i, ∑' z, f i (scaled R z)) * (ε / 2) :=
    tsum_of_norm_bounded (hwsum.mul_right (ε / 2)) hbound
  have hpow : 0 < R ^ (3 * k) := by positivity
  have hF : F R = (∑' z, w z * (T R z - T R z₀)) / R ^ (3 * k) + r R * T R z₀ := by
    change (∑' z, w z * T R z) / R ^ (3 * k) = _
    rw [hsplit]
    simp only [r]
    ring
  have hFr : |T R z₀ - F R / r R| ≤ ε / 2 := by
    have h1 : T R z₀ - F R / r R = -((∑' z, w z * (T R z - T R z₀)) / R ^ (3 * k)) / r R := by
      rw [hF]
      field_simp
      ring
    rw [h1, abs_div, abs_neg, abs_div, abs_of_pos hpow, abs_of_pos hrpos, div_le_iff₀ hrpos,
      div_le_iff₀ hpow]
    refine hnorm.trans (le_of_eq ?_)
    simp only [r]
    field_simp
  calc |T R z₀ - A / ρ| ≤ |T R z₀ - F R / r R| + |F R / r R - A / ρ| := abs_sub_le _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hFr hclose
    _ = ε := by ring

/-! ### Ties -/

/-- The number of ties: two different points with the same value of a coordinate. -/
noncomputable def ties (y : Fin k → Fin 3 → ℝ) : ℕ :=
  (Finset.univ.filter fun p : (Fin k × Fin k) × Fin 3 =>
    p.1.1 ≠ p.1.2 ∧ y p.1.1 p.2 = y p.1.2 p.2).card

theorem tendsto_shiftPoints (B : Finset (Fin k)) (D : Finset (Fin 3)) (y : Fin k → Fin 3 → ℝ)
    (i : Fin k) (c : Fin 3) :
    Tendsto (fun u => shiftPoints B D u y i c) (𝓝[>] 0) (𝓝 (y i c)) := by
  have h : Tendsto (fun u : ℝ => y i c + if i ∈ B ∧ c ∈ D then u else 0) (𝓝 0) (𝓝 (y i c)) := by
    by_cases hB : i ∈ B ∧ c ∈ D
    · simp only [if_pos hB]
      have h2 : Tendsto (fun u : ℝ => y i c + u) (𝓝 0) (𝓝 (y i c + 0)) :=
        tendsto_const_nhds.add tendsto_id
      rwa [add_zero] at h2
    · simp only [if_neg hB, add_zero]
      exact tendsto_const_nhds
  exact h.mono_left nhdsWithin_le_nhds

/-- A small shift of a group along a direction in which two tied points are separated removes this
tie and makes no new one. -/
theorem eventually_ties_lt {y : Fin k → Fin 3 → ℝ} {B : Finset (Fin k)} {D : Finset (Fin 3)}
    {p q : Fin k} {c : Fin 3} (hpq : p ≠ q) (hc : y p c = y q c) (hcD : c ∈ D) (hp : p ∉ B)
    (hq : q ∈ B) : ∀ᶠ u in 𝓝[>] (0 : ℝ), ties (shiftPoints B D u y) < ties y := by
  have hopen : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ i j : Fin k, ∀ d : Fin 3, y i d ≠ y j d →
      shiftPoints B D u y i d ≠ shiftPoints B D u y j d := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun d => ?_
    by_cases h : y i d = y j d
    · exact Eventually.of_forall fun u h' => absurd h h'
    · exact (((tendsto_shiftPoints B D y i d).sub (tendsto_shiftPoints B D y j d)).eventually_ne
        (sub_ne_zero.mpr h)).mono fun u hu _ => sub_ne_zero.mp hu
  filter_upwards [hopen, eventually_mem_nhdsWithin] with u hu hu0
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun x hx => ?_) |>.mpr
    ⟨((p, q), c), ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, by_contra fun h => hu _ _ _ h hx.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hpq, hc⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro _ h
    simp only [shiftPoints, hp, hq, hcD, false_and, true_and, if_true, if_false, hc] at h
    have : (0 : ℝ) < u := hu0
    linarith

theorem eventually_injective_shift {y : Fin k → Fin 3 → ℝ} (hy : Function.Injective y)
    (B : Finset (Fin k)) (D : Finset (Fin 3)) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), Function.Injective (shiftPoints B D u y) := by
  have h : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ i j : Fin k, i ≠ j →
      shiftPoints B D u y i ≠ shiftPoints B D u y j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun u h' => absurd hij h'
    · obtain ⟨d, hd⟩ := Function.ne_iff.mp (hy.ne hij)
      exact (((tendsto_shiftPoints B D y i d).sub (tendsto_shiftPoints B D y j d)).eventually_ne
        (sub_ne_zero.mpr hd)).mono fun u hu _ h' => sub_ne_zero.mp hu (congrFun h' d)
  exact h.mono fun u hu i j hij => by_contra fun hne => hu i j hne hij

/-- If the function is settled at slightly shifted tuples, it is settled at the tuple. -/
theorem settled_of_shift {y : Fin k → Fin 3 → ℝ} {D : Finset (Fin 3)} {a : ℝ}
    (hshift : ShiftBound T y D a)
    (hsettled : ∃ᶠ u in 𝓝[>] (0 : ℝ),
      ∀ ε, 0 < ε → Settled T (shiftPoints (beyond y D a) D u y) ε)
    {ε : ℝ} (hε : 0 < ε) : Settled T y ε := by
  obtain ⟨C, η, R₀, hC, hη, hR₀, hbound⟩ := hshift
  have hsmall : ∀ᶠ u in 𝓝[>] (0 : ℝ), u < min η (ε / (2 * C)) :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (lt_min hη (by positivity)))
  obtain ⟨u, hu, husmall, hu0⟩ := (hsettled.and_eventually
    (hsmall.and eventually_mem_nhdsWithin)).exists
  have hu0' : (0 : ℝ) < u := hu0
  obtain ⟨L, η', R', hη', hR', hL⟩ := hu (ε / 2) (by positivity)
  refine ⟨L, min η (η' / 2), max (max R₀ R') (2 / η'), lt_min hη (by positivity), by positivity,
    fun R hR z hz => ?_⟩
  have hRR₀ : R₀ ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hRR' : R' ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hRη : 2 / η' ≤ R := (le_max_right _ _).trans hR
  have hRpos : 0 < R := hR₀.trans_le hRR₀
  have hone : 1 ≤ η' / 2 * R := by
    rw [div_le_iff₀ hη'] at hRη
    linarith
  set m : ℕ := ⌊u * R⌋₊
  have hm1 : (m : ℝ) ≤ u * R := Nat.floor_le (by positivity)
  have hm2 : u * R < m + 1 := Nat.lt_floor_add_one _
  have h1 := hbound R hRR₀ z (hz.mono hRpos.le (min_le_left _ _)) m
    (hm1.trans (mul_le_mul_of_nonneg_right (husmall.le.trans (min_le_left _ _)) hRpos.le))
  have h2 := hL R hRR' (shiftGroup (beyond y D a) D m z) fun i c => by
    have hzi := abs_le.mp (hz.mono hRpos.le (min_le_right _ _) i c)
    simp only [shiftGroup, shiftPoints]
    by_cases hB : i ∈ beyond y D a ∧ c ∈ D
    · simp only [if_pos hB]
      push_cast
      rw [abs_le]
      constructor <;> nlinarith [hzi.1, hzi.2]
    · simp only [if_neg hB, add_zero]
      rw [abs_le]
      constructor <;> nlinarith [hzi.1, hzi.2]
  have h3 : C * (m / R) ≤ ε / 2 := by
    have h4 : (m : ℝ) / R ≤ u := by rwa [div_le_iff₀ hRpos]
    have h5 : u ≤ ε / (2 * C) := husmall.le.trans (min_le_right _ _)
    calc C * (m / R) ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left (h4.trans h5) hC.le
      _ = ε / 2 := by field_simp
  calc |T R z - L| ≤ |T R z - T R (shiftGroup (beyond y D a) D m z)|
        + |T R (shiftGroup (beyond y D a) D m z) - L| := abs_sub_le _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (by rw [abs_sub_comm]; exact h1.trans h3) h2
    _ = ε := by ring

/-- A value strictly between two numbers that avoids finitely many others. -/
theorem exists_between_avoiding {a b : ℝ} (h : a < b) (s : Finset ℝ) :
    ∃ c, a < c ∧ c < b ∧ c ∉ s := by
  obtain ⟨c, hc, hcs⟩ := (Set.Ioo_infinite h).exists_notMem_finset s
  exact ⟨c, hc.1, hc.2, hcs⟩

theorem settled (hT : ShiftFamily T) : ∀ (n : ℕ) (y : Fin k → Fin 3 → ℝ), ties y = n →
    Function.Injective y → ∀ ε, 0 < ε → Settled T y ε := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y hn hy ε hε
    by_cases hties : ∀ c, Function.Injective fun i => y i c
    · exact settled_of_nearly_constant hT (fun ε hε => nearly_constant hT hy hties hε) hε
    -- two points that are tied in the coordinate `c` and differ in the coordinate `d`
    have htie : ∃ (c d : Fin 3) (p q : Fin k), p ≠ q ∧ y p c = y q c ∧ y p d < y q d := by
      simp only [not_forall, Function.Injective] at hties
      obtain ⟨c, p, q, hpq, hne⟩ := hties
      obtain ⟨d, hd⟩ := Function.ne_iff.mp (hy.ne hne)
      rcases lt_or_gt_of_ne hd with h | h
      · exact ⟨c, d, p, q, hne, hpq, h⟩
      · exact ⟨c, d, q, p, fun h => hne h.symm, hpq.symm, h⟩
    obtain ⟨c, d, p, q, hpq, hc, hd⟩ := htie
    have hcd : c ≠ d := fun h => by rw [h] at hc; exact hd.ne hc
    have hsum : ∀ i, ∑ e ∈ ({c, d} : Finset (Fin 3)), y i e = y i c + y i d := fun i =>
      Finset.sum_pair hcd
    obtain ⟨a, hpa, haq, ha⟩ := exists_between_avoiding (show y p c + y p d < y q c + y q d by linarith)
      (Finset.univ.image fun i => y i c + y i d)
    have havoid : ∀ i, ∑ e ∈ ({c, d} : Finset (Fin 3)), y i e ≠ a := fun i h =>
      ha (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by rw [← hsum, h]⟩)
    refine settled_of_shift (hT.shift y hy {c, d} ⟨c, by simp⟩ Finset.card_le_two a havoid) ?_ hε
    have hp : p ∉ beyond y {c, d} a := by
      simp only [beyond, Finset.mem_filter, Finset.mem_univ, true_and, hsum, not_lt]
      exact hpa.le
    have hq : q ∈ beyond y {c, d} a := by
      simp only [beyond, Finset.mem_filter, Finset.mem_univ, true_and, hsum]
      exact haq
    refine Eventually.frequently ?_
    filter_upwards [eventually_ties_lt (D := {c, d}) hpq hc (by simp) hp hq,
      eventually_injective_shift hy (beyond y {c, d} a) {c, d}] with u hu huinj
    exact ih _ (hn ▸ hu) _ rfl huinj

/-! ### The limit -/

theorem near_floor {η R : ℝ} (hη : 0 < η) (hR : 1 / η ≤ R) (y : Fin k → Fin 3 → ℝ) :
    Near η R y fun i c => ⌊R * y i c⌋ := fun i c => by
  have h1 := Int.floor_le (R * y i c)
  have h2 := Int.lt_floor_add_one (R * y i c)
  rw [div_le_iff₀ hη] at hR
  rw [abs_le]
  constructor <;> linarith

/-- The function has a limit near every tuple of distinct points. -/
theorem exists_limit_near (hT : ShiftFamily T) {y : Fin k → Fin 3 → ℝ} (hy : Function.Injective y) :
    ∃ L : ℝ, ∀ ε, 0 < ε → ∃ η R₀ : ℝ, 0 < η ∧ 0 < R₀ ∧ ∀ R, R₀ ≤ R → ∀ z, Near η R y z →
      |T R z - L| ≤ ε := by
  have hset := settled hT _ y rfl hy
  obtain ⟨L, hL⟩ := exists_limit_of_approx (fun R : ℝ => T R fun i c => ⌊R * y i c⌋) fun ε hε => by
    obtain ⟨L, η, R₀, hη, hR₀, h⟩ := hset ε hε
    refine ⟨fun _ => L, L, tendsto_const_nhds, eventually_atTop.mpr ⟨max R₀ (1 / η), fun R hR => ?_⟩⟩
    exact h R ((le_max_left _ _).trans hR) _ (near_floor hη ((le_max_right _ _).trans hR) y)
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨L', η, R₀, hη, hR₀, h⟩ := hset (ε / 2) (by positivity)
  have hLL : |L - L'| ≤ ε / 2 := by
    refine le_of_tendsto (hL.sub_const L').abs (eventually_atTop.mpr ⟨max R₀ (1 / η), fun R hR => ?_⟩)
    exact h R ((le_max_left _ _).trans hR) _ (near_floor hη ((le_max_right _ _).trans hR) y)
  refine ⟨η, R₀, hη, hR₀, fun R hR z hz => ?_⟩
  calc |T R z - L| ≤ |T R z - L'| + |L' - L| := abs_sub_le _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (h R hR z hz) (by rw [abs_sub_comm]; exact hLL)
    _ = ε := by ring

end IsingMag
