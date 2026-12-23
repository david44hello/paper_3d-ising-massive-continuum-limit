-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Elementary analysis for the units of the temperature
-/

@[expose] public section

open Filter Topology Set

namespace IsingMag

private theorem continuous_additive_real_eq_mul (f : ℝ →+ ℝ) (hf : Continuous f)
    (x : ℝ) : f x = x * f 1 := by
  have hint (m : ℤ) : f (m : ℝ) = (m : ℝ) * f 1 := by
    first
    | simpa only [zsmul_eq_mul, mul_one] using (map_zsmul f m (1 : ℝ))
    | simpa only [zsmul_eq_mul, mul_one] using (map_zsmul f (1 : ℝ) m)
  have hrat (r : ℚ) : f (r : ℝ) = (r : ℝ) * f 1 := by
    have hd : (r.den : ℝ) ≠ 0 := by
      first
      | exact_mod_cast r.den_nz
      | exact_mod_cast r.den_ne_zero
      | exact_mod_cast (Nat.ne_of_gt r.den_pos)
    rw [Rat.cast_def]
    apply mul_right_cancel₀ hd
    calc
      f ((r.num : ℝ) / (r.den : ℝ)) * (r.den : ℝ) =
          (r.den : ℝ) * f ((r.num : ℝ) / (r.den : ℝ)) := mul_comm _ _
      _ = f ((r.den : ℝ) * ((r.num : ℝ) / (r.den : ℝ))) := by
        simpa only [nsmul_eq_mul] using
          (map_nsmul f r.den ((r.num : ℝ) / (r.den : ℝ))).symm
      _ = f (r.num : ℝ) := by
        congr 1
        field_simp [hd]
      _ = (r.num : ℝ) * f 1 := hint r.num
      _ = ((r.num : ℝ) / (r.den : ℝ) * f 1) * (r.den : ℝ) := by
        field_simp [hd] <;> ring
  have hdense : DenseRange ((↑) : ℚ → ℝ) := by
    first
    | exact Rat.denseRange_cast
    | exact Rat.denseRange_cast ℝ
    | exact Rat.isDenseEmbedding_castReal.denseRange
    | exact Rat.denseEmbedding_castReal.dense
    | exact Rat.denseRange_castReal
  have hclosed : IsClosed {t : ℝ | f t = t * f 1} :=
    isClosed_eq hf (continuous_id.mul continuous_const)
  have hsubset :
      Set.range ((↑) : ℚ → ℝ) ⊆ {t : ℝ | f t = t * f 1} := by
    rintro _ ⟨r, rfl⟩
    exact hrat r
  have hclosure :
      closure (Set.range ((↑) : ℚ → ℝ)) ⊆ {t : ℝ | f t = t * f 1} :=
    closure_minimal hsubset hclosed
  exact hclosure (hdense x)

private theorem additive_linear_of_bounds (f : ℝ →+ ℝ) (A B p q : ℝ)
    (hlow : ∀ x, 0 ≤ x → A + p * x ≤ f x)
    (hup : ∀ x, 0 ≤ x → f x ≤ B + q * x) :
    ∃ θ : ℝ, p ≤ θ ∧ θ ≤ q ∧ ∀ x, f x = x * θ := by
  have hscale (n : ℕ) (x : ℝ) :
      f ((n : ℝ) * x) = (n : ℝ) * f x := by
    simpa only [nsmul_eq_mul] using (map_nsmul f n x)
  have hlower (x : ℝ) (hx : 0 ≤ x) : p * x ≤ f x := by
    by_contra hbad
    have hgap : 0 < p * x - f x :=
      sub_pos.mpr (lt_of_not_ge hbad)
    obtain ⟨n, hn⟩ := exists_nat_gt (-A / (p * x - f x))
    have hlarge : -A < (n : ℝ) * (p * x - f x) :=
      (div_lt_iff₀ hgap).mp hn
    have hb := hlow ((n : ℝ) * x) (mul_nonneg (Nat.cast_nonneg n) hx)
    rw [hscale n x] at hb
    nlinarith only [hlarge, hb]
  have hupper (x : ℝ) (hx : 0 ≤ x) : f x ≤ q * x := by
    by_contra hbad
    have hgap : 0 < f x - q * x :=
      sub_pos.mpr (lt_of_not_ge hbad)
    obtain ⟨n, hn⟩ := exists_nat_gt (B / (f x - q * x))
    have hlarge : B < (n : ℝ) * (f x - q * x) :=
      (div_lt_iff₀ hgap).mp hn
    have hb := hup ((n : ℝ) * x) (mul_nonneg (Nat.cast_nonneg n) hx)
    rw [hscale n x] at hb
    nlinarith only [hlarge, hb]
  have habs_pos (x : ℝ) (hx : 0 ≤ x) :
      |f x| ≤ (|p| + |q|) * |x| := by
    rw [abs_of_nonneg hx, abs_le]
    have hp : -(|p| + |q|) ≤ p := by
      linarith only [neg_abs_le p, abs_nonneg q]
    have hq : q ≤ |p| + |q| := by
      linarith only [le_abs_self q, abs_nonneg p]
    constructor
    · have ht := mul_le_mul_of_nonneg_right hp hx
      nlinarith only [ht, hlower x hx]
    · exact (hupper x hx).trans (mul_le_mul_of_nonneg_right hq hx)
  have habs (x : ℝ) : |f x| ≤ (|p| + |q|) * |x| := by
    by_cases hx : 0 ≤ x
    · exact habs_pos x hx
    · have hx' : 0 ≤ -x := by linarith
      have hh := habs_pos (-x) hx'
      simpa only [map_neg, abs_neg] using hh
  have hcont : Continuous f :=
    AddMonoidHomClass.continuous_of_bound f (|p| + |q|) (by
      intro x
      simpa only [Real.norm_eq_abs] using habs x)
  refine ⟨f 1, ?_, ?_, ?_⟩
  · simpa only [mul_one] using hlower 1 zero_le_one
  · simpa only [mul_one] using hupper 1 zero_le_one
  · intro x
    exact continuous_additive_real_eq_mul f hcont x

/-- A multiplicative function between two powers is a power. -/
theorem exists_rpow_of_mul {φ : ℝ → ℝ} (hpos : ∀ a, 0 < a → 0 < φ a)
    (hmul : ∀ a b, 0 < a → 0 < b → φ (a * b) = φ a * φ b) {c C p q : ℝ} (hc : 0 < c)
    (hlow : ∀ a, 1 ≤ a → c * a ^ p ≤ φ a) (hup : ∀ a, 1 ≤ a → φ a ≤ C * a ^ q) :
    ∃ θ : ℝ, p ≤ θ ∧ θ ≤ q ∧ ∀ a, 0 < a → φ a = a ^ θ := by
  have hzero : Real.log (φ 1) = 0 := by
    have hh : φ 1 = φ 1 * φ 1 := by
      simpa only [one_mul] using hmul 1 1 zero_lt_one zero_lt_one
    have hlog := congrArg Real.log hh
    rw [Real.log_mul (ne_of_gt (hpos 1 zero_lt_one))
      (ne_of_gt (hpos 1 zero_lt_one))] at hlog
    linarith
  let f : ℝ →+ ℝ :=
    { toFun := fun x => Real.log (φ (Real.exp x))
      map_zero' := by
        simpa only [Real.exp_zero] using hzero
      map_add' := by
        intro x y
        rw [Real.exp_add, hmul _ _ (Real.exp_pos x) (Real.exp_pos y)]
        exact Real.log_mul
          (ne_of_gt (hpos _ (Real.exp_pos x)))
          (ne_of_gt (hpos _ (Real.exp_pos y))) }
  have hC : 0 < C := by
    have hu1 : φ 1 ≤ C := by
      simpa using hup 1 (le_refl _)
    exact lt_of_lt_of_le (hpos 1 zero_lt_one) hu1
  have hloglow : ∀ x : ℝ, 0 ≤ x → Real.log c + p * x ≤ f x := by
    intro x hx
    have hexp : 1 ≤ Real.exp x := by
      simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr hx)
    have hh := Real.log_le_log
      (mul_pos hc (Real.rpow_pos_of_pos (Real.exp_pos x) p))
      (hlow (Real.exp x) hexp)
    rw [Real.log_mul (ne_of_gt hc)
        (ne_of_gt (Real.rpow_pos_of_pos (Real.exp_pos x) p)),
      Real.log_rpow (Real.exp_pos x) p, Real.log_exp] at hh
    exact hh
  have hlogup : ∀ x : ℝ, 0 ≤ x → f x ≤ Real.log C + q * x := by
    intro x hx
    have hexp : 1 ≤ Real.exp x := by
      simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr hx)
    have hh := Real.log_le_log
      (hpos (Real.exp x) (Real.exp_pos x))
      (hup (Real.exp x) hexp)
    rw [Real.log_mul (ne_of_gt hC)
        (ne_of_gt (Real.rpow_pos_of_pos (Real.exp_pos x) q)),
      Real.log_rpow (Real.exp_pos x) q, Real.log_exp] at hh
    exact hh
  obtain ⟨θ, hp, hq, hθ⟩ :=
    additive_linear_of_bounds f (Real.log c) (Real.log C) p q hloglow hlogup
  refine ⟨θ, hp, hq, ?_⟩
  intro a ha
  have hh : Real.log (φ a) = Real.log a * θ := by
    have ht := hθ (Real.log a)
    change Real.log (φ (Real.exp (Real.log a))) = Real.log a * θ at ht
    rw [Real.exp_log ha] at ht
    exact ht
  calc
    φ a = Real.exp (Real.log (φ a)) := (Real.exp_log (hpos a ha)).symm
    _ = Real.exp (Real.log a * θ) := by rw [hh]
    _ = a ^ θ := (Real.rpow_def_of_pos ha θ).symm

/-- Among finitely many scales there is one at which a positive sequence does not drop by more than the
average factor. -/
theorem exists_small_ratio {n : ℕ → ℝ} {I : ℕ} (hI : 1 ≤ I) (hpos : ∀ i ≤ I, 0 < n i) {K : ℝ} (hK : 0 < K)
    (h : n 0 ≤ K ^ I * n I) : ∃ i < I, n i ≤ K * n (i + 1) := by
  classical
  by_contra! hbad
  have hchain : ∀ j : ℕ, j + 1 ≤ I → K ^ (j + 1) * n (j + 1) < n 0 := by
    intro j
    induction j with
    | zero =>
        intro hj
        simpa using hbad 0 (by omega)
    | succ j ih =>
        intro hj
        have hprev : K ^ (j + 1) * n (j + 1) < n 0 :=
          ih (by omega)
        have hnext : K * n (j + 1 + 1) < n (j + 1) :=
          hbad (j + 1) (by omega)
        calc
          K ^ (j + 1 + 1) * n (j + 1 + 1) =
              K ^ (j + 1) * (K * n (j + 1 + 1)) := by
                rw [pow_succ]
                ring
          _ < K ^ (j + 1) * n (j + 1) :=
            mul_lt_mul_of_pos_left hnext (pow_pos hK _)
          _ < n 0 := hprev
  have hidx : I - 1 + 1 = I := Nat.sub_add_cancel hI
  have hfinal : K ^ I * n I < n 0 := by
    simpa only [hidx] using hchain (I - 1) (by omega)
  exact (not_lt_of_ge h) hfinal

/-- For a positive semidefinite even kernel `D` the differences `D 0 - D z` grow at most quadratically. -/
theorem kernel_difference_le {G : Type*} [AddCommGroup G] {D : G → ℝ} (heven : ∀ z, D (-z) = D z)
    (hpos : ∀ (s : Finset G) (ξ : G → ℝ), 0 ≤ ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * D (x - y)) :
    (∀ (l : ℕ) (z : G), D 0 - D (l • z) ≤ l ^ 2 * (D 0 - D z)) ∧
      ∀ x y : G, D 0 - D (x + y) ≤ 2 * (D 0 - D x) + 2 * (D 0 - D y) := by
  classical
  have hthree (r t : ℝ) (x y : G) :
      0 ≤ r * (r + t) * (D 0 - D x) + t * (r + t) * (D 0 - D y) -
        r * t * (D 0 - D (x + y)) := by
    let s : Finset G := {0, x, x + y}
    have h0 : (0 : G) ∈ s := by simp [s]
    have hx : x ∈ s := by simp [s]
    have hxy : x + y ∈ s := by simp [s]
    have hsum (p q : G) (hp : p ∈ s) (hq : q ∈ s) (α β : ℝ) :
        (∑ u ∈ s, ∑ v ∈ s,
          (if u = p then α else 0) * (if v = q then β else 0) * D (u - v)) =
          α * β * D (p - q) := by
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]
        · simp
        · intro v hv hvq
          simp [hvq]
        · intro hq'
          exact (hq' hq).elim
      · intro u hu hup
        simp [hup]
      · intro hp'
        exact (hp' hp).elim
    let ξ : G → ℝ := fun u =>
      (if u = 0 then r else 0) +
        (if u = x then -(r + t) else 0) +
        (if u = x + y then t else 0)
    have hps := hpos s ξ
    dsimp only [ξ] at hps
    simp only [add_mul, mul_add, Finset.sum_add_distrib] at hps
    simp only [
      hsum 0 0 h0 h0,
      hsum 0 x h0 hx,
      hsum 0 (x + y) h0 hxy,
      hsum x 0 hx h0,
      hsum x x hx hx,
      hsum x (x + y) hx hxy,
      hsum (x + y) 0 hxy h0,
      hsum (x + y) x hxy hx,
      hsum (x + y) (x + y) hxy hxy] at hps
    have hsub : x - (x + y) = -y := by abel
    have haddsub : x + y - x = y := by abel
    simp only [sub_self, sub_zero, zero_sub, hsub, haddsub, heven] at hps
    nlinarith only [hps]
  constructor
  · intro l z
    induction l with
    | zero =>
        simp
    | succ l ih =>
        by_cases hl : l = 0
        · subst l
          simp
        · have hlpos : 0 < (l : ℝ) := by
            exact_mod_cast (Nat.pos_of_ne_zero hl)
          have hstep := hthree 1 (l : ℝ) (l • z) z
          have hz : l • z + z = (l + 1) • z := by
            simp only [add_nsmul, one_nsmul]
          rw [hz] at hstep
          have hmul := mul_le_mul_of_nonneg_left ih
            (show 0 ≤ 1 + (l : ℝ) by positivity)
          have hnext :
              (l : ℝ) * (D 0 - D ((l + 1) • z)) ≤
                (l : ℝ) * (((l : ℝ) + 1) ^ 2 * (D 0 - D z)) := by
            nlinarith only [hstep, hmul]
          have hnext' :
              D 0 - D ((l + 1) • z) ≤
                ((l : ℝ) + 1) ^ 2 * (D 0 - D z) := by
            by_contra hnot
            have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hnot) hlpos
            exact (not_lt_of_ge hnext) hlt
          simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, Nat.cast_pow] using hnext'
  · intro x y
    have hstep := hthree 1 1 x y
    nlinarith only [hstep]

/-- If for every tolerance one number is close to all families in the limit, the families have one common
limit. -/
theorem exists_common_limit {Z ι : Type*} [Nonempty Z] {l : Filter ι} [l.NeBot] {a : Z → ι → ℝ}
    (h : ∀ ε > 0, ∃ L : ℝ, ∀ z, ∀ᶠ i in l, |a z i - L| ≤ ε) : ∃ L : ℝ, ∀ z, Tendsto (a z) l (𝓝 L) := by
  classical
  let z₀ : Z := Classical.choice inferInstance
  have ha : Cauchy (Filter.map (a z₀) l) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, ?_⟩
    intro ε hε
    obtain ⟨M, hM⟩ := h (ε / 3) (by linarith)
    refine ⟨{x : ℝ | |x - M| ≤ ε / 3}, ?_, ?_⟩
    · change ∀ᶠ i in l, |a z₀ i - M| ≤ ε / 3
      exact hM z₀
    · intro x hx y hy
      calc
        dist x y ≤ dist x M + dist M y := dist_triangle _ _ _
        _ = |x - M| + |y - M| := by
          rw [Real.dist_eq, Real.dist_eq, abs_sub_comm M y]
        _ ≤ ε / 3 + ε / 3 := add_le_add hx hy
        _ < ε := by linarith
  obtain ⟨L, hL⟩ := cauchy_iff_exists_le_nhds.1 ha
  have hz₀ : Tendsto (a z₀) l (𝓝 L) := hL
  refine ⟨L, fun z => Metric.tendsto_nhds.2 ?_⟩
  intro ε hε
  obtain ⟨M, hM⟩ := h (ε / 4) (by linarith)
  have hnear : ∀ᶠ i in l, dist (a z₀ i) L < ε / 4 :=
    (Metric.tendsto_nhds.1 hz₀) (ε / 4) (by linarith)
  filter_upwards [hM z, hM z₀, hnear] with i hi hi₀ hiL
  have hi' : dist (a z i) M ≤ ε / 4 := by
    simpa only [Real.dist_eq] using hi
  have hi₀' : dist M (a z₀ i) ≤ ε / 4 := by
    rw [dist_comm, Real.dist_eq]
    exact hi₀
  calc
    dist (a z i) L ≤ dist (a z i) M + dist M L := dist_triangle _ _ _
    _ ≤ dist (a z i) M + (dist M (a z₀ i) + dist (a z₀ i) L) :=
      add_le_add le_rfl (dist_triangle M (a z₀ i) L)
    _ < ε := by linarith

end IsingMag
