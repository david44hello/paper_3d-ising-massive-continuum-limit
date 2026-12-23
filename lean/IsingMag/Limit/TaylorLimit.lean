-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Convergence of functions with uniformly bounded derivatives of all orders

If the derivatives of order `k` of the functions `f i` on `[0, S]` are at most
`C ^ (k + 1) k!`, and all derivatives converge at `0`, then all derivatives converge
uniformly on `[0, S]`.
-/

@[expose] public section

open Filter Topology Set

namespace IsingMag

/-- A Taylor polynomial written directly in terms of a specified derivative family.
The expansion point is `t`, and the evaluation point is `x`. -/
private noncomputable def jetTaylor (u : ℕ → ℝ → ℝ) (n : ℕ) (t x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    (j.factorial : ℝ)⁻¹ * (x - t) ^ j * u j t

private theorem jetTaylor_self (u : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :
    jetTaylor u n x x = u 0 x := by
  classical
  unfold jetTaylor
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j hj hj0
    simp [hj0]
  · simp

/-- Differentiating a Taylor polynomial in its expansion point makes all but
the final term cancel. This uses the given derivative family directly. -/
private theorem hasDerivWithinAt_jetTaylor
    {u : ℕ → ℝ → ℝ} {A : Set ℝ} {t x : ℝ}
    (hder : ∀ j, HasDerivWithinAt (u j) (u (j + 1) t) A t) (n : ℕ) :
    HasDerivWithinAt (fun y => jetTaylor u n y x)
      ((n.factorial : ℝ)⁻¹ * (x - t) ^ n * u (n + 1) t) A t := by
  induction n with
  | zero =>
      simpa [jetTaylor] using hder 0
  | succ n ih =>
      have hmono :
          HasDerivWithinAt (fun y : ℝ => (x - y) ^ (n + 1))
            (-(n + 1 : ℝ) * (x - t) ^ n) A t :=
        (monomial_has_deriv_aux t x n).hasDerivWithinAt
      have hadd :=
        ih.add
          ((hmono.const_mul (((n + 1).factorial : ℝ)⁻¹)).mul
            (hder (n + 1)))
      convert! hadd using 1
      · funext y
        simp only [jetTaylor, Finset.sum_range_succ]
        rfl
      · have hf : (n.factorial : ℝ) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero n
        have hn : (n : ℝ) + 1 ≠ 0 := by
          positivity
        simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp [hf, hn] <;> ring

/-- A Taylor remainder estimate for a specified derivative family.

The denominator is `n!` rather than `(n+1)!`. This slightly weaker estimate
suffices for geometric decay on sufficiently short intervals. -/
private theorem jetTaylor_remainder_bound
    {u : ℕ → ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (n : ℕ)
    (hder : ∀ j, ∀ t ∈ Icc a b,
      HasDerivWithinAt (u j) (u (j + 1) t) (Icc a b) t)
    (hbound : ∀ t ∈ Icc a b, |u (n + 1) t| ≤ M) :
    |u 0 b - jetTaylor u n a b| ≤
      M * (b - a) ^ (n + 1) / (n.factorial : ℝ) := by
  have hM : 0 ≤ M :=
    (abs_nonneg (u (n + 1) a)).trans (hbound a ⟨le_rfl, hab⟩)
  have hp :
      ∀ t ∈ Icc a b,
        HasDerivWithinAt (fun y => jetTaylor u n y b)
          ((n.factorial : ℝ)⁻¹ * (b - t) ^ n * u (n + 1) t)
          (Icc a b) t := by
    intro t ht
    exact hasDerivWithinAt_jetTaylor (fun j => hder j t ht) n
  have hdb :
      ∀ t ∈ Ico a b,
        ‖(n.factorial : ℝ)⁻¹ * (b - t) ^ n * u (n + 1) t‖ ≤
          (n.factorial : ℝ)⁻¹ * (b - a) ^ n * M := by
    intro t ht
    have hbt : 0 ≤ b - t := sub_nonneg.mpr ht.2.le
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    calc
      ‖(n.factorial : ℝ)⁻¹ * (b - t) ^ n * u (n + 1) t‖ =
          (n.factorial : ℝ)⁻¹ * (b - t) ^ n * |u (n + 1) t| := by
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (show
                0 ≤ (n.factorial : ℝ)⁻¹ * (b - t) ^ n by positivity)]
      _ ≤ (n.factorial : ℝ)⁻¹ * (b - t) ^ n * M :=
        mul_le_mul_of_nonneg_left
          (hbound t ⟨ht.1, ht.2.le⟩) (by positivity)
      _ ≤ (n.factorial : ℝ)⁻¹ * (b - a) ^ n * M := by
        gcongr <;> linarith [ht.1]
  have hpbound :=
    norm_image_sub_le_of_norm_deriv_le_segment' hp hdb b ⟨hab, le_rfl⟩
  rw [jetTaylor_self, Real.norm_eq_abs] at hpbound
  calc
    |u 0 b - jetTaylor u n a b| ≤
        ((n.factorial : ℝ)⁻¹ * (b - a) ^ n * M) * (b - a) := hpbound
    _ = M * (b - a) ^ (n + 1) / (n.factorial : ℝ) := by
      rw [pow_succ, div_eq_mul_inv]
      ring

/-- The scalar remainder bound tends to zero on intervals of length `1 / (2*C)`.
After cancellation of powers of `C`, this is a polynomial times `2⁻ⁿ`. -/
private theorem jetTaylor_tail_tendsto
    (B : ℝ) {C : ℝ} (hC : 0 < C) (k : ℕ) :
    Tendsto
      (fun n : ℕ =>
        (B * C ^ (k + (n + 1)) * ((k + (n + 1)).factorial : ℝ)) *
          (1 / (2 * C)) ^ (n + 1) / (n.factorial : ℝ))
      atTop (𝓝 0) := by
  let v : ℕ → ℝ := fun n =>
    ((k + (n + 1)).factorial : ℝ) / (n.factorial : ℝ) /
      (2 : ℝ) ^ (n + 1)
  have hv_nonneg (n : ℕ) : 0 ≤ v n := by
    dsimp [v]
    positivity
  have hrec (n : ℕ) :
      (2 * ((n : ℝ) + 1)) * v (n + 1) =
        ((k : ℝ) + (n : ℝ) + 2) * v n := by
    have hfn : (n.factorial : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero n
    have hn1 : (n : ℝ) + 1 ≠ 0 := by
      positivity
    have hp : (2 : ℝ) ^ n ≠ 0 := by
      positivity
    have hk : k + (n + 1 + 1) = (k + (n + 1)) + 1 := by
      omega
    dsimp [v]
    rw [hk]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, pow_succ]
    field_simp [hfn, hn1, hp] <;> ring
  have hsum : Summable v := by
    apply summable_of_ratio_norm_eventually_le (r := (3 / 4 : ℝ)) (by norm_num)
    filter_upwards [eventually_ge_atTop (2 * k + 1)] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hv_nonneg (n + 1)), abs_of_nonneg (hv_nonneg n)]
    have hn' : (2 : ℝ) * (k : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast hn
    have hp : 0 < 2 * ((n : ℝ) + 1) := by
      positivity
    have hcoef :
        (k : ℝ) + (n : ℝ) + 2 ≤
          (3 / 4 : ℝ) * (2 * ((n : ℝ) + 1)) := by
      linarith
    suffices hmul :
        (2 * ((n : ℝ) + 1)) * v (n + 1) ≤
          (2 * ((n : ℝ) + 1)) * ((3 / 4 : ℝ) * v n) by
      by_contra hnot
      exact (not_lt_of_ge hmul)
        (mul_lt_mul_of_pos_left (lt_of_not_ge hnot) hp)
    calc
      (2 * ((n : ℝ) + 1)) * v (n + 1) =
          ((k : ℝ) + (n : ℝ) + 2) * v n := hrec n
      _ ≤ ((3 / 4 : ℝ) * (2 * ((n : ℝ) + 1))) * v n :=
        mul_le_mul_of_nonneg_right hcoef (hv_nonneg n)
      _ = (2 * ((n : ℝ) + 1)) * ((3 / 4 : ℝ) * v n) := by
        ring
  have hvlim : Tendsto v atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  have hvlim' :
      Tendsto (fun n => (B * C ^ k) * v n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hvlim.const_mul (B * C ^ k)
  convert! hvlim' using 1
  funext n
  have hfn : (n.factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  dsimp [v]
  rw [pow_add, div_pow, one_pow, mul_pow]
  field_simp [hC.ne', hfn] <;> ring

/-- Vanishing of all the jets at one point propagates uniformly over a short
interval to its right. -/
private theorem uniform_zero_on_short_interval
    {ι : Type*} {l : Filter ι} {S C B a : ℝ}
    (hC : 0 < C) (hB : 0 ≤ B) (ha : a ∈ Icc 0 S)
    {u : ι → ℕ → ℝ → ℝ}
    (hder : ∀ᶠ i in l, ∀ k, ∀ s ∈ Icc 0 S,
      HasDerivWithinAt (u i k) (u i (k + 1) s) (Icc 0 S) s)
    (hbound : ∀ᶠ i in l, ∀ k, ∀ s ∈ Icc 0 S,
      |u i k s| ≤ B * C ^ k * k.factorial)
    (hzero : ∀ k, Tendsto (fun i => u i k a) l (𝓝 0)) :
    ∀ k, TendstoUniformlyOn (fun i => u i k) (fun _ => 0) l
      (Icc a (min (a + 1 / (2 * C)) S)) := by
  classical
  let h : ℝ := 1 / (2 * C)
  have hh : 0 < h := by
    dsimp [h]
    positivity
  intro k
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have htail := jetTaylor_tail_tendsto B hC k
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (htail.eventually (gt_mem_nhds (half_pos hε)))
  have hNsmall :
      (B * C ^ (k + (N + 1)) * ((k + (N + 1)).factorial : ℝ)) *
          (1 / (2 * C)) ^ (N + 1) / (N.factorial : ℝ) < ε / 2 :=
    hN N le_rfl
  let P : ι → ℝ := fun i =>
    ∑ j ∈ Finset.range (N + 1),
      (j.factorial : ℝ)⁻¹ * h ^ j * |u i (k + j) a|
  have hP : Tendsto P l (𝓝 0) := by
    have hterm (j : ℕ) :
        Tendsto
          (fun i => (j.factorial : ℝ)⁻¹ * h ^ j * |u i (k + j) a|)
          l (𝓝 0) := by
      simpa only [abs_zero, mul_zero] using
        ((hzero (k + j)).abs.const_mul ((j.factorial : ℝ)⁻¹ * h ^ j))
    simpa [P] using
      (tendsto_finset_sum (Finset.range (N + 1)) (fun j _ => hterm j))
  filter_upwards [hder, hbound,
    hP.eventually (gt_mem_nhds (half_pos hε))] with i hdi hbi hPi
  intro s hs
  change dist (0 : ℝ) (u i k s) < ε
  rw [Real.dist_eq, zero_sub, abs_neg]
  have hsS : s ∈ Icc 0 S :=
    ⟨ha.1.trans hs.1, hs.2.trans (min_le_right _ _)⟩
  have hsa0 : 0 ≤ s - a := sub_nonneg.mpr hs.1
  have hsah : s - a ≤ h := by
    have hs' : s ≤ a + h := hs.2.trans (min_le_left _ _)
    linarith
  have hsub : Icc a s ⊆ Icc 0 S := by
    intro t ht
    exact ⟨ha.1.trans ht.1, ht.2.trans hsS.2⟩
  let M : ℝ :=
    B * C ^ (k + (N + 1)) * ((k + (N + 1)).factorial : ℝ)
  have hM : 0 ≤ M := by
    dsimp [M]
    positivity
  have hd :
      ∀ j, ∀ t ∈ Icc a s,
        HasDerivWithinAt (fun x => u i (k + j) x)
          (u i (k + (j + 1)) t) (Icc a s) t := by
    intro j t ht
    simpa only [Nat.add_assoc] using
      (hdi (k + j) t (hsub ht)).mono hsub
  have hb :
      ∀ t ∈ Icc a s, |u i (k + (N + 1)) t| ≤ M := by
    intro t ht
    exact hbi (k + (N + 1)) t (hsub ht)
  have hr :=
    jetTaylor_remainder_bound
      (u := fun j t => u i (k + j) t) hs.1 N hd hb
  have hr' :
      |u i k s - jetTaylor (fun j t => u i (k + j) t) N a s| ≤
        M * h ^ (N + 1) / (N.factorial : ℝ) := by
    calc
      |u i k s - jetTaylor (fun j t => u i (k + j) t) N a s| ≤
          M * (s - a) ^ (N + 1) / (N.factorial : ℝ) := by
            simpa only [Nat.add_zero] using hr
      _ ≤ M * h ^ (N + 1) / (N.factorial : ℝ) := by
        gcongr <;> linarith
  have hp :
      |jetTaylor (fun j t => u i (k + j) t) N a s| ≤ P i := by
    unfold jetTaylor
    calc
      |∑ j ∈ Finset.range (N + 1),
          (j.factorial : ℝ)⁻¹ * (s - a) ^ j * u i (k + j) a| ≤
          ∑ j ∈ Finset.range (N + 1),
            |(j.factorial : ℝ)⁻¹ * (s - a) ^ j * u i (k + j) a| := by
              simpa only [Real.norm_eq_abs] using
                (norm_sum_le (Finset.range (N + 1))
                  (fun j =>
                    (j.factorial : ℝ)⁻¹ * (s - a) ^ j * u i (k + j) a))
      _ ≤ P i := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul,
          abs_of_nonneg (show 0 ≤ (j.factorial : ℝ)⁻¹ * (s - a) ^ j by
            positivity)]
        gcongr <;> linarith
  have hsmall : M * h ^ (N + 1) / (N.factorial : ℝ) < ε / 2 := by
    simpa only [M, h] using hNsmall
  calc
    |u i k s| =
        |(u i k s - jetTaylor (fun j t => u i (k + j) t) N a s) +
          jetTaylor (fun j t => u i (k + j) t) N a s| := by
            rw [sub_add_cancel]
    _ ≤ |u i k s - jetTaylor (fun j t => u i (k + j) t) N a s| +
          |jetTaylor (fun j t => u i (k + j) t) N a s| :=
      abs_add_le _ _
    _ ≤ M * h ^ (N + 1) / (N.factorial : ℝ) + P i :=
      add_le_add hr' hp
    _ < ε := by
      linarith

/-- Iteration of the short-interval lemma propagates vanishing across `[0,S]`. -/
private theorem uniform_zero_of_derivatives
    {ι : Type*} {l : Filter ι} {S C B : ℝ}
    (hS : 0 < S) (hC : 0 < C) (hB : 0 ≤ B)
    {u : ι → ℕ → ℝ → ℝ}
    (hder : ∀ᶠ i in l, ∀ k, ∀ s ∈ Icc 0 S,
      HasDerivWithinAt (u i k) (u i (k + 1) s) (Icc 0 S) s)
    (hbound : ∀ᶠ i in l, ∀ k, ∀ s ∈ Icc 0 S,
      |u i k s| ≤ B * C ^ k * k.factorial)
    (hzero : ∀ k, Tendsto (fun i => u i k 0) l (𝓝 0)) :
    ∀ k, TendstoUniformlyOn (fun i => u i k) (fun _ => 0) l (Icc 0 S) := by
  let h : ℝ := 1 / (2 * C)
  have hh : 0 < h := by
    dsimp [h]
    positivity
  have hiter :
      ∀ n : ℕ, ∀ k,
        TendstoUniformlyOn (fun i => u i k) (fun _ => 0) l
          (Icc 0 (min ((n : ℝ) * h) S)) := by
    intro n
    induction n with
    | zero =>
        intro k
        apply Metric.tendstoUniformlyOn_iff.mpr
        intro ε hε
        filter_upwards [(Metric.tendsto_nhds.mp (hzero k)) ε hε] with i hi
        intro s hs
        simp only [Nat.cast_zero, zero_mul, min_eq_left hS.le] at hs
        have hs0 : s = 0 := le_antisymm hs.2 hs.1
        simpa only [hs0, dist_comm] using hi
    | succ n ih =>
        let a : ℝ := min ((n : ℝ) * h) S
        have ha0 : 0 ≤ a :=
          le_min (mul_nonneg (Nat.cast_nonneg n) hh.le) hS.le
        have haS : a ≤ S := min_le_right _ _
        have hza : ∀ k, Tendsto (fun i => u i k a) l (𝓝 0) := by
          intro k
          exact (ih k).tendsto_at ⟨ha0, le_rfl⟩
        have hshort :=
          uniform_zero_on_short_interval hC hB
            (show a ∈ Icc 0 S from ⟨ha0, haS⟩) hder hbound hza
        intro k
        apply Metric.tendstoUniformlyOn_iff.mpr
        intro ε hε
        filter_upwards [
          (Metric.tendstoUniformlyOn_iff.mp (ih k)) ε hε,
          (Metric.tendstoUniformlyOn_iff.mp (hshort k)) ε hε] with i hi hi'
        intro s hs
        by_cases hsa : s ≤ a
        · exact hi s ⟨hs.1, hsa⟩
        · apply hi' s
          refine ⟨(lt_of_not_ge hsa).le, ?_⟩
          change s ≤ min (a + h) S
          refine le_min ?_ (hs.2.trans (min_le_right _ _))
          by_cases hn : (n : ℝ) * h ≤ S
          · have haeq : a = (n : ℝ) * h := min_eq_left hn
            rw [haeq]
            calc
              s ≤ ((n + 1 : ℕ) : ℝ) * h :=
                hs.2.trans (min_le_left _ _)
              _ = (n : ℝ) * h + h := by
                push_cast
                ring
          · have haeq : a = S := min_eq_right (le_of_not_ge hn)
            rw [haeq]
            have hsS : s ≤ S := hs.2.trans (min_le_right _ _)
            linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (S / h)
  have hSn : S ≤ (n : ℝ) * h := ((div_lt_iff₀ hh).mp hn).le
  intro k
  simpa only [min_eq_right hSn] using hiter n k

/-- The remaining analytic step: construct uniform limits. Continuity and
identification of their values at zero are handled separately below. -/
private theorem exists_uniform_limit_of_derivatives
    {ι : Type*} {l : Filter ι} [l.NeBot] {S C : ℝ}
    (hS : 0 < S) (hC : 1 ≤ C)
    {f : ι → ℕ → ℝ → ℝ}
    (hder : ∀ᶠ i in l, ∀ k, ∀ s ∈ Icc 0 S,
      HasDerivWithinAt (f i k) (f i (k + 1) s) (Icc 0 S) s)
    (hbound : ∀ᶠ i in l, ∀ k, ∀ s ∈ Icc 0 S,
      |f i k s| ≤ C ^ (k + 1) * k.factorial)
    {a : ℕ → ℝ} (ha : ∀ k, Tendsto (fun i => f i k 0) l (𝓝 (a k))) :
    ∃ g : ℕ → ℝ → ℝ,
      ∀ k, TendstoUniformlyOn (fun i => f i k) (g k) l (Icc 0 S) := by
  classical
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let u : (ι × ι) → ℕ → ℝ → ℝ :=
    fun p k s => f p.1 k s - f p.2 k s
  have hfst :
      Tendsto (fun p : ι × ι => p.1) (l ×ˢ l) l := tendsto_fst
  have hsnd :
      Tendsto (fun p : ι × ι => p.2) (l ×ˢ l) l := tendsto_snd
  have hdu :
      ∀ᶠ p in l ×ˢ l, ∀ k, ∀ s ∈ Icc 0 S,
        HasDerivWithinAt (u p k) (u p (k + 1) s) (Icc 0 S) s := by
    filter_upwards [hfst.eventually hder, hsnd.eventually hder] with p hp hp'
    intro k s hs
    change HasDerivWithinAt (fun x => f p.1 k x - f p.2 k x)
      (f p.1 (k + 1) s - f p.2 (k + 1) s) (Icc 0 S) s
    convert! (hp k s hs).sub (hp' k s hs) using 1 <;> rfl
  have hbu :
      ∀ᶠ p in l ×ˢ l, ∀ k, ∀ s ∈ Icc 0 S,
        |u p k s| ≤ (2 * C) * C ^ k * k.factorial := by
    filter_upwards [hfst.eventually hbound, hsnd.eventually hbound] with p hp hp'
    intro k s hs
    change |f p.1 k s - f p.2 k s| ≤
      (2 * C) * C ^ k * (k.factorial : ℝ)
    calc
      |f p.1 k s - f p.2 k s| ≤ |f p.1 k s| + |f p.2 k s| := by
        simpa only [Real.norm_eq_abs] using
          (norm_sub_le (f p.1 k s) (f p.2 k s))
      _ ≤ C ^ (k + 1) * (k.factorial : ℝ) +
            C ^ (k + 1) * (k.factorial : ℝ) :=
        add_le_add (hp k s hs) (hp' k s hs)
      _ = (2 * C) * C ^ k * (k.factorial : ℝ) := by
        rw [pow_succ]
        ring
  have hzu :
      ∀ k, Tendsto (fun p : ι × ι => u p k 0) (l ×ˢ l) (𝓝 0) := by
    intro k
    change Tendsto (fun p : ι × ι => f p.1 k 0 - f p.2 k 0)
      (l ×ˢ l) (𝓝 0)
    simpa only [Function.comp_def, sub_self] using
      (((ha k).comp hfst).sub ((ha k).comp hsnd))
  have hz :=
    uniform_zero_of_derivatives hS hCpos
      (show 0 ≤ 2 * C by positivity) hdu hbu hzu
  have hc (k : ℕ) :
      UniformCauchySeqOn (fun i => f i k) l (Icc 0 S) := by
    intro V hV
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.mp hV
    filter_upwards [
      (Metric.tendstoUniformlyOn_iff.mp (hz k)) ε hε] with p hp
    intro s hs
    apply hεV
    simpa only [u, Real.dist_eq, zero_sub, abs_neg] using hp s hs
  have hex :
      ∀ k s, ∃ z : ℝ,
        s ∈ Icc 0 S → Tendsto (fun i => f i k s) l (𝓝 z) := by
    intro k s
    by_cases hs : s ∈ Icc 0 S
    · obtain ⟨z, hz⟩ :=
        cauchy_map_iff_exists_tendsto.mp ((hc k).cauchy_map hs)
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun hs' => (hs hs').elim⟩
  choose g hg using hex
  refine ⟨g, ?_⟩
  intro k
  apply (hc k).tendstoUniformlyOn_of_tendsto
  intro s hs
  exact hg k s hs

/-- `f i k` is the derivative of order `k` of the function `f i 0` on `[0, S]`. -/
theorem tendstoUniformlyOn_of_derivatives {ι : Type*} {l : Filter ι} [l.NeBot] {S C : ℝ} (hS : 0 < S) (hC : 1 ≤ C)
    {f : ι → ℕ → ℝ → ℝ}
    (hder : ∀ᶠ i in l, ∀ k, ∀ s ∈ Icc 0 S, HasDerivWithinAt (f i k) (f i (k + 1) s) (Icc 0 S) s)
    (hbound : ∀ᶠ i in l, ∀ k, ∀ s ∈ Icc 0 S, |f i k s| ≤ C ^ (k + 1) * k.factorial)
    {a : ℕ → ℝ} (ha : ∀ k, Tendsto (fun i => f i k 0) l (𝓝 (a k))) :
    ∃ g : ℕ → ℝ → ℝ, (∀ k, ContinuousOn (g k) (Icc 0 S)) ∧ (∀ k, g k 0 = a k) ∧
      ∀ k, TendstoUniformlyOn (fun i => f i k) (g k) l (Icc 0 S) := by
  obtain ⟨g, hg⟩ :=
    exists_uniform_limit_of_derivatives hS hC hder hbound ha
  refine ⟨g, ?_, ?_, hg⟩
  · intro k
    have hcont : ∀ᶠ i in l, ContinuousOn (f i k) (Icc 0 S) := by
      filter_upwards [hder] with i hi
      intro s hs
      exact (hi k s hs).continuousWithinAt
    exact (hg k).continuousOn hcont.frequently
  · intro k
    exact tendsto_nhds_unique
      ((hg k).tendsto_at ⟨le_rfl, hS.le⟩) (ha k)

/-- The limits depend only on the limits of the derivatives at `0`. -/
theorem tendsto_sub_of_derivatives {ι : Type*} {l : Filter ι} [l.NeBot] {S C : ℝ} (hS : 0 < S) (hC : 1 ≤ C)
    {f f' : ι → ℕ → ℝ → ℝ}
    (hder : ∀ᶠ i in l, ∀ k, ∀ s ∈ Icc 0 S, HasDerivWithinAt (f i k) (f i (k + 1) s) (Icc 0 S) s)
    (hder' : ∀ᶠ i in l, ∀ k, ∀ s ∈ Icc 0 S, HasDerivWithinAt (f' i k) (f' i (k + 1) s) (Icc 0 S) s)
    (hbound : ∀ᶠ i in l, ∀ k, ∀ s ∈ Icc 0 S, |f i k s| ≤ C ^ (k + 1) * k.factorial)
    (hbound' : ∀ᶠ i in l, ∀ k, ∀ s ∈ Icc 0 S, |f' i k s| ≤ C ^ (k + 1) * k.factorial)
    (h0 : ∀ k, Tendsto (fun i => f i k 0 - f' i k 0) l (𝓝 0)) :
    ∀ k, ∀ s ∈ Icc 0 S, Tendsto (fun i => f i k s - f' i k s) l (𝓝 0) := by
  -- Adjoin an identically zero branch. The first theorem supplies a common
  -- limit for both branches, and the zero branch forces that limit to vanish.
  let L : Filter (ι × Bool) := l ×ˢ (⊤ : Filter Bool)
  let F : (ι × Bool) → ℕ → ℝ → ℝ :=
    fun p k s => if p.2 then f p.1 k s - f' p.1 k s else 0
  letI : L.NeBot := by
    dsimp [L]
    infer_instance
  have hfst : Tendsto (fun p : ι × Bool => p.1) L l := tendsto_fst
  have hC0 : 0 ≤ C := by linarith
  have hD : 1 ≤ 2 * C := by linarith
  have hD0 : 0 ≤ 2 * C := by linarith
  have hpow (k : ℕ) : C ^ k ≤ (2 * C) ^ k := by
    gcongr <;> linarith
  have hFder :
      ∀ᶠ p in L, ∀ k, ∀ s ∈ Icc 0 S,
        HasDerivWithinAt (F p k) (F p (k + 1) s) (Icc 0 S) s := by
    filter_upwards [hfst.eventually (hder.and hder')] with p hp
    intro k s hs
    rcases p with ⟨i, b⟩
    cases b with
    | false =>
        simpa [F] using
          (hasDerivWithinAt_const s (Icc 0 S) (0 : ℝ))
    | true =>
        change HasDerivWithinAt (fun x => f i k x - f' i k x)
          (f i (k + 1) s - f' i (k + 1) s) (Icc 0 S) s
        convert! (hp.1 k s hs).sub (hp.2 k s hs) using 1 <;> rfl
  have hFbound :
      ∀ᶠ p in L, ∀ k, ∀ s ∈ Icc 0 S,
        |F p k s| ≤ (2 * C) ^ (k + 1) * k.factorial := by
    filter_upwards [hfst.eventually (hbound.and hbound')] with p hp
    intro k s hs
    rcases p with ⟨i, b⟩
    cases b with
    | false =>
        simpa [F] using
          (mul_nonneg (pow_nonneg hD0 (k + 1)) (Nat.cast_nonneg k.factorial) :
            (0 : ℝ) ≤ (2 * C) ^ (k + 1) * (k.factorial : ℝ))
    | true =>
        change |f i k s - f' i k s| ≤
          (2 * C) ^ (k + 1) * (k.factorial : ℝ)
        calc
          |f i k s - f' i k s| ≤ |f i k s| + |f' i k s| := by
            simpa only [Real.norm_eq_abs] using
              (norm_sub_le (f i k s) (f' i k s))
          _ ≤ C ^ (k + 1) * (k.factorial : ℝ) +
                C ^ (k + 1) * (k.factorial : ℝ) :=
            add_le_add (hp.1 k s hs) (hp.2 k s hs)
          _ = (2 * C) * C ^ k * (k.factorial : ℝ) := by
            simp only [pow_succ]
            ring
          _ ≤ (2 * C) * (2 * C) ^ k * (k.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpow k) hD0)
              (Nat.cast_nonneg k.factorial)
          _ = (2 * C) ^ (k + 1) * (k.factorial : ℝ) := by
            simp only [pow_succ]
            ring
  have hFzero :
      ∀ k, Tendsto (fun p : ι × Bool => F p k 0) L (𝓝 (0 : ℝ)) := by
    intro k
    have hh :
        Tendsto (fun p : ι × Bool => f p.1 k 0 - f' p.1 k 0)
          L (𝓝 (0 : ℝ)) :=
      (h0 k).comp hfst
    rw [Metric.tendsto_nhds] at hh ⊢
    intro ε hε
    filter_upwards [hh ε hε] with p hp
    rcases p with ⟨i, b⟩
    cases b with
    | false =>
        simpa [F] using hε
    | true =>
        simpa [F] using hp
  obtain ⟨g, _, _, hgu⟩ :=
    tendstoUniformlyOn_of_derivatives
      (l := L) (C := 2 * C) (f := F) (a := fun _ => 0)
      hS hD hFder hFbound hFzero
  have hbranch (b : Bool) : Tendsto (fun i : ι => (i, b)) l L := by
    exact tendsto_id.prodMk
      (show Tendsto (fun _ : ι => b) l (⊤ : Filter Bool) from le_top)
  intro k s hs
  have hpoint := (hgu k).tendsto_at hs
  have hfalse := hpoint.comp (hbranch false)
  have htrue := hpoint.comp (hbranch true)
  change Tendsto (fun _ : ι => (0 : ℝ)) l (𝓝 (g k s)) at hfalse
  change Tendsto (fun i : ι => f i k s - f' i k s) l (𝓝 (g k s)) at htrue
  have hgzero : g k s = 0 :=
    tendsto_nhds_unique hfalse tendsto_const_nhds
  rw [hgzero] at htrue
  exact htrue

end IsingMag
