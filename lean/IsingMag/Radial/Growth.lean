-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# A bound for an operator from the growth of its powers
-/

@[expose] public section

open scoped InnerProductSpace

namespace IsingMag

private theorem le_of_dyadic_pow_le {x k C : ℝ} (hx : 0 ≤ x) (hk : 0 ≤ k)
    (h : ∀ n : ℕ, x ^ (2 ^ n) ≤ C * k ^ (2 ^ n)) :
    x ≤ k := by
  by_contra hnot
  have hlt : k < x := lt_of_not_ge hnot
  rcases hk.eq_or_lt with hkzero | hkpos
  · have hh := h 0
    norm_num [← hkzero] at hh
    linarith
  · let r : ℝ := x / k
    have hr : 1 < r := (one_lt_div hkpos).2 hlt
    have hr_bound (n : ℕ) : r ^ (2 ^ n) ≤ C := by
      dsimp only [r]
      rw [div_pow, div_le_iff₀ (pow_pos hkpos _)]
      exact h n
    have hlinear : ∀ m : ℕ, 1 + (m : ℝ) * (r - 1) ≤ r ^ m := by
      intro m
      induction m with
      | zero =>
          norm_num
      | succ m ih =>
          rw [pow_succ, Nat.cast_succ]
          have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
          have hsq := mul_nonneg hm (sq_nonneg (r - 1))
          have hmul := mul_le_mul_of_nonneg_right ih
            (le_trans (by norm_num : (0 : ℝ) ≤ 1) hr.le)
          nlinarith
    have htwo : ∀ m : ℕ, m ≤ 2 ^ m := by
      intro m
      induction m with
      | zero =>
          norm_num
      | succ m ih =>
          rw [pow_succ]
          have hpos : 0 < (2 : ℕ) ^ m := pow_pos (by norm_num) _
          omega
    obtain ⟨n, hn⟩ := exists_nat_gt ((C - 1) / (r - 1))
    have hn' : C - 1 < (n : ℝ) * (r - 1) :=
      (div_lt_iff₀ (sub_pos.mpr hr)).mp hn
    have hnat : (n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
      exact_mod_cast htwo n
    have hmul := mul_le_mul_of_nonneg_right hnat (sub_nonneg.mpr hr.le)
    have hl := hlinear (2 ^ n)
    have hu := hr_bound n
    linarith

private theorem extend_dense_submodule {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [NormedSpace ℝ 𝓗] [CompleteSpace 𝓗] (p : Submodule ℝ 𝓗)
    (hdense : p.topologicalClosure = ⊤) (S : p →L[ℝ] 𝓗)
    {K : ℝ} (hK : 0 ≤ K) (hS : ‖S‖ ≤ K) :
    ∃ A : 𝓗 →L[ℝ] 𝓗, ‖A‖ ≤ K ∧ ∀ y : p, A (y : 𝓗) = S y := by
  let e : p →L[ℝ] 𝓗 := p.subtypeL
  have hclosure : closure (p : Set 𝓗) = Set.univ := by
    change (p.topologicalClosure : Set 𝓗) = Set.univ
    rw [hdense]
    rfl
  have hd : DenseRange e := by
    change Dense (Set.range (fun y : p => (y : 𝓗)))
    have hrange : Set.range (fun y : p => (y : 𝓗)) = (p : Set 𝓗) := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact y.property
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
    rw [hrange]
    exact dense_iff_closure_eq.mpr hclosure
  have he : ∀ y : p, ‖y‖ ≤ ((1 : NNReal) : ℝ) * ‖e y‖ := by
    intro y
    change ‖(y : 𝓗)‖ ≤ ((1 : NNReal) : ℝ) * ‖(y : 𝓗)‖
    simp
  refine ⟨S.extend e, ?_, ?_⟩
  · calc
      ‖S.extend e‖ ≤ ((1 : NNReal) : ℝ) * ‖S‖ :=
        S.opNorm_extend_le (e := e) (N := 1) hd he
      _ ≤ K := by simpa using hS
  · intro y
    exact S.extend_eq hd
      (ContinuousLinearMap.isUniformEmbedding_of_bound e he).isUniformInducing y

/-- Let `Ψ` map a vector space into an inner product space, let `T` and `T'` be linear maps of the
vector space that are adjoint to each other for the scalar product of the images, and let the matrix
elements of the powers of `T' T` at `u` grow at most like `K ^ m`.  Then `Ψ (T u)` is at most `√K`
times as long as `Ψ u`. -/
theorem norm_sq_le_of_growth {𝒱 𝓗 : Type*} [AddCommGroup 𝒱] [Module ℝ 𝒱] [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℝ 𝓗] (Ψ : 𝒱 →ₗ[ℝ] 𝓗) (T T' : 𝒱 →ₗ[ℝ] 𝒱)
    (hadj : ∀ u w, ⟪Ψ (T u), Ψ w⟫_ℝ = ⟪Ψ u, Ψ (T' w)⟫_ℝ) {K : ℝ} (hK : 0 ≤ K) (u : 𝒱)
    (hgrowth : ∃ C : ℝ, ∀ m : ℕ, ⟪Ψ u, Ψ (((T' ∘ₗ T) ^ m) u)⟫_ℝ ≤ C * K ^ m) :
    ‖Ψ (T u)‖ ^ 2 ≤ K * ‖Ψ u‖ ^ 2 := by
  let A : 𝒱 →ₗ[ℝ] 𝒱 := T' ∘ₗ T
  have hA (v w : 𝒱) :
      ⟪Ψ (A v), Ψ w⟫_ℝ = ⟪Ψ v, Ψ (A w)⟫_ℝ := by
    calc
      ⟪Ψ (A v), Ψ w⟫_ℝ = ⟪Ψ w, Ψ (T' (T v))⟫_ℝ :=
        real_inner_comm _ _
      _ = ⟪Ψ (T w), Ψ (T v)⟫_ℝ := (hadj w (T v)).symm
      _ = ⟪Ψ (T v), Ψ (T w)⟫_ℝ := real_inner_comm _ _
      _ = ⟪Ψ v, Ψ (A w)⟫_ℝ := hadj v (T w)
  have hpow (m : ℕ) (v w : 𝒱) :
      ⟪Ψ ((A ^ m) v), Ψ w⟫_ℝ = ⟪Ψ v, Ψ ((A ^ m) w)⟫_ℝ := by
    induction m generalizing v w with
    | zero =>
        simp
    | succ m ih =>
        calc
          ⟪Ψ ((A ^ (m + 1)) v), Ψ w⟫_ℝ =
              ⟪Ψ (A ((A ^ m) v)), Ψ w⟫_ℝ := by
                simp only [pow_succ'] <;> rfl
          _ = ⟪Ψ ((A ^ m) v), Ψ (A w)⟫_ℝ := hA _ _
          _ = ⟪Ψ v, Ψ ((A ^ m) (A w))⟫_ℝ := ih _ _
          _ = ⟪Ψ v, Ψ ((A ^ (m + 1)) w)⟫_ℝ := by
                simp only [pow_succ] <;> rfl
  let a : ℕ → ℝ := fun m => ⟪Ψ u, Ψ ((A ^ m) u)⟫_ℝ
  have ha0 : a 0 = ‖Ψ u‖ ^ 2 := by
    simp [a, real_inner_self_eq_norm_sq]
  have ha1 : a 1 = ‖Ψ (T u)‖ ^ 2 := by
    simp only [a, pow_one]
    change ⟪Ψ u, Ψ (T' (T u))⟫_ℝ = ‖Ψ (T u)‖ ^ 2
    rw [← hadj u (T u), real_inner_self_eq_norm_sq]
  have ha_even (m : ℕ) : a (2 * m) = ‖Ψ ((A ^ m) u)‖ ^ 2 := by
    calc
      a (2 * m) = ⟪Ψ u, Ψ ((A ^ m) ((A ^ m) u))⟫_ℝ := by
        simp only [a, two_mul, pow_add] <;> rfl
      _ = ⟪Ψ ((A ^ m) u), Ψ ((A ^ m) u)⟫_ℝ :=
        (hpow m u ((A ^ m) u)).symm
      _ = ‖Ψ ((A ^ m) u)‖ ^ 2 := real_inner_self_eq_norm_sq _
  have ha_sq (m : ℕ) : (a m) ^ 2 ≤ a 0 * a (2 * m) := by
    have hcs : |a m| ≤ ‖Ψ u‖ * ‖Ψ ((A ^ m) u)‖ :=
      abs_real_inner_le_norm _ _
    calc
      (a m) ^ 2 = |a m| ^ 2 := (sq_abs _).symm
      _ ≤ (‖Ψ u‖ * ‖Ψ ((A ^ m) u)‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ = a 0 * a (2 * m) := by
        rw [ha0, ha_even]
        ring
  have ha0nonneg : 0 ≤ a 0 := by
    rw [ha0]
    positivity
  have ha1nonneg : 0 ≤ a 1 := by
    rw [ha1]
    positivity
  obtain ⟨C, hC⟩ := hgrowth
  have hmain : a 1 ≤ K * a 0 := by
    rcases ha0nonneg.eq_or_lt with hz | hp
    · have hs := ha_sq 1
      rw [← hz] at hs ⊢
      nlinarith
    · let b : ℕ → ℝ := fun m => a m / a 0
      have hb1 : 0 ≤ b 1 := div_nonneg ha1nonneg hp.le
      have hb_sq (m : ℕ) : (b m) ^ 2 ≤ b (2 * m) := by
        dsimp only [b]
        rw [div_pow]
        apply (div_le_div_iff₀ (pow_pos hp 2) hp).2
        have hh := mul_le_mul_of_nonneg_right (ha_sq m) hp.le
        nlinarith only [hh]
      have hb_pow : ∀ n : ℕ, (b 1) ^ (2 ^ n) ≤ b (2 ^ n) := by
        intro n
        induction n with
        | zero =>
            simp
        | succ n ih =>
            have hnonneg : 0 ≤ (b 1) ^ (2 ^ n) := pow_nonneg hb1 _
            have hsquare :
                ((b 1) ^ (2 ^ n)) ^ 2 ≤ (b (2 ^ n)) ^ 2 :=
              pow_le_pow_left₀ hnonneg ih 2
            calc
              (b 1) ^ (2 ^ (n + 1)) = ((b 1) ^ (2 ^ n)) ^ 2 := by
                rw [pow_succ, pow_mul]
              _ ≤ (b (2 ^ n)) ^ 2 := hsquare
              _ ≤ b (2 * (2 ^ n)) := hb_sq _
              _ = b (2 ^ (n + 1)) := by
                rw [pow_succ, Nat.mul_comm]
      have hb_growth (m : ℕ) : b m ≤ (C / a 0) * K ^ m := by
        dsimp only [b]
        calc
          a m / a 0 ≤ (C * K ^ m) / a 0 :=
            div_le_div_of_nonneg_right (hC m) hp.le
          _ = (C / a 0) * K ^ m := by ring
      have hbk : b 1 ≤ K :=
        le_of_dyadic_pow_le hb1 hK
          (fun n => (hb_pow n).trans (hb_growth (2 ^ n)))
      have hbk' : a 1 / a 0 ≤ K := hbk
      exact (div_le_iff₀ hp).mp hbk'
  simpa only [ha1, ha0] using hmain

/-- A linear map of a vector space that is bounded on the images in a Hilbert space gives a bounded
operator there, if the images are dense. -/
theorem exists_operator_of_bound {𝒱 𝓗 : Type*} [AddCommGroup 𝒱] [Module ℝ 𝒱]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] (Ψ : 𝒱 →ₗ[ℝ] 𝓗)
    (hdense : (LinearMap.range Ψ).topologicalClosure = ⊤) (T : 𝒱 →ₗ[ℝ] 𝒱) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ u, ‖Ψ (T u)‖ ≤ K * ‖Ψ u‖) :
    ∃ A : 𝓗 →L[ℝ] 𝓗, ‖A‖ ≤ K ∧ ∀ u, A (Ψ u) = Ψ (T u) := by
  classical
  have hzero (v : 𝒱) (hv : Ψ v = 0) : Ψ (T v) = 0 := by
    apply norm_eq_zero.mp
    have hh := hbound v
    rw [hv, norm_zero, mul_zero] at hh
    exact le_antisymm hh (norm_nonneg _)
  have hcongr (v w : 𝒱) (hvw : Ψ v = Ψ w) :
      Ψ (T v) = Ψ (T w) := by
    have hz : Ψ (v - w) = 0 := by
      rw [map_sub, hvw, sub_self]
    have hh := hzero (v - w) hz
    simpa only [map_sub, sub_eq_zero] using hh
  have hrep : ∀ y : LinearMap.range Ψ, ∃ v : 𝒱, Ψ v = (y : 𝓗) := by
    intro y
    exact y.property
  choose r hr using hrep
  let S : LinearMap.range Ψ →ₗ[ℝ] 𝓗 :=
    { toFun := fun y => Ψ (T (r y))
      map_add' := by
        intro x y
        change Ψ (T (r (x + y))) = Ψ (T (r x)) + Ψ (T (r y))
        calc
          Ψ (T (r (x + y))) = Ψ (T (r x + r y)) := by
            apply hcongr
            simp only [map_add, hr] <;> rfl
          _ = Ψ (T (r x)) + Ψ (T (r y)) := by
            simp only [map_add]
      map_smul' := by
        intro c y
        change Ψ (T (r (c • y))) = c • Ψ (T (r y))
        calc
          Ψ (T (r (c • y))) = Ψ (T (c • r y)) := by
            apply hcongr
            simp only [map_smul, hr] <;> rfl
          _ = c • Ψ (T (r y)) := by
            simp only [map_smul] }
  have hSbound (y : LinearMap.range Ψ) : ‖S y‖ ≤ K * ‖y‖ := by
    change ‖Ψ (T (r y))‖ ≤ K * ‖(y : 𝓗)‖
    simpa only [hr] using hbound (r y)
  let Sc : LinearMap.range Ψ →L[ℝ] 𝓗 := S.mkContinuous K hSbound
  have hSc : ‖Sc‖ ≤ K := by
    apply ContinuousLinearMap.opNorm_le_bound _ hK
    intro y
    exact hSbound y
  obtain ⟨A, hAK, hA⟩ :=
    extend_dense_submodule (LinearMap.range Ψ) hdense Sc hK hSc
  refine ⟨A, hAK, ?_⟩
  intro u
  let y : LinearMap.range Ψ := ⟨Ψ u, ⟨u, rfl⟩⟩
  have hy : Ψ (r y) = Ψ u := hr y
  calc
    A (Ψ u) = Sc y := hA y
    _ = Ψ (T (r y)) := rfl
    _ = Ψ (T u) := hcongr _ _ hy

end IsingMag
