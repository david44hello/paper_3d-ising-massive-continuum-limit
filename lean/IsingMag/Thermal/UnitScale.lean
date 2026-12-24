-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.StabilityScale

/-!
# The first loss and the unit of the temperature

`UnitBounds δ₁ t₁ C` collects what is known about the first loss `N(t, δ) = firstLoss (β_c - t) δ`:

* `upper`: if the pair function at `β_c - t` is stable through `n`, then `t W(n) ≤ C`.
* `loss`: the first loss exists, and `t W(N)` lies between two positive constants.
* `tendsto`: the first loss tends to infinity as `t → 0`.
* `compare`: the first losses at two tolerances are comparable.
* `below`: at distances of smaller order than the first loss the pair function is stable at every tolerance.
* `norm`: below the first loss the prediction norm of every bond is comparable to the critical one, for all
  couplings between `β_c - t` and `β_c`.

`unitBounds_of_upper` proves the other statements from the first one.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

/-- The first loss at the tolerances up to `δ₁` as the length that belongs to the time `t`. -/
structure UnitBounds (δ₁ t₁ C : ℝ) : Prop where
  delta_pos : 0 < δ₁
  time_pos : 0 < t₁
  time_le : t₁ ≤ criticalCoupling
  one_le : 1 ≤ C
  upper : ∀ δ, 0 < δ → δ ≤ δ₁ → ∀ t, 0 ≤ t → t ≤ t₁ → ∀ n : ℕ, 1 ≤ n →
    IsStableThrough (criticalCoupling - t) δ n → t * critWeight n ≤ C
  loss : ∀ δ, 0 < δ → δ ≤ δ₁ → ∃ t₀ c : ℝ, 0 < t₀ ∧ 0 < c ∧ ∀ t, 0 < t → t ≤ t₀ →
    ¬ IsStableThrough (criticalCoupling - t) δ (firstLoss (criticalCoupling - t) δ) ∧
    1 ≤ firstLoss (criticalCoupling - t) δ ∧
    c ≤ t * critWeight (firstLoss (criticalCoupling - t) δ) ∧
    t * critWeight (firstLoss (criticalCoupling - t) δ) ≤ C
  tendsto : ∀ δ, 0 < δ → δ ≤ δ₁ →
    Tendsto (fun t => firstLoss (criticalCoupling - t) δ) (𝓝[>] 0) atTop
  compare : ∀ δ δ', 0 < δ' → δ' ≤ δ → δ ≤ δ₁ → ∃ t₀ c : ℝ, 0 < t₀ ∧ 0 < c ∧ ∀ t, 0 < t → t ≤ t₀ →
    c * firstLoss (criticalCoupling - t) δ ≤ firstLoss (criticalCoupling - t) δ' ∧
    firstLoss (criticalCoupling - t) δ' ≤ firstLoss (criticalCoupling - t) δ
  below : ∀ δ, 0 < δ → δ ≤ δ₁ → ∀ r : ℝ → ℝ,
    Tendsto (fun t => r t / firstLoss (criticalCoupling - t) δ) (𝓝[>] 0) (𝓝 0) →
      ∀ K δ' : ℝ, 0 < δ' → ∀ᶠ t in 𝓝[>] 0, IsStableThrough (criticalCoupling - t) δ' ⌊K * r t⌋₊
  norm : ∀ δ, 0 < δ → δ ≤ δ₁ → ∃ t₀ C' : ℝ, 0 < t₀ ∧ 1 ≤ C' ∧ ∀ t, 0 < t → t ≤ t₀ → ∀ r : ℝ, 1 ≤ r →
    C' * r ≤ firstLoss (criticalCoupling - t) δ →
      ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J → ∀ x x' : Site, Adjacent x x' →
        critNorm r ≤ C' * predNorm J x x' r ∧ predNorm J x x' r ≤ C' * critNorm r

variable {Δ E δ₀ t₁ C₁ : ℝ} {R₁ : ℕ}

theorem unit_isStableThrough_zero (β δ : ℝ) : IsStableThrough β δ 0 := fun _ r hr hr' _ => by omega

theorem unit_isStableThrough_anti {β δ : ℝ} {m n : ℕ} (h : m ≤ n) (hs : IsStableThrough β δ n) :
    IsStableThrough β δ m := fun x r hr hrm hx => hs x r hr (hrm.trans h) hx

/-- The first loss, if the pair function is not stable through all distances. -/
theorem unit_firstLoss_spec {β δ : ℝ} (h : ∃ n, ¬ IsStableThrough β δ n) :
    ¬ IsStableThrough β δ (firstLoss β δ) ∧ 1 ≤ firstLoss β δ ∧
      ∀ m, m < firstLoss β δ → IsStableThrough β δ m := by
  have h1 : ¬ IsStableThrough β δ (firstLoss β δ) := Nat.sInf_mem (s := {R : ℕ | ¬ IsStableThrough β δ R}) h
  refine ⟨h1, Nat.one_le_iff_ne_zero.mpr fun h0 => ?_, fun m hm => ?_⟩
  · rw [h0] at h1
    exact h1 (unit_isStableThrough_zero β δ)
  · by_contra h2
    exact Nat.notMem_of_lt_sInf hm h2

/-- A power with a positive exponent is small near zero. -/
theorem unit_exists_small_rpow {A α : ℝ} (hA : 0 < A) (hα : 0 < α) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ A * η ^ (28 / 100 : ℝ) ≤ α := by
  have h1 : 0 < α / A := div_pos hα hA
  have h2 : 0 < (α / A) ^ (100 / 28 : ℝ) := Real.rpow_pos_of_pos h1 _
  refine ⟨min 1 ((α / A) ^ (100 / 28 : ℝ)), lt_min one_pos h2, min_le_left _ _, ?_⟩
  have h3 : (min 1 ((α / A) ^ (100 / 28 : ℝ))) ^ (28 / 100 : ℝ) ≤ α / A := by
    refine (Real.rpow_le_rpow (lt_min one_pos h2).le (min_le_right _ _) (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul h1.le]
    norm_num
  calc A * (min 1 ((α / A) ^ (100 / 28 : ℝ))) ^ (28 / 100 : ℝ) ≤ A * (α / A) := by gcongr
    _ = α := by field_simp

/-- Everything about the first loss follows from the upper bound for `t W(n)`. -/
theorem unitBounds_of_upper (hin : ThermalInputs Δ E) (h : ResponseBounds E δ₀ t₁ R₁ C₁)
    {δ₁ t₂ C : ℝ} (hδ₁ : 0 < δ₁) (hδ₁₀ : δ₁ ≤ δ₀) (ht₂ : 0 < t₂) (ht₂₁ : t₂ ≤ t₁) (hC : 1 ≤ C)
    (hup : ∀ δ, 0 < δ → δ ≤ δ₁ → ∀ t, 0 ≤ t → t ≤ t₂ → ∀ n : ℕ, 1 ≤ n →
      IsStableThrough (criticalCoupling - t) δ n → t * critWeight n ≤ C) :
    ∃ C', UnitBounds δ₁ t₂ C' := by
  have hE := hin.bond
  obtain ⟨Cg, hCg, hgrow⟩ := critWeight_growth hE h
  have hW0 : ∀ n : ℕ, 0 ≤ critWeight n := fun n => critWeight_nonneg h (Nat.cast_nonneg n)
  have hβc := criticalCoupling_nonneg
  set Cf : ℝ := 8 * Cg * C + criticalCoupling with hCf
  have hCCf : C ≤ Cf := by rw [hCf]; nlinarith
  have hCf1 : 1 ≤ Cf := hC.trans hCCf
  have hCf0 : 0 < Cf := by linarith
  have hCgf : 0 < Cg * Cf := by positivity
  -- the first loss exists
  have hex : ∀ δ, 0 < δ → δ ≤ δ₁ → ∀ t, 0 < t → t ≤ t₂ →
      ∃ n, ¬ IsStableThrough (criticalCoupling - t) δ n := by
    intro δ hδ hδ' t ht ht'
    by_contra hall
    push Not at hall
    have h1 := (tendsto_critWeight_atTop hE h).comp tendsto_natCast_atTop_atTop
    obtain ⟨n, hn1, hn2⟩ := ((h1.eventually_gt_atTop (C / t)).and (eventually_ge_atTop 1)).exists
    have h2 := hup δ hδ hδ' t ht.le ht' n hn2 (hall n)
    rw [Function.comp_apply, div_lt_iff₀ ht] at hn1
    linarith
  have hupN : ∀ δ, 0 < δ → δ ≤ δ₁ → ∀ t, 0 < t → t ≤ t₂ →
      t * critWeight (firstLoss (criticalCoupling - t) δ) ≤ Cf := by
    intro δ hδ hδ' t ht ht'
    obtain ⟨-, hN1, hN2⟩ := unit_firstLoss_spec (hex δ hδ hδ' t ht ht')
    set N := firstLoss (criticalCoupling - t) δ with hN
    rcases Nat.lt_or_ge 1 N with h1 | h1
    · have h2 := hup δ hδ hδ' t ht.le ht' (N - 1) (by omega) (hN2 (N - 1) (by omega))
      have h3 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N - 1 by omega)
      have h4 : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
      have h5 := (hgrow _ _ h3 h4).2
      have h6 : (N : ℝ) ≤ 2 * ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ 2 * (N - 1) by omega)
      have h7 : ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ (201 / 100 : ℝ) ≤ 8 := by
        have h8 : (N : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; exact h6
        calc ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ (201 / 100 : ℝ) ≤ 2 ^ (201 / 100 : ℝ) :=
              Real.rpow_le_rpow (by positivity) h8 (by norm_num)
          _ ≤ 2 ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 8 := by norm_num
      have h9 := hW0 (N - 1)
      calc t * critWeight N ≤ t * (Cg * 8 * critWeight ((N - 1 : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (h5.trans ?_) ht.le
            gcongr
        _ = 8 * Cg * (t * critWeight ((N - 1 : ℕ) : ℝ)) := by ring
        _ ≤ 8 * Cg * C := by gcongr
        _ ≤ Cf := by rw [hCf]; linarith
    · have h2 : N = 1 := le_antisymm h1 hN1
      have h3 : critWeight ((1 : ℕ) : ℝ) ≤ 1 := by
        rw [critWeight, Nat.cast_one, one_pow, one_mul]
        exact critNorm_le_one 1
      rw [h2]
      have h4 := hW0 1
      have h5 : t ≤ criticalCoupling := (ht'.trans ht₂₁).trans h.time_le
      have h6 : 0 ≤ 8 * Cg * C := by positivity
      calc t * critWeight ((1 : ℕ) : ℝ) ≤ criticalCoupling * 1 := by gcongr
        _ ≤ Cf := by rw [hCf]; linarith
  -- the lower bound
  have hloss : ∀ δ, 0 < δ → δ ≤ δ₁ → ∃ t₀ c : ℝ, 0 < t₀ ∧ 0 < c ∧ t₀ ≤ t₂ ∧ ∀ t, 0 < t → t ≤ t₀ →
      ¬ IsStableThrough (criticalCoupling - t) δ (firstLoss (criticalCoupling - t) δ) ∧
      1 ≤ firstLoss (criticalCoupling - t) δ ∧
      c ≤ t * critWeight (firstLoss (criticalCoupling - t) δ) ∧
      t * critWeight (firstLoss (criticalCoupling - t) δ) ≤ Cf := by
    intro δ hδ hδ'
    obtain ⟨α, t', hα, ht', _, hstab⟩ :=
      exists_stable_of_critWeight_le hin.critical hin.odds hE h hδ (hδ'.trans hδ₁₀)
    refine ⟨min t' t₂, α, lt_min ht' ht₂, hα, min_le_right _ _, fun t ht htt => ?_⟩
    have htt₂ := htt.trans (min_le_right _ _)
    obtain ⟨hN0, hN1, -⟩ := unit_firstLoss_spec (hex δ hδ hδ' t ht htt₂)
    refine ⟨hN0, hN1, ?_, hupN δ hδ hδ' t ht htt₂⟩
    by_contra hlt
    exact hN0 (hstab t ht.le (htt.trans (min_le_left _ _)) _ hN1 (not_le.mp hlt).le)
  have hlarge : ∀ δ, 0 < δ → δ ≤ δ₁ → ∀ n : ℕ, ∃ t' : ℝ, 0 < t' ∧ ∀ t, 0 < t → t ≤ t' →
      n < firstLoss (criticalCoupling - t) δ := by
    intro δ hδ hδ' n
    obtain ⟨t', ht', _, hstab⟩ := exists_isStableThrough hin.critical n hδ
    refine ⟨min t' t₂, lt_min ht' ht₂, fun t ht htt => ?_⟩
    obtain ⟨hN0, -, -⟩ := unit_firstLoss_spec (hex δ hδ hδ' t ht (htt.trans (min_le_right _ _)))
    by_contra hle
    exact hN0 (unit_isStableThrough_anti (not_lt.mp hle) (hstab t ht.le (htt.trans (min_le_left _ _))))
  have hnhds : ∀ {t' : ℝ}, 0 < t' → ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ t' := fun {t'} ht' =>
    eventually_of_mem (Ioc_mem_nhdsGT ht') fun t ht => ht
  -- small ratios give small times
  have hratio : ∀ δ, 0 < δ → δ ≤ δ₁ → ∀ t, 0 < t → t ≤ t₂ → ∀ u η α : ℝ, 1 ≤ u → 0 < η → η ≤ 1 →
      Cg * Cf * η ^ (28 / 100 : ℝ) ≤ α → u ≤ η * firstLoss (criticalCoupling - t) δ →
        t * critWeight u ≤ α := by
    intro δ hδ hδ' t ht ht' u η α hu hη hη1 hηα huN
    set N := firstLoss (criticalCoupling - t) δ with hN
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : u ≤ N := huN.trans (mul_le_of_le_one_left hN0 hη1)
    have hN1 : (0 : ℝ) < N := by linarith
    have h2 := (hgrow u N hu h1).1
    have h3 : (u / N) ^ (28 / 100 : ℝ) ≤ η ^ (28 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by rwa [div_le_iff₀ hN1]) (by norm_num)
    have h4 := hupN δ hδ hδ' t ht ht'
    have h5 := hW0 N
    have h6 : 0 ≤ η ^ (28 / 100 : ℝ) := Real.rpow_nonneg hη.le _
    calc t * critWeight u ≤ t * (Cg * η ^ (28 / 100 : ℝ) * critWeight N) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) ht.le
          gcongr
      _ = Cg * η ^ (28 / 100 : ℝ) * (t * critWeight N) := by ring
      _ ≤ Cg * η ^ (28 / 100 : ℝ) * Cf := by gcongr
      _ = Cg * Cf * η ^ (28 / 100 : ℝ) := by ring
      _ ≤ α := hηα
  refine ⟨Cf, hδ₁, ht₂, ht₂₁.trans h.time_le, hCf1, fun δ hδ hδ' t ht ht' n hn hs =>
    (hup δ hδ hδ' t ht ht' n hn hs).trans hCCf, fun δ hδ hδ' => ?_, fun δ hδ hδ' => ?_, ?_, ?_, ?_⟩
  · obtain ⟨t₀, c, h1, h2, -, h3⟩ := hloss δ hδ hδ'
    exact ⟨t₀, c, h1, h2, h3⟩
  · refine tendsto_atTop.mpr fun n => ?_
    obtain ⟨t', ht', hn⟩ := hlarge δ hδ hδ' n
    exact (hnhds ht').mono fun t ht => (hn t ht.1 ht.2).le
  · intro δ δ' hδ' hδδ hδ
    have hδ0 : 0 < δ := hδ'.trans_le hδδ
    obtain ⟨t₀, c, ht₀, hc, ht₀₂, hN'⟩ := hloss δ' hδ' (hδδ.trans hδ)
    obtain ⟨η, hη, hη1, hηc⟩ := unit_exists_small_rpow hCgf (half_pos hc)
    refine ⟨t₀, η, ht₀, hη, fun t ht htt => ⟨?_, ?_⟩⟩
    · obtain ⟨-, h1, h2, -⟩ := hN' t ht htt
      by_contra hlt
      have h3 := hratio δ hδ0 hδ t ht (htt.trans ht₀₂) _ η (c / 2) (by exact_mod_cast h1) hη hη1 hηc
        (not_le.mp hlt).le
      linarith
    · obtain ⟨h1, -, -⟩ := unit_firstLoss_spec (hex δ hδ0 hδ t ht (htt.trans ht₀₂))
      exact Nat.sInf_le fun hs => h1 (hs.mono_tolerance hδδ)
  · intro δ hδ hδ' r hr K δ' hδ'0
    have hδ₀ : 0 < δ₀ := h.delta_pos
    obtain ⟨α, t', hα, ht', _, hstab⟩ :=
      exists_stable_of_critWeight_le hin.critical hin.odds hE h (lt_min hδ'0 hδ₀) (min_le_right δ' δ₀)
    obtain ⟨η, hη, hη1, hηα⟩ := unit_exists_small_rpow hCgf hα
    have h1 : Tendsto (fun t => K * (r t / firstLoss (criticalCoupling - t) δ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hr.const_mul K
    filter_upwards [h1.eventually_lt_const hη, hnhds (lt_min ht' ht₂)] with t h2 h3
    have ht := h3.1
    have htt₂ := h3.2.trans (min_le_right _ _)
    obtain ⟨-, hN1, -⟩ := unit_firstLoss_spec (hex δ hδ hδ' t ht htt₂)
    have hN0 : (0 : ℝ) < firstLoss (criticalCoupling - t) δ := by exact_mod_cast hN1
    rcases Nat.eq_zero_or_pos ⌊K * r t⌋₊ with h4 | h4
    · rw [h4]; exact unit_isStableThrough_zero _ _
    · refine IsStableThrough.mono_tolerance (min_le_left δ' δ₀)
        (hstab t ht.le (h3.2.trans (min_le_left _ _)) _ h4 ?_)
      refine hratio δ hδ hδ' t ht htt₂ _ η α (by exact_mod_cast h4) hη hη1 hηα ?_
      have h5 : 0 ≤ K * r t := (Nat.pos_of_floor_pos h4).le
      refine (Nat.floor_le h5).trans ?_
      rw [← mul_div_assoc, div_lt_iff₀ hN0] at h2
      exact h2.le
  · intro δ hδ hδ'
    obtain ⟨a₁, C₂, ha₁, hC₂, _, hcomp⟩ := exists_predNorm_comparable hin.odds hE h
    obtain ⟨η, hη, hη1, hηa⟩ := unit_exists_small_rpow hCgf ha₁
    obtain ⟨t', ht', hN⟩ := hlarge δ hδ hδ' (R₁ + 1)
    have hη' : 0 < 1 / η := by positivity
    refine ⟨min t' t₂, C₂ + 1 + 1 / η, lt_min ht' ht₂, by linarith, fun t ht htt r hr hrN J hJ x x' hx => ?_⟩
    have htt₂ := htt.trans (min_le_right _ _)
    have h1 := hN t ht (htt.trans (min_le_left _ _))
    obtain ⟨-, hN1, hN2⟩ := unit_firstLoss_spec (hex δ hδ hδ' t ht htt₂)
    set N := firstLoss (criticalCoupling - t) δ with hNdef
    have hadm : Admissible δ₀ t₁ R₁ t (N - 1) :=
      ⟨ht.le, htt₂.trans ht₂₁, by omega, (hN2 (N - 1) (by omega)).mono_tolerance (hδ'.trans hδ₁₀)⟩
    have h2 : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub hN1, Nat.cast_one]
    have h3 : 0 ≤ 1 / η * r := by positivity
    have h4 : C₂ * r ≤ ((N - 1 : ℕ) : ℝ) := by rw [h2]; linarith
    have h5 : r ≤ η * N := by
      have h6 : 1 / η * r ≤ N := by nlinarith
      rw [one_div, inv_mul_le_iff₀ hη] at h6
      exact h6
    have h7 := hcomp t (N - 1) hadm r hr h4 (hratio δ hδ hδ' t ht htt₂ r η a₁ hr hη hη1 hηa h5) J hJ x x' hx
    have h8 := (critNorm_pos h r).le
    have h9 := predNorm_nonneg J x x' r
    have h10 : C₂ ≤ C₂ + 1 + 1 / η := by linarith
    exact ⟨h7.1.trans (mul_le_mul_of_nonneg_right h10 h9), h7.2.trans (mul_le_mul_of_nonneg_right h10 h8)⟩

end IsingMag
