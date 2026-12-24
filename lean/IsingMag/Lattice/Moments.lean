-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Exponential
public import IsingMag.Lattice.State

/-!
# The tilted mean as a series of zero-field moments

For a compactly supported field `φ ≥ 0` and a linear combination of spins with coefficients
`0 ≤ f ≤ φ`, the mean under the field `φ` in growing boxes converges, and the limit is a quotient of
two series of zero-field moments.  The terms of both series decay geometrically, uniformly in the
box, with a bound that depends only on the second moment.
-/

@[expose] public section

open Filter Topology Finset

namespace IsingMag

local notation:10000 n " !" => Nat.factorial n

/-- The moment of linear combinations of spins in a box, by expansion into correlations. -/
noncomputable def boxMoment (β : ℝ) (Λ T : Finset Site) {k : ℕ} (c : Fin k → Site → ℝ) : ℝ :=
  ∑ z ∈ Fintype.piFinset fun _ : Fin k => T, (∏ i, c i (z i)) * boxCorr β Λ z

/-- The same moment in infinite volume. -/
noncomputable def stateMoment (β : ℝ) (T : Finset Site) {k : ℕ} (c : Fin k → Site → ℝ) : ℝ :=
  ∑ z ∈ Fintype.piFinset fun _ : Fin k => T, (∏ i, c i (z i)) * stateCorr β k z

/-- The finite model of a box. -/
abbrev boxCoupling (β : ℝ) (Λ : Finset Site) (u v : Λ) : ℝ := coupling β u v

theorem linearSpin_eq_sum (Λ T : Finset Site) (hT : T ⊆ Λ) (c : Site → ℝ)
    (hc : ∀ z, z ∉ T → c z = 0) (σ : Λ → Bool) :
    linearSpin (fun v : Λ => c v) σ = ∑ z ∈ T, c z * spin (extend Λ σ z) := by
  have h1 : ∑ z ∈ T, c z * spin (extend Λ σ z) = ∑ z ∈ Λ, c z * spin (extend Λ σ z) :=
    Finset.sum_subset hT fun z _ hz => by rw [hc z hz, zero_mul]
  rw [h1, ← Finset.sum_coe_sort Λ, linearSpin]
  exact Finset.sum_congr rfl fun v _ => by rw [extend, dif_pos v.2]

theorem gibbsMean_prod_linearSpin (β : ℝ) (Λ T : Finset Site) (hT : T ⊆ Λ) {k : ℕ}
    (c : Fin k → Site → ℝ) (hc : ∀ i z, z ∉ T → c i z = 0) :
    gibbsMean (boxCoupling β Λ) (fun _ => 0) (fun σ => ∏ i, linearSpin (fun v : Λ => c i v) σ)
      = boxMoment β Λ T c := by
  have hexpand : ∀ σ : Λ → Bool, ∏ i, linearSpin (fun v : Λ => c i v) σ
      = ∑ z ∈ Fintype.piFinset fun _ : Fin k => T,
          (∏ i, c i (z i)) * ∏ i, spin (extend Λ σ (z i)) := by
    intro σ
    rw [Finset.prod_congr rfl fun i _ => linearSpin_eq_sum Λ T hT (c i) (hc i) σ,
      Finset.prod_univ_sum]
    exact Finset.sum_congr rfl fun z _ => Finset.prod_mul_distrib
  simp only [hexpand]
  rw [gibbsMean_sum, boxMoment]
  exact Finset.sum_congr rfl fun z _ => gibbsMean_const_mul _ _ _ _

section Limits

variable {β : ℝ}

theorem tendsto_boxMoment (hβ : 0 ≤ β) (T : Finset Site) {k : ℕ} (c : Fin k → Site → ℝ) :
    Tendsto (fun n => boxMoment β (cube n) T c) atTop (𝓝 (stateMoment β T c)) :=
  tendsto_finsetSum _ fun z _ => (tendsto_boxCorr hβ z).const_mul _

theorem boxMoment_mono (hβ : 0 ≤ β) {Λ T : Finset Site} (hT : T ⊆ Λ) {k : ℕ}
    {c d : Fin k → Site → ℝ} (hc : ∀ i z, 0 ≤ c i z) (hcd : ∀ i z, c i z ≤ d i z) :
    boxMoment β Λ T c ≤ boxMoment β Λ T d := by
  refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_right
    (show ∏ i, c i (z i) ≤ ∏ i, d i (z i) by
      gcongr with i _
      · exact fun i _ => hc i _
      · exact hcd i _) ?_
  exact boxCorr_nonneg hβ Λ z fun i => hT (Fintype.mem_piFinset.mp hz i)

theorem boxMoment_nonneg (hβ : 0 ≤ β) {Λ T : Finset Site} (hT : T ⊆ Λ) {k : ℕ}
    {c : Fin k → Site → ℝ} (hc : ∀ i z, 0 ≤ c i z) : 0 ≤ boxMoment β Λ T c :=
  Finset.sum_nonneg fun z hz => mul_nonneg (Finset.prod_nonneg fun i _ => hc i _)
    (boxCorr_nonneg hβ Λ z fun i => hT (Fintype.mem_piFinset.mp hz i))

theorem boxMoment_le_stateMoment (hβ : 0 ≤ β) {T : Finset Site} {n : ℕ} (hT : T ⊆ cube n) {k : ℕ}
    {c : Fin k → Site → ℝ} (hc : ∀ i z, 0 ≤ c i z) :
    boxMoment β (cube n) T c ≤ stateMoment β T c :=
  Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
    (boxCorr_le_stateCorr hβ z fun i => hT (Fintype.mem_piFinset.mp hz i))
    (Finset.prod_nonneg fun i _ => hc i _)

/-! ### The two series -/

/-- The moments `E[S(φ)^k]` in infinite volume. -/
noncomputable def selfMoment (β : ℝ) (T : Finset Site) (φ : Site → ℝ) (k : ℕ) : ℝ :=
  stateMoment β T fun _ : Fin k => φ

/-- The moments `E[S(f) S(φ)^k]` in infinite volume. -/
noncomputable def crossMoment (β : ℝ) (T : Finset Site) (f φ : Site → ℝ) (k : ℕ) : ℝ :=
  stateMoment β T (Fin.cons f fun _ : Fin k => φ : Fin (k + 1) → Site → ℝ)

theorem hasSum_weighted_exp {V : Type} [Fintype V] [DecidableEq V] (J : V → V → ℝ)
    (F L : (V → Bool) → ℝ) (u : ℝ) :
    HasSum (fun k : ℕ => u ^ k / k ! * gibbsMean J (fun _ => 0) fun σ => F σ * L σ ^ k)
      (gibbsMean J (fun _ => 0) fun σ => F σ * Real.exp (u * L σ)) := by
  have hone : ∀ σ : V → Bool, HasSum
      (fun k : ℕ => weight J (fun _ => 0) σ * (F σ * ((u * L σ) ^ k / k !)))
      (weight J (fun _ => 0) σ * (F σ * Real.exp (u * L σ))) := fun σ => by
    have h := NormedSpace.expSeries_div_hasSum_exp (u * L σ)
    rw [← Real.exp_eq_exp_ℝ] at h
    exact (h.mul_left _).mul_left _
  have hall := (hasSum_sum fun σ (_ : σ ∈ univ) => hone σ).div_const (partitionFn J fun _ => 0)
  refine hall.congr_fun fun k => ?_
  rw [gibbsMean, mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_pow]
  ring

variable {T : Finset Site} {f φ : Site → ℝ}

/-- The uniform geometric bounds on the terms of both series in a box. -/
theorem box_terms_le (hβ : 0 ≤ β) {n : ℕ} (hT : T ⊆ cube n) (hf0 : ∀ z, 0 ≤ f z)
    (hfφ : ∀ z, f z ≤ φ z) (hφ : ∀ z, z ∉ T → φ z = 0) (k : ℕ) :
    boxMoment β (cube n) T (fun _ : Fin k => φ) / k !
        ≤ Real.exp (8 * selfMoment β T φ 2) * (1 / 2) ^ k ∧
      boxMoment β (cube n) T (Fin.cons f fun _ : Fin k => φ : Fin (k + 1) → Site → ℝ) / k !
        ≤ Real.exp (8 * selfMoment β T φ 2) * (1 / 2) ^ k := by
  have hφ0 : ∀ z, 0 ≤ φ z := fun z => (hf0 z).trans (hfφ z)
  set E := Real.exp (8 * selfMoment β T φ 2) with hE
  have hEpos : 0 < E := Real.exp_pos _
  let J := boxCoupling β (cube n)
  let L : (cube n → Bool) → ℝ := linearSpin fun v : cube n => φ v
  have hself : ∀ j : ℕ, gibbsMean J (fun _ => 0) (fun σ => L σ ^ j)
      = boxMoment β (cube n) T fun _ : Fin j => φ := by
    intro j
    rw [← gibbsMean_prod_linearSpin β (cube n) T hT _ fun _ => hφ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  have hsum := hasSum_weighted_exp J (fun _ => 1) L 4
  simp only [one_mul, hself] at hsum
  have hterm0 : ∀ j : ℕ, 0 ≤ (4 : ℝ) ^ j / j ! * boxMoment β (cube n) T fun _ : Fin j => φ :=
    fun j => mul_nonneg (by positivity) (boxMoment_nonneg hβ hT fun _ => hφ0)
  have hexp : gibbsMean J (fun _ => 0) (fun σ => Real.exp (4 * L σ)) ≤ E := by
    refine (expMoment_le J (fun u v => coupling_comm β u v) (fun u => coupling_self β u)
      (fun u v => coupling_nonneg hβ _ _) (fun v => φ v) (fun v => hφ0 v) (by norm_num : (0:ℝ) ≤ 4)).trans
      (Real.exp_le_exp.mpr ?_)
    have h2 : secondMoment J (fun v => φ v) ≤ selfMoment β T φ 2 := by
      change gibbsMean J (fun _ => 0) (fun σ => L σ ^ 2) ≤ _
      rw [hself]
      exact boxMoment_le_stateMoment hβ hT fun _ => hφ0
    linarith
  have hbound : ∀ j : ℕ, boxMoment β (cube n) T (fun _ : Fin j => φ) / j ! ≤ E * (1 / 4) ^ j := by
    intro j
    have h1 := (le_hasSum hsum j fun i _ => hterm0 i).trans hexp
    have h4 : (0 : ℝ) < 4 ^ j := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ h4]
    calc boxMoment β (cube n) T (fun _ : Fin j => φ) / j ! * 4 ^ j
        = 4 ^ j / j ! * boxMoment β (cube n) T fun _ : Fin j => φ := by ring
      _ ≤ E := h1
  constructor
  · refine (hbound k).trans (mul_le_mul_of_nonneg_left ?_ hEpos.le)
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  · have hle : boxMoment β (cube n) T (Fin.cons f fun _ : Fin k => φ : Fin (k + 1) → Site → ℝ)
        ≤ boxMoment β (cube n) T fun _ : Fin (k + 1) => φ := by
      refine boxMoment_mono hβ hT (fun i z => ?_) fun i z => ?_
      · refine Fin.cases ?_ (fun j => ?_) i
        · exact hf0 z
        · exact hφ0 z
      · refine Fin.cases ?_ (fun j => ?_) i
        · exact hfφ z
        · exact le_rfl
    have hk : (0 : ℝ) < k ! := by positivity
    have h1 := hbound (k + 1)
    rw [Nat.factorial_succ, Nat.cast_mul, div_le_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ hk]
    refine (hle.trans h1).trans ?_
    have hpow : ((k + 1 : ℕ) : ℝ) * (1 / 4) ^ (k + 1) ≤ (1 / 2) ^ k := by
      have hlt : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast (Nat.lt_two_pow_self).le
      calc ((k + 1 : ℕ) : ℝ) * (1 / 4) ^ (k + 1) ≤ 2 ^ (k + 1) * (1 / 4) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right hlt (by positivity)
        _ = (1 / 2) ^ (k + 1) := by rw [← mul_pow]; norm_num
        _ ≤ (1 / 2) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
    calc E * (1 / 4) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * k !)
        = E * (((k + 1 : ℕ) : ℝ) * (1 / 4) ^ (k + 1)) * k ! := by ring
      _ ≤ E * (1 / 2) ^ k * k ! :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hEpos.le) hk.le

theorem exists_cube_superset (T : Finset Site) : ∃ N : ℕ, ∀ n, N ≤ n → T ⊆ cube n := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, fun n _ => Finset.empty_subset _⟩
  | insert a T _ ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := exists_cube fun _ : Fin 1 => a
    refine ⟨max N M, fun n hn => Finset.insert_subset (hM n (le_of_max_le_right hn) 0)
      (hN n (le_of_max_le_left hn))⟩

/-- The same bounds in infinite volume, together with positivity. -/
theorem state_terms_le (hβ : 0 ≤ β) (hf0 : ∀ z, 0 ≤ f z) (hfφ : ∀ z, f z ≤ φ z)
    (hφ : ∀ z, z ∉ T → φ z = 0) (k : ℕ) :
    (0 ≤ selfMoment β T φ k / k ! ∧
      selfMoment β T φ k / k ! ≤ Real.exp (8 * selfMoment β T φ 2) * (1 / 2) ^ k) ∧
    (0 ≤ crossMoment β T f φ k / k ! ∧
      crossMoment β T f φ k / k ! ≤ Real.exp (8 * selfMoment β T φ 2) * (1 / 2) ^ k) := by
  have hφ0 : ∀ z, 0 ≤ φ z := fun z => (hf0 z).trans (hfφ z)
  obtain ⟨N, hN⟩ := exists_cube_superset T
  have hk : (0 : ℝ) < k ! := by positivity
  have h1 := (tendsto_boxMoment hβ T fun _ : Fin k => φ).div_const (k ! : ℝ)
  have h2 := (tendsto_boxMoment hβ T
    (Fin.cons f fun _ : Fin k => φ : Fin (k + 1) → Site → ℝ)).div_const (k ! : ℝ)
  have hcons : ∀ (i : Fin (k + 1)) (z : Site),
      0 ≤ (Fin.cons f fun _ : Fin k => φ : Fin (k + 1) → Site → ℝ) i z := fun i z => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hf0 z
    · exact hφ0 z
  refine ⟨⟨ge_of_tendsto h1 ?_, le_of_tendsto h1 ?_⟩, ge_of_tendsto h2 ?_, le_of_tendsto h2 ?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    exact div_nonneg (boxMoment_nonneg hβ (hN n hn) fun _ => hφ0) hk.le
  · filter_upwards [eventually_ge_atTop N] with n hn
    exact (box_terms_le hβ (hN n hn) hf0 hfφ hφ k).1
  · filter_upwards [eventually_ge_atTop N] with n hn
    exact div_nonneg (boxMoment_nonneg hβ (hN n hn) hcons) hk.le
  · filter_upwards [eventually_ge_atTop N] with n hn
    exact (box_terms_le hβ (hN n hn) hf0 hfφ hφ k).2

theorem summable_half (E : ℝ) : Summable fun k : ℕ => E * (1 / 2 : ℝ) ^ k :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left E

/-- The mean of `S(f)` under the field `φ` in the box `cube n`. -/
noncomputable def boxTilted (β : ℝ) (T : Finset Site) (f φ : Site → ℝ) (n : ℕ) : ℝ :=
  ∑ z ∈ T, f z * boxMean β (cube n) φ z

/-- The limit of the tilted means over growing boxes. -/
noncomputable def stateTilted (β : ℝ) (T : Finset Site) (f φ : Site → ℝ) : ℝ :=
  (∑' k : ℕ, crossMoment β T f φ k / k !) / ∑' k : ℕ, selfMoment β T φ k / k !

theorem selfMoment_zero (β : ℝ) (hβ : 0 ≤ β) (T : Finset Site) (φ : Site → ℝ) :
    selfMoment β T φ 0 = 1 := by
  have h : ∀ z : Fin 0 → Site, stateCorr β 0 z = 1 := fun z => by
    have hbox : ∀ n, boxCorr β (cube n) z = 1 := fun n => by
      simp only [boxCorr, boxExpect, Finset.univ_eq_empty, Finset.prod_empty]
      exact gibbsMean_const _ _ _
    have hlim := tendsto_boxCorr hβ z
    simp only [hbox] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  simp [selfMoment, stateMoment, h]

theorem one_le_tsum_selfMoment (hβ : 0 ≤ β) (hφ0 : ∀ z, 0 ≤ φ z) (hφ : ∀ z, z ∉ T → φ z = 0) :
    1 ≤ ∑' k : ℕ, selfMoment β T φ k / k ! := by
  have hterm := fun k => (state_terms_le hβ hφ0 (fun _ => le_rfl) hφ k).1
  have hs : Summable fun k : ℕ => selfMoment β T φ k / k ! :=
    Summable.of_nonneg_of_le (fun k => (hterm k).1) (fun k => (hterm k).2) (summable_half _)
  have h := hs.sum_le_tsum {0} fun k _ => (hterm k).1
  simpa [selfMoment_zero β hβ] using h

theorem tendsto_boxTilted (hβ : 0 ≤ β) (hf0 : ∀ z, 0 ≤ f z) (hfφ : ∀ z, f z ≤ φ z)
    (hφ : ∀ z, z ∉ T → φ z = 0) :
    Tendsto (boxTilted β T f φ) atTop (𝓝 (stateTilted β T f φ)) := by
  have hφ0 : ∀ z, 0 ≤ φ z := fun z => (hf0 z).trans (hfφ z)
  have hf : ∀ z, z ∉ T → f z = 0 := fun z hz => le_antisymm ((hfφ z).trans_eq (hφ z hz)) (hf0 z)
  obtain ⟨N, hN⟩ := exists_cube_superset T
  set E := Real.exp (8 * selfMoment β T φ 2)
  have hnum : Tendsto (fun n => ∑' k : ℕ, boxMoment β (cube n) T
      (Fin.cons f fun _ : Fin k => φ : Fin (k + 1) → Site → ℝ) / k !) atTop
      (𝓝 (∑' k : ℕ, crossMoment β T f φ k / k !)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_half E)
      (fun k => (tendsto_boxMoment hβ T _).div_const _) ?_
    filter_upwards [eventually_ge_atTop N] with n hn k
    rw [Real.norm_of_nonneg (div_nonneg (boxMoment_nonneg hβ (hN n hn) fun i z => ?_)
      (by positivity))]
    · exact (box_terms_le hβ (hN n hn) hf0 hfφ hφ k).2
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact hf0 z
      · exact hφ0 z
  have hden : Tendsto (fun n => ∑' k : ℕ, boxMoment β (cube n) T (fun _ : Fin k => φ) / k !) atTop
      (𝓝 (∑' k : ℕ, selfMoment β T φ k / k !)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_half E)
      (fun k => (tendsto_boxMoment hβ T _).div_const _) ?_
    filter_upwards [eventually_ge_atTop N] with n hn k
    rw [Real.norm_of_nonneg (div_nonneg (boxMoment_nonneg hβ (hN n hn) fun _ => hφ0)
      (by positivity))]
    exact (box_terms_le hβ (hN n hn) hf0 hfφ hφ k).1
  have hquot := hnum.div hden (one_pos.trans_le (one_le_tsum_selfMoment hβ hφ0 hφ)).ne'
  refine hquot.congr' ((eventually_ge_atTop N).mono fun n hn => ?_)
  let J := boxCoupling β (cube n)
  let L : (cube n → Bool) → ℝ := linearSpin fun v : cube n => φ v
  let M : (cube n → Bool) → ℝ := linearSpin fun v : cube n => f v
  have hTn := hN n hn
  have e1 : ∀ k : ℕ, gibbsMean J (fun _ => 0) (fun σ => M σ * L σ ^ k)
      = boxMoment β (cube n) T (Fin.cons f fun _ : Fin k => φ : Fin (k + 1) → Site → ℝ) := by
    intro k
    rw [← gibbsMean_prod_linearSpin β (cube n) T hTn _ fun i z hz => ?_]
    · congr 1
      funext σ
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rfl
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact hf z hz
      · exact hφ z hz
  have e2 : ∀ k : ℕ, gibbsMean J (fun _ => 0) (fun σ => 1 * L σ ^ k)
      = boxMoment β (cube n) T fun _ : Fin k => φ := by
    intro k
    rw [← gibbsMean_prod_linearSpin β (cube n) T hTn _ fun _ => hφ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_mul]
    rfl
  have s1 := (hasSum_weighted_exp J M L 1).tsum_eq
  have s2 := (hasSum_weighted_exp J (fun _ => 1) L 1).tsum_eq
  simp only [e1, one_pow, one_div_mul_eq_div] at s1
  simp only [e2, one_pow, one_div_mul_eq_div] at s2
  change (∑' k : ℕ, boxMoment β (cube n) T
      (Fin.cons f fun _ : Fin k => φ : Fin (k + 1) → Site → ℝ) / k !)
    / (∑' k : ℕ, boxMoment β (cube n) T (fun _ : Fin k => φ) / k !) = _
  rw [s1, s2]
  have htilt := gibbsMean_tilt J (fun v : cube n => φ v) 1 M
  simp only [one_mul] at htilt ⊢
  rw [← htilt, gibbsMean_linearSpin, boxTilted]
  have hall : ∑ z ∈ T, f z * boxMean β (cube n) φ z
      = ∑ z ∈ cube n, f z * boxMean β (cube n) φ z :=
    Finset.sum_subset hTn fun z _ hz => by rw [hf z hz, zero_mul]
  rw [hall, ← Finset.sum_coe_sort (cube n)]
  exact Finset.sum_congr rfl fun v _ => by rw [boxMean_of_mem β φ v.2]

end Limits

end IsingMag
