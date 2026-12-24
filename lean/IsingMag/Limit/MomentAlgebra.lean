-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.PredictionCalculus
public import IsingMag.Thermal.LocalHilbert
public import IsingMag.Thermal.CouplingChange

/-!
# Families of local functions with bounded moments

Along a filter `l` and a family of couplings `J i` a family `F i` of local functions is `Tame` if all its
absolute moments are bounded, and `Vanishing` if they tend to zero.  Sums and products of tame families are
tame, the product of a vanishing and a tame family vanishes.  Two families are `IsNear` if their difference
vanishes.  Then products, sums and means of near families are near.
-/

@[expose] public section

open Filter Topology

namespace IsingMag

variable {ι : Type*} {l : Filter ι} {J : ι → Site → Site → ℝ} {F G H K : ι → (Site → Bool) → ℝ}

/-- All absolute moments are bounded along the filter. -/
structure Tame (l : Filter ι) (J : ι → Site → Site → ℝ) (F : ι → (Site → Bool) → ℝ) : Prop where
  loc : ∀ᶠ i in l, IsLocal (F i)
  bound : ∀ p : ℕ, ∃ C : ℝ, ∀ᶠ i in l, (couplingMean (J i) fun σ => |F i σ| ^ p) ≤ C

/-- All absolute moments tend to zero along the filter. -/
structure Vanishing (l : Filter ι) (J : ι → Site → Site → ℝ) (F : ι → (Site → Bool) → ℝ) : Prop where
  loc : ∀ᶠ i in l, IsLocal (F i)
  lim : ∀ p : ℕ, 1 ≤ p → Tendsto (fun i => couplingMean (J i) fun σ => |F i σ| ^ p) l (𝓝 0)

/-- The difference vanishes. -/
def IsNear (l : Filter ι) (J : ι → Site → Site → ℝ) (F G : ι → (Site → Bool) → ℝ) : Prop :=
  Vanishing l J fun i σ => F i σ - G i σ

theorem isLocal_abs_pow {f : (Site → Bool) → ℝ} (hf : IsLocal f) (p : ℕ) : IsLocal fun σ => |f σ| ^ p :=
  hf.comp_real fun x => |x| ^ p

theorem abs_pow_mean_nonneg (J : Site → Site → ℝ) (f : (Site → Bool) → ℝ) (p : ℕ) :
    0 ≤ couplingMean J fun σ => |f σ| ^ p := couplingMean_nonneg J fun _ => by positivity

theorem abs_add_pow_le (a b : ℝ) (p : ℕ) : |a + b| ^ p ≤ 2 ^ p * |a| ^ p + 2 ^ p * |b| ^ p := by
  rw [← mul_pow, ← mul_pow]
  rcases le_total |a| |b| with h | h
  · refine (pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le a b).trans (by linarith : |a| + |b| ≤ 2 * |b|)) p).trans ?_
    exact le_add_of_nonneg_left (by positivity)
  · refine (pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le a b).trans (by linarith : |a| + |b| ≤ 2 * |a|)) p).trans ?_
    exact le_add_of_nonneg_right (by positivity)

theorem abs_mul_pow_le (a b : ℝ) (p : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    |a * b| ^ p ≤ κ * |a| ^ (2 * p) + κ⁻¹ * |b| ^ (2 * p) := by
  rw [abs_mul, mul_pow, mul_comm 2 p, pow_mul, pow_mul]
  have h1 : 0 ≤ |a| ^ p := by positivity
  have h2 : 0 ≤ |b| ^ p := by positivity
  have h3 : 0 ≤ κ⁻¹ * (κ * |a| ^ p - |b| ^ p) ^ 2 := by positivity
  have h4 : κ⁻¹ * (κ * |a| ^ p - |b| ^ p) ^ 2
      = κ * (|a| ^ p) ^ 2 - 2 * (|a| ^ p * |b| ^ p) + κ⁻¹ * (|b| ^ p) ^ 2 := by
    field_simp
    ring
  nlinarith [mul_nonneg h1 h2]

theorem mean_abs_add_pow_le (J : Site → Site → ℝ) {f g : (Site → Bool) → ℝ} (hf : IsLocal f) (hg : IsLocal g)
    (p : ℕ) : (couplingMean J fun σ => |f σ + g σ| ^ p)
      ≤ 2 ^ p * (couplingMean J fun σ => |f σ| ^ p) + 2 ^ p * couplingMean J fun σ => |g σ| ^ p := by
  have h1 := isLocal_abs_pow hf p
  have h2 := isLocal_abs_pow hg p
  rw [← couplingMean_const_mul, ← couplingMean_const_mul, ← couplingMean_add J (h1.const_mul' _) (h2.const_mul' _)]
  exact couplingMean_mono J (isLocal_abs_pow (hf.add' hg) p) ((h1.const_mul' _).add' (h2.const_mul' _))
    fun σ => abs_add_pow_le _ _ p

theorem mean_abs_mul_pow_le (J : Site → Site → ℝ) {f g : (Site → Bool) → ℝ} (hf : IsLocal f) (hg : IsLocal g)
    (p : ℕ) {κ : ℝ} (hκ : 0 < κ) : (couplingMean J fun σ => |f σ * g σ| ^ p)
      ≤ κ * (couplingMean J fun σ => |f σ| ^ (2 * p)) + κ⁻¹ * couplingMean J fun σ => |g σ| ^ (2 * p) := by
  have h1 := isLocal_abs_pow hf (2 * p)
  have h2 := isLocal_abs_pow hg (2 * p)
  rw [← couplingMean_const_mul, ← couplingMean_const_mul, ← couplingMean_add J (h1.const_mul' _) (h2.const_mul' _)]
  exact couplingMean_mono J (isLocal_abs_pow (hf.mul' hg) p) ((h1.const_mul' _).add' (h2.const_mul' _))
    fun σ => abs_mul_pow_le _ _ p hκ

theorem Tame.exists_bound (hF : Tame l J F) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, (couplingMean (J i) fun σ => |F i σ| ^ p) ≤ C := by
  obtain ⟨C, hC⟩ := hF.bound p
  exact ⟨max C 1, by positivity, hC.mono fun i hi => hi.trans (le_max_left _ _)⟩

theorem Tame.add (hF : Tame l J F) (hG : Tame l J G) : Tame l J fun i σ => F i σ + G i σ := by
  refine ⟨by filter_upwards [hF.loc, hG.loc] with i h1 h2 using h1.add' h2, fun p => ?_⟩
  obtain ⟨C, hC⟩ := hF.bound p
  obtain ⟨D, hD⟩ := hG.bound p
  refine ⟨2 ^ p * C + 2 ^ p * D, ?_⟩
  filter_upwards [hF.loc, hG.loc, hC, hD] with i h1 h2 h3 h4
  refine (mean_abs_add_pow_le (J i) h1 h2 p).trans ?_
  gcongr

theorem Tame.mul (hF : Tame l J F) (hG : Tame l J G) : Tame l J fun i σ => F i σ * G i σ := by
  refine ⟨by filter_upwards [hF.loc, hG.loc] with i h1 h2 using h1.mul' h2, fun p => ?_⟩
  obtain ⟨C, hC⟩ := hF.bound (2 * p)
  obtain ⟨D, hD⟩ := hG.bound (2 * p)
  refine ⟨C + D, ?_⟩
  filter_upwards [hF.loc, hG.loc, hC, hD] with i h1 h2 h3 h4
  have h5 := mean_abs_mul_pow_le (J i) h1 h2 p one_pos
  rw [inv_one, one_mul, one_mul] at h5
  exact h5.trans (add_le_add h3 h4)

theorem tame_of_bound {C : ℝ} (hloc : ∀ᶠ i in l, IsLocal (F i)) (hC : ∀ᶠ i in l, ∀ σ, |F i σ| ≤ C) :
    Tame l J F := by
  refine ⟨hloc, fun p => ⟨C ^ p, ?_⟩⟩
  filter_upwards [hloc, hC] with i h1 h2
  refine (couplingMean_mono (J i) (isLocal_abs_pow h1 p) (isLocal_const (C ^ p)) fun σ =>
    pow_le_pow_left₀ (abs_nonneg _) (h2 σ) p).trans (couplingMean_const _ _).le

theorem tame_const {c : ι → ℝ} {C : ℝ} (hC : ∀ᶠ i in l, |c i| ≤ C) : Tame l J fun i _ => c i :=
  tame_of_bound (Eventually.of_forall fun i => isLocal_const (c i)) (hC.mono fun _ h _ => h)

theorem Vanishing.add (hF : Vanishing l J F) (hG : Vanishing l J G) : Vanishing l J fun i σ => F i σ + G i σ := by
  refine ⟨by filter_upwards [hF.loc, hG.loc] with i h1 h2 using h1.add' h2, fun p hp => ?_⟩
  have h1 := ((hF.lim p hp).const_mul (2 ^ p)).add ((hG.lim p hp).const_mul (2 ^ p))
  simp only [mul_zero, add_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun i => abs_pow_mean_nonneg (J i) _ p) ?_ h1
  filter_upwards [hF.loc, hG.loc] with i h2 h3
  exact mean_abs_add_pow_le (J i) h2 h3 p

theorem Vanishing.neg (hF : Vanishing l J F) : Vanishing l J fun i σ => -F i σ := by
  refine ⟨hF.loc.mono fun i h => h.comp_real fun x => -x, fun p hp => ?_⟩
  simpa only [abs_neg] using hF.lim p hp

theorem Vanishing.mul_tame (hF : Vanishing l J F) (hG : Tame l J G) :
    Vanishing l J fun i σ => F i σ * G i σ := by
  refine ⟨by filter_upwards [hF.loc, hG.loc] with i h1 h2 using h1.mul' h2, fun p hp => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hG.exists_bound (2 * p)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set κ : ℝ := 2 * C / ε with hκ
  have hκ0 : 0 < κ := by positivity
  have h1 : Tendsto (fun i => κ * couplingMean (J i) fun σ => |F i σ| ^ (2 * p)) l (𝓝 0) := by
    simpa using (hF.lim (2 * p) (by omega)).const_mul κ
  filter_upwards [hF.loc, hG.loc, hC, h1.eventually_lt_const (show 0 < ε / 2 by positivity)] with i h2 h3 h4 h5
  rw [Real.dist_0_eq_abs, abs_of_nonneg (abs_pow_mean_nonneg (J i) _ p)]
  have h6 : κ⁻¹ * (couplingMean (J i) fun σ => |G i σ| ^ (2 * p)) ≤ ε / 2 := by
    calc _ ≤ κ⁻¹ * C := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = ε / 2 := by rw [hκ]; field_simp
  linarith [mean_abs_mul_pow_le (J i) h2 h3 p hκ0]

theorem Vanishing.tame (hF : Vanishing l J F) : Tame l J F := by
  refine ⟨hF.loc, fun p => ⟨1, ?_⟩⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine Eventually.of_forall fun i => ?_
    simp only [pow_zero]
    exact (couplingMean_const _ _).le
  · exact ((hF.lim p hp).eventually_lt_const one_pos).mono fun i h => h.le

theorem couplingNorm_sq_eq (J : Site → Site → ℝ) (f : (Site → Bool) → ℝ) :
    couplingNorm J f ^ 2 = couplingMean J fun σ => |f σ| ^ 2 := by
  rw [couplingNorm_sq]
  exact congrArg _ (funext fun σ => (sq_abs _).symm)

theorem Tame.exists_norm_le (hF : Tame l J F) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, couplingNorm (J i) (F i) ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hF.exists_bound 2
  refine ⟨√C, Real.sqrt_pos.mpr hC0, hC.mono fun i hi => ?_⟩
  rw [← couplingNorm_sq_eq] at hi
  exact Real.le_sqrt_of_sq_le hi

theorem Vanishing.tendsto_mean (hF : Vanishing l J F) : Tendsto (fun i => couplingMean (J i) (F i)) l (𝓝 0) := by
  have h1 := hF.lim 1 le_rfl
  simp only [pow_one] at h1
  exact squeeze_zero_norm (fun i => by rw [Real.norm_eq_abs]; exact abs_couplingMean_le _ _) h1

theorem near_refl (hF : ∀ᶠ i in l, IsLocal (F i)) : IsNear l J F F := by
  refine ⟨hF.mono fun i h => h.comp_real fun x => x - x, fun p hp => ?_⟩
  simp only [sub_self, abs_zero, zero_pow (show p ≠ 0 by omega), couplingMean_const]
  exact tendsto_const_nhds

theorem IsNear.symm (h : IsNear l J F G) : IsNear l J G F := by
  have h1 := Vanishing.neg h
  simp only [neg_sub] at h1
  exact h1

theorem IsNear.tame (h : IsNear l J F G) (hG : Tame l J G) : Tame l J F := by
  have h1 := (Vanishing.tame h).add hG
  simp only [sub_add_cancel] at h1
  exact h1

theorem IsNear.add (h : IsNear l J F G) (h' : IsNear l J H K) :
    IsNear l J (fun i σ => F i σ + H i σ) fun i σ => G i σ + K i σ := by
  have h1 := Vanishing.add h h'
  simp only [sub_add_sub_comm] at h1
  exact h1

theorem IsNear.mul (h : IsNear l J F G) (h' : IsNear l J H K) (hG : Tame l J G) (hK : Tame l J K) :
    IsNear l J (fun i σ => F i σ * H i σ) fun i σ => G i σ * K i σ := by
  have h1 := (Vanishing.mul_tame h (IsNear.tame h' hK)).add (Vanishing.mul_tame h' hG)
  have h2 : (fun i σ => (F i σ - G i σ) * H i σ + (H i σ - K i σ) * G i σ)
      = fun i σ => F i σ * H i σ - G i σ * K i σ := funext fun i => funext fun σ => by ring
  rw [h2] at h1
  exact h1

theorem IsNear.tendsto_mean_sub (h : IsNear l J F G) (hF : ∀ᶠ i in l, IsLocal (F i)) (hG : ∀ᶠ i in l, IsLocal (G i)) :
    Tendsto (fun i => couplingMean (J i) (F i) - couplingMean (J i) (G i)) l (𝓝 0) := by
  refine (Vanishing.tendsto_mean h).congr' ?_
  filter_upwards [hF, hG] with i h1 h2 using couplingMean_sub (J i) h1 h2

theorem IsNear.tendsto_mean (h : IsNear l J F G) (hF : ∀ᶠ i in l, IsLocal (F i)) (hG : ∀ᶠ i in l, IsLocal (G i))
    {a : ℝ} (ha : Tendsto (fun i => couplingMean (J i) (G i)) l (𝓝 a)) :
    Tendsto (fun i => couplingMean (J i) (F i)) l (𝓝 a) := by
  have h1 := (h.tendsto_mean_sub hF hG).add ha
  simpa using h1

theorem near_prod {κ : Type*} (s : Finset κ) {A B : κ → ι → (Site → Bool) → ℝ} (h : ∀ k ∈ s, IsNear l J (A k) (B k))
    (hB : ∀ k ∈ s, Tame l J (B k)) :
    IsNear l J (fun i σ => ∏ k ∈ s, A k i σ) (fun i σ => ∏ k ∈ s, B k i σ)
      ∧ Tame l J fun i σ => ∏ k ∈ s, B k i σ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨near_refl (Eventually.of_forall fun _ => isLocal_const 1),
      tame_const (C := 1) (Eventually.of_forall fun _ => by simp)⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk)) fun k hk => hB k (Finset.mem_insert_of_mem hk)
    simp only [Finset.prod_insert ha]
    exact ⟨(h a (Finset.mem_insert_self a s)).mul h1 (hB a (Finset.mem_insert_self a s)) h2,
      (hB a (Finset.mem_insert_self a s)).mul h2⟩

end IsingMag
