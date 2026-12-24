-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.RingChain

/-!
# The bounds along the rings in terms of numbers

`RingData.Numbers D E J x m` collects what the transport along a line says about the numbers `D.size`,
`D.part` and `D.line` through the ring `m`: `D.line` decays with a rate close to `L^{-E}`, every centred
even function decays at most like `D.line`, its coefficient on the line converges with the rate `2 / 3`
per ring, a function with a part on the line keeps it, and a function almost without such a part decays
faster.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace

namespace IsingMag

namespace RingData

variable {D : RingData} {E : ℝ} {J : Site → Site → ℝ} {R : ℕ} {x : Site}

/-- The bounds of the transport about `x` through the ring `m`. -/
structure Numbers (D : RingData) (E : ℝ) (J : Site → Site → ℝ) (x : Site) (m : ℕ) : Prop where
  line_zero : D.line J x 0 = 1
  line_pos : ∀ k ≤ m, 0 < D.line J x k
  line_le_one : ∀ k ≤ m, D.line J x k ≤ 1
  line_lower : ∀ k < m, (1 - 2 * D.eps) * (D.ratio : ℝ) ^ (-E) * D.line J x k ≤ D.line J x (k + 1)
  line_upper : ∀ k < m, D.line J x (k + 1) ≤ (1 + 2 * D.eps) * (D.ratio : ℝ) ^ (-E) * D.line J x k
  size_le : ∀ i k, i ≤ k → k ≤ m → ∀ F, IsCentredEven (couplingState J : Measure (Site → Bool))
    ((D.core i x ∪ D.ring i x : Finset Site) : Set Site) F →
      D.size J x k F ≤ 4 * (D.line J x k / D.line J x i) * D.size J x i F
  size_of_part_zero : ∀ i k, i ≤ k → k ≤ m → ∀ F,
    IsCentredEven (couplingState J : Measure (Site → Bool))
      ((D.core i x ∪ D.ring i x : Finset Site) : Set Site) F → D.part J x k F = 0 →
        D.size J x k F ≤ 2 * (2 / 3) ^ (k - i) * (D.line J x k / D.line J x i) * D.size J x i F
  coefficient : ∀ i k l, i ≤ k → k ≤ l → l ≤ m → ∀ F,
    IsCentredEven (couplingState J : Measure (Site → Bool))
      ((D.core i x ∪ D.ring i x : Finset Site) : Set Site) F →
        |D.part J x l F / D.line J x l - D.part J x k F / D.line J x k|
          ≤ 36 * D.eps * (2 / 3) ^ (k - i) * D.size J x i F / D.line J x i
  stays : ∀ i k, i ≤ k → k ≤ m → ∀ F, IsCentredEven (couplingState J : Measure (Site → Bool))
    ((D.core i x ∪ D.ring i x : Finset Site) : Set Site) F →
      D.size J x i F / 20 ≤ |D.part J x i F| →
        1 / 40 * (D.line J x k / D.line J x i) * D.size J x i F ≤ |D.part J x k F|
  shrinks : ∀ k < m, ∀ F, IsCentredEven (couplingState J : Measure (Site → Bool))
    ((D.core k x ∪ D.ring k x : Finset Site) : Set Site) F →
      |D.part J x k F| < D.size J x k F / 20 →
        D.size J x (k + 1) F ≤ (D.ratio : ℝ) ^ (-E) / 2 * D.size J x k F
  abs_part_le : ∀ i, ∀ k ≤ m, ∀ F, IsCentredEven (couplingState J : Measure (Site → Bool))
    ((D.core i x ∪ D.ring i x : Finset Site) : Set Site) F → |D.part J x k F| ≤ D.size J x k F

theorem size_nonneg (D : RingData) (J : Site → Site → ℝ) (x : Site) (k : ℕ)
    (F : (Site → Bool) → ℝ) : 0 ≤ D.size J x k F := stateNorm_nonneg _ _

theorem size_le_norm (hJ : IsCoupling 0 criticalCoupling J) (k : ℕ) {F : (Site → Bool) → ℝ}
    (hF : IsLocal F) : D.size J x k F ≤ couplingNorm J F := couplingNorm_predict_le hJ _ hF

namespace Shape

theorem isLocal (_h : D.Shape) {i : ℕ} {F : (Site → Bool) → ℝ}
    (hF : DependsOn F ((D.core i x ∪ D.ring i x : Finset Site) : Set Site)) : IsLocal F :=
  isLocal_of_dependsOn hF

theorem size_antitone (h : D.Shape) (hJ : IsCoupling 0 criticalCoupling J) {k l : ℕ} (hkl : k ≤ l)
    {F : (Site → Bool) → ℝ} (hF : DependsOn F ((D.core k x ∪ D.ring k x : Finset Site) : Set Site)) :
    D.size J x l F ≤ D.size J x k F :=
  couplingNorm_predict_le_predict hJ (h.encloses k x) hF (h.disjoint hkl)

/-- The correlation of a function inside the ring `k` with a function outside. -/
theorem abs_couplingMean_mul_le (h : D.Shape) (hJ : IsCoupling 0 criticalCoupling J) {k : ℕ}
    {F G : (Site → Bool) → ℝ} (hF : DependsOn F ((D.core k x ∪ D.ring k x : Finset Site) : Set Site))
    (hG : IsLocal G) (hG' : DependsOn G ((D.core k x : Set Site)ᶜ)) :
    |couplingMean J fun σ => F σ * G σ| ≤ D.size J x k F * couplingNorm J G := by
  rw [couplingMean_mul_eq hJ (h.encloses k x) hF hG hG']
  exact abs_integral_mul_le (isLocal_of_dependsOn (dependsOn_predict J _ F)) hG

theorem unit_mem (h : D.Shape) (J : Site → Site → ℝ) (x : Site) :
    IsCentredEven (couplingState J : Measure (Site → Bool))
      ((D.core 0 x ∪ D.ring 0 x : Finset Site) : Set Site) (D.unit J x 0) :=
  (h.isCentredEven_unit J x 0).mono fun _ hy =>
    Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hy))

end Shape

theorem inner_part (h : D.Shape) (hJ : IsCoupling 0 criticalCoupling J) {i : ℕ} (k : ℕ)
    {F : (Site → Bool) → ℝ} (hF : IsCentredEven (couplingState J : Measure (Site → Bool))
      ((D.core i x ∪ D.ring i x : Finset Site) : Set Site) F) :
    ⟪localClass (couplingState J : Measure (Site → Bool)) (predict J (D.ring k x) F),
      localClass (couplingState J : Measure (Site → Bool)) (D.unit J x k)⟫_ℝ = D.part J x k F :=
  inner_localClass (isCentredEven_predict hJ (D.ring k x) hF).isLocal
    (h.isCentredEven_unit J x k).isLocal

theorem norm_size (hJ : IsCoupling 0 criticalCoupling J) {i : ℕ} (k : ℕ)
    {F : (Site → Bool) → ℝ} (hF : IsCentredEven (couplingState J : Measure (Site → Bool))
      ((D.core i x ∪ D.ring i x : Finset Site) : Set Site) F) :
    ‖localClass (couplingState J : Measure (Site → Bool)) (predict J (D.ring k x) F)‖
      = D.size J x k F :=
  norm_localClass (isCentredEven_predict hJ (D.ring k x) hF).isLocal

/-- The bounds of the transport about every site, through the last ring that `R` allows. -/
theorem Good.numbers (hg : D.Good E J R) (h : D.Shape) {m : ℕ}
    (hm : 100 * D.ratio * D.scale m ≤ R) (x : Site) : D.Numbers E J x m := by
  have hJ := hg.coupling
  have hchain := hg.lineChain h (x := x) hm
  have hu := h.unit_mem J x
  have hy := h.isTransported (m := m) hJ hu
  have h0 : predict J (D.ring 0 x) (D.unit J x 0) = D.unit J x 0 :=
    predict_of_dependsOn hJ (h.isCentredEven_unit J x 0).dep
  have hy0 : localClass (couplingState J : Measure (Site → Bool))
      (predict J (D.ring 0 x) (D.unit J x 0))
        = localClass (couplingState J : Measure (Site → Bool)) (D.unit J x 0) := by rw [h0]
  have hline (k : ℕ) := inner_part (x := x) h hJ k hu
  have hunit := hchain.unit 0 (Nat.zero_le m)
  refine ⟨?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    fun i k hik hk F hF => ?_, fun i k hik hk F hF hz => ?_, fun i k l hik hkl hl F hF => ?_,
    fun i k hik hk F hF htop => ?_, fun k hk F hF htop => ?_, fun i k hk F hF => ?_⟩
  · rw [line, ← hline 0, hy0, real_inner_self_eq_norm_sq, hunit, one_pow]
  · have h1 := (hchain.main_line hy hy0 hk).1
    rwa [hline k] at h1
  · rw [line, ← hline k]
    refine (real_inner_le_norm _ _).trans ?_
    rw [hchain.unit k hk, mul_one, norm_size hJ k hu]
    refine (size_le_norm hJ k (h.isLocal hu.dep)).trans ?_
    rw [norm_localClass (h.isLocal hu.dep)] at hunit
    exact hunit.le
  · have h1 := (hchain.main_line_ratio hy hy0 hk).1
    rwa [hline k, hline (k + 1)] at h1
  · have h1 := (hchain.main_line_ratio hy hy0 hk).2
    rwa [hline k, hline (k + 1)] at h1
  · have h1 := (hchain.close_to_line hy hy0 (h.isTransported hJ hF) hik hk).2
    rwa [hline k, hline i, norm_size hJ k hF, norm_size hJ i hF] at h1
  · have h1 := (hchain.close_to_line hy hy0 (h.isTransported hJ hF) hik hk).1
    rwa [inner_part h hJ k hF, hz, zero_div, zero_smul, sub_zero, hline k, hline i,
      norm_size hJ k hF, norm_size hJ i hF] at h1
  · have h1 := hchain.coefficient_sub_le hy hy0 (h.isTransported hJ hF) hik hkl hl
    rwa [inner_part h hJ k hF, inner_part h hJ l hF, hline k, hline i, hline l,
      norm_size hJ i hF] at h1
  · have h1 := (hchain.stays_on_line hy hy0 (h.isTransported hJ hF)
      (by rwa [inner_part h hJ i hF, norm_size hJ i hF]) hik hk).1
    rwa [inner_part h hJ k hF, hline k, hline i, norm_size hJ i hF] at h1
  · have h1 := hchain.shrinks_off_line (h.isTransported (m := m) hJ hF) le_rfl hk
      (by rwa [inner_part h hJ k hF, norm_size hJ k hF])
    rwa [norm_size hJ (k + 1) hF, norm_size hJ k hF] at h1
  · rw [← inner_part h hJ k hF, ← norm_size hJ k hF]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hchain.unit k hk, mul_one]

/-! ### The growth over several rings -/

theorem Numbers.line_le_pow {m : ℕ} (hn : D.Numbers E J x m) (h : D.Shape) {k : ℕ} :
    ∀ j : ℕ, k + j ≤ m →
      D.line J x (k + j) ≤ ((1 + 2 * D.eps) * (D.ratio : ℝ) ^ (-E)) ^ j * D.line J x k := by
  have hr : 0 < (D.ratio : ℝ) ^ (-E) := Real.rpow_pos_of_pos (by linarith [h.ratio_ge']) _
  have he := h.eps_pos
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := hn.line_upper (k + j) (by omega)
    have h2 := ih (by omega)
    rw [← add_assoc, pow_succ']
    refine h1.trans ?_
    rw [mul_assoc ((1 + 2 * D.eps) * _)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem Numbers.pow_le_line {m : ℕ} (hn : D.Numbers E J x m) (h : D.Shape) {k : ℕ} :
    ∀ j : ℕ, k + j ≤ m →
      ((1 - 2 * D.eps) * (D.ratio : ℝ) ^ (-E)) ^ j * D.line J x k ≤ D.line J x (k + j) := by
  have hr : 0 < (D.ratio : ℝ) ^ (-E) := Real.rpow_pos_of_pos (by linarith [h.ratio_ge']) _
  have he : 0 < 1 - 2 * D.eps := by linarith [h.eps_le]
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := hn.line_lower (k + j) (by omega)
    have h2 := ih (by omega)
    rw [← add_assoc, pow_succ']
    refine le_trans ?_ h1
    rw [mul_assoc ((1 - 2 * D.eps) * _)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)

end RingData

end IsingMag
