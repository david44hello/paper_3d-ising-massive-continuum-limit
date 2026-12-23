-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.RingUnit

/-!
# The chain of rings about a site

* `RingData`, `RingData.Valid`: the choices for the chain, once for all: the ratio `L` of the rings, their
  width `a`, the first scale `s₀`, the tests and the polynomial, and the tolerances.
* `D.ring k x`, `D.core k x`: the ring at the scale `s₀ L^k` about `x` and the ball inside it.
* `D.size J x k F`: the norm of the conditional mean of `F` on the ring `k`; `D.part J x k F`: the part of this
  conditional mean on the line of the unit polynomial `D.unit J x k`; `D.line J x k`: this part for the unit
  polynomial of the first ring.
* `D.Good J R`: the steps between the rings hold through the distance `R`.
* `RingData.Good.numbers`: the bounds of the transport along a line in terms of these numbers.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace

namespace IsingMag

/-- The choices for the chain of rings. -/
structure RingData where
  /-- the small number `ε` -/
  eps : ℝ
  /-- the width `a` of the rings -/
  width : ℝ
  /-- the scale `s₀` of the first ring -/
  base : ℝ
  /-- the tolerance `δ₀` of stability -/
  delta : ℝ
  /-- the smallest coupling `β₀` -/
  beta : ℝ
  /-- the ratio `L` of consecutive scales -/
  ratio : ℕ
  /-- the number of tests -/
  arity : ℕ
  /-- the tests -/
  test : Fin arity → 𝓢(Space, ℝ)
  /-- the polynomial in the smeared spins -/
  poly : MvPolynomial (Fin arity) ℝ

namespace RingData

/-- The scale `s₀ L^k` of the ring `k`. -/
noncomputable def scale (D : RingData) (k : ℕ) : ℝ := D.base * (D.ratio : ℝ) ^ k

/-- The ring `k` about `x`. -/
noncomputable def ring (D : RingData) (k : ℕ) (x : Site) : Finset Site :=
  ringSites D.width (D.scale k) x

/-- The ball inside the ring `k`. -/
noncomputable def core (D : RingData) (k : ℕ) (x : Site) : Finset Site :=
  coreSites D.width (D.scale k) x

/-- The unit polynomial on the ring `k`. -/
noncomputable def unit (D : RingData) (J : Site → Site → ℝ) (x : Site) (k : ℕ) : (Site → Bool) → ℝ :=
  unitFunction (couplingState J : Measure (Site → Bool)) (smearPoly D.poly D.test (D.scale k) x)

/-- The norm of the conditional mean of `F` on the ring `k`. -/
noncomputable def size (D : RingData) (J : Site → Site → ℝ) (x : Site) (k : ℕ)
    (F : (Site → Bool) → ℝ) : ℝ :=
  couplingNorm J (predict J (D.ring k x) F)

/-- The part of the conditional mean of `F` on the line of the unit polynomial of the ring `k`. -/
noncomputable def part (D : RingData) (J : Site → Site → ℝ) (x : Site) (k : ℕ)
    (F : (Site → Bool) → ℝ) : ℝ :=
  couplingMean J fun σ => predict J (D.ring k x) F σ * D.unit J x k σ

/-- The part on the line for the unit polynomial of the first ring. -/
noncomputable def line (D : RingData) (J : Site → Site → ℝ) (x : Site) (k : ℕ) : ℝ :=
  D.part J x k (D.unit J x 0)

/-- The conditions on the geometric choices. -/
structure Shape (D : RingData) : Prop where
  ratio_ge : 8 ≤ D.ratio
  eps_pos : 0 < D.eps
  eps_le : D.eps ≤ 1 / 2000
  width_pos : 0 < D.width
  width_le : D.width ≤ 1 / 2
  base_ge : 16 ≤ D.base
  base_width : 1 ≤ D.width * D.base
  supp : ∀ i, tsupport (D.test i) ⊆ {x | Real.exp (-D.width) < ‖x‖ ∧ ‖x‖ < Real.exp D.width}
  even : ∀ m ∈ D.poly.support, Even (m.sum fun _ k => k)

/-- The steps between the rings hold for the couplings `J` through the distance `R`. -/
structure Good (D : RingData) (E : ℝ) (J : Site → Site → ℝ) (R : ℕ) : Prop where
  coupling : IsCoupling 0 criticalCoupling J
  step : ∀ (z : Site) (s : ℝ), D.base ≤ s → 100 * D.ratio * s ≤ R →
    TransportStep (couplingState J : Measure (Site → Bool)) ((D.ratio : ℝ) ^ (-E)) (D.eps ^ 2)
      (ringSet D.width s z) (ringSet D.width (D.ratio * s) z)
      (unitFunction (couplingState J : Measure (Site → Bool)) (smearPoly D.poly D.test s z))
      (unitFunction (couplingState J : Measure (Site → Bool))
        (smearPoly D.poly D.test (D.ratio * s) z)) ∧
    1 / 2 ≤ ProbabilityTheory.variance (smearPoly D.poly D.test s z)
      (couplingState J : Measure (Site → Bool))

/-- The conditions on all choices, for the energy `E`. -/
structure Valid (D : RingData) (E : ℝ) : Prop extends D.Shape where
  up : 1 + 2 * D.eps ≤ (D.ratio : ℝ) ^ (1 / 100 : ℝ)
  down : (D.ratio : ℝ) ^ (-(1 / 100) : ℝ) ≤ 1 - 2 * D.eps
  delta_pos : 0 < D.delta
  beta_lt : D.beta < criticalCoupling
  good : ∀ β : ℝ, 0 ≤ β → D.beta ≤ β → β ≤ criticalCoupling → ∀ J, IsCoupling β criticalCoupling J →
    ∀ R : ℕ, IsStableThrough β D.delta R → D.Good E J R

variable {D : RingData} {E : ℝ} {J : Site → Site → ℝ} {R : ℕ} {x : Site}

/-! ### Geometry of the rings -/

theorem scale_succ (D : RingData) (k : ℕ) : D.scale (k + 1) = D.ratio * D.scale k := by
  rw [scale, scale, pow_succ]
  ring

theorem scale_zero (D : RingData) : D.scale 0 = D.base := by rw [scale, pow_zero, mul_one]

namespace Shape

theorem ratio_ge' (h : D.Shape) : (8 : ℝ) ≤ D.ratio := by exact_mod_cast h.ratio_ge

theorem base_le_scale (h : D.Shape) (k : ℕ) : D.base ≤ D.scale k := by
  have h1 : (1 : ℝ) ≤ (D.ratio : ℝ) ^ k := one_le_pow₀ (by linarith [h.ratio_ge'])
  rw [scale]
  nlinarith [h.base_ge]

theorem scale_pos (h : D.Shape) (k : ℕ) : 0 < D.scale k := by
  linarith [h.base_le_scale k, h.base_ge]

theorem scale_mono (h : D.Shape) {i k : ℕ} (hik : i ≤ k) : D.scale i ≤ D.scale k := by
  rw [scale, scale]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [h.ratio_ge']) hik)
    (by linarith [h.base_ge])

theorem eight_mul_scale_le (h : D.Shape) {i k : ℕ} (hik : i < k) : 8 * D.scale i ≤ D.scale k := by
  refine le_trans ?_ (h.scale_mono hik)
  rw [scale_succ]
  exact mul_le_mul_of_nonneg_right h.ratio_ge' (h.scale_pos i).le

theorem encloses (h : D.Shape) (k : ℕ) (x : Site) : Encloses (D.ring k x) (D.core k x) :=
  encloses_ringSites h.width_pos (h.base_width.trans
    (mul_le_mul_of_nonneg_left (h.base_le_scale k) h.width_pos.le))

theorem mem_core (h : D.Shape) {k : ℕ} {y : Site} (hy : ‖scaled 1 (y - x)‖ ≤ D.scale k / 2) :
    y ∈ D.core k x :=
  core_of_le h.width_le (h.scale_pos k).le hy

theorem lt_of_mem (h : D.Shape) {k : ℕ} {y : Site} (hy : y ∈ D.core k x ∪ D.ring k x) :
    ‖scaled 1 (y - x)‖ < 2 * D.scale k :=
  lt_two_mul_of_mem h.width_pos h.width_le (h.scale_pos k) hy

theorem lt_of_mem_ring (h : D.Shape) {k : ℕ} {y : Site} (hy : y ∈ D.ring k x) :
    D.scale k / 2 < ‖scaled 1 (y - x)‖ :=
  lt_of_mem_ringSites h.width_le (h.scale_pos k) hy

theorem subset (h : D.Shape) {i k : ℕ} (hik : i ≤ k) :
    D.core i x ∪ D.ring i x ⊆ D.core k x ∪ D.ring k x := by
  rcases hik.eq_or_lt with rfl | hlt
  · exact le_rfl
  · intro y hy
    refine Finset.mem_union_left _ (h.mem_core ?_)
    linarith [h.lt_of_mem hy, h.eight_mul_scale_le hlt, h.scale_pos k]

theorem disjoint (h : D.Shape) {i k : ℕ} (hik : i ≤ k) : Disjoint (D.ring k x) (D.core i x) :=
  disjoint_ringSites_coreSites h.width_pos h.width_le (h.scale_pos i) (h.scale_mono hik)

theorem notMem_core (h : D.Shape) {k : ℕ} {y : Site} (hy : 2 * D.scale k ≤ ‖scaled 1 (y - x)‖) :
    y ∉ D.core k x :=
  fun h1 => absurd (h.lt_of_mem (Finset.mem_union_left _ h1)) (not_lt.mpr hy)

theorem dependsOn (h : D.Shape) {i k : ℕ} (hik : i ≤ k) {F : (Site → Bool) → ℝ}
    (hF : DependsOn F ((D.core i x ∪ D.ring i x : Finset Site) : Set Site)) :
    DependsOn F ((D.core k x ∪ D.ring k x : Finset Site) : Set Site) :=
  fun _ _ hs => hF fun y hy => hs y (Finset.mem_coe.mpr (h.subset hik (Finset.mem_coe.mp hy)))

theorem isCentredEven_unit (h : D.Shape) (J : Site → Site → ℝ) (x : Site) (k : ℕ) :
    IsCentredEven (couplingState J : Measure (Site → Bool)) (D.ring k x : Set Site) (D.unit J x k) := by
  refine isCentredEven_unitFunction ?_ (smearPoly_flip h.even x)
  rw [ring, coe_ringSites]
  exact dependsOn_smearPoly (h.scale_pos k) h.supp x

end Shape

/-! ### The transport along the rings -/

/-- The conditional means of a centred even function on the rings are transported. -/
theorem Shape.isTransported (h : D.Shape) (hJ : IsCoupling 0 criticalCoupling J) {i m : ℕ}
    {F : (Site → Bool) → ℝ} (hF : IsCentredEven (couplingState J : Measure (Site → Bool))
      ((D.core i x ∪ D.ring i x : Finset Site) : Set Site) F) :
    IsTransported (fun k => evenSpace (couplingState J : Measure (Site → Bool)) (D.ring k x)) i m
      (fun k => localClass (couplingState J : Measure (Site → Bool)) (predict J (D.ring k x) F)) := by
  have hmem (k : ℕ) := isCentredEven_predict hJ (D.ring k x) hF
  refine ⟨fun k _ _ => localClass_mem_evenSpace (hmem k), fun k hik hk => ?_⟩
  rintro _ ⟨G, hG, rfl⟩
  rw [inner_localClass (hmem (k + 1)).isLocal hG.isLocal, inner_localClass (hmem k).isLocal hG.isLocal]
  refine (couplingMean_predict_mul hJ hF.isLocal hG.dep).trans ?_
  refine couplingMean_mul_eq hJ (h.encloses k x) (h.dependsOn hik hF.dep) hG.isLocal ?_
  intro σ τ hs
  refine hG.dep fun y hy => hs y fun hy' => ?_
  exact Finset.disjoint_left.mp (h.disjoint (x := x) (Nat.le_succ k)) (Finset.mem_coe.mp hy)
    (Finset.mem_coe.mp hy')

/-- The rings through the distance `R` form a chain that almost keeps a line. -/
theorem Good.lineChain (hg : D.Good E J R) (h : D.Shape) {m : ℕ}
    (hm : 100 * D.ratio * D.scale m ≤ R) :
    LineChain (fun k => evenSpace (couplingState J : Measure (Site → Bool)) (D.ring k x))
      (fun k => localClass (couplingState J : Measure (Site → Bool)) (D.unit J x k))
      ((D.ratio : ℝ) ^ (-E)) D.eps m := by
  have hr := h.ratio_ge'
  have hle (k : ℕ) (hk : k ≤ m) : 100 * D.ratio * D.scale k ≤ R :=
    (mul_le_mul_of_nonneg_left (h.scale_mono hk) (by positivity)).trans hm
  refine lineChain_of_steps (Real.rpow_pos_of_pos (by linarith) _) h.eps_pos h.eps_le
    (fun k _ => h.isCentredEven_unit J x k) (fun k hk => ?_) fun k hk => ?_
  · refine stateNorm_unitFunction (S := D.ring k x) ?_ ?_
    · rw [ring, coe_ringSites]
      exact dependsOn_smearPoly (h.scale_pos k) h.supp x
    · linarith [(hg.step x (D.scale k) (h.base_le_scale k) (hle k hk)).2]
  · have h1 := (hg.step x (D.scale k) (h.base_le_scale k) (hle k hk.le)).1
    rw [← scale_succ] at h1
    rw [ring, ring, coe_ringSites, coe_ringSites]
    exact h1

end RingData

end IsingMag
