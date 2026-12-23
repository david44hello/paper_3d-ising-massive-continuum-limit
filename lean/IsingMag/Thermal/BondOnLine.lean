-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.RingNumbers
public import IsingMag.Thermal.CouplingChange

/-!
# A bond has a part on the line

The covariance of two bonds at distance `n` is at most the product of the norms of their conditional
means on two disjoint rings.  One of these norms decays at most like the main line.  So the printed lower
bound for the covariance shows that the other one does not decay as fast as a function without a part on
the line.  Closeness to the critical coupling enters only through the means of three functions at one
fixed distance.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {Δ E : ℝ} {J : Site → Site → ℝ} {R : ℕ}

/-! ### Two bonds -/

theorem abs_couplingMean_bond_le (J : Site → Site → ℝ) (x x' : Site) :
    |couplingMean J (bondSpin x x')| ≤ 1 := by
  refine (abs_integral_le_integral_abs).trans ?_
  simp only [abs_bondSpin, integral_const, probReal_univ, smul_eq_mul, mul_one, le_refl]

theorem couplingNorm_centred_bond_le (J : Site → Site → ℝ) (x x' : Site) :
    couplingNorm J (centred J (bondSpin x x')) ≤ 2 := by
  refine stateNorm_le_of_abs_le ((isLocal_bondSpin x x').sub_const _) zero_le_two fun σ => ?_
  have h1 := abs_couplingMean_bond_le J x x'
  have h2 := abs_bondSpin x x' σ
  have h3 := abs_sub (bondSpin x x' σ) (couplingMean J (bondSpin x x'))
  change |bondSpin x x' σ - couplingMean J (bondSpin x x')| ≤ 2
  linarith

theorem couplingMean_centred_mul (J : Site → Site → ℝ) (x x' y y' : Site) :
    (couplingMean J fun σ => centred J (bondSpin x x') σ * centred J (bondSpin y y') σ)
      = (couplingMean J fun σ => bondSpin x x' σ * bondSpin y y' σ)
        - couplingMean J (bondSpin x x') * couplingMean J (bondSpin y y') := by
  have h1 := (isLocal_bondSpin x x').integrable (couplingState J : Measure (Site → Bool))
  have h2 := (isLocal_bondSpin y y').integrable (couplingState J : Measure (Site → Bool))
  have h3 := ((isLocal_bondSpin x x').prod_mul (isLocal_bondSpin y y')).integrable
    (couplingState J : Measure (Site → Bool))
  have h4 : (fun σ => centred J (bondSpin x x') σ * centred J (bondSpin y y') σ)
      = fun σ => (bondSpin x x' σ * bondSpin y y' σ
        - couplingMean J (bondSpin y y') * bondSpin x x' σ)
        - (couplingMean J (bondSpin x x') * bondSpin y y' σ
          - couplingMean J (bondSpin x x') * couplingMean J (bondSpin y y')) := by
    funext σ
    rw [centred, centred]
    ring
  rw [h4]
  have h5 : ∫ σ, ((bondSpin x x' σ * bondSpin y y' σ
        - couplingMean J (bondSpin y y') * bondSpin x x' σ)
        - (couplingMean J (bondSpin x x') * bondSpin y y' σ
          - couplingMean J (bondSpin x x') * couplingMean J (bondSpin y y')))
        ∂(couplingState J : Measure (Site → Bool))
      = ((couplingMean J fun σ => bondSpin x x' σ * bondSpin y y' σ)
        - couplingMean J (bondSpin y y') * couplingMean J (bondSpin x x'))
        - (couplingMean J (bondSpin x x') * couplingMean J (bondSpin y y')
          - couplingMean J (bondSpin x x') * couplingMean J (bondSpin y y')) := by
    have g1 : Integrable (fun σ => couplingMean J (bondSpin y y') * bondSpin x x' σ)
        (couplingState J : Measure (Site → Bool)) := h1.const_mul _
    have g2 : Integrable (fun σ => couplingMean J (bondSpin x x') * bondSpin y y' σ)
        (couplingState J : Measure (Site → Bool)) := h2.const_mul _
    have g3 : Integrable (fun _ : Site → Bool =>
        couplingMean J (bondSpin x x') * couplingMean J (bondSpin y y'))
        (couplingState J : Measure (Site → Bool)) := integrable_const _
    have g4 : Integrable (fun σ => bondSpin x x' σ * bondSpin y y' σ
        - couplingMean J (bondSpin y y') * bondSpin x x' σ)
        (couplingState J : Measure (Site → Bool)) := h3.sub g1
    have g5 : Integrable (fun σ => couplingMean J (bondSpin x x') * bondSpin y y' σ
        - couplingMean J (bondSpin x x') * couplingMean J (bondSpin y y'))
        (couplingState J : Measure (Site → Bool)) := g2.sub g3
    rw [integral_sub g4 g5, integral_sub h3 g1, integral_sub g2 g3,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    rfl
  refine h5.trans ?_
  ring

theorem couplingMean_critical_bonds (hβ : 0 ≤ criticalCoupling) (x x' y y' : Site) :
    (couplingMean (coupling criticalCoupling) fun σ => bondSpin x x' σ * bondSpin y y' σ)
        - couplingMean (coupling criticalCoupling) (bondSpin x x')
          * couplingMean (coupling criticalCoupling) (bondSpin y y')
      = criticalCorr 4 ![x, x', y, y'] - criticalCorr 2 ![x, x'] * criticalCorr 2 ![y, y'] := by
  have h1 : (couplingMean (coupling criticalCoupling) fun σ => bondSpin x x' σ * bondSpin y y' σ)
      = criticalCorr 4 ![x, x', y, y'] := by
    rw [criticalCorr, ← couplingMean_coupling_prod hβ]
    congr 1
    funext σ
    simp [Fin.prod_univ_four, bondSpin]
    ring
  have h2 (u v : Site) : couplingMean (coupling criticalCoupling) (bondSpin u v)
      = criticalCorr 2 ![u, v] := by
    rw [criticalCorr, ← couplingMean_coupling_prod hβ]
    congr 1
    funext σ
    simp [Fin.prod_univ_two, bondSpin]
  rw [h1, h2, h2]

theorem dist_adjacent_le {x x' : Site} (h : Adjacent x x') : dist x' x ≤ 1 :=
  (dist_le_norm_scaled x x').trans (norm_scaled_adjacent h).le

theorem mem_image_closedCube {x y : Site} {n : ℕ} (h : dist y x ≤ n) :
    y ∈ (closedCube 0 n).image fun z => z + x := by
  refine Finset.mem_image.mpr ⟨y - x, mem_closedCube.mpr ?_, sub_add_cancel y x⟩
  rwa [dist_zero_right, ← dist_eq_norm]

theorem abs_mul_sub_mul_le {p q p' q' e : ℝ} (hp : |p'| ≤ 1) (hq : |q| ≤ 1) (h1 : |p - p'| ≤ e)
    (h2 : |q - q'| ≤ e) : |p * q - p' * q'| ≤ 2 * e := by
  have h3 : p * q - p' * q' = (p - p') * q + p' * (q - q') := by ring
  have h4 : |(p - p') * q| ≤ e * 1 := by
    rw [abs_mul]
    exact mul_le_mul h1 hq (abs_nonneg _) ((abs_nonneg _).trans h1)
  have h5 : |p' * (q - q')| ≤ 1 * e := by
    rw [abs_mul]
    exact mul_le_mul hp h2 (abs_nonneg _) zero_le_one
  rw [h3]
  linarith [abs_add_le ((p - p') * q) (p' * (q - q'))]

/-- Close to the critical coupling the covariances of two bonds at a fixed distance keep half of a
critical lower bound. -/
theorem exists_bond_covariance_lower (hin : CriticalInputs Δ) (n : ℕ) {c : ℝ} (hc : 0 < c)
    (h : ∀ x x' y y' : Site, dist x y = n → Adjacent x x' → Adjacent y y' →
      c ≤ criticalCorr 4 ![x, x', y, y'] - criticalCorr 2 ![x, x'] * criticalCorr 2 ![y, y']) :
    ∃ t' : ℝ, 0 < t' ∧ t' ≤ criticalCoupling ∧ ∀ t, 0 ≤ t → t ≤ t' →
      ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J → ∀ x x' y y' : Site,
        dist x y = n → Adjacent x x' → Adjacent y y' →
          c / 2 ≤ couplingMean J fun σ =>
            centred J (bondSpin x x') σ * centred J (bondSpin y y') σ := by
  have hpos := criticalCoupling_pos hin
  obtain ⟨t', ht0, ht1, ht⟩ := exists_couplingMean_close hpos (closedCube 0 (n + 1))
    (show 0 < c / 6 by positivity)
  refine ⟨t', ht0, ht1, fun t h0 h1 J hJ x x' y y' hxy hx hy => ?_⟩
  have hcrit := h x x' y y' hxy hx hy
  rw [← couplingMean_critical_bonds hpos.le] at hcrit
  rw [couplingMean_centred_mul]
  have hD (z : Site) (hz : dist z x ≤ (n : ℝ) + 1) :
      z ∈ ((closedCube 0 (n + 1)).image fun w => w + x : Finset Site) :=
    mem_image_closedCube (by exact_mod_cast hz)
  have hyx : dist y x = n := by rw [dist_comm, hxy]
  have m1 := hD x (by rw [dist_self]; positivity)
  have m2 := hD x' (by linarith [dist_adjacent_le hx, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have m3 := hD y (by linarith)
  have m4 := hD y' (by linarith [dist_adjacent_le hy, dist_triangle y' y x])
  have dx : DependsOn (bondSpin x x') (((closedCube 0 (n + 1)).image fun w => w + x : Finset Site)
      : Set Site) := fun σ τ hs => by rw [bondSpin, bondSpin, hs x m1, hs x' m2]
  have dy : DependsOn (bondSpin y y') (((closedCube 0 (n + 1)).image fun w => w + x : Finset Site)
      : Set Site) := fun σ τ hs => by rw [bondSpin, bondSpin, hs y m3, hs y' m4]
  have b1 := ht t h0 h1 J hJ x _ dx fun σ => (abs_bondSpin x x' σ).le
  have b2 := ht t h0 h1 J hJ x _ dy fun σ => (abs_bondSpin y y' σ).le
  have b3 := ht t h0 h1 J hJ x (fun σ => bondSpin x x' σ * bondSpin y y' σ)
    (fun σ τ hs => by simp only; rw [dx hs, dy hs])
    fun σ => by rw [abs_mul, abs_bondSpin, abs_bondSpin, one_mul]
  have b4 := abs_mul_sub_mul_le (abs_couplingMean_bond_le (coupling criticalCoupling) x x')
    (abs_couplingMean_bond_le J y y') b1 b2
  have b5 := (abs_le.mp b3).1
  have b6 := (abs_le.mp b4).2
  linarith

namespace RingData

variable {D : RingData}

theorem Shape.bond_mem (h : D.Shape) (J : Site → Site → ℝ) {x x' : Site} (hx : Adjacent x x') (k : ℕ) :
    IsCentredEven (couplingState J : Measure (Site → Bool))
      ((D.core k x ∪ D.ring k x : Finset Site) : Set Site) (centred J (bondSpin x x')) :=
  isCentredEven_bond hx fun y hy => Finset.mem_coe.mpr (Finset.mem_union_left _
    (h.mem_core (by linarith [h.base_le_scale k, h.base_ge])))

/-- The covariance of two bonds with disjoint rings. -/
theorem Shape.covariance_le (h : D.Shape) (hJ : IsCoupling 0 criticalCoupling J) (m : ℕ)
    {x x' y y' : Site} (hx : Adjacent x x') (hy : Adjacent y y')
    (hxy : 4 * D.scale m ≤ ‖scaled 1 (y - x)‖) :
    (couplingMean J fun σ => centred J (bondSpin x x') σ * centred J (bondSpin y y') σ)
      ≤ D.size J x m (centred J (bondSpin x x')) * D.size J y m (centred J (bondSpin y y')) := by
  have hs := h.base_le_scale m
  have hb := h.base_ge
  have hbx := h.bond_mem J hx m
  have hby := h.bond_mem J hy m
  rw [couplingMean_mul_eq hJ (h.encloses m x) hbx.dep hby.isLocal]
  · have h1 := h.abs_couplingMean_mul_le hJ hby.dep
      (isLocal_of_dependsOn (dependsOn_predict J (D.ring m x) (centred J (bondSpin x x')))) ?_
    · have h2 := (le_abs_self _).trans h1
      rw [mul_comm (D.size J x m _)]
      refine le_trans (le_of_eq ?_) h2
      congr 1
      funext σ
      exact mul_comm _ _
    · intro σ τ hs'
      refine dependsOn_predict J (D.ring m x) _ fun z hz => hs' z fun hz' => ?_
      have h3 := h.lt_of_mem (Finset.mem_union_right (D.core m x) (Finset.mem_coe.mp hz))
      have h4 := h.lt_of_mem (Finset.mem_union_left (D.ring m y) (Finset.mem_coe.mp hz'))
      have h5 := norm_scaled_sub_le x y z
      rw [norm_scaled_sub_comm z y] at h5
      linarith
  · refine dependsOn_centred fun σ τ hs' => dependsOn_bond_pair y y' fun z hz => hs' z fun hz' => ?_
    have h4 := h.lt_of_mem (Finset.mem_union_left (D.ring m x) (Finset.mem_coe.mp hz'))
    rcases hz with rfl | hz
    · linarith
    · rw [mem_singleton_iff.mp hz] at h4
      have h5 := norm_scaled_sub_le x y y'
      rw [norm_scaled_sub_comm y' y, norm_scaled_adjacent hy] at h5
      linarith

end RingData

end IsingMag
