-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.FarSum
public import IsingMag.Limit.TaylorLimit

/-!
# The critical coupling, lowered on the bonds of a ball

`tilted D K r s`: the coupling `β_c - (s / V(r)) w` with the weight `w` of a bond, one on the ball of radius
`K r` and zero outside twice this ball.  The derivatives in `s` of the mean of a product of smears are, up to
the sign, the weighted sums `bondSum` of cumulants.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E : ℝ} {k p : ℕ} {b c C : ℝ} {φ : CTest} {D : ℝ → ℝ}

/-- The weight of the bond from `u` to `u + e_i`. -/
noncomputable def stepWeight (K r : ℝ) (u v : Site) : ℝ :=
  ∑ i : Fin 3, if v = u + Pi.single i 1 then ballWeight K (scaled r u) else 0

/-- The symmetric weight. -/
noncomputable def tiltWeight (K r : ℝ) (u v : Site) : ℝ := stepWeight K r u v + stepWeight K r v u

/-- The lowered coupling. -/
noncomputable def tilted (D : ℝ → ℝ) (K r s : ℝ) (u v : Site) : ℝ :=
  coupling criticalCoupling u v - s * ((bondUnit D r)⁻¹ * tiltWeight K r u v)

theorem adjacent_step (u : Site) (i : Fin 3) : Adjacent u (u + Pi.single i 1) := adjacent_bondEnd (u, i)

theorem step_injective {u : Site} {i j : Fin 3} (h : u + Pi.single i (1 : ℤ) = u + Pi.single j 1) : i = j := by
  have h1 := congrFun (add_left_cancel h) i
  by_contra hij
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at h1
  exact one_ne_zero h1

theorem stepWeight_step (K r : ℝ) (u : Site) (i : Fin 3) :
    stepWeight K r u (u + Pi.single i 1) = ballWeight K (scaled r u) := by
  rw [stepWeight, Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro j _ hj
    exact if_neg fun h => hj (step_injective h).symm
  · exact fun h => absurd (Finset.mem_univ i) h

theorem stepWeight_zero (K r : ℝ) {u v : Site} (h : ∀ i : Fin 3, v ≠ u + Pi.single i 1) : stepWeight K r u v = 0 :=
  Finset.sum_eq_zero fun i _ => if_neg (h i)

theorem step_not_back (u : Site) (i j : Fin 3) : u ≠ u + Pi.single i (1 : ℤ) + Pi.single j 1 := by
  intro h
  have h1 : (Pi.single i (1 : ℤ) : Site) + Pi.single j 1 = 0 := by
    have h2 : u + ((Pi.single i (1 : ℤ) : Site) + Pi.single j 1) = u + 0 := by rw [add_zero, ← add_assoc]; exact h.symm
    exact add_left_cancel h2
  have h3 := congrFun h1 i
  rw [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at h3
  by_cases hij : i = j
  · rw [hij, Pi.single_eq_same] at h3
    omega
  · rw [Pi.single_eq_of_ne hij] at h3
    omega

theorem adjacent_cases {u v : Site} (h : Adjacent u v) :
    (∃ i : Fin 3, v = u + Pi.single i 1) ∨ ∃ i : Fin 3, u = v + Pi.single i 1 := by
  obtain ⟨i, hi, hj⟩ := adjacent_zero_cases (adjacent_sub_zero h)
  rcases (abs_eq (zero_le_one' ℤ)).mp hi with h1 | h1
  · refine Or.inl ⟨i, ?_⟩
    funext j
    by_cases hji : j = i
    · rw [hji, Pi.add_apply, Pi.single_eq_same]
      rw [Pi.sub_apply] at h1
      omega
    · have h2 := hj j hji
      rw [Pi.add_apply, Pi.single_eq_of_ne hji]
      rw [Pi.sub_apply] at h2
      omega
  · refine Or.inr ⟨i, ?_⟩
    funext j
    by_cases hji : j = i
    · rw [hji, Pi.add_apply, Pi.single_eq_same]
      rw [Pi.sub_apply] at h1
      omega
    · have h2 := hj j hji
      rw [Pi.add_apply, Pi.single_eq_of_ne hji]
      rw [Pi.sub_apply] at h2
      omega

theorem tiltWeight_step (K r : ℝ) (u : Site) (i : Fin 3) :
    tiltWeight K r u (u + Pi.single i 1) = ballWeight K (scaled r u) := by
  rw [tiltWeight, stepWeight_step, stepWeight_zero K r (fun j => step_not_back u i j), add_zero]

theorem tiltWeight_symm (K r : ℝ) (u v : Site) : tiltWeight K r u v = tiltWeight K r v u := add_comm _ _

theorem tiltWeight_mem (K r : ℝ) (u v : Site) (h : Adjacent u v) : 0 ≤ tiltWeight K r u v ∧ tiltWeight K r u v ≤ 1 := by
  rcases adjacent_cases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [tiltWeight_step]
    exact ⟨ballWeight_nonneg _ _, ballWeight_le_one _ _⟩
  · rw [tiltWeight_symm, tiltWeight_step]
    exact ⟨ballWeight_nonneg _ _, ballWeight_le_one _ _⟩

theorem tiltWeight_zero (K r : ℝ) {u v : Site} (h : ¬Adjacent u v) : tiltWeight K r u v = 0 := by
  have h1 : ∀ i : Fin 3, v ≠ u + Pi.single i 1 := fun i h0 => h (by rw [h0]; exact adjacent_step u i)
  have h2 : ∀ i : Fin 3, u ≠ v + Pi.single i 1 := fun i h0 => h ((adjacent_comm _ _).mp (by
    rw [h0]; exact adjacent_step v i))
  rw [tiltWeight, stepWeight_zero K r h1, stepWeight_zero K r h2, add_zero]

/-- The lowered couplings lie between `β_c - S / V(r)` and `β_c`. -/
theorem isCoupling_tilted {K r s S : ℝ} (hV : 0 < bondUnit D r) (hs : 0 ≤ s) (hS : s ≤ S) :
    IsCoupling (criticalCoupling - S / bondUnit D r) criticalCoupling (tilted D K r s) where
  symm u v := by rw [tilted, tilted, coupling_comm, tiltWeight_symm]
  zero u v h := by rw [tilted, tiltWeight_zero K r h, coupling, if_neg h, mul_zero, mul_zero, sub_zero]
  mem u v h := by
    obtain ⟨h1, h2⟩ := tiltWeight_mem K r u v h
    have hi : 0 ≤ (bondUnit D r)⁻¹ := by positivity
    rw [tilted, coupling, if_pos h]
    have h3 : s * ((bondUnit D r)⁻¹ * tiltWeight K r u v) ≤ S / bondUnit D r := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hS (mul_le_of_le_one_right hi h2) (mul_nonneg hi h1) (hs.trans hS)
    have h4 : 0 ≤ s * ((bondUnit D r)⁻¹ * tiltWeight K r u v) := mul_nonneg hs (mul_nonneg hi h1)
    constructor <;> linarith

theorem tilted_zero (K r : ℝ) : tilted D K r 0 = coupling criticalCoupling := by
  funext u v
  rw [tilted, zero_mul, sub_zero]

/-! ### The energy of the weight -/

/-- A cube that contains all bonds of positive weight. -/
noncomputable def tiltCube (K r : ℝ) : Finset Site := cube (⌈2 * K * r⌉₊ + 1)

theorem weight_mem_box {K r : ℝ} (hK : 0 < K) (hr : 0 < r) {u : Site} (h : ballWeight K (scaled r u) ≠ 0) :
    u ∈ smearBox (2 * K) r := by
  refine mem_smearBox hr ?_
  by_contra hlt
  exact h (ballWeight_zero hK (not_le.mp hlt).le)

theorem smearBox_subset_tiltCube (K r : ℝ) : smearBox (2 * K) r ⊆ tiltCube K r := cube_mono (Nat.le_succ _)

theorem step_mem_tiltCube {K r : ℝ} {u : Site} (h : u ∈ smearBox (2 * K) r) (i : Fin 3) :
    u + Pi.single i 1 ∈ tiltCube K r := by
  refine mem_cube.mpr fun j => ?_
  have h1 := mem_cube.mp h j
  have h2 : |(Pi.single i 1 : Site) j| ≤ 1 := by
    by_cases hij : j = i
    · rw [hij, Pi.single_eq_same, abs_one]
    · rw [Pi.single_eq_of_ne hij, abs_zero]
      exact zero_le_one
  have h3 : |(u + (Pi.single i 1 : Site)) j| ≤ |u j| + |(Pi.single i 1 : Site) j| := abs_add_le _ _
  push_cast
  linarith

theorem tiltWeight_outside {K r : ℝ} (hK : 0 < K) (hr : 0 < r) (u v : Site)
    (h : ¬(u ∈ tiltCube K r ∧ v ∈ tiltCube K r)) : tiltWeight K r u v = 0 := by
  by_cases hadj : Adjacent u v
  · by_contra hne
    refine h ?_
    rcases adjacent_cases hadj with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [tiltWeight_step] at hne
      have h1 := weight_mem_box hK hr hne
      exact ⟨smearBox_subset_tiltCube K r h1, step_mem_tiltCube h1 i⟩
    · rw [tiltWeight_symm, tiltWeight_step] at hne
      have h1 := weight_mem_box hK hr hne
      exact ⟨step_mem_tiltCube h1 i, smearBox_subset_tiltCube K r h1⟩
  · exact tiltWeight_zero K r hadj

/-- The energy of the weight is the weighted sum of the bonds of the box. -/
theorem pairEnergy_tilt {K r : ℝ} (hK : 0 < K) (hr : 0 < r) (σ : Site → Bool) :
    pairEnergy (tiltCube K r) (tiltWeight K r) σ
      = ∑ e ∈ bondBox (2 * K) r, ballWeight K (scaled r e.1) * bondSpin e.1 (bondEnd e) σ := by
  have h1 : ∑ u ∈ tiltCube K r, ∑ v ∈ tiltCube K r, stepWeight K r u v * bondSpin u v σ
      = ∑ e ∈ bondBox (2 * K) r, ballWeight K (scaled r e.1) * bondSpin e.1 (bondEnd e) σ := by
    rw [bondBox, Finset.sum_product]
    rw [← Finset.sum_subset (smearBox_subset_tiltCube K r) fun u _ hu => ?_]
    · refine Finset.sum_congr rfl fun u hu => ?_
      simp only [stepWeight, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (u + Pi.single i 1)]
      · rw [if_pos rfl]
        rfl
      · intro v _ hv
        rw [if_neg hv, zero_mul]
      · exact fun h => absurd (step_mem_tiltCube hu i) h
    · have h2 : ballWeight K (scaled r u) = 0 := by
        by_contra hne
        exact hu (weight_mem_box hK hr hne)
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [stepWeight]
      simp only [h2, ite_self, Finset.sum_const_zero, zero_mul]
  have h2 : ∑ u ∈ tiltCube K r, ∑ v ∈ tiltCube K r, stepWeight K r v u * bondSpin u v σ
      = ∑ u ∈ tiltCube K r, ∑ v ∈ tiltCube K r, stepWeight K r u v * bondSpin u v σ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => congrArg (_ * ·) (mul_comm _ _)
  rw [pairEnergy]
  simp only [tiltWeight, add_mul, Finset.sum_add_distrib]
  rw [h2, h1]
  ring

/-! ### Derivatives -/

/-- The derivative of a mean in the parameter `s`. -/
theorem hasDerivWithinAt_tilted {K r S : ℝ} (hK : 0 < K) (hr : 0 < r) (hV : 0 < bondUnit D r) (hS : 0 < S)
    (hSV : S / bondUnit D r ≤ criticalCoupling) {F : (Site → Bool) → ℝ} (hF : IsLocal F) {s : ℝ} (hs : s ∈ Icc 0 S) :
    HasDerivWithinAt (fun s : ℝ => couplingMean (tilted D K r s) F)
      (∑ e ∈ bondBox (2 * K) r, -((bondUnit D r)⁻¹ * ballWeight K (scaled r e.1))
        * ((couplingMean (tilted D K r s) fun σ => F σ * bondSpin e.1 (bondEnd e) σ)
          - couplingMean (tilted D K r s) F * couplingMean (tilted D K r s) (bondSpin e.1 (bondEnd e))))
      (Icc 0 S) s := by
  set w : Site → Site → ℝ := fun u v => S * (bondUnit D r)⁻¹ * tiltWeight K r u v with hw
  have hfun : ∀ θ : ℝ, (fun u v => coupling criticalCoupling u v - θ * w u v) = tilted D K r (θ * S) := fun θ => by
    funext u v
    rw [tilted, hw]
    ring
  have hJ : ∀ θ ∈ Icc (0 : ℝ) 1, IsCoupling 0 criticalCoupling fun u v => coupling criticalCoupling u v - θ * w u v := by
    intro θ hθ
    rw [hfun]
    exact (isCoupling_tilted hV (mul_nonneg hθ.1 hS.le) (mul_le_of_le_one_left hS.le hθ.2)).mono (by linarith) le_rfl
  have hθ : s / S ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 hS.le, (div_le_one hS).mpr hs.2⟩
  have h1 := hasDerivWithinAt_couplingMean (Λ := tiltCube K r) (w := w) (fun u v h => by
    rw [hw]
    change S * (bondUnit D r)⁻¹ * tiltWeight K r u v = 0
    rw [tiltWeight_outside hK hr u v h, mul_zero]) hJ hF hθ
  simp only [hfun] at h1
  rw [div_mul_cancel₀ s hS.ne'] at h1
  have h2 : HasDerivWithinAt (fun x : ℝ => x / S) (1 / S) (Icc 0 S) s := (hasDerivWithinAt_id s _).div_const S
  have hmaps : MapsTo (fun x : ℝ => x / S) (Icc 0 S) (Icc 0 1) := fun x hx =>
    ⟨div_nonneg hx.1 hS.le, (div_le_one hS).mpr hx.2⟩
  have h3 := h1.scomp s h2 hmaps
  have hBl : ∀ e : Site × Fin 3, IsLocal (bondSpin e.1 (bondEnd e)) := fun e => isLocal_bondSpin _ _
  have hE : pairEnergy (tiltCube K r) w = fun σ => ∑ e ∈ bondBox (2 * K) r,
      (S * (bondUnit D r)⁻¹ * ballWeight K (scaled r e.1)) * bondSpin e.1 (bondEnd e) σ := by
    funext σ
    rw [hw, pairEnergy_const_mul, pairEnergy_tilt hK hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  refine (h3.congr (fun x _ => ?_) ?_).congr_deriv ?_
  · simp only [Function.comp_apply]
    rw [div_mul_cancel₀ x hS.ne']
  · simp only [Function.comp_apply]
    rw [div_mul_cancel₀ s hS.ne']
  · set J := tilted D K r s with hJdef
    have e1 : couplingMean J (pairEnergy (tiltCube K r) w) = ∑ e ∈ bondBox (2 * K) r,
        (S * (bondUnit D r)⁻¹ * ballWeight K (scaled r e.1)) * couplingMean J (bondSpin e.1 (bondEnd e)) := by
      rw [hE, couplingMean_sum J _ (fun e σ => (S * (bondUnit D r)⁻¹ * ballWeight K (scaled r e.1)) * bondSpin e.1 (bondEnd e) σ)
        fun e _ => (hBl e).const_mul' _]
      exact Finset.sum_congr rfl fun e _ => couplingMean_const_mul _ _ _
    have e2 : (couplingMean J fun σ => F σ * pairEnergy (tiltCube K r) w σ) = ∑ e ∈ bondBox (2 * K) r,
        (S * (bondUnit D r)⁻¹ * ballWeight K (scaled r e.1)) * couplingMean J fun σ => F σ * bondSpin e.1 (bondEnd e) σ := by
      have h4 : (fun σ => F σ * pairEnergy (tiltCube K r) w σ) = fun σ => ∑ e ∈ bondBox (2 * K) r,
          (S * (bondUnit D r)⁻¹ * ballWeight K (scaled r e.1)) * (F σ * bondSpin e.1 (bondEnd e) σ) := by
        funext σ
        rw [hE, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by ring
      rw [h4, couplingMean_sum J _ (fun e σ => (S * (bondUnit D r)⁻¹ * ballWeight K (scaled r e.1))
        * (F σ * bondSpin e.1 (bondEnd e) σ)) fun e _ => (hF.mul' (hBl e)).const_mul' _]
      exact Finset.sum_congr rfl fun e _ => couplingMean_const_mul _ _ _
    rw [e1, e2, Finset.mul_sum, ← Finset.sum_sub_distrib, smul_eq_mul, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    field_simp

end IsingMag
