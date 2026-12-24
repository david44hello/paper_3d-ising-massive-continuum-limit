-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.PredictionCalculus
public import IsingMag.Thermal.PredictionDerivative
public import IsingMag.Lattice.Pressure

/-!
# The prediction of a bond stays comparable to the critical one

* `exists_three_bodies`: the response of the prediction of a bond to a second bond.
* `exists_path_bound`: two couplings that differ little have comparable predictions.
* `exists_predNorm_comparable`: as long as `t W(r)` is small, all predictions at the radius `r` are
  comparable to `d_r`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {Δ E δ₀ t₁ C₁ : ℝ} {R₁ : ℕ} {J : Site → Site → ℝ}

/-- An even function near `x` against the prediction of a bond at `x` from a rim. -/
theorem ResponseBounds.abs_mean_mul_predict_le (h : ResponseBounds E δ₀ t₁ R₁ C₁) {t : ℝ} {R : ℕ}
    (ht : Admissible δ₀ t₁ R₁ t R) (hJ : IsCoupling (criticalCoupling - t) criticalCoupling J)
    {x x' : Site} (hx : Adjacent x x') {u r : ℝ} (hu : 4 ≤ u) (hur : u ≤ r) (hr : C₁ * r ≤ R)
    {F : (Site → Bool) → ℝ} (hF : IsLocal F) (hd : DependsOn F {y | ‖scaled 1 (y - x)‖ ≤ u})
    (he : ∀ σ, (F fun y => !σ y) = F σ) :
    |couplingMean J fun σ => F σ * predict J (eRim x r) (centred J (bondSpin x x')) σ|
      ≤ C₁ * (predNorm J x x' r / predNorm J x x' u) * couplingNorm J F * predNorm J x x' r := by
  have hJ0 := h.isCoupling ht hJ
  set X := predict J (eRim x r) (centred J (bondSpin x x')) with hX
  have hXl : IsLocal X := isLocal_predict _ _ _
  have hXm : couplingMean J X = 0 :=
    (couplingMean_predict hJ0 _ (isLocal_centred_bondSpin J x x')).trans
      (couplingMean_centred J (isLocal_bondSpin x x'))
  have hXn : couplingNorm J X = predNorm J x x' r := by rw [predNorm, max_eq_left (hu.trans hur)]
  have heq : (couplingMean J fun σ => F σ * X σ) = couplingMean J fun σ => centred J F σ * X σ := by
    have h1 : (fun σ => F σ * X σ) = fun σ => centred J F σ * X σ + couplingMean J F * X σ :=
      funext fun σ => by rw [centred]; ring
    rw [h1, couplingMean_add J ((isLocal_centred J hF).mul' hXl) (hXl.const_mul' _),
      couplingMean_const_mul, hXm, mul_zero, add_zero]
  have h1 := h.pair t R ht J hJ x x' hx u r hu hur hr (centred J F) X
    (isCentredEven_centred J hF hd he) hXl
    (dependsOn_mono_set (fun y hy => (mem_eRim.mp (Finset.mem_coe.mp hy)).1) (dependsOn_predict _ _ _))
  rw [heq, ← hXn]
  rw [← hXn] at h1
  refine h1.trans ?_
  have h2 : 0 ≤ C₁ * (couplingNorm J X / predNorm J x x' u) :=
    mul_nonneg (by linarith [h.one_le]) (div_nonneg (couplingNorm_nonneg _ _) (predNorm_nonneg _ _ _ _))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (couplingNorm_centred_le J hF) h2)
    (couplingNorm_nonneg _ _)

theorem ResponseBounds.three_first (hE : BondLower E) (h : ResponseBounds E δ₀ t₁ R₁ C₁) {t : ℝ} {R : ℕ}
    (ht : Admissible δ₀ t₁ R₁ t R) (hJ : IsCoupling (criticalCoupling - t) criticalCoupling J)
    {x x' z z' : Site} (hx : Adjacent x x') (hz : Adjacent z z') {r : ℝ} (hr : 64 ≤ r)
    (hrR : C₁ * r ≤ R) (hzr : ‖scaled 1 (z - x)‖ ≤ r / 4) :
    |couplingMean J fun σ => predict J (eRim x r) (centred J (bondSpin x x')) σ ^ 2
        * centred J (bondSpin z z') σ|
      ≤ 8 * C₁ ^ 2 * (predNorm J x x' r ^ 2 * predNorm J z z' (max ‖scaled 1 (z - x)‖ 4)) := by
  have hJ0 := h.isCoupling ht hJ
  have hC := h.one_le
  set X := predict J (eRim x r) (centred J (bondSpin x x')) with hX
  set c := centred J (bondSpin z z') with hc
  set c' := predict J (eRim z (r / 8)) c with hc'
  set D := predNorm J x x' r with hD
  have hD0 : 0 ≤ D := predNorm_nonneg _ _ _ _
  have hXl : IsLocal X := isLocal_predict _ _ _
  have hcl : IsLocal c := isLocal_centred_bondSpin _ _ _
  have hcl' : IsLocal c' := isLocal_predict _ _ _
  have hXn : couplingNorm J X = D := by rw [hD, predNorm, max_eq_left (by linarith)]
  have hXs : ∀ σ, |X σ| ≤ C₁ * D := fun σ =>
    h.bond_exterior t R ht J hJ x x' hx r (by linarith) hrR _ (fun y hy => (mem_eRim.mp hy).1) σ
  have hXd : DependsOn X ((eBall z (r / 8) : Set Site)ᶜ) := by
    refine dependsOn_mono_set (fun y hy hy' => ?_) (dependsOn_predict J (eRim x r) _)
    have h1 := (mem_eRim.mp (Finset.mem_coe.mp hy)).1
    have h2 := mem_eBall.mp (Finset.mem_coe.mp hy')
    have h3 := norm_scaled_sub_le x y z
    linarith
  have h1 : (couplingMean J fun σ => c σ * X σ ^ 2) = couplingMean J fun σ => c' σ * X σ ^ 2 :=
    couplingMean_mul_eq hJ0 (encloses_eRim z (by linarith)) (dependsOn_bond_ball hz (by linarith) _)
      (isLocal_sq hXl) fun σ τ hs => by
        change X σ ^ 2 = X τ ^ 2
        rw [hXd hs]
  have h2 : (couplingMean J fun σ => X σ ^ 2 * c σ) = couplingMean J fun σ => (X σ * c' σ) * X σ := by
    have h3 : (fun σ => X σ ^ 2 * c σ) = fun σ => c σ * X σ ^ 2 := funext fun σ => mul_comm _ _
    have h4 : (fun σ => (X σ * c' σ) * X σ) = fun σ => c' σ * X σ ^ 2 := funext fun σ => by ring
    rw [h3, h1, h4]
  have h5 : couplingNorm J c' ≤ C₁ * 2 ^ 3 * predNorm J z z' (max ‖scaled 1 (z - x)‖ 4) := by
    have h6 : couplingNorm J c' = predNorm J z z' (r / 8) := by
      rw [predNorm, max_eq_left (by linarith)]
    have hle : max ‖scaled 1 (z - x)‖ 4 ≤ r / 4 := max_le hzr (by linarith)
    rw [h6]
    refine h.predNorm_le hE ht hJ hz (by linarith) (le_max_right _ _) ?_ (by norm_num) (by linarith)
    exact (mul_le_mul_of_nonneg_left (hle.trans (by linarith)) (by linarith)).trans hrR
  rw [h2]
  calc |couplingMean J fun σ => (X σ * c' σ) * X σ|
      ≤ couplingNorm J (fun σ => X σ * c' σ) * couplingNorm J X :=
        abs_couplingMean_mul_le J (hXl.mul' hcl') hXl
    _ ≤ (C₁ * D * couplingNorm J c') * D := by
        rw [hXn]
        exact mul_le_mul_of_nonneg_right (couplingNorm_mul_le hXl hcl' (by positivity) hXs) hD0
    _ ≤ (C₁ * D * (C₁ * 2 ^ 3 * predNorm J z z' (max ‖scaled 1 (z - x)‖ 4))) * D := by gcongr
    _ = _ := by ring

theorem ResponseBounds.three_far (hE : BondLower E) (h : ResponseBounds E δ₀ t₁ R₁ C₁) {t : ℝ} {R : ℕ}
    (ht : Admissible δ₀ t₁ R₁ t R) (hJ : IsCoupling (criticalCoupling - t) criticalCoupling J)
    {x x' z z' : Site} (hx : Adjacent x x') (hz : Adjacent z z') {r : ℝ}
    (hrR : C₁ * r ≤ R) (hzr : ‖scaled 1 (z - x)‖ ≤ r / 4) (hz64 : 64 ≤ ‖scaled 1 (z - x)‖) :
    |couplingMean J fun σ => predict J (eRim x r) (centred J (bondSpin x x')) σ
        * centred J (bondSpin x x') σ * centred J (bondSpin z z') σ|
      ≤ 32768 * C₁ ^ 4 * (predNorm J x x' r ^ 2 * predNorm J z z' ‖scaled 1 (z - x)‖) := by
  have hJ0 := h.isCoupling ht hJ
  have hC := h.one_le
  set u := ‖scaled 1 (z - x)‖ with hu
  set X := predict J (eRim x r) (centred J (bondSpin x x')) with hX
  set b := centred J (bondSpin x x') with hb
  set c := centred J (bondSpin z z') with hc
  set b' := predict J (eRim x (u / 4)) b with hb'
  set c' := predict J (eRim z (u / 4)) c with hc'
  set D := predNorm J x x' r with hD
  have hD0 : 0 ≤ D := predNorm_nonneg _ _ _ _
  have hrad : ∀ s : ℝ, s ≤ r → C₁ * s ≤ R := fun s hs =>
    (mul_le_mul_of_nonneg_left hs (by linarith)).trans hrR
  have hXl : IsLocal X := isLocal_predict _ _ _
  have hbl : IsLocal b := isLocal_centred_bondSpin _ _ _
  have hcl : IsLocal c := isLocal_centred_bondSpin _ _ _
  have hbl' : IsLocal b' := isLocal_predict _ _ _
  have hcl' : IsLocal c' := isLocal_predict _ _ _
  have hzz : ‖scaled 1 (z - z')‖ = 1 := by
    rw [norm_scaled_sub_comm]; exact norm_scaled_sub_of_adjacent hz
  have hXx : DependsOn X ((eBall x (u / 4) : Set Site)ᶜ) := by
    refine dependsOn_mono_set (fun y hy hy' => ?_) (dependsOn_predict J (eRim x r) _)
    have h1 := (mem_eRim.mp (Finset.mem_coe.mp hy)).1
    have h2 := mem_eBall.mp (Finset.mem_coe.mp hy')
    linarith
  have hXz : DependsOn X ((eBall z (u / 4) : Set Site)ᶜ) := by
    refine dependsOn_mono_set (fun y hy hy' => ?_) (dependsOn_predict J (eRim x r) _)
    have h1 := (mem_eRim.mp (Finset.mem_coe.mp hy)).1
    have h2 := mem_eBall.mp (Finset.mem_coe.mp hy')
    have h3 := norm_scaled_sub_le x y z
    linarith
  have hcx : DependsOn c ((eBall x (u / 4) : Set Site)ᶜ) := by
    refine dependsOn_mono_set (fun y hy hy' => ?_) (dependsOn_centred_bondSpin J z z')
    have h2 := mem_eBall.mp (Finset.mem_coe.mp hy')
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy
    · linarith
    · rw [Finset.mem_singleton.mp hy] at h2
      have h3 := norm_scaled_sub_le x z z'
      linarith
  have hbz : DependsOn b' ((eBall z (u / 4) : Set Site)ᶜ) := by
    refine dependsOn_mono_set (fun y hy hy' => ?_) (dependsOn_predict J (eRim x (u / 4)) _)
    have h1 := (mem_eRim.mp (Finset.mem_coe.mp hy)).2
    have h2 := mem_eBall.mp (Finset.mem_coe.mp hy')
    have h3 := norm_scaled_sub_le x z y
    rw [norm_scaled_sub_comm y z] at h3
    linarith
  have h1 : (couplingMean J fun σ => b σ * (X σ * c σ)) = couplingMean J fun σ => b' σ * (X σ * c σ) :=
    couplingMean_mul_eq hJ0 (encloses_eRim x (by linarith)) (dependsOn_bond_ball hx (by linarith) _)
      (hXl.mul' hcl) (dependsOn_mul hXx hcx)
  have h2 : (couplingMean J fun σ => c σ * (b' σ * X σ)) = couplingMean J fun σ => c' σ * (b' σ * X σ) :=
    couplingMean_mul_eq hJ0 (encloses_eRim z (by linarith)) (dependsOn_bond_ball hz (by linarith) _)
      (hbl'.mul' hXl) (dependsOn_mul hbz hXz)
  have h3 : (couplingMean J fun σ => X σ * b σ * c σ)
      = couplingMean J fun σ => (b' σ * c' σ) * X σ := by
    have e1 : (fun σ => X σ * b σ * c σ) = fun σ => b σ * (X σ * c σ) := funext fun σ => by ring
    have e2 : (fun σ => b' σ * (X σ * c σ)) = fun σ => c σ * (b' σ * X σ) := funext fun σ => by ring
    have e3 : (fun σ => c' σ * (b' σ * X σ)) = fun σ => (b' σ * c' σ) * X σ := funext fun σ => by ring
    rw [e1, h1, e2, h2, e3]
  have hFd : DependsOn (fun σ => b' σ * c' σ) {y | ‖scaled 1 (y - x)‖ ≤ 2 * u} := by
    refine dependsOn_mul (dependsOn_mono_set (fun y hy => ?_) (dependsOn_predict J (eRim x (u / 4)) _))
      (dependsOn_mono_set (fun y hy => ?_) (dependsOn_predict J (eRim z (u / 4)) _))
    · have h4 := (mem_eRim.mp (Finset.mem_coe.mp hy)).2
      change ‖scaled 1 (y - x)‖ ≤ 2 * u
      linarith
    · have h4 := (mem_eRim.mp (Finset.mem_coe.mp hy)).2
      have h5 := norm_scaled_sub_le x y z
      change ‖scaled 1 (y - x)‖ ≤ 2 * u
      linarith
  have hFe : ∀ σ : Site → Bool, (b' fun y => !σ y) * (c' fun y => !σ y) = b' σ * c' σ := fun σ => by
    rw [hb', hc', predict_flip hJ0 _ hbl (centred_bond_flip J x x'),
      predict_flip hJ0 _ hcl (centred_bond_flip J z z')]
  have h4 := h.abs_mean_mul_predict_le ht hJ hx (u := 2 * u) (r := r) (by linarith) (by linarith) hrR
    (hbl'.mul' hcl') hFd hFe
  have hbs : ∀ σ, |b' σ| ≤ C₁ * predNorm J x x' (u / 4) := fun σ =>
    h.bond_exterior t R ht J hJ x x' hx (u / 4) (by linarith) (hrad _ (by linarith)) _
      (fun y hy => (mem_eRim.mp hy).1) σ
  have h5 : predNorm J x x' (u / 4) ≤ C₁ * 8 ^ 3 * predNorm J x x' (2 * u) :=
    h.predNorm_le hE ht hJ hx (by linarith) (by linarith) (hrad _ (by linarith)) (by norm_num) (by linarith)
  have h6 : predNorm J z z' (u / 4) ≤ C₁ * 4 ^ 3 * predNorm J z z' u :=
    h.predNorm_le hE ht hJ hz (by linarith) (by linarith) (hrad _ (by linarith)) (by norm_num) (by linarith)
  have h7 : couplingNorm J c' = predNorm J z z' (u / 4) := by rw [predNorm, max_eq_left (by linarith)]
  have hP := h.predNorm_pos ht hJ hx (hrad (2 * u) (by linarith))
  have hG := predNorm_nonneg J z z' u
  have h8 : couplingNorm J (fun σ => b' σ * c' σ)
      ≤ C₁ * (C₁ * 8 ^ 3 * predNorm J x x' (2 * u)) * (C₁ * 4 ^ 3 * predNorm J z z' u) := by
    refine (couplingNorm_mul_le hbl' hcl' (mul_nonneg (by linarith) (predNorm_nonneg _ _ _ _)) hbs).trans ?_
    rw [h7]
    gcongr
    exact predNorm_nonneg _ _ _ _
  rw [h3]
  refine h4.trans ?_
  calc C₁ * (D / predNorm J x x' (2 * u)) * couplingNorm J (fun σ => b' σ * c' σ) * D
      ≤ C₁ * (D / predNorm J x x' (2 * u))
        * (C₁ * (C₁ * 8 ^ 3 * predNorm J x x' (2 * u)) * (C₁ * 4 ^ 3 * predNorm J z z' u)) * D := by
        gcongr
    _ = _ := by field_simp; ring

theorem ResponseBounds.three_near (hE : BondLower E) (h : ResponseBounds E δ₀ t₁ R₁ C₁) {t : ℝ} {R : ℕ}
    (ht : Admissible δ₀ t₁ R₁ t R) (hJ : IsCoupling (criticalCoupling - t) criticalCoupling J)
    {x x' z z' : Site} (hx : Adjacent x x') (hz : Adjacent z z') {r : ℝ} (hr : 512 ≤ r)
    (hrR : C₁ * r ≤ R) (hz64 : ‖scaled 1 (z - x)‖ < 64) :
    |couplingMean J fun σ => predict J (eRim x r) (centred J (bondSpin x x')) σ
        * centred J (bondSpin x x') σ * centred J (bondSpin z z') σ|
      ≤ 80494592 * C₁ ^ 5
        * (predNorm J x x' r ^ 2 * predNorm J z z' (max ‖scaled 1 (z - x)‖ 4)) := by
  have hJ0 := h.isCoupling ht hJ
  have hC := h.one_le
  set u := ‖scaled 1 (z - x)‖ with hu
  set X := predict J (eRim x r) (centred J (bondSpin x x')) with hX
  set b := centred J (bondSpin x x') with hb
  set c := centred J (bondSpin z z') with hc
  set D := predNorm J x x' r with hD
  have hD0 : 0 ≤ D := predNorm_nonneg _ _ _ _
  have hrad : ∀ s : ℝ, s ≤ r → C₁ * s ≤ R := fun s hs =>
    (mul_le_mul_of_nonneg_left hs (by linarith)).trans hrR
  have hbl : IsLocal b := isLocal_centred_bondSpin _ _ _
  have hcl : IsLocal c := isLocal_centred_bondSpin _ _ _
  have hxx : ‖scaled 1 (x - x)‖ = 0 := by
    have : scaled 1 (x - x) = 0 := by ext i; simp [scaled]
    rw [this, norm_zero]
  have hFd : DependsOn (fun σ => b σ * c σ) {y | ‖scaled 1 (y - x)‖ ≤ 65} := by
    refine dependsOn_mul (dependsOn_mono_set (fun y hy => ?_) (dependsOn_centred_bondSpin J x x'))
      (dependsOn_mono_set (fun y hy => ?_) (dependsOn_centred_bondSpin J z z'))
    · change ‖scaled 1 (y - x)‖ ≤ 65
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy
      · rw [hxx]; norm_num
      · rw [Finset.mem_singleton.mp hy, norm_scaled_sub_of_adjacent hx]; norm_num
    · change ‖scaled 1 (y - x)‖ ≤ 65
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy
      · linarith
      · rw [Finset.mem_singleton.mp hy]
        have h1 := norm_scaled_sub_le x z' z
        rw [norm_scaled_sub_of_adjacent hz] at h1
        linarith
  have hFe : ∀ σ : Site → Bool, (b fun y => !σ y) * (c fun y => !σ y) = b σ * c σ := fun σ => by
    rw [hb, hc, centred_bond_flip, centred_bond_flip]
  have h4 := h.abs_mean_mul_predict_le ht hJ hx (u := 65) (r := r) (by norm_num) (by linarith) hrR
    (hbl.mul' hcl) hFd hFe
  have h3 : (couplingMean J fun σ => X σ * b σ * c σ) = couplingMean J fun σ => (b σ * c σ) * X σ :=
    congrArg _ (funext fun σ => by ring)
  have h5 : couplingNorm J (fun σ => b σ * c σ) ≤ 4 := by
    refine couplingNorm_le_const (hbl.mul' hcl) (by norm_num) fun σ => ?_
    rw [abs_mul]
    calc |b σ| * |c σ| ≤ 2 * 2 := mul_le_mul (abs_centred_bond_le J x x' σ) (abs_centred_bond_le J z z' σ)
          (abs_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  have h6 : 1 ≤ C₁ * (C₁ * 17 ^ 3 * predNorm J x x' 65) :=
    (h.base t R ht J hJ x x' hx).trans (mul_le_mul_of_nonneg_left
      (h.predNorm_le hE ht hJ hx le_rfl (by norm_num) (hrad _ (by linarith)) (by norm_num) (by norm_num))
      (by linarith))
  have h7 : 1 ≤ C₁ * (C₁ * 16 ^ 3 * predNorm J z z' (max u 4)) := by
    have hle : max u 4 ≤ 64 := max_le hz64.le (by norm_num)
    exact (h.base t R ht J hJ z z' hz).trans (mul_le_mul_of_nonneg_left
      (h.predNorm_le hE ht hJ hz le_rfl (le_max_right _ _) (hrad _ (by linarith)) (by norm_num)
        (by linarith)) (by linarith))
  have hP := h.predNorm_pos ht hJ hx (hrad 65 (by linarith))
  have h8 : D / predNorm J x x' 65 ≤ D * (C₁ ^ 2 * 17 ^ 3) := by
    rw [div_le_iff₀ hP]
    calc D = D * 1 := (mul_one D).symm
      _ ≤ D * (C₁ * (C₁ * 17 ^ 3 * predNorm J x x' 65)) := by gcongr
      _ = _ := by ring
  rw [h3]
  refine h4.trans ?_
  calc C₁ * (D / predNorm J x x' 65) * couplingNorm J (fun σ => b σ * c σ) * D
      ≤ C₁ * (D * (C₁ ^ 2 * 17 ^ 3)) * 4 * D := by
        gcongr
        exact couplingNorm_nonneg _ _
    _ = 19652 * C₁ ^ 3 * D ^ 2 * 1 := by ring
    _ ≤ 19652 * C₁ ^ 3 * D ^ 2 * (C₁ * (C₁ * 16 ^ 3 * predNorm J z z' (max u 4))) := by gcongr
    _ = _ := by ring

/-- The response of the squared prediction of the bond `{x, x'}` to a second bond `{z, z'}` that is not
close to the rim. -/
theorem exists_three_bodies (h : ResponseBounds E δ₀ t₁ R₁ C₁) (hE : BondLower E) :
    ∃ C r₂ : ℝ, 1 ≤ C ∧ C₁ ≤ C ∧ 8 ≤ r₂ ∧ ∀ (t : ℝ) (R : ℕ), Admissible δ₀ t₁ R₁ t R →
      ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J → ∀ x x' z z' : Site,
        Adjacent x x' → Adjacent z z' → ∀ r : ℝ, r₂ ≤ r → C * r ≤ R → ‖scaled 1 (z - x)‖ ≤ r / 4 →
          |couplingMean J fun σ => predict J (eRim x r) (centred J (bondSpin x x')) σ ^ 2
              * centred J (bondSpin z z') σ|
            + 2 * |couplingMean J fun σ => predict J (eRim x r) (centred J (bondSpin x x')) σ
              * centred J (bondSpin x x') σ * centred J (bondSpin z z') σ|
            ≤ C * (predNorm J x x' r ^ 2 * predNorm J z z' (max ‖scaled 1 (z - x)‖ 4)) := by
  have hC := h.one_le
  have h5 : C₁ ≤ C₁ ^ 5 := le_self_pow₀ hC (by norm_num)
  have h2 : C₁ ^ 2 ≤ C₁ ^ 5 := pow_le_pow_right₀ hC (by norm_num)
  have h4 : C₁ ^ 4 ≤ C₁ ^ 5 := pow_le_pow_right₀ hC (by norm_num)
  refine ⟨200000000 * C₁ ^ 5, 512, by linarith, by linarith, by norm_num,
    fun t R ht J hJ x x' z z' hx hz r hr hrR hzr => ?_⟩
  have hrR' : C₁ * r ≤ R := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hrR
    linarith
  have a1 := h.three_first hE ht hJ hx hz (by linarith) hrR' hzr
  set P := predNorm J x x' r ^ 2 * predNorm J z z' (max ‖scaled 1 (z - x)‖ 4) with hP
  have hP0 : 0 ≤ P := mul_nonneg (sq_nonneg _) (predNorm_nonneg _ _ _ _)
  have a2 : |couplingMean J fun σ => predict J (eRim x r) (centred J (bondSpin x x')) σ
        * centred J (bondSpin x x') σ * centred J (bondSpin z z') σ| ≤ 80494592 * C₁ ^ 5 * P := by
    rcases lt_or_ge ‖scaled 1 (z - x)‖ 64 with h64 | h64
    · exact h.three_near hE ht hJ hx hz hr hrR' h64
    · have a3 := h.three_far hE ht hJ hx hz hrR' hzr h64
      rw [hP, max_eq_left (by linarith)]
      refine a3.trans (mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg (sq_nonneg _) (predNorm_nonneg _ _ _ _)))
  have a4 : 8 * C₁ ^ 2 * P ≤ 8 * C₁ ^ 5 * P := by gcongr
  have a5 : 0 ≤ C₁ ^ 5 * P := by positivity
  nlinarith

end IsingMag
