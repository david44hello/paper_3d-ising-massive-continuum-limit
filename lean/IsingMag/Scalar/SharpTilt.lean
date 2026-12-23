-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.TiltDerivative

/-!
# The derivatives in a coupling that is lowered in a ball

The coupling is `β_c - t` on the bonds with both ends in the ball of radius `K r`.  The `k`-th derivative of the mean of
a local function at `t = 0` is, up to the sign `(-1)^k`, the sum of its joint cumulants with `k` bonds of the ball
(`iteratedDerivWithin_ballCoupling`).
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {k : ℕ} {K r : ℝ}

open scoped Classical in
/-- The weight one on the pairs of neighbours in the ball. -/
noncomputable def ballPair (K r : ℝ) (u v : Site) : ℝ :=
  if Adjacent u v ∧ ‖scaled r u‖ ≤ K ∧ ‖scaled r v‖ ≤ K then 1 else 0

open scoped Classical in
/-- The bonds with both ends in the ball, as a finite set. -/
noncomputable def sharpBonds (K r : ℝ) : Finset (Site × Fin 3) := (bondBox K r).filter fun e => e ∈ ballEdges K r

theorem mem_sharpBonds (hr : 0 < r) {e : Site × Fin 3} : e ∈ sharpBonds K r ↔ e ∈ ballEdges K r := by
  classical
  rw [sharpBonds, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h => Finset.mem_product.mpr ⟨mem_smearBox hr h.1, Finset.mem_univ _⟩

theorem ballCoupling_eq (K r t : ℝ) : ballCoupling K r t = fun u v => coupling criticalCoupling u v - t * ballPair K r u v := by
  classical
  funext u v
  rw [ballCoupling, ballPair]
  split_ifs <;> simp

theorem isCoupling_ballCoupling {t : ℝ} (ht : t ∈ Icc 0 criticalCoupling) :
    IsCoupling 0 criticalCoupling (ballCoupling K r t) := by
  classical
  rw [ballCoupling_eq]
  refine ⟨fun u v => ?_, fun u v h => ?_, fun u v h => ?_⟩
  · have h1 : ballPair K r u v = ballPair K r v u := by
      rw [ballPair, ballPair]
      exact if_congr ⟨fun h => ⟨(adjacent_comm _ _).mp h.1, h.2.2, h.2.1⟩, fun h => ⟨(adjacent_comm _ _).mp h.1, h.2.2, h.2.1⟩⟩
        rfl rfl
    rw [coupling_comm, h1]
  · rw [ballPair, if_neg fun h1 => h h1.1, coupling, if_neg h, mul_zero, sub_zero]
  · rw [coupling, if_pos h, ballPair]
    split_ifs
    · constructor <;> linarith [ht.1, ht.2]
    · constructor <;> linarith [criticalCoupling_nonneg]

theorem ballPair_outside (hr : 0 < r) (u v : Site) (h : ¬(u ∈ smearBox K r ∧ v ∈ smearBox K r)) : ballPair K r u v = 0 := by
  classical
  exact if_neg fun h1 => h ⟨mem_smearBox hr h1.2.1, mem_smearBox hr h1.2.2⟩

/-- The energy of the weight is the sum of the bonds of the ball. -/
theorem pairEnergy_ballPair (hr : 0 < r) (σ : Site → Bool) : pairEnergy (smearBox K r) (ballPair K r) σ
    = ∑ e ∈ sharpBonds K r, bondSpin e.1 (bondEnd e) σ := by
  classical
  let st : Site → Site → ℝ := fun u v => ∑ i : Fin 3, if v = u + Pi.single i 1 then ballPair K r u v else 0
  have hst : ∀ u v, ballPair K r u v = st u v + st v u := by
    intro u v
    have hsymm : ballPair K r v u = ballPair K r u v := by
      rw [ballPair, ballPair]
      exact if_congr ⟨fun h => ⟨(adjacent_comm _ _).mp h.1, h.2.2, h.2.1⟩, fun h => ⟨(adjacent_comm _ _).mp h.1, h.2.2, h.2.1⟩⟩
        rfl rfl
    have hstep : ∀ (u : Site) (i : Fin 3), st u (u + Pi.single i 1) = ballPair K r u (u + Pi.single i 1) := by
      intro u i
      simp only [st]
      rw [Finset.sum_eq_single i]
      · rw [if_pos rfl]
      · intro j _ hj
        exact if_neg fun h => hj (step_injective h).symm
      · exact fun h => absurd (Finset.mem_univ i) h
    have hzero : ∀ u v : Site, (∀ i : Fin 3, v ≠ u + Pi.single i 1) → st u v = 0 := fun u v h =>
      Finset.sum_eq_zero fun i _ => if_neg (h i)
    by_cases h : Adjacent u v
    · rcases adjacent_cases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [hstep, hzero _ _ (fun j => step_not_back u i j), add_zero]
      · rw [hstep, hzero _ _ (fun j => step_not_back v i j), zero_add, hsymm]
    · have h0 : ballPair K r u v = 0 := if_neg fun h1 => h h1.1
      rw [h0, hzero u v fun i h1 => h (by rw [h1]; exact adjacent_step u i),
        hzero v u fun i h1 => h ((adjacent_comm _ _).mp (by rw [h1]; exact adjacent_step v i)), add_zero]
  have h1 : ∑ u ∈ smearBox K r, ∑ v ∈ smearBox K r, st u v * bondSpin u v σ
      = ∑ e ∈ sharpBonds K r, bondSpin e.1 (bondEnd e) σ := by
    rw [sharpBonds, Finset.sum_filter, bondBox, Finset.sum_product]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [st, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ballPair K r u (u + Pi.single i 1) = if ((u, i) : Site × Fin 3) ∈ ballEdges K r then 1 else 0 :=
      if_congr ⟨fun h => h.2, fun h => ⟨adjacent_step u i, h⟩⟩ rfl rfl
    by_cases hv : u + Pi.single i 1 ∈ smearBox K r
    · rw [Finset.sum_eq_single_of_mem _ hv]
      · rw [if_pos rfl, h2]
        split_ifs
        · rw [one_mul]
          rfl
        · rw [zero_mul]
      · intro v _ hne
        rw [if_neg hne, zero_mul]
    · rw [Finset.sum_eq_zero fun v hv' => by
        rw [if_neg, zero_mul]
        rintro rfl
        exact hv hv']
      rw [if_neg]
      exact fun h3 => hv (mem_smearBox hr h3.2)
  have h2 : ∑ u ∈ smearBox K r, ∑ v ∈ smearBox K r, st v u * bondSpin u v σ
      = ∑ u ∈ smearBox K r, ∑ v ∈ smearBox K r, st u v * bondSpin u v σ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => congrArg (_ * ·) (mul_comm _ _)
  rw [pairEnergy]
  simp only [hst, add_mul, Finset.sum_add_distrib]
  rw [h2, h1]
  ring

/-- The derivative of a mean. -/
theorem hasDerivWithinAt_ballMean (hr : 0 < r) (hβ : 0 < criticalCoupling) {F : (Site → Bool) → ℝ} (hF : IsLocal F) {t : ℝ}
    (ht : t ∈ Icc 0 criticalCoupling) :
    HasDerivWithinAt (fun t : ℝ => couplingMean (ballCoupling K r t) F)
      (∑ e ∈ sharpBonds K r, -((couplingMean (ballCoupling K r t) fun σ => F σ * bondSpin e.1 (bondEnd e) σ)
          - couplingMean (ballCoupling K r t) F * couplingMean (ballCoupling K r t) (bondSpin e.1 (bondEnd e))))
      (Icc 0 criticalCoupling) t := by
  set S := criticalCoupling with hS
  set w : Site → Site → ℝ := fun u v => S * ballPair K r u v with hw
  have hfun : ∀ θ : ℝ, (fun u v => coupling S u v - θ * w u v) = ballCoupling K r (θ * S) := fun θ => by
    rw [ballCoupling_eq]
    funext u v
    rw [hw]
    ring
  have hJ : ∀ θ ∈ Icc (0 : ℝ) 1, IsCoupling 0 criticalCoupling fun u v => coupling S u v - θ * w u v := by
    intro θ hθ
    rw [hfun]
    exact isCoupling_ballCoupling ⟨mul_nonneg hθ.1 hβ.le, mul_le_of_le_one_left hβ.le hθ.2⟩
  have hθ : t / S ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hβ.le, (div_le_one hβ).mpr ht.2⟩
  have h1 := hasDerivWithinAt_couplingMean (Λ := smearBox K r) (w := w) (fun u v h => by
    change S * ballPair K r u v = 0
    rw [ballPair_outside hr u v h, mul_zero]) hJ hF hθ
  simp only [hfun] at h1
  rw [div_mul_cancel₀ t hβ.ne'] at h1
  have h2 : HasDerivWithinAt (fun x : ℝ => x / S) (1 / S) (Icc 0 S) t := (hasDerivWithinAt_id t _).div_const S
  have hmaps : MapsTo (fun x : ℝ => x / S) (Icc 0 S) (Icc 0 1) := fun x hx =>
    ⟨div_nonneg hx.1 hβ.le, (div_le_one hβ).mpr hx.2⟩
  have h3 := h1.scomp t h2 hmaps
  have hBl : ∀ e : Site × Fin 3, IsLocal (bondSpin e.1 (bondEnd e)) := fun e => isLocal_bondSpin _ _
  have hE : pairEnergy (smearBox K r) w = fun σ => ∑ e ∈ sharpBonds K r, S * bondSpin e.1 (bondEnd e) σ := by
    funext σ
    rw [hw, pairEnergy_const_mul, pairEnergy_ballPair hr, Finset.mul_sum]
  refine (h3.congr (fun x _ => ?_) ?_).congr_deriv ?_
  · simp only [Function.comp_apply]
    rw [div_mul_cancel₀ x hβ.ne']
  · simp only [Function.comp_apply]
    rw [div_mul_cancel₀ t hβ.ne']
  · set J := ballCoupling K r t with hJdef
    have e1 : couplingMean J (pairEnergy (smearBox K r) w)
        = ∑ e ∈ sharpBonds K r, S * couplingMean J (bondSpin e.1 (bondEnd e)) := by
      rw [hE, couplingMean_sum J _ (fun e σ => S * bondSpin e.1 (bondEnd e) σ) fun e _ => (hBl e).const_mul' _]
      exact Finset.sum_congr rfl fun e _ => couplingMean_const_mul _ _ _
    have e2 : (couplingMean J fun σ => F σ * pairEnergy (smearBox K r) w σ)
        = ∑ e ∈ sharpBonds K r, S * couplingMean J fun σ => F σ * bondSpin e.1 (bondEnd e) σ := by
      have h4 : (fun σ => F σ * pairEnergy (smearBox K r) w σ)
          = fun σ => ∑ e ∈ sharpBonds K r, S * (F σ * bondSpin e.1 (bondEnd e) σ) := by
        funext σ
        rw [hE, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by ring
      rw [h4, couplingMean_sum J _ (fun e σ => S * (F σ * bondSpin e.1 (bondEnd e) σ))
        fun e _ => (hF.mul' (hBl e)).const_mul' _]
      exact Finset.sum_congr rfl fun e _ => couplingMean_const_mul _ _ _
    rw [e1, e2, Finset.mul_sum, ← Finset.sum_sub_distrib, smul_eq_mul, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    field_simp

/-- The joint cumulant of `G` and the bonds `e`. -/
noncomputable def edgeCumulant (J : Site → Site → ℝ) (G : (Site → Bool) → ℝ) (e : Fin k → Site × Fin 3) : ℝ :=
  jointCumulant (couplingState J : Measure (Site → Bool))
    (Fin.cons G fun j => bondSpin (e j).1 (bondEnd (e j)) : Fin (k + 1) → (Site → Bool) → ℝ)

/-- The derivative of a cumulant. -/
theorem hasDerivWithinAt_edgeCumulant (hr : 0 < r) (hβ : 0 < criticalCoupling) {G : (Site → Bool) → ℝ} (hG : IsLocal G)
    (e : Fin k → Site × Fin 3) {t : ℝ} (ht : t ∈ Icc 0 criticalCoupling) :
    HasDerivWithinAt (fun t : ℝ => edgeCumulant (ballCoupling K r t) G e)
      (∑ a ∈ sharpBonds K r, -edgeCumulant (ballCoupling K r t) G (Fin.snoc e a : Fin (k + 1) → Site × Fin 3))
      (Icc 0 criticalCoupling) t := by
  classical
  set X : Fin (k + 1) → (Site → Bool) → ℝ := Fin.cons G fun j => bondSpin (e j).1 (bondEnd (e j)) with hX
  have hXl : ∀ i, IsLocal (X i) := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hG
    · exact isLocal_bondSpin _ _
  let B₁ : Site × Fin 3 → (Site → Bool) → ℝ := fun a => bondSpin a.1 (bondEnd a)
  let m : ℝ → Finset (Fin (k + 1)) → ℝ := fun t B => couplingMean (ballCoupling K r t) fun σ => ∏ i ∈ B, X i σ
  let X' : Site × Fin 3 → Fin (k + 2) → (Site → Bool) → ℝ := fun a => Fin.snoc X (B₁ a)
  let q' : Fin (k + 2) → ℝ := Fin.snoc (fun _ => 1) (-1)
  let M' : Site × Fin 3 → Finset (Fin (k + 2)) → ℝ := fun a C => couplingMean (ballCoupling K r t) fun σ => ∏ i ∈ C, X' a i σ
  let M : ↥(sharpBonds K r) → Finset (Fin (k + 2)) → ℝ := fun y C => (∏ i ∈ C, q' i) * M' y C
  have hlast : ∀ B : Finset (Fin (k + 1)), Fin.last (k + 1) ∉ B.map Fin.castSuccEmb := fun B h => by
    obtain ⟨i, -, hi⟩ := Finset.mem_map.mp h
    exact (Fin.castSucc_lt_last i).ne hi
  have hX'c : ∀ a i σ, X' a (Fin.castSucc i) σ = X i σ := fun a i σ => by simp only [X', Fin.snoc_castSucc]
  have hX'l : ∀ a σ, X' a (Fin.last (k + 1)) σ = B₁ a σ := fun a σ => by simp only [X', Fin.snoc_last]
  have hq'c : ∀ i, q' (Fin.castSucc i) = 1 := fun i => by simp only [q', Fin.snoc_castSucc]
  have hq'l : q' (Fin.last (k + 1)) = -1 := by simp only [q', Fin.snoc_last]
  have hprodq : ∀ B : Finset (Fin (k + 1)), ∏ i ∈ B.map Fin.castSuccEmb, q' i = 1 := fun B => by
    rw [Finset.prod_map]
    exact Finset.prod_eq_one fun i _ => hq'c i
  have hprodX : ∀ a (B : Finset (Fin (k + 1))) σ, ∏ i ∈ B.map Fin.castSuccEmb, X' a i σ = ∏ i ∈ B, X i σ := fun a B σ => by
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ => hX'c a i σ
  have h1 := hasDerivWithinAt_cumulantOf (e := Fin.castSuccEmb) (a := Fin.last (k + 1)) (m := m) (M := M) (t := t)
    (I := Icc 0 criticalCoupling) (fun i => (Fin.castSucc_lt_last i).ne) (Finset.univ_nonempty (α := Fin (k + 1)))
    (fun y B => by
      change (∏ i ∈ B.map Fin.castSuccEmb, q' i) * M' y (B.map Fin.castSuccEmb) = m t B
      rw [hprodq, one_mul]
      exact congrArg _ (funext fun σ => hprodX y B σ))
    (fun B => by
      have h2 := hasDerivWithinAt_ballMean (K := K) hr hβ (isLocal_prod_family B hXl) ht
      refine h2.congr_deriv ?_
      rw [← Finset.sum_coe_sort (sharpBonds K r)]
      refine Finset.sum_congr rfl fun y _ => ?_
      have e1 : M y (insert (Fin.last (k + 1)) (B.map Fin.castSuccEmb))
          = -1 * couplingMean (ballCoupling K r t) fun σ => (∏ i ∈ B, X i σ) * B₁ y σ := by
        change (∏ i ∈ _, q' i) * M' y _ = _
        rw [Finset.prod_insert (hlast B), hprodq, mul_one, hq'l]
        refine congrArg _ (congrArg _ (funext fun σ => ?_))
        beta_reduce
        rw [Finset.prod_insert (hlast B), hprodX, hX'l, mul_comm]
      have e2 : M y {Fin.last (k + 1)} = -1 * couplingMean (ballCoupling K r t) (B₁ y) := by
        change (∏ i ∈ _, q' i) * M' y _ = _
        rw [Finset.prod_singleton, hq'l]
        refine congrArg _ (congrArg _ (funext fun σ => ?_))
        beta_reduce
        rw [Finset.prod_singleton, hX'l]
      rw [e1, e2]
      change -(_ - _) = _ - m t B * (-1 * _)
      ring)
  have huniv : insert (Fin.last (k + 1)) ((Finset.univ : Finset (Fin (k + 1))).map Fin.castSuccEmb) = Finset.univ := by
    ext i
    refine ⟨fun _ => Finset.mem_univ _, fun _ => ?_⟩
    refine Fin.lastCases (Finset.mem_insert_self _ _) (fun j => ?_) i
    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  rw [huniv] at h1
  refine h1.congr_deriv ?_
  rw [← Finset.sum_coe_sort (sharpBonds K r)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e3 : cumulantOf (M y) Finset.univ = (∏ i, q' i) * cumulantOf (M' y) Finset.univ := cumulantOf_scale (M' y) q' Finset.univ
  rw [e3, Fin.prod_univ_castSucc, hq'l, Finset.prod_eq_one fun i _ => hq'c i, one_mul, neg_one_mul]
  refine congrArg _ ?_
  have e4 : (Fin.cons G fun j => bondSpin ((Fin.snoc e (y : Site × Fin 3) : Fin (k + 1) → Site × Fin 3) j).1
      (bondEnd ((Fin.snoc e (y : Site × Fin 3) : Fin (k + 1) → Site × Fin 3) j)) : Fin (k + 2) → (Site → Bool) → ℝ)
      = X' y := by
    simp only [X', hX]
    rw [← Fin.cons_snoc_eq_snoc_cons]
    congr 1
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]
      rfl
    · simp only [Fin.snoc_castSucc]
  rw [edgeCumulant, e4, jointCumulant_eq_cumulantOf]
  rfl

/-- The sum of the cumulants with `k` bonds of the ball. -/
noncomputable def ballBondSum (K r : ℝ) (G : (Site → Bool) → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ e ∈ tuples k (sharpBonds K r), edgeCumulant (ballCoupling K r t) G e

theorem hasDerivWithinAt_ballBondSum (hr : 0 < r) (hβ : 0 < criticalCoupling) {G : (Site → Bool) → ℝ} (hG : IsLocal G) (k : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 criticalCoupling) :
    HasDerivWithinAt (ballBondSum K r G k) (-ballBondSum K r G (k + 1) t) (Icc 0 criticalCoupling) t := by
  have h1 := HasDerivWithinAt.fun_sum (u := tuples k (sharpBonds K r)) fun e _ =>
    hasDerivWithinAt_edgeCumulant (K := K) hr hβ hG e ht
  refine h1.congr_deriv ?_
  rw [ballBondSum, sum_tuples_snoc, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_neg_distrib _

theorem ballBondSum_zero (G : (Site → Bool) → ℝ) (t : ℝ) : ballBondSum K r G 0 t = couplingMean (ballCoupling K r t) G := by
  have h1 : tuples 0 (sharpBonds K r) = {Fin.elim0} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Fintype.mem_piFinset.mpr fun j => j.elim0, fun e _ => ?_⟩
    exact funext fun j => j.elim0
  rw [ballBondSum, h1, Finset.sum_singleton, edgeCumulant, jointCumulant_eq_cumulantOf]
  have h2 : (Finset.univ : Finset (Fin 1)) = {0} := rfl
  rw [h2, tilt_cumulantOf_singleton]
  simp only [Finset.prod_singleton, Fin.cons_zero]
  rfl

/-- The derivatives of a mean in the lowered coupling, on the whole interval. -/
theorem iteratedDerivWithin_ballCoupling_Icc (hr : 0 < r) (hβ : 0 < criticalCoupling) {G : (Site → Bool) → ℝ}
    (hG : IsLocal G) (k : ℕ) : ∀ t ∈ Icc 0 criticalCoupling,
      iteratedDerivWithin k (fun t => couplingMean (ballCoupling K r t) G) (Icc 0 criticalCoupling) t
        = (-1) ^ k * ballBondSum K r G k t := by
  induction k with
  | zero =>
    intro t _
    rw [iteratedDerivWithin_zero, pow_zero, one_mul, ballBondSum_zero]
  | succ k ih =>
    intro t ht
    rw [iteratedDerivWithin_succ]
    have h2 := ((hasDerivWithinAt_ballBondSum (K := K) hr hβ hG k ht).const_mul ((-1) ^ k)).congr ih (ih t ht)
    rw [h2.derivWithin (uniqueDiffOn_Icc hβ t ht), pow_succ]
    ring

theorem Ici_eventuallyEq_Icc (hβ : 0 < criticalCoupling) : (Ici (0 : ℝ)) =ᶠ[𝓝 0] Icc 0 criticalCoupling := by
  filter_upwards [eventually_lt_nhds hβ] with x hx
  exact propext ⟨fun h => ⟨h, hx.le⟩, fun h => h.1⟩

/-- **The derivatives of a mean in the lowered coupling.** -/
theorem iteratedDerivWithin_ballCoupling (hr : 0 < r) (hβ : 0 < criticalCoupling) {G : (Site → Bool) → ℝ} (hG : IsLocal G)
    (k : ℕ) : iteratedDerivWithin k (fun t => couplingMean (ballCoupling K r t) G) (Ici 0) 0 = (-1) ^ k * ballBondSum K r G k 0 := by
  rw [← iteratedDerivWithin_ballCoupling_Icc hr hβ hG k 0 ⟨le_rfl, hβ.le⟩, iteratedDerivWithin, iteratedDerivWithin,
    iteratedFDerivWithin_congr_set (Ici_eventuallyEq_Icc hβ) k]

/-- The mean is `k` times continuously differentiable from the right at the critical coupling. -/
theorem contDiffWithinAt_ballCoupling (hr : 0 < r) (hβ : 0 < criticalCoupling) {G : (Site → Bool) → ℝ} (hG : IsLocal G)
    (k : ℕ) : ContDiffWithinAt ℝ k (fun t => couplingMean (ballCoupling K r t) G) (Ici 0) 0 := by
  have h1 : ContDiffOn ℝ k (fun t => couplingMean (ballCoupling K r t) G) (Icc 0 criticalCoupling) := by
    refine contDiffOn_of_differentiableOn_deriv fun m _ t ht => ?_
    have h2 := ((hasDerivWithinAt_ballBondSum (K := K) hr hβ hG m ht).const_mul ((-1) ^ m)).congr
      (iteratedDerivWithin_ballCoupling_Icc hr hβ hG m) (iteratedDerivWithin_ballCoupling_Icc hr hβ hG m t ht)
    exact h2.differentiableWithinAt
  exact (h1 0 ⟨le_rfl, hβ.le⟩).congr_set (Ici_eventuallyEq_Icc hβ).symm

end IsingMag
