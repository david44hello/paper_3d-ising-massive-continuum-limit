-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.TiltCoupling

/-!
# The derivatives in the coupling of a ball are sums of cumulants
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E : ℝ} {k p : ℕ} {b c C : ℝ} {φ : CTest} {D : ℝ → ℝ}

/-- The derivative of a cumulant within a set, see `hasDerivAt_cumulantOf`. -/
theorem hasDerivWithinAt_cumulantOf {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {e : ι ↪ κ} {a : κ}
    (ha : ∀ i, e i ≠ a) {s : Finset ι} (hs : s.Nonempty) {Y : Type*} [Fintype Y]
    {m : ℝ → Finset ι → ℝ} {t : ℝ} {I : Set ℝ} {M : Y → Finset κ → ℝ} (hM : ∀ y B, M y (B.map e) = m t B)
    (hderiv : ∀ B, HasDerivWithinAt (fun t => m t B)
      (∑ y, (M y (insert a (B.map e)) - m t B * M y {a})) I t) :
    HasDerivWithinAt (fun t => cumulantOf (m t) s) (∑ y, cumulantOf (M y) (insert a (s.map e))) I t := by
  have hall : ∑ y, cumulantOf (M y) (insert a (s.map e))
      = ∑ π : Finpartition s, cumulantCoeff π.parts.card * ∑ B ∈ π.parts,
        (∏ B' ∈ π.parts.erase B, m t B') * ∑ y, (M y (insert a (B.map e)) - m t B * M y {a}) := by
    simp only [cumulantOf_insert ha hs, hM]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun B _ => (Finset.mul_sum _ _ _).symm
  rw [hall]
  refine HasDerivWithinAt.fun_sum fun π _ => ?_
  have h := (HasDerivWithinAt.fun_finsetProd (u := π.parts) fun B _ => hderiv B).const_mul
    (cumulantCoeff π.parts.card)
  simpa only [smul_eq_mul] using h

theorem isLocal_smearProd {r : ℝ} (hr : 0 < r) (f : Fin p → CTest) :
    IsLocal fun σ => ∏ i, smearAt r 0 (f i).1 σ :=
  isLocal_prod_family Finset.univ fun i => smearAt_eq_sum hr 0 (f i)

/-- The variables of the cumulant. -/
noncomputable def smearVariable (f : Fin p → CTest) (r : ℝ) (e : Fin k → Site × Fin 3) :
    Fin (k + 1) → (Site → Bool) → ℝ :=
  Fin.cons (fun σ => ∏ i, smearAt r 0 (f i).1 σ) fun j => bondSpin (e j).1 (bondEnd (e j))

theorem isLocal_smearVariable {r : ℝ} (hr : 0 < r) (f : Fin p → CTest) (e : Fin k → Site × Fin 3) (i : Fin (k + 1)) :
    IsLocal (smearVariable f r e i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact isLocal_smearProd hr f
  · exact isLocal_bondSpin _ _

theorem smearVariable_snoc (f : Fin p → CTest) (r : ℝ) (e : Fin k → Site × Fin 3) (a : Site × Fin 3) :
    smearVariable f r (Fin.snoc e a : Fin (k + 1) → Site × Fin 3)
      = Fin.snoc (smearVariable f r e) (bondSpin a.1 (bondEnd a)) := by
  rw [smearVariable, smearVariable, ← Fin.cons_snoc_eq_snoc_cons]
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]

/-- The derivative of the cumulant of smears and bonds. -/
theorem hasDerivWithinAt_smearCumulant {K r S : ℝ} (hK : 0 < K) (hr : 0 < r) (hV : 0 < bondUnit D r) (hS : 0 < S)
    (hSV : S / bondUnit D r ≤ criticalCoupling) (f : Fin p → CTest) (e : Fin k → Site × Fin 3) {s : ℝ}
    (hs : s ∈ Icc 0 S) :
    HasDerivWithinAt (fun s : ℝ => smearCumulant (tilted D K r s) f r e)
      (∑ a ∈ bondBox (2 * K) r, -((bondUnit D r)⁻¹ * ballWeight K (scaled r a.1))
        * smearCumulant (tilted D K r s) f r (Fin.snoc e a : Fin (k + 1) → Site × Fin 3)) (Icc 0 S) s := by
  classical
  set X := smearVariable f r e with hX
  have hXl : ∀ i, IsLocal (X i) := isLocal_smearVariable hr f e
  let q : Site × Fin 3 → ℝ := fun a => -((bondUnit D r)⁻¹ * ballWeight K (scaled r a.1))
  let B₁ : Site × Fin 3 → (Site → Bool) → ℝ := fun a => bondSpin a.1 (bondEnd a)
  let m : ℝ → Finset (Fin (k + 1)) → ℝ := fun t B => couplingMean (tilted D K r t) fun σ => ∏ i ∈ B, X i σ
  let X' : Site × Fin 3 → Fin (k + 2) → (Site → Bool) → ℝ := fun a => Fin.snoc X (B₁ a)
  let q' : Site × Fin 3 → Fin (k + 2) → ℝ := fun a => Fin.snoc (fun _ => 1) (q a)
  let M' : Site × Fin 3 → Finset (Fin (k + 2)) → ℝ := fun a C => couplingMean (tilted D K r s) fun σ => ∏ i ∈ C, X' a i σ
  let M : ↥(bondBox (2 * K) r) → Finset (Fin (k + 2)) → ℝ := fun y C => (∏ i ∈ C, q' y i) * M' y C
  have hlast : ∀ B : Finset (Fin (k + 1)), Fin.last (k + 1) ∉ B.map Fin.castSuccEmb := fun B h => by
    obtain ⟨i, -, hi⟩ := Finset.mem_map.mp h
    exact (Fin.castSucc_lt_last i).ne hi
  have hX'c : ∀ a i σ, X' a (Fin.castSucc i) σ = X i σ := fun a i σ => by simp only [X', Fin.snoc_castSucc]
  have hX'l : ∀ a σ, X' a (Fin.last (k + 1)) σ = B₁ a σ := fun a σ => by simp only [X', Fin.snoc_last]
  have hq'c : ∀ a i, q' a (Fin.castSucc i) = 1 := fun a i => by simp only [q', Fin.snoc_castSucc]
  have hq'l : ∀ a, q' a (Fin.last (k + 1)) = q a := fun a => by simp only [q', Fin.snoc_last]
  have hprodq : ∀ a (B : Finset (Fin (k + 1))), ∏ i ∈ B.map Fin.castSuccEmb, q' a i = 1 := fun a B => by
    rw [Finset.prod_map]
    exact Finset.prod_eq_one fun i _ => hq'c a i
  have hprodX : ∀ a (B : Finset (Fin (k + 1))) σ, ∏ i ∈ B.map Fin.castSuccEmb, X' a i σ = ∏ i ∈ B, X i σ := fun a B σ => by
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ => hX'c a i σ
  have h1 := hasDerivWithinAt_cumulantOf (e := Fin.castSuccEmb) (a := Fin.last (k + 1)) (m := m) (M := M) (t := s)
    (I := Icc 0 S) (fun i => (Fin.castSucc_lt_last i).ne) (Finset.univ_nonempty (α := Fin (k + 1)))
    (fun y B => by
      change (∏ i ∈ B.map Fin.castSuccEmb, q' y i) * M' y (B.map Fin.castSuccEmb) = m s B
      rw [hprodq, one_mul]
      exact congrArg _ (funext fun σ => hprodX y B σ))
    (fun B => by
      have h2 := hasDerivWithinAt_tilted hK hr hV hS hSV (isLocal_prod_family B hXl) hs
      refine h2.congr_deriv ?_
      rw [← Finset.sum_coe_sort (bondBox (2 * K) r)]
      refine Finset.sum_congr rfl fun y _ => ?_
      have e1 : M y (insert (Fin.last (k + 1)) (B.map Fin.castSuccEmb))
          = q y * couplingMean (tilted D K r s) fun σ => (∏ i ∈ B, X i σ) * B₁ y σ := by
        change (∏ i ∈ _, q' y i) * M' y _ = _
        rw [Finset.prod_insert (hlast B), hprodq, mul_one, hq'l]
        refine congrArg _ (congrArg _ (funext fun σ => ?_))
        beta_reduce
        rw [Finset.prod_insert (hlast B), hprodX, hX'l, mul_comm]
      have e2 : M y {Fin.last (k + 1)} = q y * couplingMean (tilted D K r s) (B₁ y) := by
        change (∏ i ∈ _, q' y i) * M' y _ = _
        rw [Finset.prod_singleton, hq'l]
        refine congrArg _ (congrArg _ (funext fun σ => ?_))
        beta_reduce
        rw [Finset.prod_singleton, hX'l]
      rw [e1, e2]
      change q y * (_ - _) = _ - m s B * (q y * _)
      rw [mul_sub]
      congr 1
      exact mul_left_comm _ _ _)
  have huniv : insert (Fin.last (k + 1)) ((Finset.univ : Finset (Fin (k + 1))).map Fin.castSuccEmb) = Finset.univ := by
    ext i
    refine ⟨fun _ => Finset.mem_univ _, fun _ => ?_⟩
    refine Fin.lastCases (Finset.mem_insert_self _ _) (fun j => ?_) i
    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  rw [huniv] at h1
  refine h1.congr_deriv ?_
  rw [← Finset.sum_coe_sort (bondBox (2 * K) r)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e3 : cumulantOf (M y) Finset.univ = (∏ i, q' y i) * cumulantOf (M' y) Finset.univ :=
    cumulantOf_scale (M' y) (q' y) Finset.univ
  rw [e3, Fin.prod_univ_castSucc, hq'l, Finset.prod_eq_one fun i _ => hq'c y i, one_mul]
  refine congrArg _ ?_
  change _ = jointCumulant _ (smearVariable f r (Fin.snoc e (y : Site × Fin 3) : Fin (k + 1) → Site × Fin 3))
  rw [smearVariable_snoc, jointCumulant_eq_cumulantOf]
  rfl

theorem sum_tuples_snoc {α : Type*} [DecidableEq α] (S : Finset α) (F : (Fin (k + 1) → α) → ℝ) :
    ∑ e ∈ tuples (k + 1) S, F e = ∑ e ∈ tuples k S, ∑ a ∈ S, F (Fin.snoc e a : Fin (k + 1) → α) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun e _ => ((fun j => e (Fin.castSucc j)), e (Fin.last k)))
    (fun x _ => (Fin.snoc x.1 x.2 : Fin (k + 1) → α)) ?_ ?_ ?_ ?_ ?_
  · intro e he
    have h := Fintype.mem_piFinset.mp he
    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => h _, h _⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
    refine Fintype.mem_piFinset.mpr fun j => ?_
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.snoc_last]
      exact h2
    · rw [Fin.snoc_castSucc]
      exact Fintype.mem_piFinset.mp h1 i
  · intro e _
    exact Fin.snoc_init_self e
  · intro x _
    refine Prod.ext (funext fun j => ?_) ?_
    · exact Fin.snoc_castSucc (α := fun _ => α) x.2 x.1 j
    · exact Fin.snoc_last (α := fun _ => α) x.2 x.1
  · intro e _
    exact congrArg F (Fin.snoc_init_self e).symm

theorem weightProd_snoc (K r : ℝ) (e : Fin k → Site × Fin 3) (a : Site × Fin 3) :
    weightProd K (bondPoints r (Fin.snoc e a : Fin (k + 1) → Site × Fin 3))
      = weightProd K (bondPoints r e) * ballWeight K (scaled r a.1) := by
  rw [weightProd, Fin.prod_univ_castSucc, weightProd]
  simp only [bondPoints, Fin.snoc_castSucc, Fin.snoc_last]

/-- **The derivative of a sum of cumulants is the next sum, with the other sign.** -/
theorem hasDerivWithinAt_bondSum {K r S : ℝ} (hK : 0 < K) (hr : 0 < r) (hV : 0 < bondUnit D r) (hS : 0 < S)
    (hSV : S / bondUnit D r ≤ criticalCoupling) (f : Fin p → CTest) (k : ℕ) {s : ℝ} (hs : s ∈ Icc 0 S) :
    HasDerivWithinAt (fun s : ℝ => (-1) ^ k * bondSum (tilted D K r s) D K f k r)
      ((-1) ^ (k + 1) * bondSum (tilted D K r s) D K f (k + 1) r) (Icc 0 S) s := by
  have h1 : HasDerivWithinAt (fun s : ℝ => ∑ e ∈ tuples k (bondBox (2 * K) r),
      weightProd K (bondPoints r e) * smearCumulant (tilted D K r s) f r e) _ (Icc 0 S) s :=
    HasDerivWithinAt.fun_sum fun e _ => (hasDerivWithinAt_smearCumulant hK hr hV hS hSV f e hs).const_mul _
  have h2 := (h1.const_mul ((bondUnit D r)⁻¹ ^ k)).const_mul ((-1 : ℝ) ^ k)
  refine h2.congr_deriv ?_
  rw [bondSum, sum_tuples_snoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [weightProd_snoc, pow_succ, pow_succ]
  ring

theorem tilt_cumulantOf_singleton {ι : Type*} [DecidableEq ι] (m : Finset ι → ℝ) (i : ι) :
    cumulantOf m {i} = m {i} := by
  have hatom : IsAtom ({i} : Finset ι) := Finset.isAtom_singleton i
  let _ := hatom.uniqueFinpartition (P := Finpartition.indiscrete hatom.1)
  rw [cumulantOf, Fintype.sum_unique]
  have hparts : (default : Finpartition ({i} : Finset ι)).parts = {{i}} := by
    have h : (default : Finpartition ({i} : Finset ι)) = Finpartition.indiscrete hatom.1 := Subsingleton.elim _ _
    rw [h]
    rfl
  rw [hparts, Finset.card_singleton, Finset.prod_singleton, cumulantCoeff]
  simp

/-- The sum without bonds is the mean. -/
theorem bondSum_zero (J : Site → Site → ℝ) (K r : ℝ) (f : Fin p → CTest) :
    bondSum J D K f 0 r = couplingMean J fun σ => ∏ i, smearAt r 0 (f i).1 σ := by
  have h1 : tuples 0 (bondBox (2 * K) r) = {Fin.elim0} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Fintype.mem_piFinset.mpr fun j => j.elim0, fun e _ => ?_⟩
    exact funext fun j => j.elim0
  rw [bondSum, h1, Finset.sum_singleton, pow_zero, one_mul, weightProd, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
    smearCumulant, jointCumulant_eq_cumulantOf]
  have h2 : (Finset.univ : Finset (Fin 1)) = {0} := rfl
  rw [h2, tilt_cumulantOf_singleton]
  simp only [Finset.prod_singleton, Fin.cons_zero]
  rfl

end IsingMag
