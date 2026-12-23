-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.UnitGap
public import IsingMag.Thermal.UnitLinear
public import IsingMag.Thermal.UnitGriffiths
public import IsingMag.Thermal.PredictionCalculus
public import IsingMag.Thermal.RingUnit
public import IsingMag.Lattice.Moments

/-!
# The covariance of a bond with polynomials in smeared spins

* `spinSumOver T`: the sum of the spins in the finite set `T`.
* `unit_couplingMean_pow_le`: Wick domination for the even moments of `spinSumOver T`.
* `unit_abs_bond_prod_le`: the covariance of a bond with a product of `m` linear combinations of the spins in
  `T` is bounded by its covariance with the square of `spinSumOver T`.
* `exists_bond_smearPoly_le`: the same for an even polynomial in smeared spins.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The covariance of a pair with a list, for sites `x`, `y` and a list `ζ`. -/
theorem unit_gibbsCov_list {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (hsymm : ∀ u v, J u v = J v u)
    (x y : V) (ζ : ι → V) :
    0 ≤ gibbsCov J (fun σ => spin (σ x) * spin (σ y)) (spinList ζ Finset.univ) ∧
      gibbsCov J (fun σ => spin (σ x) * spin (σ y)) (spinList ζ Finset.univ)
        ≤ 2 ^ Fintype.card ι * ∑ a, ∑ b ∈ Finset.univ.erase a,
          gibbsMean J 0 (spinList ζ ((Finset.univ.erase a).erase b))
            * gibbsCov J (fun σ => spin (σ x) * spin (σ y))
              fun σ => spin (σ (ζ a)) * spin (σ (ζ b)) := by
  set z : Bool ⊕ ι → V := Sum.elim (fun b => if b then x else y) ζ with hz
  set e : ι ↪ Bool ⊕ ι := Function.Embedding.inr with he
  set p : Bool ⊕ ι := Sum.inl true with hp
  set q : Bool ⊕ ι := Sum.inl false with hq
  have hpq : p ≠ q := by simp [hp, hq]
  have hpA : ∀ A : Finset ι, p ∉ A.map e := fun A => by simp [hp, he]
  have hqA : ∀ A : Finset ι, q ∉ A.map e := fun A => by simp [hq, he]
  have hmap : ∀ A : Finset ι, spinList z (A.map e) = spinList ζ A := fun A => by
    funext σ
    rw [spinList, Finset.prod_map]
    rfl
  have h2 : spinList z {p, q} = fun σ => spin (σ x) * spin (σ y) := by
    funext σ
    rw [spinList, Finset.prod_pair hpq]
    simp [hz, hp, hq]
  have hins : ∀ A : Finset ι, spinList z (insert p (insert q (A.map e)))
      = fun σ => spin (σ x) * spin (σ y) * spinList ζ A σ := fun A => by
    funext σ
    rw [unit_spinList_insert_insert z hpq (hpA A) (hqA A), hmap]
    simp [hz, hp, hq]
  have hcov : ∀ A : Finset ι, gibbsMean J 0 (spinList z (insert p (insert q (A.map e))))
        - gibbsMean J 0 (spinList z {p, q}) * gibbsMean J 0 (spinList z (A.map e))
      = gibbsCov J (fun σ => spin (σ x) * spin (σ y)) (spinList ζ A) := fun A => by
    rw [hins, h2, hmap, gibbsCov]
  refine ⟨?_, ?_⟩
  · rw [← hcov]
    exact unit_cov_list_nonneg hJ z hpq (hpA _) (hqA _)
  · have h := unit_cov_list_le hJ hsymm z hpq (hpA Finset.univ) (hqA Finset.univ)
    rw [hcov, Finset.card_map, Finset.card_univ, Finset.sum_map] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.map_erase, Finset.sum_map]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
    have h3 : ({e a, e b} : Finset (Bool ⊕ ι)) = ({a, b} : Finset ι).map e := by
      rw [Finset.map_insert, Finset.map_singleton]
    have h4 : spinList ζ {a, b} = fun σ => spin (σ (ζ a)) * spin (σ (ζ b)) :=
      funext fun σ => Finset.prod_pair hab
    rw [← Finset.map_erase, hmap, h3, hcov, h4]

theorem unit_gibbsCov_sq_nonneg {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v)
    (hsymm : ∀ u v, J u v = J v u) (x y : V) {k : V → ℝ} (hk : ∀ v, 0 ≤ k v) :
    0 ≤ gibbsCov J (fun σ => spin (σ x) * spin (σ y)) fun σ => linearSpin k σ ^ 2 := by
  have h1 : (fun σ : V → Bool => linearSpin k σ ^ 2)
      = fun σ => ∑ ζ : Fin 2 → V, (∏ j, k (ζ j)) * spinList ζ Finset.univ σ := by
    funext σ
    rw [← unit_prod_linearSpin (fun _ => k) σ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h1, unit_gibbsCov_sum_mul]
  exact Finset.sum_nonneg fun ζ _ => mul_nonneg (Finset.prod_nonneg fun j _ => hk _)
    (unit_gibbsCov_list hJ hsymm x y ζ).1

theorem unit_gibbsCov_prod_le {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v)
    (hsymm : ∀ u v, J u v = J v u) (x y : V) {c : ι → V → ℝ} {k : V → ℝ} (hk : ∀ v, 0 ≤ k v)
    (hck : ∀ j v, |c j v| ≤ k v) :
    |gibbsCov J (fun σ => spin (σ x) * spin (σ y)) fun σ => ∏ j, linearSpin (c j) σ|
      ≤ 2 ^ Fintype.card ι * (Fintype.card ι : ℝ) ^ 2
        * (gibbsMean J 0 (fun σ => linearSpin k σ ^ (Fintype.card ι - 2))
          * gibbsCov J (fun σ => spin (σ x) * spin (σ y)) fun σ => linearSpin k σ ^ 2) :=
  unit_abs_cov_prod_le _ (fun ζ => (unit_gibbsCov_list hJ hsymm x y ζ).1)
    (fun ζ => (unit_gibbsCov_list hJ hsymm x y ζ).2) hck
    (mul_nonneg (unit_gibbsMean_pow_nonneg hJ hk _) (unit_gibbsCov_sq_nonneg hJ hsymm x y hk))

end Finite

/-! ### Sums of spins on the lattice -/

/-- The sum of the spins in `T`. -/
noncomputable def spinSumOver (T : Finset Site) (σ : Site → Bool) : ℝ := ∑ y ∈ T, spin (σ y)

variable {b : ℝ} {J : Site → Site → ℝ} {T : Finset Site} {ι : Type*} [Fintype ι]

theorem unit_isLocal_finsetSum {α : Type*} (s : Finset α) {F : α → (Site → Bool) → ℝ}
    (hF : ∀ i, IsLocal (F i)) : IsLocal fun σ => ∑ i ∈ s, F i σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLocal_const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i).add' ih

theorem unit_isLocal_sum_pow (T : Finset Site) (m : ℕ) : IsLocal fun σ => spinSumOver T σ ^ m :=
  isLocal_of_dependsOn (A := T) fun σ τ h => by
    have h1 : spinSumOver T σ = spinSumOver T τ :=
      Finset.sum_congr rfl fun y hy => by rw [h y (Finset.mem_coe.mpr hy)]
    change spinSumOver T σ ^ m = spinSumOver T τ ^ m
    rw [h1]

theorem unit_isLocal_prod_linear (T : Finset Site) (c : ι → Site → ℝ) :
    IsLocal fun σ : Site → Bool => ∏ j, ∑ y ∈ T, c j y * spin (σ y) :=
  isLocal_of_dependsOn (A := T) fun σ τ h =>
    Finset.prod_congr rfl fun j _ => Finset.sum_congr rfl fun y hy => by
      rw [h y (Finset.mem_coe.mpr hy)]

theorem unit_couplingMean_centred_mul (J : Site → Site → ℝ) {f g : (Site → Bool) → ℝ} (hf : IsLocal f)
    (hg : IsLocal g) :
    (couplingMean J fun σ => centred J f σ * g σ)
      = (couplingMean J fun σ => f σ * g σ) - couplingMean J f * couplingMean J g := by
  have h1 : (fun σ => centred J f σ * g σ) = fun σ => f σ * g σ - couplingMean J f * g σ :=
    funext fun σ => by rw [centred]; ring
  rw [h1, couplingMean_sub J (hf.mul' hg) (hg.const_mul' _), couplingMean_const_mul]

theorem unit_linearSpin_eq {Λ : Finset Site} (hT : T ⊆ Λ) (κ : ℝ) (σ : Λ → Bool) :
    linearSpin (fun v : Λ => if (v : Site) ∈ T then κ else 0) σ = κ * spinSumOver T (extend Λ σ) := by
  rw [linearSpin_eq_sum Λ T hT (fun y => if y ∈ T then κ else 0) (fun y hy => if_neg hy) σ, spinSumOver,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun y hy => by rw [if_pos hy]

theorem unit_eventually_cube (A : Finset Site) : ∀ᶠ n in atTop, A ⊆ cube n := by
  obtain ⟨N, hN⟩ := exists_cube_superset A
  exact eventually_atTop.mpr ⟨N, hN⟩

/-- **Wick domination** for the sum of the spins in a finite set. -/
theorem unit_couplingMean_pow_le (hJ : IsCoupling 0 b J) (T : Finset Site) (r : ℕ) :
    (couplingMean J fun σ => spinSumOver T σ ^ (2 * r))
      ≤ (2 * r).factorial * (couplingMean J fun σ => spinSumOver T σ ^ 2) ^ r := by
  refine le_of_tendsto_of_tendsto (tendsto_freeMean hJ (unit_isLocal_sum_pow T _))
    (((tendsto_freeMean hJ (unit_isLocal_sum_pow T 2)).pow r).const_mul _) ?_
  filter_upwards [unit_eventually_cube T] with n hn
  have h := unit_gibbsMean_pow_two_mul_le (J := fun u v : cube n => J u v)
    (fun u v => hJ.nonneg u v) (k := fun v : cube n => if (v : Site) ∈ T then 1 else 0)
    (fun v => by split_ifs <;> norm_num) r
  simp only [unit_linearSpin_eq hn, one_mul] at h
  exact h

theorem unit_couplingMean_pow_nonneg (hJ : IsCoupling 0 b J) (T : Finset Site) (m : ℕ) :
    0 ≤ couplingMean J fun σ => spinSumOver T σ ^ m := by
  refine ge_of_tendsto (tendsto_freeMean hJ (unit_isLocal_sum_pow T _)) ?_
  filter_upwards [unit_eventually_cube T] with n hn
  have h := unit_gibbsMean_pow_nonneg (J := fun u v : cube n => J u v)
    (fun u v => hJ.nonneg u v) (k := fun v : cube n => if (v : Site) ∈ T then 1 else 0)
    (fun v => by split_ifs <;> norm_num) m
  simp only [unit_linearSpin_eq hn, one_mul] at h
  exact h

theorem unit_sum_sq (T : Finset Site) (σ : Site → Bool) :
    spinSumOver T σ ^ 2 = ∑ y ∈ T, ∑ y' ∈ T, bondSpin y y' σ := by
  rw [sq, spinSumOver, Finset.sum_mul_sum]
  rfl

theorem unit_couplingMean_mul_sq (J : Site → Site → ℝ) {g : (Site → Bool) → ℝ} (hg : IsLocal g)
    (T : Finset Site) :
    (couplingMean J fun σ => g σ * spinSumOver T σ ^ 2)
      = ∑ y ∈ T, ∑ y' ∈ T, couplingMean J fun σ => g σ * bondSpin y y' σ := by
  simp only [unit_sum_sq, Finset.mul_sum]
  rw [couplingMean_sum J T _ fun y _ => unit_isLocal_finsetSum T fun y' => hg.mul' (isLocal_bondSpin y y')]
  exact Finset.sum_congr rfl fun y _ => couplingMean_sum J T _ fun y' _ =>
    hg.mul' (isLocal_bondSpin y y')

/-- The covariance of a bond with the square of a sum of spins is nonnegative. -/
theorem unit_bond_sq_nonneg (hJ : IsCoupling 0 b J) (x x' : Site) (T : Finset Site) :
    0 ≤ couplingMean J fun σ => centred J (bondSpin x x') σ * spinSumOver T σ ^ 2 := by
  rw [unit_couplingMean_mul_sq J (isLocal_centred_bondSpin J x x')]
  refine Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun y' _ => ?_
  rw [unit_couplingMean_centred_mul J (isLocal_bondSpin x x') (isLocal_bondSpin y y'), sub_nonneg]
  exact unit_couplingMean_pair_mul hJ x x' y y'

/-- The covariance of a bond with a product of `m` linear combinations of the spins in `T`. -/
theorem unit_abs_bond_prod_le [DecidableEq ι] (hJ : IsCoupling 0 b J) (x x' : Site) {c : ι → Site → ℝ}
    (hcT : ∀ j y, y ∉ T → c j y = 0) {κ : ℝ} (hκ : 0 ≤ κ) (hc : ∀ j y, |c j y| ≤ κ) :
    |couplingMean J fun σ => centred J (bondSpin x x') σ * ∏ j, ∑ y ∈ T, c j y * spin (σ y)|
      ≤ 2 ^ Fintype.card ι * (Fintype.card ι : ℝ) ^ 2
        * (κ ^ (Fintype.card ι - 2) * (couplingMean J fun σ => spinSumOver T σ ^ (Fintype.card ι - 2))
          * (κ ^ 2 * couplingMean J fun σ => centred J (bondSpin x x') σ * spinSumOver T σ ^ 2)) := by
  have hB := isLocal_bondSpin x x'
  have hP := unit_isLocal_prod_linear T c
  have hS := unit_isLocal_sum_pow T 2
  rw [unit_couplingMean_centred_mul J hB hP, unit_couplingMean_centred_mul J hB hS]
  refine le_of_tendsto_of_tendsto
    (((tendsto_freeMean hJ (hB.mul' hP)).sub
      ((tendsto_freeMean hJ hB).mul (tendsto_freeMean hJ hP))).abs)
    ((((tendsto_freeMean hJ (unit_isLocal_sum_pow T (Fintype.card ι - 2))).const_mul
      (κ ^ (Fintype.card ι - 2))).mul (((tendsto_freeMean hJ (hB.mul' hS)).sub
        ((tendsto_freeMean hJ hB).mul (tendsto_freeMean hJ hS))).const_mul (κ ^ 2))).const_mul _) ?_
  filter_upwards [unit_eventually_cube T, unit_eventually_cube {x, x'}] with n hn hx
  have hx1 : x ∈ cube n := hx (by simp)
  have hx2 : x' ∈ cube n := hx (by simp)
  have h := unit_gibbsCov_prod_le (J := fun u v : cube n => J u v) (fun u v => hJ.nonneg u v)
    (fun u v => hJ.symm u v) ⟨x, hx1⟩ ⟨x', hx2⟩ (c := fun j (v : cube n) => c j v)
    (k := fun v : cube n => if (v : Site) ∈ T then κ else 0)
    (fun v => by split_ifs <;> [exact hκ; exact le_rfl])
    (fun j v => by
      split_ifs with hv
      · exact hc j v
      · rw [hcT j v hv, abs_zero])
  have hbond : ∀ σ : cube n → Bool, bondSpin x x' (extend (cube n) σ)
      = spin (σ ⟨x, hx1⟩) * spin (σ ⟨x', hx2⟩) := fun σ => by
    rw [bondSpin, extend, extend, dif_pos hx1, dif_pos hx2]
  simp only [unit_linearSpin_eq hn, linearSpin_eq_sum (cube n) T hn (c _) (hcT _), mul_pow] at h
  have hm : ∀ m : ℕ, gibbsMean (fun u v : cube n => J u v) 0
        (fun σ => κ ^ m * spinSumOver T (extend (cube n) σ) ^ m)
      = κ ^ m * freeMean J (cube n) fun σ => spinSumOver T σ ^ m := fun m =>
    freeMean_const_mul J (cube n) (κ ^ m) fun σ => spinSumOver T σ ^ m
  have hc2 : gibbsCov (fun u v : cube n => J u v) (fun σ => spin (σ ⟨x, hx1⟩) * spin (σ ⟨x', hx2⟩))
        (fun σ => κ ^ 2 * spinSumOver T (extend (cube n) σ) ^ 2)
      = κ ^ 2 * ((freeMean J (cube n) fun σ => bondSpin x x' σ * spinSumOver T σ ^ 2)
        - freeMean J (cube n) (bondSpin x x') * freeMean J (cube n) fun σ => spinSumOver T σ ^ 2) := by
    rw [gibbsCov, hm 2]
    have h1 : (fun σ : cube n → Bool => spin (σ ⟨x, hx1⟩) * spin (σ ⟨x', hx2⟩)
          * (κ ^ 2 * spinSumOver T (extend (cube n) σ) ^ 2))
        = fun σ => (fun σ : Site → Bool => κ ^ 2 * (bondSpin x x' σ * spinSumOver T σ ^ 2))
          (extend (cube n) σ) := funext fun σ => by
      change _ = κ ^ 2 * (bondSpin x x' (extend (cube n) σ) * spinSumOver T (extend (cube n) σ) ^ 2)
      rw [hbond]; ring
    have h2 : (fun σ : cube n → Bool => spin (σ ⟨x, hx1⟩) * spin (σ ⟨x', hx2⟩))
        = fun σ => bondSpin x x' (extend (cube n) σ) := funext fun σ => (hbond σ).symm
    rw [h1, h2]
    have h3 := freeMean_const_mul J (cube n) (κ ^ 2) fun σ => bondSpin x x' σ * spinSumOver T σ ^ 2
    change freeMean J (cube n) (fun σ => κ ^ 2 * (bondSpin x x' σ * spinSumOver T σ ^ 2))
      - freeMean J (cube n) (bondSpin x x') * _ = _
    rw [h3]
    ring
  rw [hm, hc2] at h
  have hc1 : gibbsCov (fun u v : cube n => J u v) (fun σ => spin (σ ⟨x, hx1⟩) * spin (σ ⟨x', hx2⟩))
        (fun σ => ∏ j, ∑ y ∈ T, c j y * spin (extend (cube n) σ y))
      = (freeMean J (cube n) fun σ => bondSpin x x' σ * ∏ j, ∑ y ∈ T, c j y * spin (σ y))
        - freeMean J (cube n) (bondSpin x x')
          * freeMean J (cube n) fun σ => ∏ j, ∑ y ∈ T, c j y * spin (σ y) := by
    simp only [gibbsCov, ← hbond]
    rfl
  rw [hc1] at h
  exact h

/-! ### Even polynomials in smeared spins -/

/-- The covariance of a bond with an even polynomial in smeared spins at the scale `s` is bounded by its
covariance with the square of the sum of the spins, if this sum is of order one in the unit of the scale. -/
theorem exists_bond_smearPoly_le {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (f : Fin n → 𝓢(Space, ℝ)) {a : ℝ}
    (hsupp : ∀ i, tsupport (f i) ⊆ {x | Real.exp (-a) < ‖x‖ ∧ ‖x‖ < Real.exp a})
    (heven : ∀ m ∈ P.support, Even (m.sum fun _ k => k)) {M : ℝ} (hM : ∀ i x, |f i x| ≤ M)
    (hM0 : 0 ≤ M) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ (b : ℝ) (J : Site → Site → ℝ), IsCoupling 0 b J →
      ∀ (x x' z : Site) (s : ℝ), 0 < s → 0 < criticalScale s → ∀ T : Finset Site,
        ringSet a s z ⊆ (T : Set Site) →
          |couplingMean J fun σ => centred J (bondSpin x x') σ * smearPoly P f s z σ|
            ≤ C * (1 + (M / criticalScale s) ^ 2 * couplingMean J fun σ => spinSumOver T σ ^ 2) ^ d
              * ((M / criticalScale s) ^ 2
                * couplingMean J fun σ => centred J (bondSpin x x') σ * spinSumOver T σ ^ 2) := by
  classical
  set deg : (Fin n →₀ ℕ) → ℕ := fun m => ∑ i, m i with hdeg
  set d : ℕ := ∑ m ∈ P.support, deg m with hd
  set w : (Fin n →₀ ℕ) → ℝ := fun m => |P.coeff m| * (2 ^ deg m * (deg m : ℝ) ^ 2 * (deg m).factorial)
    with hw
  have hw0 : ∀ m, 0 ≤ w m := fun m => by simp only [hw]; positivity
  refine ⟨1 + ∑ m ∈ P.support, w m, d, by
    have := Finset.sum_nonneg fun m (_ : m ∈ P.support) => hw0 m
    linarith, ?_⟩
  intro b J hJ x x' z s hs hscale T hT
  set κ : ℝ := M / criticalScale s with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set v : ℝ := couplingMean J fun σ => spinSumOver T σ ^ 2 with hv
  have hv0 : 0 ≤ v := unit_couplingMean_pow_nonneg hJ T 2
  set S : ℝ := couplingMean J fun σ => centred J (bondSpin x x') σ * spinSumOver T σ ^ 2 with hS
  have hS0 : 0 ≤ S := unit_bond_sq_nonneg hJ x x' T
  set c : Fin n → Site → ℝ := fun i y => (criticalScale s)⁻¹ * f i (scaled s (y - z)) with hc
  have hcT : ∀ i y, y ∉ T → c i y = 0 := by
    intro i y hy
    have h1 : scaled s (y - z) ∉ tsupport (f i) := fun h2 => by
      have h3 := hsupp i h2
      rw [mem_setOf_eq, norm_scaled hs, lt_div_iff₀ hs, div_lt_iff₀ hs] at h3
      exact hy (Finset.mem_coe.mp (hT ⟨by linarith [h3.1], by linarith [h3.2]⟩))
    simp only [hc]
    rw [image_eq_zero_of_notMem_tsupport h1, mul_zero]
  have hcκ : ∀ i y, |c i y| ≤ κ := by
    intro i y
    simp only [hc]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hscale), hκ, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hM i _) (inv_pos.mpr hscale).le
  have hX : ∀ (i : Fin n) (σ : Site → Bool),
      (criticalScale s)⁻¹ * ∑' y : Site, f i (scaled s (y - z)) * spin (σ y)
        = ∑ y ∈ T, c i y * spin (σ y) := by
    intro i σ
    rw [← tsum_mul_left, tsum_eq_sum (s := T) fun y hy => ?_]
    · exact Finset.sum_congr rfl fun y _ => by simp only [hc]; ring
    · have h1 := hcT i y hy
      simp only [hc] at h1
      rw [← mul_assoc, h1, zero_mul]
  have hpoly : ∀ σ, smearPoly P f s z σ
      = ∑ m ∈ P.support, P.coeff m * ∏ j : Σ i, Fin (m i), ∑ y ∈ T, c j.1 y * spin (σ y) := by
    intro σ
    rw [smearPoly, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ => ?_
    change _ = ∏ _y : Fin (m i), ∑ y ∈ T, c i y * spin (σ y)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hX]
  have hB := isLocal_centred_bondSpin J x x'
  have e1 : (couplingMean J fun σ => centred J (bondSpin x x') σ * smearPoly P f s z σ)
      = ∑ m ∈ P.support, P.coeff m * couplingMean J fun σ => centred J (bondSpin x x') σ
        * ∏ j : Σ i, Fin (m i), ∑ y ∈ T, c j.1 y * spin (σ y) := by
    have e2 : (fun σ => centred J (bondSpin x x') σ * smearPoly P f s z σ)
        = fun σ => ∑ m ∈ P.support, P.coeff m * (centred J (bondSpin x x') σ
          * ∏ j : Σ i, Fin (m i), ∑ y ∈ T, c j.1 y * spin (σ y)) := funext fun σ => by
      rw [hpoly, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [e2, couplingMean_sum J _ _ fun m _ =>
      (hB.mul' (unit_isLocal_prod_linear T fun j : Σ i, Fin (m i) => c j.1)).const_mul' _]
    exact Finset.sum_congr rfl fun m _ => couplingMean_const_mul J _ _
  have hbase : 1 ≤ 1 + κ ^ 2 * v := by have : 0 ≤ κ ^ 2 * v := by positivity
                                       linarith
  have hterm : ∀ m ∈ P.support, |P.coeff m * couplingMean J fun σ => centred J (bondSpin x x') σ
        * ∏ j : Σ i, Fin (m i), ∑ y ∈ T, c j.1 y * spin (σ y)|
      ≤ w m * ((1 + κ ^ 2 * v) ^ d * (κ ^ 2 * S)) := by
    intro m hm
    have hcard : Fintype.card (Σ i, Fin (m i)) = deg m := by
      rw [Fintype.card_sigma]; simp only [Fintype.card_fin, hdeg]
    have hdeven : Even (deg m) := by
      have h1 := heven m hm
      rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h1
    have hdm : deg m ≤ d := Finset.single_le_sum (f := deg) (fun _ _ => Nat.zero_le _) hm
    rw [abs_mul, hw]
    simp only
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases Nat.eq_zero_or_pos (deg m) with h0 | h0
    · have h1 : (fun σ => centred J (bondSpin x x') σ
            * ∏ j : Σ i, Fin (m i), ∑ y ∈ T, c j.1 y * spin (σ y)) = centred J (bondSpin x x') := by
        have : IsEmpty (Σ i, Fin (m i)) := Fintype.card_eq_zero_iff.mp (hcard.trans h0)
        funext σ
        rw [Finset.prod_of_isEmpty, mul_one]
      rw [h1, couplingMean_centred J (isLocal_bondSpin x x'), abs_zero]
      positivity
    · obtain ⟨r, hr⟩ := hdeven
      have hr1 : 1 ≤ r := by omega
      have hr2 : deg m - 2 = 2 * (r - 1) := by omega
      have h1 := unit_abs_bond_prod_le (T := T) hJ x x' (c := fun j : Σ i, Fin (m i) => c j.1)
        (fun j y hy => hcT j.1 y hy) hκ0 fun j y => hcκ j.1 y
      rw [hcard] at h1
      refine h1.trans ?_
      have h2 : κ ^ (deg m - 2) * (couplingMean J fun σ => spinSumOver T σ ^ (deg m - 2))
          ≤ (deg m).factorial * (1 + κ ^ 2 * v) ^ d := by
        rw [hr2]
        have h3 := unit_couplingMean_pow_le hJ T (r - 1)
        have h4 : ((2 * (r - 1)).factorial : ℝ) ≤ ((deg m).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (by omega)
        calc κ ^ (2 * (r - 1)) * (couplingMean J fun σ => spinSumOver T σ ^ (2 * (r - 1)))
            ≤ κ ^ (2 * (r - 1)) * ((2 * (r - 1)).factorial * v ^ (r - 1)) := by gcongr
          _ = (2 * (r - 1)).factorial * (κ ^ 2 * v) ^ (r - 1) := by rw [pow_mul, mul_pow]; ring
          _ ≤ (deg m).factorial * (1 + κ ^ 2 * v) ^ (r - 1) := by gcongr; linarith
          _ ≤ (deg m).factorial * (1 + κ ^ 2 * v) ^ d :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase (by omega)) (Nat.cast_nonneg _)
      calc 2 ^ deg m * (deg m : ℝ) ^ 2 * (κ ^ (deg m - 2)
            * (couplingMean J fun σ => spinSumOver T σ ^ (deg m - 2)) * (κ ^ 2 * S))
          ≤ 2 ^ deg m * (deg m : ℝ) ^ 2 * ((deg m).factorial * (1 + κ ^ 2 * v) ^ d * (κ ^ 2 * S)) := by
            gcongr
        _ = _ := by ring
  rw [e1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end IsingMag
