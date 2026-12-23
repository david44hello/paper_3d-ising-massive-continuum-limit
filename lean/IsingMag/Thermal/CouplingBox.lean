-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.Coupling
public import IsingMag.Lattice.State

/-!
# Free boxes with unequal couplings

* `freeMean J Λ F`: the mean of `F` in the free box `Λ` with the couplings `J`.
* `freeMean_prod_mono`: Griffiths' inequality in the couplings and in the box.
* `exists_local_expansion`: a function of finitely many spins is a linear combination of spin products.
* `le_mul_freeMean_agreeOn_insert`: fixing one more spin costs at most a constant factor.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

/-- The mean of `F` in the free box `Λ` with the couplings `J`. -/
noncomputable def freeMean (J : Site → Site → ℝ) (Λ : Finset Site) (F : (Site → Bool) → ℝ) : ℝ :=
  gibbsMean (fun u v : Λ => J u v) (fun _ => 0) fun σ => F (extend Λ σ)

theorem freeMean_eq_integral (J : Site → Site → ℝ) (Λ : Finset Site) (F : (Site → Bool) → ℝ) :
    freeMean J Λ F = ∫ σ, F σ ∂(couplingLaw J Λ 0 : Measure (Site → Bool)) := by
  have hZ := partitionFn_pos (fun u v : Λ => J u v) fun u : Λ => (0 : Site → ℝ) u
  have hint : ∀ σ ∈ (Finset.univ : Finset (Λ → Bool)), Integrable F
      (ENNReal.ofReal (weight (fun u v : Λ => J u v) (fun u : Λ => (0 : Site → ℝ) u) σ
        / partitionFn (fun u v : Λ => J u v) fun u : Λ => (0 : Site → ℝ) u) •
      Measure.dirac (extend Λ σ)) := fun σ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  change _ = ∫ σ, F σ ∂(∑ σ : Λ → Bool, _)
  rw [integral_finset_sum_measure hint, freeMean, gibbsMean, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
    (div_nonneg (weight_pos _ _ σ).le hZ.le), smul_eq_mul]
  change _ * _ / _ = _ / _ * _
  simp only [Pi.zero_apply]
  ring

variable {J J' : Site → Site → ℝ}

theorem freeMean_prod_of_mem (J : Site → Site → ℝ) (Λ : Finset Site) {k : ℕ} (z : Fin k → Site)
    (hz : ∀ i, z i ∈ Λ) : (freeMean J Λ fun σ => ∏ i, spin (σ (z i)))
      = gibbsMean (fun u v : Λ => J u v) (fun _ => 0)
        (spinProd (∑ i, Pi.single (⟨z i, hz i⟩ : Λ) 1)) := by
  rw [freeMean]
  congr 1
  funext σ
  rw [← prod_spin_eq_spinProd fun i => (⟨z i, hz i⟩ : Λ)]
  exact Finset.prod_congr rfl fun i _ => by rw [extend, dif_pos (hz i)]

theorem freeMean_prod_nonneg (hJ : ∀ u v, 0 ≤ J u v) (Λ : Finset Site) {k : ℕ} (z : Fin k → Site)
    (hz : ∀ i, z i ∈ Λ) : 0 ≤ freeMean J Λ fun σ => ∏ i, spin (σ (z i)) := by
  rw [freeMean_prod_of_mem J Λ z hz]
  exact gibbsMean_spinProd_nonneg _ (fun u v => hJ _ _) _ (fun _ => le_rfl) _

theorem abs_freeMean_le (J : Site → Site → ℝ) (Λ : Finset Site) {F : (Site → Bool) → ℝ} {M : ℝ}
    (hM : ∀ σ, |F σ| ≤ M) : |freeMean J Λ F| ≤ M :=
  abs_gibbsMean_le _ _ _ M fun _ => hM _

theorem abs_prod_spin {k : ℕ} (z : Fin k → Site) (σ : Site → Bool) : |∏ i, spin (σ (z i))| = 1 := by
  simp [Finset.abs_prod, abs_spin]

/-- Free correlations do not decrease when the box or the couplings grow. -/
theorem freeMean_prod_mono (hJ : ∀ u v, 0 ≤ J u v) (hsymm : ∀ u v, J u v = J v u)
    (hJJ : ∀ u v, J u v ≤ J' u v) {Λ Λ' : Finset Site} (hΛ : Λ ⊆ Λ') {k : ℕ}
    (z : Fin k → Site) (hz : ∀ i, z i ∈ Λ) :
    (freeMean J Λ fun σ => ∏ i, spin (σ (z i))) ≤ freeMean J' Λ' fun σ => ∏ i, spin (σ (z i)) := by
  let p : Λ' → Prop := fun v => (v : Site) ∈ Λ
  let cut : Λ' → Λ' → ℝ := fun u v => if p u ∧ p v then J u v else 0
  have hcut0 : ∀ u v, 0 ≤ cut u v := fun u v => by
    simp only [cut]; split_ifs
    · exact hJ _ _
    · exact le_rfl
  have hcutle : ∀ u v, cut u v ≤ J' u v := fun u v => by
    simp only [cut]; split_ifs
    · exact hJJ _ _
    · exact (hJ _ _).trans (hJJ _ _)
  have hcutsymm : ∀ u v, cut u v = cut v u := fun u v => by
    simp only [cut, and_comm (a := p u), hsymm u v]
  let F : ({v // p v} → Bool) → ℝ := fun ξ => ∏ i, spin (ξ ⟨⟨z i, hΛ (hz i)⟩, hz i⟩)
  let e : {v : Λ' // p v} ≃ Λ :=
    { toFun := fun v => ⟨v.1.1, v.2⟩
      invFun := fun w => ⟨⟨w.1, hΛ w.2⟩, w.2⟩
      left_inv := fun v => rfl
      right_inv := fun w => rfl }
  have hinside : ∀ η, inducedField p cut (fun _ => 0) η = fun _ => 0 := by
    intro η
    funext u
    rw [inducedField, zero_add]
    exact Finset.sum_eq_zero fun v _ => by simp only [cut, v.2, and_false, if_false, zero_mul]
  have hsmall : gibbsMean (fun u v : {v // p v} => cut u v) (fun _ => 0) F
      = freeMean J Λ fun σ => ∏ i, spin (σ (z i)) := by
    rw [freeMean_prod_of_mem J Λ z hz, ← gibbsMean_relabel e _ _ (fun _ => 0) _
      (fun u v => ?_) (fun _ => rfl)]
    · congr 1
      funext σ
      rw [← prod_spin_eq_spinProd]
      rfl
    · simp only [cut, u.2, v.2, and_self, if_true]
      rfl
  calc (freeMean J Λ fun σ => ∏ i, spin (σ (z i)))
      ≤ gibbsMean cut (fun _ => 0) (fun σ => F fun v => σ v) :=
        le_gibbsMean_of_conditional p cut hcutsymm (fun _ => 0) F _ fun η => by
          rw [hinside, hsmall]
    _ = gibbsMean cut (fun _ => 0) (spinProd (∑ i, Pi.single (⟨z i, hΛ (hz i)⟩ : Λ') 1)) := by
        congr 1
        funext σ
        exact prod_spin_eq_spinProd (fun i => (⟨z i, hΛ (hz i)⟩ : Λ')) σ
    _ ≤ freeMean J' Λ' fun σ => ∏ i, spin (σ (z i)) := by
        rw [freeMean_prod_of_mem J' Λ' z fun i => hΛ (hz i)]
        exact gibbsMean_spinProd_mono _ _ hcut0 hcutle _ _ (fun _ => le_rfl) (fun _ => le_rfl) _

theorem freeMean_sum {ι : Type*} (J : Site → Site → ℝ) (Λ : Finset Site) (s : Finset ι)
    (F : ι → (Site → Bool) → ℝ) :
    freeMean J Λ (fun σ => ∑ i ∈ s, F i σ) = ∑ i ∈ s, freeMean J Λ (F i) := by
  simp only [freeMean, gibbsMean, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem freeMean_const_mul (J : Site → Site → ℝ) (Λ : Finset Site) (c : ℝ) (F : (Site → Bool) → ℝ) :
    freeMean J Λ (fun σ => c * F σ) = c * freeMean J Λ F := by
  simp only [freeMean, gibbsMean, mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc]

/-! ### Local functions -/

theorem spin_mul_spin_eq (a b : Bool) : (1 + spin a * spin b) / 2 = if b = a then 1 else 0 := by
  cases a <;> cases b <;> norm_num [spin]

theorem agreeOn_eq_prod (S : Finset Site) (τ σ : Site → Bool) :
    agreeOn (S : Set Site) τ σ = ∏ x ∈ S, (1 + spin (τ x) * spin (σ x)) / 2 := by
  by_cases h : ∀ x ∈ (S : Set Site), σ x = τ x
  · rw [agreeOn_of_agree h]
    refine (Finset.prod_eq_one fun x hx => ?_).symm
    rw [spin_mul_spin_eq, if_pos (h x hx)]
  · rw [agreeOn_of_not h]
    push Not at h
    obtain ⟨x, hx, hne⟩ := h
    refine (Finset.prod_eq_zero (Finset.mem_coe.mp hx) ?_).symm
    rw [spin_mul_spin_eq, if_neg hne]

/-- The indicator functions of the assignments of `S` add up to one. -/
theorem sum_agreeOn_extend (S : Finset Site) (F : (Site → Bool) → ℝ)
    (hF : DependsOn F (S : Set Site)) (σ : Site → Bool) :
    ∑ τ : S → Bool, F (extend S τ) * agreeOn (S : Set Site) (extend S τ) σ = F σ := by
  rw [Finset.sum_eq_single (fun v : S => σ v)]
  · have h : ∀ x ∈ (S : Set Site), σ x = extend S (fun v : S => σ v) x := fun x hx => by
      rw [extend, dif_pos (Finset.mem_coe.mp hx)]
    rw [agreeOn_of_agree h, mul_one]
    exact hF fun x hx => (h x hx).symm
  · intro τ _ hτ
    rw [agreeOn_of_not, mul_zero]
    intro h
    refine hτ (funext fun v => ?_)
    have := h v (Finset.mem_coe.mpr v.2)
    rw [extend, dif_pos v.2] at this
    exact this.symm
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A function of the spins in `S` is a linear combination of spin products. -/
theorem exists_local_expansion {F : (Site → Bool) → ℝ} {S : Finset Site}
    (hF : DependsOn F (S : Set Site)) :
    ∃ c : Finset Site → ℝ, ∀ σ, F σ = ∑ A ∈ S.powerset, c A * ∏ x ∈ A, spin (σ x) := by
  refine ⟨fun A => ∑ τ : S → Bool, F (extend S τ) * ((1 / 2) ^ S.card * ∏ x ∈ A, spin (extend S τ x)),
    fun σ => ?_⟩
  rw [← sum_agreeOn_extend S F hF σ]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [agreeOn_eq_prod, Finset.prod_div_distrib, Finset.prod_const, Finset.prod_one_add,
    div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.prod_mul_distrib, one_div, inv_pow]
  ring

theorem prod_finset_eq_prod_fin (A : Finset Site) (σ : Site → Bool) :
    ∏ x ∈ A, spin (σ x) = ∏ i : Fin A.card, spin (σ (A.equivFin.symm i)) := by
  rw [← Finset.prod_coe_sort A fun x => spin (σ x)]
  exact (Equiv.prod_comp A.equivFin.symm fun x : A => spin (σ x)).symm

/-! ### Fixing one more spin -/

section Energy

variable {V : Type*} [DecidableEq V]

/-- The configuration with the spin at `x` reversed. -/
def flipAt (x : V) (σ : V → Bool) (v : V) : Bool := if v = x then !σ v else σ v

theorem flipAt_involutive (x : V) : Function.Involutive (flipAt x) := fun σ => by
  funext v
  by_cases h : v = x <;> simp [flipAt, h]

theorem weight_flipAt_le [Fintype V] (J : V → V → ℝ) (hJ : ∀ u v, J u v = J v u) {K : ℝ} (x : V)
    (hK : ∑ v, |J x v| ≤ K) (σ : V → Bool) :
    weight J (fun _ => 0) (flipAt x σ) ≤ Real.exp (2 * K) * weight J (fun _ => 0) σ := by
  rw [weight, weight, ← Real.exp_add, Real.exp_le_exp]
  have hterm : ∀ u v : V, J u v * (spin (flipAt x σ u) * spin (flipAt x σ v))
      ≤ J u v * (spin (σ u) * spin (σ v)) + ((if u = x then 2 * |J x v| else 0)
        + if v = x then 2 * |J x u| else 0) := by
    intro u v
    have habs : ∀ a b : Bool, |spin a * spin b| ≤ 1 := fun a b => by
      cases a <;> cases b <;> norm_num [spin]
    have hdiff : ∀ a b c d : Bool, J u v * (spin a * spin b)
        ≤ J u v * (spin c * spin d) + 2 * |J u v| := by
      intro a b c d
      have h1 : J u v * (spin a * spin b) ≤ |J u v| := by
        calc J u v * (spin a * spin b) ≤ |J u v * (spin a * spin b)| := le_abs_self _
          _ = |J u v| * |spin a * spin b| := abs_mul _ _
          _ ≤ |J u v| * 1 := mul_le_mul_of_nonneg_left (habs a b) (abs_nonneg _)
          _ = |J u v| := mul_one _
      have h2 : -|J u v| ≤ J u v * (spin c * spin d) := by
        have : |J u v * (spin c * spin d)| ≤ |J u v| := by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (habs c d)
        exact (abs_le.mp this).1
      linarith
    have hn1 : (0 : ℝ) ≤ if u = x then 2 * |J x v| else 0 := by split_ifs <;> positivity
    have hn2 : (0 : ℝ) ≤ if v = x then 2 * |J x u| else 0 := by split_ifs <;> positivity
    by_cases hu : u = x
    · subst hu
      have := hdiff (flipAt u σ u) (flipAt u σ v) (σ u) (σ v)
      rw [if_pos rfl]
      linarith
    · by_cases hv : v = x
      · subst hv
        have := hdiff (flipAt v σ u) (flipAt v σ v) (σ u) (σ v)
        rw [if_pos rfl, hJ v u]
        linarith
      · rw [flipAt, flipAt, if_neg hu, if_neg hv, if_neg hu, if_neg hv]
        linarith
  have hsum : ∑ u, ∑ v, J u v * (spin (flipAt x σ u) * spin (flipAt x σ v))
      ≤ ∑ u, ∑ v, J u v * (spin (σ u) * spin (σ v)) + 4 * K := by
    refine (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm u v).trans ?_
    simp only [Finset.sum_add_distrib]
    have h1 : ∑ u, ∑ v, (if u = x then 2 * |J x v| else 0) = 2 * ∑ v, |J x v| := by
      rw [Finset.sum_eq_single x]
      · simp [Finset.mul_sum]
      · intro u _ hu; simp [hu]
      · intro h; exact absurd (Finset.mem_univ x) h
    have h2 : ∑ u, ∑ v, (if v = x then 2 * |J x u| else 0) = 2 * ∑ v, |J x v| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp
    rw [h1, h2]
    linarith
  simp only [interaction, zero_mul, Finset.sum_const_zero, add_zero]
  linarith

end Energy

theorem sum_abs_coupling_le {b : ℝ} (hb : 0 ≤ b) (hJ : IsCoupling 0 b J) (Λ : Finset Site) (x : Λ) :
    ∑ v : Λ, |J x v| ≤ 27 * b := by
  have hle : ∀ v : Site, |J x v| ≤ if v ∈ neighbours (x : Site) then b else 0 := fun v => by
    by_cases h : Adjacent (x : Site) v
    · rw [if_pos (mem_neighbours.mpr h), abs_of_nonneg (hJ.mem _ _ h).1]
      exact (hJ.mem _ _ h).2
    · rw [hJ.zero _ _ h, abs_zero]
      split_ifs <;> first | exact hb | exact le_rfl
  have hcard : (neighbours (x : Site)).card ≤ 27 := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset, Fin.prod_univ_three]
    simp only [Int.card_Icc]
    have : ∀ a : ℤ, (a + 1 + 1 - (a - 1)).toNat = 3 := fun a => by omega
    simp only [this]
    norm_num
  calc ∑ v : Λ, |J x v| = ∑ v ∈ Λ, |J x v| := Finset.sum_coe_sort Λ fun v => |J x v|
    _ ≤ ∑ v ∈ Λ, if v ∈ neighbours (x : Site) then b else 0 := Finset.sum_le_sum fun v _ => hle v
    _ = ((Λ.filter fun v => v ∈ neighbours (x : Site)).card : ℝ) * b := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 27 * b := by
        refine mul_le_mul_of_nonneg_right ?_ hb
        have : (Λ.filter fun v => v ∈ neighbours (x : Site)).card ≤ 27 :=
          (Finset.card_le_card fun v hv => (Finset.mem_filter.mp hv).2).trans hcard
        exact_mod_cast this

/-- Fixing one more spin costs at most a constant factor. -/
theorem le_mul_freeMean_agreeOn_insert {b : ℝ} (hb : 0 ≤ b) (hJ : IsCoupling 0 b J)
    {Λ : Finset Site} {x : Site} (hx : x ∈ Λ) (S : Finset Site) (τ : Site → Bool) :
    freeMean J Λ (agreeOn (S : Set Site) τ)
      ≤ (1 + Real.exp (2 * (27 * b))) * freeMean J Λ (agreeOn ((insert x S : Finset Site) : Set Site) τ) := by
  set w := weight (fun u v : Λ => J u v) (fun _ => 0) with hw
  set f : (Λ → Bool) → ℝ := fun σ => agreeOn ((insert x S : Finset Site) : Set Site) τ (extend Λ σ) with hf
  have hZ : 0 < partitionFn (fun u v : Λ => J u v) (fun _ : Λ => 0) := partitionFn_pos _ _
  have hf0 : ∀ σ, 0 ≤ f σ := fun σ => agreeOn_nonneg _ _ _
  have hpoint : ∀ σ : Λ → Bool, agreeOn (S : Set Site) τ (extend Λ σ)
      ≤ f σ + f (flipAt ⟨x, hx⟩ σ) := by
    intro σ
    by_cases hS : ∀ y ∈ (S : Set Site), extend Λ σ y = τ y
    · rw [agreeOn_of_agree hS]
      by_cases hxτ : extend Λ σ x = τ x
      · have : f σ = 1 := agreeOn_of_agree fun y hy => by
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy
          · exact hxτ
          · exact hS y (Finset.mem_coe.mpr hy)
        have := hf0 (flipAt ⟨x, hx⟩ σ)
        linarith
      · have hxS : x ∉ S := fun h => hxτ (hS x (Finset.mem_coe.mpr h))
        have : f (flipAt ⟨x, hx⟩ σ) = 1 := agreeOn_of_agree fun y hy => by
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy
          · rw [extend, dif_pos hx] at hxτ ⊢
            simp only [flipAt, if_true]
            revert hxτ
            cases σ ⟨y, hx⟩ <;> cases τ y <;> simp
          · have hyx : y ≠ x := fun h => hxS (h ▸ hy)
            rw [← hS y (Finset.mem_coe.mpr hy)]
            by_cases hyΛ : y ∈ Λ
            · rw [extend, extend, dif_pos hyΛ, dif_pos hyΛ]
              simp only [flipAt, Subtype.mk.injEq, if_neg hyx]
            · rw [extend, extend, dif_neg hyΛ, dif_neg hyΛ]
        have := hf0 σ
        linarith
    · rw [agreeOn_of_not hS]
      exact add_nonneg (hf0 _) (hf0 _)
  have hflip : ∑ σ, w σ * f (flipAt ⟨x, hx⟩ σ) ≤ Real.exp (2 * (27 * b)) * ∑ σ, w σ * f σ := by
    let e : Equiv.Perm (Λ → Bool) := Function.Involutive.toPerm (flipAt ⟨x, hx⟩)
      (flipAt_involutive (⟨x, hx⟩ : Λ))
    rw [← Equiv.sum_comp e fun σ => w σ * f (flipAt ⟨x, hx⟩ σ), Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    have h1 : e σ = flipAt ⟨x, hx⟩ σ := rfl
    rw [h1, flipAt_involutive (⟨x, hx⟩ : Λ) σ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight_flipAt_le _ (fun u v => hJ.symm _ _) _
      (sum_abs_coupling_le hb hJ Λ ⟨x, hx⟩) σ) (hf0 σ)
  have hnum : ∑ σ, w σ * agreeOn (S : Set Site) τ (extend Λ σ)
      ≤ (1 + Real.exp (2 * (27 * b))) * ∑ σ, w σ * f σ := by
    calc ∑ σ, w σ * agreeOn (S : Set Site) τ (extend Λ σ)
        ≤ ∑ σ, (w σ * f σ + w σ * f (flipAt ⟨x, hx⟩ σ)) := Finset.sum_le_sum fun σ _ => by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (hpoint σ) (weight_pos _ _ σ).le
      _ = ∑ σ, w σ * f σ + ∑ σ, w σ * f (flipAt ⟨x, hx⟩ σ) := Finset.sum_add_distrib
      _ ≤ _ := by linarith
  rw [freeMean, freeMean, gibbsMean, gibbsMean, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hnum hZ.le

end IsingMag
