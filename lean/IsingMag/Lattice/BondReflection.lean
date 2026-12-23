-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.SiteReflection

/-!
# Reflections between sites

A finite Ising model with an involution `θ` of its sites that keeps couplings and fields and
exchanges a side `L` with its complement.  The only couplings between the two sides are those of the
pairs `(u, θ u)`, and they are not negative.  Since
`exp (J s s') = cosh J + s s' sinh J` for `s, s' = ±1`, the product of the weights of these pairs is
a sum over sets `S` of pairs, and every term is the product of a function of one side and its mirror
image.

* `sum_weight_bondReflect`: the expansion.
* `gibbsMean_bondReflect_nonneg`: reflection positivity.
-/

@[expose] public section

open Finset

namespace IsingMag

variable {V : Type*}

/-- The data of a reflection that fixes no site: it exchanges the side `L` with its complement, and
a site of `L` is coupled to the other side at most through its own mirror image. -/
structure IsBondReflection (J : V → V → ℝ) (g : V → ℝ) (θ : V → V) (L : Set V) : Prop where
  involutive : Function.Involutive θ
  coupling : ∀ u v, J (θ u) (θ v) = J u v
  field : ∀ v, g (θ v) = g v
  side : ∀ v, θ v ∈ L ↔ v ∉ L
  bond_nonneg : ∀ u ∈ L, 0 ≤ J u (θ u)
  separated : ∀ u ∈ L, ∀ v, v ∉ L → v ≠ θ u → J u v = 0

/-- The weight of a pair of spins as a polynomial in the spins. -/
theorem exp_mul_spin_spin (a : ℝ) (b c : Bool) :
    Real.exp (a * (spin b * spin c)) = Real.sinh a * (spin b * spin c) + Real.cosh a := by
  have h1 := Real.cosh_add_sinh a
  have h2 := Real.cosh_sub_sinh a
  cases b <;> cases c <;> simp only [spin, Bool.false_eq_true, ite_true, ite_false] <;> norm_num <;>
    linarith

/-- The configuration `τ` of the side `L`, continued by minus spins. -/
noncomputable def sideExtend (L : Set V) (τ : L → Bool) (v : V) : Bool := by
  classical exact if h : v ∈ L then τ ⟨v, h⟩ else false

theorem sideExtend_restrict {L : Set V} (σ : V → Bool) {v : V} (hv : v ∈ L) :
    sideExtend L (fun u : L => σ u) v = σ v := by
  simp only [sideExtend, hv, dite_true]

variable [Fintype V]

/-- The sites of the side `L`. -/
noncomputable def sideSites (L : Set V) : Finset V := by
  classical exact univ.filter (· ∈ L)

theorem mem_sideSites {L : Set V} {v : V} : v ∈ sideSites L ↔ v ∈ L := by
  classical simp [sideSites]

/-- The part of the exponent of the Gibbs weight that belongs to the side `L`. -/
noncomputable def sideInteraction (J : V → V → ℝ) (g : V → ℝ) (L : Set V) (σ : V → Bool) : ℝ :=
  (1 / 2) * ∑ u ∈ sideSites L, ∑ v ∈ sideSites L, J u v * (spin (σ u) * spin (σ v))
    + ∑ u ∈ sideSites L, g u * spin (σ u)

variable {J : V → V → ℝ} {g : V → ℝ} {θ : V → V} {L : Set V}

/-- A sum over all sites is a sum over the pairs `(u, θ u)`. -/
theorem sum_bondReflect (h : IsBondReflection J g θ L) (f : V → ℝ) :
    ∑ v, f v = ∑ v ∈ sideSites L, (f v + f (θ v)) := by
  classical
  rw [sum_add_distrib, ← sum_add_sum_compl (sideSites L) f]
  congr 1
  refine (sum_nbij' θ θ (fun v hv => ?_) (fun v hv => ?_) (fun v _ => h.involutive v)
    (fun v _ => h.involutive v) fun v _ => rfl).symm
  · rw [mem_compl, mem_sideSites, h.side, not_not]
    exact mem_sideSites.mp hv
  · rw [mem_sideSites, h.side, ← mem_sideSites (L := L)]
    exact mem_compl.mp hv

/-- The exponent of the Gibbs weight: the two sides and the pairs `(u, θ u)`. -/
theorem interaction_bondReflect (h : IsBondReflection J g θ L) (σ : V → Bool) :
    interaction J g σ = sideInteraction J g L σ + sideInteraction J g L (fun v => σ (θ v))
      + ∑ u ∈ sideSites L, J u (θ u) * (spin (σ u) * spin (σ (θ u))) := by
  classical
  have hcross : ∀ u ∈ sideSites L, ∀ φ : V → ℝ,
      ∑ v ∈ sideSites L, J u (θ v) * φ v = J u (θ u) * φ u := fun u hu φ => by
    refine sum_eq_single_of_mem u hu fun v hv hne => ?_
    have h1 : θ v ∉ L := fun h' => (h.side v).mp h' (mem_sideSites.mp hv)
    rw [h.separated u (mem_sideSites.mp hu) (θ v) h1 fun h' => hne (h.involutive.injective h'),
      zero_mul]
  have hswap : ∀ u v, J (θ u) v = J u (θ v) := fun u v => by
    rw [← h.coupling u (θ v), h.involutive v]
  have hrow : ∀ u ∈ sideSites L,
      (∑ v, J u v * (spin (σ u) * spin (σ v))) + ∑ v, J (θ u) v * (spin (σ (θ u)) * spin (σ v))
        = ((∑ v ∈ sideSites L, J u v * (spin (σ u) * spin (σ v)))
          + ∑ v ∈ sideSites L, J u v * (spin (σ (θ u)) * spin (σ (θ v))))
          + 2 * (J u (θ u) * (spin (σ u) * spin (σ (θ u)))) := fun u hu => by
    rw [sum_bondReflect h, sum_bondReflect h]
    simp only [sum_add_distrib, h.coupling, hswap]
    rw [hcross u hu fun v => spin (σ u) * spin (σ (θ v)),
      hcross u hu fun v => spin (σ (θ u)) * spin (σ v)]
    ring
  have hquad := sum_bondReflect h fun u => ∑ v, J u v * (spin (σ u) * spin (σ v))
  rw [sum_congr rfl hrow] at hquad
  have hlin := sum_bondReflect h fun u => g u * spin (σ u)
  simp only [h.field] at hlin
  simp only [interaction, sideInteraction, hquad, hlin, sum_add_distrib, ← mul_sum]
  ring

theorem sideInteraction_congr {σ τ : V → Bool} (h : ∀ v ∈ L, σ v = τ v) :
    sideInteraction J g L σ = sideInteraction J g L τ := by
  have h1 : ∀ v ∈ sideSites L, σ v = τ v := fun v hv => h v (mem_sideSites.mp hv)
  unfold sideInteraction
  congr 1
  · congr 1
    exact sum_congr rfl fun u hu => sum_congr rfl fun v hv => by rw [h1 u hu, h1 v hv]
  · exact sum_congr rfl fun u hu => by rw [h1 u hu]

/-- A configuration is a pair of configurations of the side `L`: the restriction of its mirror image and
its own restriction. -/
noncomputable def foldConfig (h : IsBondReflection J g θ L) :
    (V → Bool) ≃ (L → Bool) × (L → Bool) where
  toFun σ := (fun u => σ (θ u), fun u => σ u)
  invFun p := fun v => by
    classical exact if hv : v ∈ L then p.2 ⟨v, hv⟩ else p.1 ⟨θ v, (h.side v).mpr hv⟩
  left_inv σ := by
    funext v
    by_cases hv : v ∈ L
    · simp only [hv, dite_true]
    · simp only [hv, dite_false, h.involutive v]
  right_inv p := by
    refine Prod.ext (funext fun u => ?_) (funext fun u => ?_)
    · have hu : θ u ∉ L := fun h' => (h.side u).mp h' u.2
      simp only [hu, dite_false, h.involutive (u : V), Subtype.coe_eta]
    · simp only [u.2, dite_true, Subtype.coe_eta]

variable [DecidableEq V]

open scoped Classical in
/-- The sum over the configurations of the side `L` with the spins of the set `S` as a factor. -/
noncomputable def sideSum (J : V → V → ℝ) (g : V → ℝ) (L : Set V) (S : Finset V)
    (F : (V → Bool) → ℝ) : ℝ :=
  ∑ τ : L → Bool, Real.exp (sideInteraction J g L (sideExtend L τ))
    * F (sideExtend L τ) * ∏ u ∈ S, spin (sideExtend L τ u)

/-- The coefficient of the set `S` of pairs in the expansion. -/
noncomputable def pairFactor (J : V → V → ℝ) (θ : V → V) (L : Set V) (S : Finset V) : ℝ :=
  (∏ u ∈ S, Real.sinh (J u (θ u))) * ∏ u ∈ sideSites L \ S, Real.cosh (J u (θ u))

theorem pairFactor_nonneg (h : IsBondReflection J g θ L) {S : Finset V} (hS : S ⊆ sideSites L) :
    0 ≤ pairFactor J θ L S :=
  mul_nonneg
    (prod_nonneg fun u hu => Real.sinh_nonneg_iff.mpr (h.bond_nonneg u (mem_sideSites.mp (hS hu))))
    (prod_nonneg fun _ _ => (Real.cosh_pos _).le)

/-- The expansion of the reflected product over the sets of pairs `(u, θ u)`. -/
theorem sum_weight_bondReflect (h : IsBondReflection J g θ L) {F G : (V → Bool) → ℝ}
    (hF : DependsOn F L) (hG : DependsOn G L) :
    ∑ σ, weight J g σ * (F (fun v => σ (θ v)) * G σ)
      = ∑ S ∈ (sideSites L).powerset,
        pairFactor J θ L S * (sideSum J g L S F * sideSum J g L S G) := by
  classical
  have hweight : ∀ σ : V → Bool, weight J g σ
      = Real.exp (sideInteraction J g L fun v => σ (θ v)) * Real.exp (sideInteraction J g L σ)
        * ∑ S ∈ (sideSites L).powerset, pairFactor J θ L S
          * ((∏ u ∈ S, spin (σ (θ u))) * ∏ u ∈ S, spin (σ u)) := fun σ => by
    rw [weight, interaction_bondReflect h, Real.exp_add, Real.exp_add, Real.exp_sum]
    simp only [exp_mul_spin_spin]
    rw [prod_add, mul_comm (Real.exp (sideInteraction J g L σ))]
    congr 1
    refine sum_congr rfl fun S _ => ?_
    simp only [pairFactor, prod_mul_distrib]
    ring
  have hterm : ∀ S ∈ (sideSites L).powerset,
      ∑ σ : V → Bool, (Real.exp (sideInteraction J g L fun v => σ (θ v)) * F (fun v => σ (θ v))
          * ∏ u ∈ S, spin (σ (θ u)))
          * (Real.exp (sideInteraction J g L σ) * G σ * ∏ u ∈ S, spin (σ u))
        = sideSum J g L S F * sideSum J g L S G := fun S hS => by
    have hS' : ∀ u ∈ S, u ∈ L := fun u hu => mem_sideSites.mp (mem_powerset.mp hS hu)
    have hside : ∀ (K : (V → Bool) → ℝ), DependsOn K L → ∀ σ : V → Bool,
        Real.exp (sideInteraction J g L σ) * K σ * ∏ u ∈ S, spin (σ u)
          = Real.exp (sideInteraction J g L (sideExtend L fun u : L => σ u))
            * K (sideExtend L fun u : L => σ u)
            * ∏ u ∈ S, spin (sideExtend L (fun u : L => σ u) u) := fun K hK σ => by
      have h1 : ∀ v ∈ L, σ v = sideExtend L (fun u : L => σ u) v := fun v hv =>
        (sideExtend_restrict σ hv).symm
      rw [sideInteraction_congr h1, hK h1, prod_congr rfl fun u hu => by rw [h1 u (hS' u hu)]]
    unfold sideSum
    rw [sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (foldConfig h) _ _ fun σ => ?_
    rw [hside G hG σ, hside F hF fun v => σ (θ v)]
    rfl
  calc ∑ σ, weight J g σ * (F (fun v => σ (θ v)) * G σ)
      = ∑ σ : V → Bool, ∑ S ∈ (sideSites L).powerset, pairFactor J θ L S
          * ((Real.exp (sideInteraction J g L fun v => σ (θ v)) * F (fun v => σ (θ v))
            * ∏ u ∈ S, spin (σ (θ u)))
            * (Real.exp (sideInteraction J g L σ) * G σ * ∏ u ∈ S, spin (σ u))) := by
        refine sum_congr rfl fun σ _ => ?_
        rw [hweight σ, mul_sum, sum_mul]
        exact sum_congr rfl fun S _ => by ring
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun S hS => ?_
        rw [← mul_sum, hterm S hS]

/-- **Reflection positivity** for a reflection between sites. -/
theorem gibbsMean_bondReflect_nonneg (h : IsBondReflection J g θ L) {F : (V → Bool) → ℝ}
    (hF : DependsOn F L) : 0 ≤ gibbsMean J g fun σ => F (fun v => σ (θ v)) * F σ := by
  refine div_nonneg ?_ (partitionFn_pos J g).le
  rw [sum_weight_bondReflect h hF hF]
  exact sum_nonneg fun S hS =>
    mul_nonneg (pairFactor_nonneg h (mem_powerset.mp hS)) (mul_self_nonneg _)

end IsingMag
