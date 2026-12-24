-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Square-free series on a set of variables

A square-free series in the variables `t a`, `a : A`, is the function that sends a finite set `S` of
variables to the coefficient of `∏ a ∈ S, t a`.  The product is the convolution over disjoint unions,
so `t a * t a = 0`.  Every sum in this file is finite.

* `SetSeries A K` with its ring structure.
* `atom a c`: the series `c * t a`, and the coefficients of `∏ a ∈ T, (1 + t a * O a)`.
* `ginv f`: the inverse of a series with constant term `1`, a finite geometric sum.
* Subrings: series supported in a set of variables, series with coefficients in a subring.
* Homomorphisms: `awayFrom D` keeps the sets that do not meet `D`; `twist D φ` applies `φ` to the
  coefficients, with the sign `(-1) ^ |S ∩ D|`.
* `TwoWeight`: the condition on two weights under which products of series are estimated.
-/

@[expose] public section

open Finset

namespace IsingMag

/-- A square-free series: the value at `S` is the coefficient of the monomial `∏ a ∈ S, t a`. -/
def SetSeries (A K : Type*) := Finset A → K

namespace SetSeries

variable {A K : Type*}

@[ext] theorem ext {f g : SetSeries A K} (h : ∀ S : Finset A, f S = g S) : f = g := funext h

instance [AddCommGroup K] : AddCommGroup (SetSeries A K) :=
  inferInstanceAs (AddCommGroup (Finset A → K))

section Ring

variable [DecidableEq A] [CommRing K]

instance : Mul (SetSeries A K) := ⟨fun f g S => ∑ T ∈ S.powerset, f T * g (S \ T)⟩

instance : One (SetSeries A K) := ⟨fun S => if S = ∅ then 1 else 0⟩

omit [DecidableEq A] in
@[simp] theorem zero_apply (S : Finset A) : (0 : SetSeries A K) S = 0 := rfl

omit [DecidableEq A] in
@[simp] theorem add_apply (f g : SetSeries A K) (S : Finset A) : (f + g) S = f S + g S := rfl

omit [DecidableEq A] in
@[simp] theorem sub_apply (f g : SetSeries A K) (S : Finset A) : (f - g) S = f S - g S := rfl

omit [DecidableEq A] in
@[simp] theorem neg_apply (f : SetSeries A K) (S : Finset A) : (-f) S = -f S := rfl

theorem mul_apply (f g : SetSeries A K) (S : Finset A) :
    (f * g) S = ∑ T ∈ S.powerset, f T * g (S \ T) := rfl

theorem one_apply (S : Finset A) : (1 : SetSeries A K) S = if S = ∅ then 1 else 0 := rfl

omit [DecidableEq A] in
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → SetSeries A K) (S : Finset A) :
    (∑ i ∈ s, f i) S = ∑ i ∈ s, f i S := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

theorem series_mul_comm (f g : SetSeries A K) : f * g = g * f := by
  ext S
  rw [mul_apply, mul_apply]
  refine Finset.sum_nbij' (fun T => S \ T) (fun T => S \ T) ?_ ?_ ?_ ?_ ?_
  · intro T _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro T _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro T hT; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)
  · intro T hT; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)
  · intro T hT
    rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT), mul_comm]

theorem series_mul_assoc (f g h : SetSeries A K) : f * g * h = f * (g * h) := by
  ext S
  simp only [mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨x.2, x.1 \ x.2⟩) (fun x => ⟨x.1 ∪ x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T, U⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hx ⊢
    exact ⟨hx.2.trans hx.1, Finset.sdiff_subset_sdiff hx.1 subset_rfl⟩
  · rintro ⟨U, X⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hx ⊢
    exact ⟨Finset.union_subset hx.1 (hx.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  · rintro ⟨T, U⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hx
    simp only [Finset.union_sdiff_of_subset hx.2]
  · rintro ⟨U, X⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hx
    have hd : Disjoint U X := (Finset.disjoint_of_subset_left hx.2 Finset.sdiff_disjoint).symm
    simp only [Finset.union_sdiff_cancel_left hd]
  · rintro ⟨T, U⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hx
    have hs : (S \ U) \ (T \ U) = S \ T := by
      ext a
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun h4 => h3 ⟨h4, h2⟩⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun h3 => h2 (hx.2 h3)⟩, fun h3 => h2 h3.1⟩
    simp only [hs, mul_assoc]

theorem series_one_mul (f : SetSeries A K) : 1 * f = f := by
  ext S
  rw [mul_apply, Finset.sum_eq_single ∅]
  · rw [one_apply, if_pos rfl, one_mul, Finset.sdiff_empty]
  · intro T _ hT
    rw [one_apply, if_neg hT, zero_mul]
  · intro h; exact absurd (Finset.empty_mem_powerset S) h

theorem series_left_distrib (f g h : SetSeries A K) : f * (g + h) = f * g + f * h := by
  ext S
  simp only [mul_apply, add_apply, mul_add, Finset.sum_add_distrib]

instance : CommRing (SetSeries A K) :=
  { (inferInstance : AddCommGroup (SetSeries A K)),
    (inferInstance : Mul (SetSeries A K)),
    (inferInstance : One (SetSeries A K)) with
    mul_assoc := series_mul_assoc
    mul_comm := series_mul_comm
    one_mul := series_one_mul
    mul_one := fun f => by rw [series_mul_comm, series_one_mul]
    left_distrib := series_left_distrib
    right_distrib := fun f g h => by
      rw [series_mul_comm, series_left_distrib, series_mul_comm h f, series_mul_comm h g]
    zero_mul := fun f => by ext S; simp only [mul_apply, zero_apply, zero_mul, Finset.sum_const_zero]
    mul_zero := fun f => by ext S; simp only [mul_apply, zero_apply, mul_zero, Finset.sum_const_zero] }

@[simp] theorem one_empty : (1 : SetSeries A K) ∅ = 1 := if_pos rfl

theorem mul_empty (f g : SetSeries A K) : (f * g) ∅ = f ∅ * g ∅ := by
  rw [mul_apply, Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_empty]

/-- The constant term. -/
def constHom : SetSeries A K →+* K where
  toFun f := f ∅
  map_one' := one_empty
  map_mul' := mul_empty
  map_zero' := rfl
  map_add' _ _ := rfl

/-! ### Single variables -/

/-- The series `c * t a`. -/
def atom (a : A) (c : K) : SetSeries A K := fun S => if S = {a} then c else 0

/-- The product of the series `1 + t a * O a` over the variables of `T`. -/
def atomProduct (T : Finset A) (O : A → K) : SetSeries A K := ∏ a ∈ T, (1 + atom a (O a))

theorem atom_mul_apply (a : A) (c : K) (f : SetSeries A K) (S : Finset A) :
    (atom a c * f) S = if a ∈ S then c * f (S.erase a) else 0 := by
  rw [mul_apply]
  by_cases ha : a ∈ S
  · rw [if_pos ha, Finset.sum_eq_single {a}]
    · rw [atom, if_pos rfl, Finset.sdiff_singleton_eq_erase]
    · intro T _ hT
      rw [atom, if_neg hT, zero_mul]
    · intro h
      exact absurd
        (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ha)) h
  · rw [if_neg ha]
    apply Finset.sum_eq_zero
    intro T hT
    have hne : T ≠ {a} := by
      intro heq
      apply ha
      apply Finset.mem_powerset.mp hT
      rw [heq]
      exact Finset.mem_singleton_self a
    rw [atom, if_neg hne, zero_mul]

theorem atom_mul_atom (a : A) (c c' : K) : atom a c * atom a c' = 0 := by
  ext S
  rw [atom_mul_apply, zero_apply]
  by_cases ha : a ∈ S
  · rw [if_pos ha]
    have hne : S.erase a ≠ {a} := by
      intro h
      have hm : a ∈ S.erase a := by
        rw [h]
        exact Finset.mem_singleton_self a
      exact (Finset.mem_erase.mp hm).1 rfl
    rw [atom, if_neg hne, mul_zero]
  · rw [if_neg ha]

theorem atomProduct_apply (T : Finset A) (O : A → K) (S : Finset A) :
    atomProduct T O S = if S ⊆ T then ∏ a ∈ S, O a else 0 := by
  induction T using Finset.induction_on generalizing S with
  | empty =>
      by_cases hS : S = ∅
      · subst S
        simp only [atomProduct, Finset.prod_empty, one_empty,
          Finset.empty_subset, if_true]
      · simp only [atomProduct, Finset.prod_empty, one_apply,
          Finset.subset_empty, hS, if_false]
  | insert a T ha ih =>
      have hprod : atomProduct (insert a T) O =
          (1 + atom a (O a)) * atomProduct T O := by
        unfold atomProduct
        rw [Finset.prod_insert ha]
      rw [hprod, add_mul, one_mul, add_apply, atom_mul_apply,
        ih S, ih (S.erase a)]
      by_cases haS : a ∈ S
      · have hnot : ¬ S ⊆ T := fun h => ha (h haS)
        have herase : S.erase a ⊆ T ↔ S ⊆ insert a T := by
          constructor
          · intro h b hb
            by_cases hba : b = a
            · subst b
              exact Finset.mem_insert_self a T
            · exact Finset.mem_insert_of_mem
                (h (Finset.mem_erase.mpr ⟨hba, hb⟩))
          · intro h b hb
            have hbS : b ∈ S := (Finset.mem_erase.mp hb).2
            have hba : b ≠ a := (Finset.mem_erase.mp hb).1
            rcases Finset.mem_insert.mp (h hbS) with hEq | hbT
            · exact (hba hEq).elim
            · exact hbT
        rw [if_neg hnot, if_pos haS, zero_add]
        by_cases hST : S ⊆ insert a T
        · rw [if_pos hST, if_pos (herase.mpr hST)]
          have hna : a ∉ S.erase a := by
            intro hm
            exact (Finset.mem_erase.mp hm).1 rfl
          rw [← Finset.prod_insert hna, Finset.insert_erase haS]
        · have hn : ¬ S.erase a ⊆ T := fun h => hST (herase.mp h)
          rw [if_neg hST, if_neg hn, mul_zero]
      · have hsub : S ⊆ insert a T ↔ S ⊆ T := by
          constructor
          · intro h b hb
            rcases Finset.mem_insert.mp (h hb) with hba | hbT
            · exact (haS (hba ▸ hb)).elim
            · exact hbT
          · intro h b hb
            exact Finset.mem_insert_of_mem (h hb)
        simp only [if_neg haS, add_zero, hsub]

theorem one_add_atom_add (a : A) (c c' : K) :
    1 + atom a (c + c') = (1 + atom a c) * (1 + atom a c') := by
  have hadd : atom a (c + c') = atom a c + atom a c' := by
    ext S
    by_cases h : S = {a}
    · simp only [add_apply, atom, if_pos h]
    · simp only [add_apply, atom, if_neg h, add_zero]
  rw [hadd, add_mul, mul_add, mul_add, atom_mul_atom]
  ring

/-! ### The inverse of a series with constant term one -/

theorem pow_apply_eq_zero {f : SetSeries A K} (hf : f ∅ = 0) (j : ℕ) {S : Finset A}
    (hS : S.card < j) : (f ^ j) S = 0 := by
  induction j generalizing S with
  | zero => omega
  | succ j ih =>
      rw [pow_succ', mul_apply]
      apply Finset.sum_eq_zero
      intro T hT
      by_cases hTe : T = ∅
      · subst T
        rw [hf, zero_mul]
      · have hTS : T ⊆ S := Finset.mem_powerset.mp hT
        have hpos : 0 < T.card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hTe)
        have hle : T.card ≤ S.card := Finset.card_le_card hTS
        have hcard : (S \ T).card = S.card - T.card :=
          Finset.card_sdiff_of_subset hTS
        have hlt : (S \ T).card < j := by omega
        rw [ih (S := S \ T) hlt, mul_zero]

/-- The inverse of a series with constant term `1`. -/
def ginv [Fintype A] (f : SetSeries A K) : SetSeries A K :=
  ∑ j ∈ Finset.range (Fintype.card A + 1), (1 - f) ^ j

theorem mul_ginv [Fintype A] {f : SetSeries A K} (hf : f ∅ = 1) : f * ginv f = 1 := by
  have hnil : (1 - f) ^ (Fintype.card A + 1) = (0 : SetSeries A K) := by
    ext S
    apply pow_apply_eq_zero
    · rw [sub_apply, one_empty, hf, sub_self]
    · have hcard : S.card ≤ Fintype.card A := Finset.card_le_univ S
      omega
  have hgeom : ∀ n : ℕ,
      (1 - (1 - f)) * (∑ j ∈ Finset.range n, (1 - f) ^ j) =
        1 - (1 - f) ^ n := by
    intro n
    induction n with
    | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, sub_self]
    | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  have hsub : (1 : SetSeries A K) - (1 - f) = f := by ring
  simpa only [hsub, hnil, sub_zero, ginv] using hgeom (Fintype.card A + 1)

theorem ginv_mem [Fintype A] {R : Subring (SetSeries A K)} {f : SetSeries A K} (hf : f ∈ R) :
    ginv f ∈ R := by
  unfold ginv
  exact R.sum_mem fun j _ => R.pow_mem (R.sub_mem R.one_mem hf) j

theorem ginv_empty [Fintype A] {f : SetSeries A K} (hf : f ∅ = 1) : ginv f ∅ = 1 := by
  have h := congrArg (fun g : SetSeries A K => g ∅) (mul_ginv hf)
  rw [mul_empty, hf, one_mul, one_empty] at h
  exact h

/-! ### Subrings -/

theorem mul_apply_eq_zero_of_support {T : Finset A} {f g : SetSeries A K}
    (hf : ∀ S, ¬ S ⊆ T → f S = 0) (hg : ∀ S, ¬ S ⊆ T → g S = 0) (S : Finset A) (hS : ¬ S ⊆ T) :
    (f * g) S = 0 := by
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro U _
  by_cases hUT : U ⊆ T
  · have hn : ¬ S \ U ⊆ T := by
      intro hdiff
      apply hS
      intro a ha
      by_cases haU : a ∈ U
      · exact hUT haU
      · exact hdiff (Finset.mem_sdiff.mpr ⟨ha, haU⟩)
    rw [hg _ hn, mul_zero]
  · rw [hf _ hUT, zero_mul]

/-- The series in the variables of `T`. -/
def supportRing (K : Type*) [CommRing K] (T : Finset A) : Subring (SetSeries A K) where
  carrier := {f | ∀ S, ¬ S ⊆ T → f S = 0}
  mul_mem' hf hg := mul_apply_eq_zero_of_support hf hg
  one_mem' := fun S hS => if_neg fun h => hS (by rw [h]; exact Finset.empty_subset T)
  add_mem' hf hg := fun S hS => by rw [add_apply, hf S hS, hg S hS, add_zero]
  zero_mem' := fun _ _ => rfl
  neg_mem' hf := fun S hS => by rw [neg_apply, hf S hS, neg_zero]

/-- The series with coefficients in the subring `K₀`. -/
def coeffRing (A : Type*) [DecidableEq A] (K₀ : Subring K) : Subring (SetSeries A K) where
  carrier := {f | ∀ S, f S ∈ K₀}
  mul_mem' hf hg := fun S => K₀.sum_mem fun T _ => K₀.mul_mem (hf T) (hg (S \ T))
  one_mem' := fun S => by
    by_cases h : S = ∅
    · rw [one_apply, if_pos h]; exact K₀.one_mem
    · rw [one_apply, if_neg h]; exact K₀.zero_mem
  add_mem' hf hg := fun S => K₀.add_mem (hf S) (hg S)
  zero_mem' := fun _ => K₀.zero_mem
  neg_mem' hf := fun S => K₀.neg_mem (hf S)

theorem mem_supportRing {T : Finset A} {f : SetSeries A K} :
    f ∈ supportRing K T ↔ ∀ S, ¬ S ⊆ T → f S = 0 := Iff.rfl

theorem mem_coeffRing {K₀ : Subring K} {f : SetSeries A K} :
    f ∈ coeffRing A K₀ ↔ ∀ S, f S ∈ K₀ := Iff.rfl

theorem supportRing_mono {T T' : Finset A} (h : T ⊆ T') : supportRing K T ≤ supportRing K T' :=
  fun _ hf S hS => hf S fun h' => hS (h'.trans h)

theorem coeffRing_mono {K₀ K₁ : Subring K} (h : K₀ ≤ K₁) : coeffRing A K₀ ≤ coeffRing A K₁ :=
  fun _ hf S => h (hf S)

/-! ### Homomorphisms -/

/-- The coefficients at the sets that do not meet `D`. -/
def awayPart (D : Finset A) (f : SetSeries A K) : SetSeries A K :=
  fun S => if Disjoint S D then f S else 0

theorem awayPart_mul (D : Finset A) (f g : SetSeries A K) :
    awayPart D (f * g) = awayPart D f * awayPart D g := by
  ext S
  change (if Disjoint S D then (f * g) S else 0) =
    ∑ T ∈ S.powerset, awayPart D f T * awayPart D g (S \ T)
  by_cases hS : Disjoint S D
  · rw [if_pos hS, mul_apply]
    apply Finset.sum_congr rfl
    intro T hT
    have hTD : Disjoint T D :=
      Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hT) hS
    have hdiff : Disjoint (S \ T) D :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset hS
    simp only [awayPart, if_pos hTD, if_pos hdiff]
  · rw [if_neg hS]
    symm
    apply Finset.sum_eq_zero
    intro T _
    by_cases hTD : Disjoint T D
    · have hdiff : ¬ Disjoint (S \ T) D := by
        intro hd
        apply hS
        apply Finset.disjoint_left.mpr
        intro a haS haD
        by_cases haT : a ∈ T
        · exact Finset.disjoint_left.mp hTD haT haD
        · exact Finset.disjoint_left.mp hd
            (Finset.mem_sdiff.mpr ⟨haS, haT⟩) haD
      simp only [awayPart, if_pos hTD, if_neg hdiff, mul_zero]
    · simp only [awayPart, if_neg hTD, zero_mul]

/-- The part of a series without the variables of `D`. -/
def awayFrom (D : Finset A) : SetSeries A K →+* SetSeries A K where
  toFun := awayPart D
  map_one' := by
    ext S
    by_cases h : S = ∅
    · subst h; simp [awayPart, one_apply]
    · simp [awayPart, one_apply, h]
  map_mul' := awayPart_mul D
  map_zero' := by ext S; simp [awayPart]
  map_add' f g := by ext S; by_cases h : Disjoint S D <;> simp [awayPart, h]

theorem awayFrom_apply (D : Finset A) (f : SetSeries A K) (S : Finset A) :
    awayFrom D f S = if Disjoint S D then f S else 0 := rfl

/-- The coefficients `(-1) ^ |S ∩ D| * φ (f S)`. -/
def twistPart (D : Finset A) (φ : K →+* K) (f : SetSeries A K) : SetSeries A K :=
  fun S => (-1) ^ (S ∩ D).card * φ (f S)

theorem twistPart_mul (D : Finset A) (φ : K →+* K) (f g : SetSeries A K) :
    twistPart D φ (f * g) = twistPart D φ f * twistPart D φ g := by
  ext S
  change (-1 : K) ^ (S ∩ D).card * φ ((f * g) S) =
    ∑ T ∈ S.powerset, twistPart D φ f T * twistPart D φ g (S \ T)
  rw [mul_apply, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  have hTS : T ⊆ S := Finset.mem_powerset.mp hT
  have hunion : (T ∩ D) ∪ ((S \ T) ∩ D) = S ∩ D := by
    ext a
    have hTa : a ∈ T → a ∈ S := fun ha => hTS ha
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint (T ∩ D) ((S \ T) ∩ D) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb).1).2
      (Finset.mem_inter.mp ha).1
  have hcard : (S ∩ D).card = (T ∩ D).card + ((S \ T) ∩ D).card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  change (-1 : K) ^ (S ∩ D).card * φ (f T * g (S \ T)) =
    ((-1 : K) ^ (T ∩ D).card * φ (f T)) *
      ((-1 : K) ^ ((S \ T) ∩ D).card * φ (g (S \ T)))
  rw [map_mul, hcard, pow_add]
  ring

/-- The homomorphism `φ` on the coefficients, with a sign for every variable of `D`. -/
def twist (D : Finset A) (φ : K →+* K) : SetSeries A K →+* SetSeries A K where
  toFun := twistPart D φ
  map_one' := by
    ext S
    by_cases h : S = ∅
    · subst h; simp [twistPart, one_apply]
    · simp [twistPart, one_apply, h]
  map_mul' := twistPart_mul D φ
  map_zero' := by ext S; simp [twistPart]
  map_add' f g := by ext S; simp [twistPart, mul_add]

theorem twist_apply (D : Finset A) (φ : K →+* K) (f : SetSeries A K) (S : Finset A) :
    twist D φ f S = (-1) ^ (S ∩ D).card * φ (f S) := rfl

end Ring

/-! ### Two weights -/

/-- Two weights on finite sets.  The second one is larger by the factor that a product of two series
without constant term gains. -/
structure TwoWeight [DecidableEq A] (Ω Ω' : Finset A → ℝ) (B : ℝ) : Prop where
  one_le : 1 ≤ B
  nonneg : ∀ S, 0 ≤ Ω S
  nonneg' : ∀ S, 0 ≤ Ω' S
  mul_le : ∀ S T, S.Nonempty → T.Nonempty → Disjoint S T → Ω' (S ∪ T) ≤ B * (Ω S * Ω T)
  le : ∀ S, S.Nonempty → Ω S ≤ B * Ω' S

/-- The weighted sum of the norms of the coefficients. -/
noncomputable def weightedNorm [Fintype A] [NormedCommRing K] (Ω : Finset A → ℝ)
    (f : SetSeries A K) : ℝ :=
  ∑ S : Finset A, ‖f S‖ * Ω S

end SetSeries

end IsingMag
