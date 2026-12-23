-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Star.TopScale
public import IsingMag.Star.CumulantSystem

/-!
# Sums of cumulants over all positions, in a finite system

* `tupleCumulant`: the joint cumulant of one product of spins and of `k` bonds, `k + 1` variables.
* `connected_tuple`: it is a coefficient of the connected series.
* `exists_tuple_bounds`: the sum of its absolute values over all positions of `p` spins and `k` bonds, and the
  smaller sum over the positions at which two of them are close.
-/

@[expose] public section

open Finset

namespace IsingMag

variable {box : Finset Site} {w : (box → Bool) → ℝ} {p k : ℕ}

/-- The full mean, a number. -/
noncomputable def fullMean (w : (box → Bool) → ℝ) (f : (box → Bool) → ℝ) : ℝ :=
  cellMean w box f fun _ => true

/-- The sites of a slot: one spin or the two ends of a bond. -/
def slotSites (X : Fin p → Site) (e : Fin k → Site × Fin 3) : Fin p ⊕ Fin k → Finset Site
  | .inl i => {X i}
  | .inr l => {(e l).1, bondEnd (e l)}

/-- The product of the spins of a slot. -/
noncomputable def slotValue (box : Finset Site) (X : Fin p → Site) (e : Fin k → Site × Fin 3)
    (j : Fin p ⊕ Fin k) : (box → Bool) → ℝ :=
  fun σ => ∏ x ∈ slotSites X e j, spin (extend box σ x)

/-- The variables of the cumulant: the product of all spins, and the bonds. -/
noncomputable def tupleVariable (box : Finset Site) (X : Fin p → Site) (e : Fin k → Site × Fin 3) :
    Fin (k + 1) → (box → Bool) → ℝ :=
  Fin.cons (∏ i, slotValue box X e (.inl i)) fun l => slotValue box X e (.inr l)

/-- The joint cumulant of the product of the spins and the `k` bonds. -/
noncomputable def tupleCumulant (w : (box → Bool) → ℝ) (X : Fin p → Site) (e : Fin k → Site × Fin 3) : ℝ :=
  cumulantOf (fun B => fullMean w (∏ j ∈ B, tupleVariable box X e j)) univ

/-- Two different slots are at distance at most `h`. -/
def CloseSlots (h : ℕ) (X : Fin p → Site) (e : Fin k → Site × Fin 3) : Prop :=
  ∃ a b : Fin p ⊕ Fin k, a ≠ b ∧ ∃ y ∈ slotSites X e a, ∃ z ∈ slotSites X e b, dist y z ≤ h

namespace CellSetup

open SetSeries

variable (s : CellSetup)

/-- The atom of a slot. -/
def tupleAtom (X : Fin s.p → cube s.M) (e : Fin s.k → boxBonds s.M) :
    Fin s.p ⊕ Fin s.k ↪ Atom s.M s.p s.k where
  toFun := Sum.map (fun i => (X i, i)) fun l => (e l, l)
  inj' := by
    refine Sum.map_injective.mpr ⟨fun i j h => ?_, fun i j h => ?_⟩
    · exact (Prod.ext_iff.mp h).2
    · exact (Prod.ext_iff.mp h).2

/-- The atoms of all spins and of the bonds in `T`. -/
def tupleAtoms (X : Fin s.p → cube s.M) (e : Fin s.k → boxBonds s.M) (T : Finset (Fin s.k)) :
    Finset (Atom s.M s.p s.k) := ((univ : Finset (Fin s.p)).disjSum T).map (s.tupleAtom X e)

variable (X : Fin s.p → cube s.M) (e : Fin s.k → boxBonds s.M)

theorem value_tupleAtom (j : Fin s.p ⊕ Fin s.k) :
    s.value (s.tupleAtom X e j) = slotValue s.box (fun i => (X i : Site)) (fun l => (e l : Site × Fin 3)) j := by
  rcases j with i | l <;> rfl

theorem atomSupport_tupleAtom (j : Fin s.p ⊕ Fin s.k) :
    atomSupport (s.tupleAtom X e j) = slotSites (fun i => (X i : Site)) (fun l => (e l : Site × Fin 3)) j := by
  rcases j with i | l <;> rfl

theorem total_apply (S : Finset (Atom s.M s.p s.k)) :
    s.total S = cellMean s.w s.box (∏ x ∈ S, s.value x) := by
  rw [total, show s.meanAll (atomProduct univ s.value) S
    = cellMean s.w s.box ((atomProduct univ s.value : s.Series) S) from seriesMean_apply _ _ _ _,
    atomProduct_apply, if_pos (subset_univ _)]

theorem prod_value_tupleAtoms (T : Finset (Fin s.k)) :
    ∏ x ∈ s.tupleAtoms X e T, s.value x
      = (∏ i, slotValue s.box (fun i => (X i : Site)) (fun l => (e l : Site × Fin 3)) (.inl i))
        * ∏ l ∈ T, slotValue s.box (fun i => (X i : Site)) (fun l => (e l : Site × Fin 3)) (.inr l) := by
  rw [tupleAtoms, prod_map, prod_disjSum]
  simp only [value_tupleAtom]

/-- The bonds of a set of slots. -/
def bondAtoms (T : Finset (Fin s.k)) : Finset (Atom s.M s.p s.k) :=
  ((∅ : Finset (Fin s.p)).disjSum T).map (s.tupleAtom X e)

theorem mem_tupleAtoms {T : Finset (Fin s.k)} {x : Atom s.M s.p s.k} :
    x ∈ s.tupleAtoms X e T ↔ (∃ i, s.tupleAtom X e (.inl i) = x) ∨ ∃ l ∈ T, s.tupleAtom X e (.inr l) = x := by
  simp only [tupleAtoms, mem_map, mem_disjSum, mem_univ, true_and]
  constructor
  · rintro ⟨j, h | h, rfl⟩
    · obtain ⟨i, rfl⟩ := h; exact Or.inl ⟨i, rfl⟩
    · obtain ⟨l, hl, rfl⟩ := h; exact Or.inr ⟨l, hl, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨l, hl, rfl⟩)
    · exact ⟨.inl i, Or.inl ⟨i, rfl⟩, rfl⟩
    · exact ⟨.inr l, Or.inr ⟨l, hl, rfl⟩, rfl⟩

theorem mem_bondAtoms {T : Finset (Fin s.k)} {x : Atom s.M s.p s.k} :
    x ∈ s.bondAtoms X e T ↔ ∃ l ∈ T, s.tupleAtom X e (.inr l) = x := by
  simp only [bondAtoms, mem_map, mem_disjSum, notMem_empty, false_and, exists_false, false_or]
  constructor
  · rintro ⟨j, ⟨l, hl, rfl⟩, rfl⟩; exact ⟨l, hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩; exact ⟨.inr l, ⟨l, hl, rfl⟩, rfl⟩

theorem tupleAtom_inr_injective {l l' : Fin s.k} (h : s.tupleAtom X e (.inr l) = s.tupleAtom X e (.inr l')) :
    l = l' := Sum.inr_injective ((s.tupleAtom X e).injective h)

theorem tupleAtom_inl_mem (i : Fin s.p) : s.tupleAtom X e (.inl i) ∈ spinAtoms s.M s.p s.k := by
  simp [spinAtoms, tupleAtom]

theorem tupleAtom_inr_notMem (l : Fin s.k) : s.tupleAtom X e (.inr l) ∉ spinAtoms s.M s.p s.k := by
  simp [spinAtoms, tupleAtom]

theorem tupleAtoms_sdiff {T U : Finset (Fin s.k)} :
    s.tupleAtoms X e U \ s.tupleAtoms X e T = s.bondAtoms X e (U \ T) := by
  ext x
  rw [mem_sdiff, mem_tupleAtoms, mem_tupleAtoms, mem_bondAtoms]
  constructor
  · rintro ⟨h1 | ⟨l, hl, rfl⟩, h2⟩
    · exact absurd (Or.inl h1) h2
    · exact ⟨l, mem_sdiff.mpr ⟨hl, fun h => h2 (Or.inr ⟨l, h, rfl⟩)⟩, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨hl1, hl2⟩ := mem_sdiff.mp hl
    refine ⟨Or.inr ⟨l, hl1, rfl⟩, ?_⟩
    rintro (⟨i, hi⟩ | ⟨l', hl', h⟩)
    · exact absurd ((s.tupleAtom X e).injective hi) (by simp)
    · exact hl2 (tupleAtom_inr_injective s X e h ▸ hl')

/-- The coefficients of the connected series solve the system of the cumulants. -/
theorem connected_system (U : Finset (Fin s.k)) :
    ∑ T ∈ U.powerset, s.connected (s.tupleAtoms X e T) (fun _ => true)
        * fullMean s.w (∏ l ∈ U \ T, slotValue s.box (fun i => (X i : Site)) (fun l => (e l : Site × Fin 3))
          (.inr l))
      = fullMean s.w ((∏ i, slotValue s.box (fun i => (X i : Site)) (fun l => (e l : Site × Fin 3)) (.inl i))
        * ∏ l ∈ U, slotValue s.box (fun i => (X i : Site)) (fun l => (e l : Site × Fin 3)) (.inr l)) := by
  classical
  have h1 := congrFun s.connected_mul (s.tupleAtoms X e U)
  rw [mul_apply, total_apply, prod_value_tupleAtoms] at h1
  have h2 := congrFun h1 fun _ => true
  rw [fullMean, ← h2, Finset.sum_apply]
  symm
  have hinj : Set.InjOn (s.tupleAtoms X e) (U.powerset : Set (Finset (Fin s.k))) := by
    intro T _ T' _ h
    ext l
    have h3 : s.tupleAtom X e (.inr l) ∈ s.tupleAtoms X e T ↔ s.tupleAtom X e (.inr l) ∈ s.tupleAtoms X e T' :=
      by rw [h]
    have h4 : ∀ T'' : Finset (Fin s.k), s.tupleAtom X e (.inr l) ∈ s.tupleAtoms X e T'' ↔ l ∈ T'' := by
      intro T''
      rw [mem_tupleAtoms]
      constructor
      · rintro (⟨i, hi⟩ | ⟨l', hl', h⟩)
        · exact absurd ((s.tupleAtom X e).injective hi) (by simp)
        · exact tupleAtom_inr_injective s X e h ▸ hl'
      · exact fun h => Or.inr ⟨l, h, rfl⟩
    rwa [h4, h4] at h3
  have hsub : U.powerset.image (s.tupleAtoms X e) ⊆ (s.tupleAtoms X e U).powerset := fun V hV => by
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hV
    rw [mem_powerset] at hT ⊢
    exact map_subset_map.mpr (disjSum_mono subset_rfl hT)
  rw [← sum_subset hsub fun V hV hV' => ?_]
  · rw [sum_image hinj]
    refine sum_congr rfl fun T _ => ?_
    rw [Pi.mul_apply, tupleAtoms_sdiff, awayFrom_apply, if_pos, total_apply]
    · congr 1
      rw [fullMean, bondAtoms, prod_map, prod_disjSum, prod_empty, one_mul]
      simp only [value_tupleAtom]
    · refine disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨l, _, rfl⟩ := (mem_bondAtoms s X e).mp hx
      exact tupleAtom_inr_notMem s X e l hx'
  · -- a set that misses a spin contributes zero
    rw [Pi.mul_apply, awayFrom_apply, if_neg, Pi.zero_apply, mul_zero]
    intro hdisj
    refine hV' (mem_image.mpr ⟨U.filter fun l => s.tupleAtom X e (.inr l) ∈ V,
      mem_powerset.mpr (filter_subset _ _), ?_⟩)
    ext x
    rw [mem_tupleAtoms]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨l, hl, rfl⟩)
      · by_contra hx
        exact disjoint_left.mp hdisj
          (mem_sdiff.mpr ⟨(mem_tupleAtoms s X e).mpr (Or.inl ⟨i, rfl⟩), hx⟩) (tupleAtom_inl_mem s X e i)
      · exact (mem_filter.mp hl).2
    · intro hx
      rcases (mem_tupleAtoms s X e).mp (mem_powerset.mp hV hx) with ⟨i, rfl⟩ | ⟨l, hl, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨l, mem_filter.mpr ⟨hl, hx⟩, rfl⟩

/-- The coefficient of the connected series at a tuple is the cumulant. -/
theorem connected_tuple : s.connected (s.tupleAtoms X e univ) (fun _ => true)
    = tupleCumulant s.w (fun i => (X i : Site)) fun l => (e l : Site × Fin 3) := by
  classical
  set Y := tupleVariable s.box (fun i => (X i : Site)) (fun l => (e l : Site × Fin 3)) with hY
  set m : Finset (Fin (s.k + 1)) → ℝ := fun B => fullMean s.w (∏ j ∈ B, Y j) with hm
  have hY0 : Y 0 = ∏ i, slotValue s.box (fun i => (X i : Site)) (fun l => (e l : Site × Fin 3)) (.inl i) := rfl
  have hYs : ∀ l : Fin s.k, Y l.succ
      = slotValue s.box (fun i => (X i : Site)) (fun l => (e l : Site × Fin 3)) (.inr l) := fun _ => rfl
  have hone : fullMean s.w (1 : s.Fn) = 1 := by rw [fullMean, cellMean_one s.weight.pos]; rfl
  have hprod : ∀ T : Finset (Fin s.k), ∏ j ∈ T.map (Fin.succEmb s.k), Y j
      = ∏ l ∈ T, slotValue s.box (fun i => (X i : Site)) (fun l => (e l : Site × Fin 3)) (.inr l) := fun T => by
    rw [prod_map]; rfl
  have h0 : ∀ T : Finset (Fin s.k), (0 : Fin (s.k + 1)) ∉ T.map (Fin.succEmb s.k) := fun T h => by
    obtain ⟨l, _, hl⟩ := mem_map.mp h
    exact Fin.succ_ne_zero l hl
  have key := eq_of_moment_system (c := fun T => s.connected (s.tupleAtoms X e T) fun _ => true)
    (c' := fun T => cumulantOf m (insert 0 (T.map (Fin.succEmb s.k))))
    (m₀ := fun T => m (T.map (Fin.succEmb s.k)))
    (m₁ := fun T => m (insert 0 (T.map (Fin.succEmb s.k)))) (s := univ)
    (by simp only [hm, map_empty, prod_empty]; exact hone)
    (fun U _ => by
      have h1 := connected_system s X e U
      simp only [hm, prod_insert (h0 U), hprod, hY0]
      exact h1)
    (fun U _ => by
      have h1 := sum_cumulantOf_insert_mul m (by simp only [hm, prod_empty]; exact hone) (h0 U)
      rw [← h1]
      refine sum_bij (fun T _ => T.map (Fin.succEmb s.k)) (fun T hT => ?_) (fun T _ T' _ h => ?_)
        (fun V hV => ?_) fun T hT => ?_
      · exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hT))
      · exact map_injective _ h
      · obtain ⟨T, hT, rfl⟩ := subset_map_iff.mp (mem_powerset.mp hV)
        exact ⟨T, mem_powerset.mpr hT, rfl⟩
      · rw [Finset.map_sdiff])
  have huniv : insert (0 : Fin (s.k + 1)) ((univ : Finset (Fin s.k)).map (Fin.succEmb s.k)) = univ := by
    ext j
    simp only [mem_insert, mem_map, mem_univ, true_and, iff_true]
    exact Fin.cases (Or.inl rfl) (fun l => Or.inr ⟨l, rfl⟩) j
  simp only [huniv] at key
  exact key

/-! ### The weighted sum for one shift -/

variable {s} {X e} {c : CellScales} {Cg CH CM B₅ : ℝ}

theorem radius_top (x : Atom s.M s.p s.k) :
    s.radius c s.N x = s.baseRadius c x * shiftProduct s.ω s.N (atomBase x) := rfl

/-- The product of the radii of a tuple. -/
theorem prod_radius_tuple (X : Fin s.p → cube s.M) (e : Fin s.k → boxBonds s.M) :
    ∏ x ∈ s.tupleAtoms X e univ, s.radius c s.N x
      = (c.lam / (s.p * spinScale c.a (2 ^ s.N))) ^ s.p * (c.lam / (s.k * bondScale c.d (2 ^ s.N))) ^ s.k
        * ∏ j : Fin s.p ⊕ Fin s.k, shiftProduct s.ω s.N (atomBase (s.tupleAtom X e j)) := by
  rw [tupleAtoms, prod_map, univ_disjSum_univ]
  simp only [radius_top, prod_mul_distrib]
  congr 1
  rw [Fintype.prod_sum_type]
  have h1 : ∀ i : Fin s.p, s.baseRadius c (s.tupleAtom X e (.inl i))
      = c.lam / (s.p * spinScale c.a (2 ^ s.N)) := fun _ => rfl
  have h2 : ∀ l : Fin s.k, s.baseRadius c (s.tupleAtom X e (.inr l))
      = c.lam / (s.k * bondScale c.d (2 ^ s.N)) := fun _ => rfl
  simp only [h1, h2, prod_const, card_univ, Fintype.card_fin]

theorem tupleAtoms_injective :
    Function.Injective fun τ : (Fin s.p → cube s.M) × (Fin s.k → boxBonds s.M) =>
      s.tupleAtoms τ.1 τ.2 univ := by
  rintro ⟨X, e⟩ ⟨X', e'⟩ h
  have h1 : ∀ x, x ∈ s.tupleAtoms X e univ ↔ x ∈ s.tupleAtoms X' e' univ := fun x => by
    rw [show s.tupleAtoms X e univ = s.tupleAtoms X' e' univ from h]
  refine Prod.ext (funext fun i => ?_) (funext fun l => ?_)
  · have h2 := (h1 _).mp ((mem_tupleAtoms s X e).mpr (Or.inl ⟨i, rfl⟩))
    rcases (mem_tupleAtoms s X' e').mp h2 with ⟨j, hj⟩ | ⟨j, _, hj⟩
    · have h3 := Prod.ext_iff.mp (Sum.inl_injective hj)
      have h4 : j = i := h3.2
      subst h4
      exact h3.1.symm
    · exact absurd hj (by simp [tupleAtom])
  · have h2 := (h1 _).mp ((mem_tupleAtoms s X e).mpr (Or.inr ⟨l, mem_univ l, rfl⟩))
    rcases (mem_tupleAtoms s X' e').mp h2 with ⟨j, hj⟩ | ⟨j, _, hj⟩
    · exact absurd hj (by simp [tupleAtom])
    · have h3 := Prod.ext_iff.mp (Sum.inr_injective hj)
      have h4 : j = l := h3.2
      subst h4
      exact h3.1.symm

/-- For one shift: the sum over the tuples in `𝒯`, if every tuple in `𝒯` has the mark factor at least `z`. -/
theorem sum_tuples_le (hg : ScaleGrowth c.d c.a Cg)
    (hc : CellContraction s.box s.w c.d c.a CH (2 ^ (s.N - 1))) (hr : SmallRadius c Cg CH CM B₅)
    (hν : c.ν ≤ s.N) (hM : (s.M : ℝ) + 1 ≤ CM * 2 ^ s.N)
    (𝒯 : Finset ((Fin s.p → cube s.M) × (Fin s.k → boxBonds s.M))) {z : ℝ}
    (hz0 : 0 ≤ z) (hz : ∀ τ ∈ 𝒯, z ≤ markFactor (s.N - c.ν) (s.tupleAtoms τ.1 τ.2 univ ∩ s.atomsOf c.ν c.q₀).card) :
    z * ∑ τ ∈ 𝒯, |tupleCumulant s.w (fun i => (τ.1 i : Site)) fun l => (τ.2 l : Site × Fin 3)|
        * ∏ x ∈ s.tupleAtoms τ.1 τ.2 univ, s.radius c s.N x ≤ connectedConst Cg CM := by
  classical
  refine le_trans ?_ (norm_connected_le hg hc hr hν hM)
  have hrad : ∀ S : Finset (Atom s.M s.p s.k), 0 ≤ ∏ x ∈ S, s.radius c s.N x := fun S =>
    prod_nonneg fun x _ => radius_nonneg hg hr.nonneg _ x
  calc z * ∑ τ ∈ 𝒯, |tupleCumulant s.w (fun i => (τ.1 i : Site)) fun l => (τ.2 l : Site × Fin 3)|
        * ∏ x ∈ s.tupleAtoms τ.1 τ.2 univ, s.radius c s.N x
      ≤ ∑ τ ∈ 𝒯, ‖s.connected (s.tupleAtoms τ.1 τ.2 univ)‖ * s.topWeight c (s.tupleAtoms τ.1 τ.2 univ) := by
        rw [mul_sum]
        refine sum_le_sum fun τ hτ => ?_
        have h1 : |tupleCumulant s.w (fun i => (τ.1 i : Site)) fun l => (τ.2 l : Site × Fin 3)|
            ≤ ‖s.connected (s.tupleAtoms τ.1 τ.2 univ)‖ := by
          rw [← connected_tuple, ← Real.norm_eq_abs]
          exact norm_le_pi_norm _ _
        rw [topWeight]
        calc _ = |tupleCumulant s.w (fun i => (τ.1 i : Site)) fun l => (τ.2 l : Site × Fin 3)|
              * (z * ∏ x ∈ s.tupleAtoms τ.1 τ.2 univ, s.radius c s.N x) := by ring
          _ ≤ _ := mul_le_mul h1 (mul_le_mul_of_nonneg_right (hz τ hτ) (hrad _))
              (mul_nonneg hz0 (hrad _)) (norm_nonneg _)
    _ = ∑ S ∈ 𝒯.image fun τ => s.tupleAtoms τ.1 τ.2 univ, ‖s.connected S‖ * s.topWeight c S :=
        (sum_image (f := fun S => ‖s.connected S‖ * s.topWeight c S) tupleAtoms_injective.injOn).symm
    _ ≤ ∑ S : Finset (Atom s.M s.p s.k), ‖s.connected S‖ * s.topWeight c S :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ =>
          mul_nonneg (norm_nonneg _) (topWeight_nonneg hg hr.nonneg S)

end CellSetup

end IsingMag
