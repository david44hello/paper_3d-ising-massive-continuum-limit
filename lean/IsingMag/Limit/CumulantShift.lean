-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.CumulantDerivative
public import IsingMag.Star.SetSeries
public import IsingMag.Star.CumulantSystem

/-!
# Two rules for joint cumulants

A joint cumulant of at least two variables does not change when constants are subtracted from the
variables, and it is linear in its first variable.
-/

@[expose] public section

open Finset MeasureTheory

namespace IsingMag

private theorem cumulantShift_insert_moment {ι : Type*} [DecidableEq ι]
    {m m' : Finset ι → ℝ} (c : ι → ℝ)
    (hm : ∀ B, m' B = ∑ T ∈ B.powerset, m T * ∏ i ∈ B \ T, (-c i))
    (a : ι) {U : Finset ι} (ha : a ∉ U) :
    m' (insert a U) =
      (∑ T ∈ U.powerset, m (insert a T) * ∏ i ∈ U \ T, (-c i)) -
        c a * m' U := by
  classical
  have hdisj :
      Disjoint U.powerset
        (U.powerset.image (fun T : Finset ι => insert a T)) := by
    apply Finset.disjoint_left.mpr
    intro T hT hT'
    obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hT'
    exact ha ((Finset.mem_powerset.mp hT) (Finset.mem_insert_self _ _))
  have hinj :
      Set.InjOn (fun T : Finset ι => insert a T)
        (↑U.powerset : Set (Finset ι)) := by
    intro T hT V hV h
    have haT : a ∉ T := fun ht => ha ((Finset.mem_powerset.mp hT) ht)
    have haV : a ∉ V := fun hv => ha ((Finset.mem_powerset.mp hV) hv)
    have he := congrArg (fun W : Finset ι => W.erase a) h
    simpa [haT, haV] using he
  have hsplit :
      m' (insert a U) =
        (∑ T ∈ U.powerset, m T * ∏ i ∈ insert a U \ T, (-c i)) +
          ∑ T ∈ U.powerset,
            m (insert a T) * ∏ i ∈ insert a U \ insert a T, (-c i) := by
    rw [hm (insert a U), Finset.powerset_insert, Finset.sum_union hdisj,
      Finset.sum_image hinj]
  have hleft :
      (∑ T ∈ U.powerset, m T * ∏ i ∈ insert a U \ T, (-c i)) =
        (-c a) * m' U := by
    rw [hm U, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T hT
    have haT : a ∉ T := fun ht => ha ((Finset.mem_powerset.mp hT) ht)
    have hd : insert a U \ T = insert a (U \ T) := by
      ext i
      by_cases hi : i = a
      · subst i
        simp [haT]
      · simp [Finset.mem_sdiff, Finset.mem_insert, hi]
    rw [hd, Finset.prod_insert (by simp [ha])]
    ring
  have hright :
      (∑ T ∈ U.powerset,
        m (insert a T) * ∏ i ∈ insert a U \ insert a T, (-c i)) =
        ∑ T ∈ U.powerset, m (insert a T) * ∏ i ∈ U \ T, (-c i) := by
    apply Finset.sum_congr rfl
    intro T _
    have hd : insert a U \ insert a T = U \ T := by
      ext i
      by_cases hi : i = a
      · subst i
        simp [ha]
      · simp [Finset.mem_sdiff, Finset.mem_insert, hi]
    rw [hd]
  rw [hsplit, hleft, hright]
  ring

private theorem cumulantShift_transport {ι : Type*} [DecidableEq ι]
    {m m' : Finset ι → ℝ} (c : ι → ℝ)
    (hm : ∀ B, m' B = ∑ T ∈ B.powerset, m T * ∏ i ∈ B \ T, (-c i))
    (a : ι) {s : Finset ι} (ha : a ∉ s) {κ : Finset ι → ℝ}
    (hκ : ∀ U ⊆ s,
      (∑ T ∈ U.powerset, κ T * m (U \ T)) = m (insert a U)) :
    ∀ U ⊆ s,
      (∑ T ∈ U.powerset,
        (κ T - if T = ∅ then c a else 0) * m' (U \ T)) =
          m' (insert a U) := by
  classical
  let M : SetSeries ι ℝ := m
  let M' : SetSeries ι ℝ := m'
  let P : SetSeries ι ℝ := fun V => ∏ i ∈ V, (-c i)
  let K : SetSeries ι ℝ := κ
  have hconv : M' = M * P := by
    apply SetSeries.ext
    intro U
    exact hm U
  intro U hU
  have haU : a ∉ U := fun h => ha (hU h)
  have hassoc :
      (∑ T ∈ U.powerset, κ T * m' (U \ T)) =
        ∑ T ∈ U.powerset, m (insert a T) * ∏ i ∈ U \ T, (-c i) := by
    calc
      (∑ T ∈ U.powerset, κ T * m' (U \ T)) = (K * M') U := rfl
      _ = (K * (M * P)) U := by rw [hconv]
      _ = ((K * M) * P) U :=
        congrArg (fun F : SetSeries ι ℝ => F U)
          (SetSeries.series_mul_assoc K M P).symm
      _ = ∑ T ∈ U.powerset,
          m (insert a T) * ∏ i ∈ U \ T, (-c i) := by
        rw [SetSeries.mul_apply]
        apply Finset.sum_congr rfl
        intro T hT
        change
          (∑ V ∈ T.powerset, κ V * m (T \ V)) *
              (∏ i ∈ U \ T, (-c i)) =
            m (insert a T) * ∏ i ∈ U \ T, (-c i)
        rw [hκ T ((Finset.mem_powerset.mp hT).trans hU)]
  have hdelta :
      (∑ T ∈ U.powerset,
        (if T = ∅ then c a else 0) * m' (U \ T)) =
          c a * m' U := by
    simp [ite_mul]
  calc
    (∑ T ∈ U.powerset,
        (κ T - if T = ∅ then c a else 0) * m' (U \ T)) =
        (∑ T ∈ U.powerset, κ T * m' (U \ T)) -
          ∑ T ∈ U.powerset,
            (if T = ∅ then c a else 0) * m' (U \ T) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    _ = (∑ T ∈ U.powerset,
        m (insert a T) * ∏ i ∈ U \ T, (-c i)) - c a * m' U := by
      rw [hassoc, hdelta]
    _ = m' (insert a U) :=
      (cumulantShift_insert_moment c hm a haU).symm

/-- The moment-system interface used by the shift argument. -/
private theorem cumulantShift_system {ι : Type*} [DecidableEq ι]
    (m : Finset ι → ℝ) (h0 : m ∅ = 1) (a : ι) (s : Finset ι) (ha : a ∉ s) :
    (∀ U ⊆ s,
      (∑ T ∈ U.powerset, cumulantOf m (insert a T) * m (U \ T)) =
        m (insert a U)) ∧
    (∀ κ : Finset ι → ℝ,
      (∀ U ⊆ s, (∑ T ∈ U.powerset, κ T * m (U \ T)) = m (insert a U)) →
        κ s = cumulantOf m (insert a s)) := by
  classical
  have hcanonical : ∀ U ⊆ s,
      (∑ T ∈ U.powerset, cumulantOf m (insert a T) * m (U \ T)) =
        m (insert a U) := by
    intro U hU
    have haU : a ∉ U := fun h => ha (hU h)
    exact sum_cumulantOf_insert_mul m h0 haU
  refine ⟨hcanonical, ?_⟩
  intro κ hκ
  have hpair : ∀ U ⊆ s,
      (∑ T ∈ U.powerset, κ T * m (U \ T)) =
        ∑ T ∈ U.powerset, cumulantOf m (insert a T) * m (U \ T) := by
    intro U hU
    exact (hκ U hU).trans (hcanonical U hU).symm
  exact eq_of_moment_system (m₁ := fun U => m (insert a U)) h0 hκ hcanonical

/-- Constants do not contribute to a cumulant of at least two variables. -/
theorem cumulantOf_sub_const {ι : Type*} [DecidableEq ι] {m m' : Finset ι → ℝ} (h0 : m ∅ = 1) (c : ι → ℝ)
    (hm : ∀ B, m' B = ∑ T ∈ B.powerset, m T * ∏ i ∈ B \ T, (-c i)) {s : Finset ι} (hs : 2 ≤ s.card) :
    cumulantOf m' s = cumulantOf m s := by
  classical
  have hpos : 0 < s.card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  let u := s.erase a
  have hau : a ∉ u := Finset.notMem_erase a s
  have hu0 : u ≠ ∅ := by
    have hcard : u.card = s.card - 1 := Finset.card_erase_of_mem ha
    intro hu
    rw [hu, Finset.card_empty] at hcard
    omega
  have hsu : insert a u = s := Finset.insert_erase ha
  have h0' : m' ∅ = 1 := by
    rw [hm ∅]
    simp [h0]
  let κ : Finset ι → ℝ := fun T => cumulantOf m (insert a T)
  have hκ : ∀ U ⊆ u,
      (∑ T ∈ U.powerset, κ T * m (U \ T)) = m (insert a U) :=
    (cumulantShift_system m h0 a u hau).1
  have hκ' : ∀ U ⊆ u,
      (∑ T ∈ U.powerset,
        (κ T - if T = ∅ then c a else 0) * m' (U \ T)) =
          m' (insert a U) :=
    cumulantShift_transport c hm a hau hκ
  have heq :=
    (cumulantShift_system m' h0' a u hau).2
      (fun T => κ T - if T = ∅ then c a else 0) hκ'
  change (κ u - if u = ∅ then c a else 0) =
    cumulantOf m' (insert a u) at heq
  rw [if_neg hu0, sub_zero] at heq
  change cumulantOf m (insert a u) = cumulantOf m' (insert a u) at heq
  simpa only [hsu] using heq.symm

theorem jointCumulant_sub_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ}
    (X : Fin (k + 2) → Ω → ℝ) (hX : ∀ B : Finset (Fin (k + 2)), Integrable (fun ω => ∏ i ∈ B, X i ω) μ)
    (c : Fin (k + 2) → ℝ) : jointCumulant μ (fun i ω => X i ω - c i) = jointCumulant μ X := by
  classical
  simp_rw [jointCumulant_eq_cumulantOf]
  refine cumulantOf_sub_const (by simp) c ?_ ?_
  · intro B
    simp_rw [sub_eq_add_neg, Finset.prod_add]
    rw [integral_finset_sum _ (fun T _ => (hX T).mul_const _)]
    simp only [integral_mul_const]
  · simp only [Finset.card_univ, Fintype.card_fin]
    omega

private theorem cumulantShift_prod_cons_mem {Ω : Type*} {k : ℕ}
    (Y : Ω → ℝ) (X : Fin k → Ω → ℝ) {B : Finset (Fin (k + 1))}
    (hB : (0 : Fin (k + 1)) ∈ B) (ω : Ω) :
    (∏ i ∈ B, (Fin.cons Y X : Fin (k + 1) → Ω → ℝ) i ω) =
      Y ω * ∏ j ∈ oldPart (Fin.succEmb k) B, X j ω := by
  classical
  let e : Fin k ↪ Fin (k + 1) := Fin.succEmb k
  have he : ∀ j, e j ≠ (0 : Fin (k + 1)) := by
    intro j
    exact Fin.succ_ne_zero j
  have hcover : B ⊆ insert 0 ((Finset.univ : Finset (Fin k)).map e) := by
    intro i _
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_map_of_mem e (Finset.mem_univ j))
  have hshape :
      insert 0 ((oldPart e B).map e) = B :=
    insert_map_oldPart (e := e) (a := 0) (s := Finset.univ) he hcover hB
  have hz : (0 : Fin (k + 1)) ∉ (oldPart e B).map e := by
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
    exact he j hj
  calc
    (∏ i ∈ B, (Fin.cons Y X : Fin (k + 1) → Ω → ℝ) i ω) =
        ∏ i ∈ insert 0 ((oldPart e B).map e),
          (Fin.cons Y X : Fin (k + 1) → Ω → ℝ) i ω :=
      congrArg
        (fun C : Finset (Fin (k + 1)) =>
          ∏ i ∈ C, (Fin.cons Y X : Fin (k + 1) → Ω → ℝ) i ω)
        hshape.symm
    _ = Y ω * ∏ j ∈ oldPart (Fin.succEmb k) B, X j ω := by
      rw [Finset.prod_insert hz, Finset.prod_map]
      simp [e]

/-- A joint cumulant is linear in its first variable. -/
theorem jointCumulant_cons_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ}
    {α : Type*} (s : Finset α) (a : α → ℝ) (G : α → Ω → ℝ) (X : Fin k → Ω → ℝ)
    (hX : ∀ x ∈ s, ∀ B : Finset (Fin k), Integrable (fun ω => G x ω * ∏ i ∈ B, X i ω) μ) :
    jointCumulant μ (Fin.cons (fun ω => ∑ x ∈ s, a x * G x ω) X : Fin (k + 1) → Ω → ℝ)
      = ∑ x ∈ s, a x * jointCumulant μ (Fin.cons (G x) X : Fin (k + 1) → Ω → ℝ) := by
  classical
  simp_rw [jointCumulant_eq_cumulantOf]
  unfold cumulantOf
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro π _
  obtain ⟨B, hB, h0B⟩ :=
    π.exists_mem (Finset.mem_univ (0 : Fin (k + 1)))
  let M : (Ω → ℝ) → Finset (Fin (k + 1)) → ℝ :=
    fun Z D => ∫ ω, ∏ i ∈ D, (Fin.cons Z X : Fin (k + 1) → Ω → ℝ) i ω ∂μ
  let Y : Ω → ℝ := fun ω => ∑ x ∈ s, a x * G x ω
  change cumulantCoeff π.parts.card * (∏ D ∈ π.parts, M Y D) =
    ∑ x ∈ s, a x * (cumulantCoeff π.parts.card * ∏ D ∈ π.parts, M (G x) D)
  have hprod (Z : Ω → ℝ) :
      (∏ D ∈ π.parts, M Z D) =
        M Z B * ∏ D ∈ π.parts.erase B, M Z D := by
    calc
      (∏ D ∈ π.parts, M Z D) =
          ∏ D ∈ insert B (π.parts.erase B), M Z D := by
        rw [Finset.insert_erase hB]
      _ = M Z B * ∏ D ∈ π.parts.erase B, M Z D :=
        Finset.prod_insert (Finset.notMem_erase B π.parts)
  have hrest (Z : Ω → ℝ) :
      (∏ D ∈ π.parts.erase B, M Z D) =
        ∏ D ∈ π.parts.erase B, M (fun _ => 0) D := by
    apply Finset.prod_congr rfl
    intro D hD
    have hzD : (0 : Fin (k + 1)) ∉ D := by
      intro h0D
      exact (Finset.ne_of_mem_erase hD)
        (π.eq_of_mem_parts (Finset.mem_of_mem_erase hD) hB h0D h0B)
    dsimp only [M]
    apply integral_congr_ae
    filter_upwards [] with ω
    apply Finset.prod_congr rfl
    intro i hi
    cases i using Fin.cases with
    | zero => exact (hzD hi).elim
    | succ j => simp only [Fin.cons_succ]
  have hmarked (Z : Ω → ℝ) :
      M Z B =
        ∫ ω, Z ω * ∏ j ∈ oldPart (Fin.succEmb k) B, X j ω ∂μ := by
    dsimp only [M]
    apply integral_congr_ae
    filter_upwards [] with ω
    exact cumulantShift_prod_cons_mem Z X h0B ω
  have hlinear : M Y B = ∑ x ∈ s, a x * M (G x) B := by
    simp_rw [hmarked]
    dsimp only [Y]
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [integral_finset_sum _
      (fun x hx => (hX x hx (oldPart (Fin.succEmb k) B)).const_mul (a x))]
    simp only [integral_const_mul]
  simp_rw [hprod, hrest]
  rw [hlinear]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

end IsingMag
