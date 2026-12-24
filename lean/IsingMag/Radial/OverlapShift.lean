-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PointShift

/-!
# The shift bound for the scaled moments at nonnegative fields

The bounds of `IsingMag.Lattice.PointShift` for the field `t / s_R` with `t ≥ 0`, so in particular for
the critical model at zero field: near a tuple of distinct points that a plane splits, a shift of the
group beyond the plane by `m` steps changes the scaled moment by at most a constant times `m / R`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ β : ℝ} {k : ℕ}

/-- The moment of two lists whose sites all have distances of order `R` is bounded on the scale
`b_R`. -/
theorem exists_doubled_bound_of_nonneg (hin : CriticalInputs Δ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R → ∀ (I : Finset (Fin k)) (u w : Fin k → Site),
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → δ * R ≤ ‖u i - u j‖) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → δ * R ≤ ‖w i - w j‖) →
      (∀ i ∈ I, ∀ j ∈ I, δ * R ≤ ‖u i - w j‖) →
      bScale criticalScale R ^ (2 * I.card) *
        stateExpect criticalCoupling (constField (t / criticalScale R))
          (fun σ => (∏ i ∈ I, spin (σ (u i))) * ∏ i ∈ I, spin (σ (w i))) ≤ K := by
  obtain ⟨C, hC, hbound⟩ := exists_moment_bound hin (add_pos_of_nonneg_of_pos ht one_pos)
  have hD : 0 ≤ δ ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hδ.le _
  refine ⟨C ^ (2 * k) * ((Fintype.card (Fin k ⊕ₗ Fin k)).factorial
    * (1 + δ ^ (-(3 / 2) : ℝ)) ^ (2 * k)), by positivity, fun R hR I u w hu hw huw => ?_⟩
  have hR0 : 0 < R := by linarith
  let z : Fin k ⊕ₗ Fin k → Site := fun p => Sum.elim u w (ofLex p)
  let J : Finset (Fin k ⊕ₗ Fin k) := (I.disjSum I).map toLex.toEmbedding
  have hcard : J.card = 2 * I.card := by
    rw [Finset.card_map, Finset.card_disjSum, two_mul]
  have hle : I.card ≤ k := (Finset.card_le_univ I).trans (Fintype.card_fin k).le
  have hprod : ∀ σ : Site → Bool, ∏ p ∈ J, spin (σ (z p))
      = (∏ i ∈ I, spin (σ (u i))) * ∏ i ∈ I, spin (σ (w i)) := fun σ => by
    rw [Finset.prod_map, Finset.prod_disjSum]
    rfl
  have hsep : ∀ p ∈ J, ∀ q ∈ J, p ≠ q → δ * R ≤ ‖z p - z q‖ := by
    intro p hp q hq hpq
    obtain ⟨p', hp', rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_map.mp hq
    rcases p' with i | i <;> rcases q' with j | j
    · exact hu i (Finset.inl_mem_disjSum.mp hp') j (Finset.inl_mem_disjSum.mp hq')
        fun h => hpq (by rw [h])
    · exact huw i (Finset.inl_mem_disjSum.mp hp') j (Finset.inr_mem_disjSum.mp hq')
    · have h := huw j (Finset.inl_mem_disjSum.mp hq') i (Finset.inr_mem_disjSum.mp hp')
      rw [norm_sub_rev] at h
      exact h
    · exact hw i (Finset.inr_mem_disjSum.mp hp') j (Finset.inr_mem_disjSum.mp hq')
        fun h => hpq (by rw [h])
  have h1 := (hbound R t hR ht (le_add_of_nonneg_right zero_le_one) (Fin k ⊕ₗ Fin k) z J).2
  simp only [hprod] at h1
  rw [hcard] at h1
  refine h1.trans (mul_le_mul (pow_le_pow_right₀ hC (by omega)) ?_ ?_ (by positivity))
  · refine (pairingWeight_le_of_separated hR0 hδ z J hsep).trans ?_
    rw [hcard]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity)
  · exact pairingSum_nonneg (fun _ _ => zero_le_one.trans (one_le_pairWeight hR0.le _))
      (fun _ => zero_le_one) _

/-- The shift bound for two groups of sites on the two sides of a slab.  The plane of the reflection
passes through the site `p`.  All sites have mutual distances at least `δ R`, the first group has height
at most `height p - δ R`, the second one at least `height p + 2 n + δ R`. -/
theorem shift_of_gap_of_nonneg (hin : CriticalInputs Δ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R → ∀ (D : Finset (Fin 3)), D.Nonempty → D.card ≤ 2 →
      ∀ (B : Finset (Fin k)) (z : Fin k → Site) (p : Site) (n : ℕ),
        (∀ i j, i ≠ j → δ * R ≤ ‖z i - z j‖) →
        (∀ i, i ∉ B → (height D (z i) : ℝ) + δ * R ≤ height D p) →
        (∀ i ∈ B, (height D p : ℝ) + 2 * n + δ * R ≤ height D (z i)) →
        ∀ m : ℕ, |scaledMoment R t (shiftGroup B D m z) Finset.univ
          - scaledMoment R t z Finset.univ| ≤ K * (m / (n + 1)) := by
  obtain ⟨K, hK, hdouble⟩ := exists_doubled_bound_of_nonneg hin ht k hδ
  refine ⟨K, hK, fun R hR D hne hD B z p n hsep hlow hhigh m => ?_⟩
  have hβ := criticalCoupling_nonneg
  have hplus := hin.basic.1
  have hR0 : 0 < R := by linarith
  have hδR : 0 < δ * R := by positivity
  obtain ⟨θ, v, hθ⟩ := exists_direction hβ hplus hne hD
  set h : ℝ := t / criticalScale R
  have hinv := (hθ.shift h).involutive
  have hv : (0 : ℤ) ≤ height D v ∧ height D v ≤ 2 := by
    have h1 : height D v = D.card := by
      rw [height, Finset.sum_congr rfl fun c hc => by rw [hθ.step c, ite_eq_left hc]]
      simp
    rw [h1]
    exact ⟨by positivity, by exact_mod_cast hD⟩
  have hnv : height D (n • v) = n * height D v := by
    simp [height, Finset.mul_sum]
  -- the two groups, seen from the plane
  let a : Fin k → Site := fun i => θ (z i - p)
  let b : Fin k → Site := fun i => z i - p - n • v
  let F : (Site → Bool) → ℝ := fun σ => ∏ i ∈ Bᶜ, spin (σ (a i))
  let G : (Site → Bool) → ℝ := fun σ => ∏ i ∈ B, spin (σ (b i))
  have ha : ∀ i ∈ Bᶜ, δ * R ≤ (height D (a i) : ℝ) := fun i hi => by
    have h1 := hlow i (Finset.mem_compl.mp hi)
    simp only [a, hθ.height_reflect, height_sub]
    push_cast
    linarith
  have hb : ∀ i ∈ B, δ * R ≤ (height D (b i) : ℝ) := fun i hi => by
    have h1 := hhigh i hi
    have h2 : (height D v : ℝ) ≤ 2 := by exact_mod_cast hv.2
    have h3 : (n : ℝ) * height D v ≤ n * 2 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
    simp only [b, height_sub, hnv]
    push_cast
    linarith
  have hFdep : DependsOn F {x | 0 ≤ height D x} := dependsOn_prod_spin _ _ fun i hi => by
    have h1 : (0 : ℝ) ≤ height D (a i) := hδR.le.trans (ha i hi)
    exact_mod_cast h1
  have hGdep : DependsOn G {x | 0 ≤ height D x} := dependsOn_prod_spin _ _ fun i hi => by
    have h1 : (0 : ℝ) ≤ height D (b i) := hδR.le.trans (hb i hi)
    exact_mod_cast h1
  have hFc : Continuous F := continuous_finsetProd _ fun i _ => continuous_spin_apply _
  have hGc : Continuous G := continuous_finsetProd _ fun i _ => continuous_spin_apply _
  -- the reflected form gives the moments
  have hmoment : ∀ l : ℕ, shiftForm criticalCoupling h θ v F G (n + l)
      = stateExpect criticalCoupling (constField h)
          fun σ => ∏ i, spin (σ (shiftGroup B D l z i)) := fun l => by
    have hcont : Continuous fun σ : Site → Bool => ∏ i, spin (σ (shiftGroup B D l z i)) :=
      continuous_finsetProd _ fun i _ => continuous_spin_apply _
    rw [stateExpect_translate hβ hplus h p hcont, shiftForm]
    congr 1
    funext σ
    rw [← Finset.prod_compl_mul_prod B]
    have hlv : ∀ c, (l • v) c = if c ∈ D then (l : ℤ) else 0 := fun c => by
      rw [Pi.smul_apply, hθ.step c]
      split_ifs <;> simp
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      have h1 : θ (a i) = shiftGroup B D l z i - p := by
        simp only [a, hinv (z i - p)]
        funext c
        simp [shiftGroup, Finset.mem_compl.mp hi]
      change spin (σ (θ (a i))) = _
      rw [h1]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have h1 : b i + (n + l) • v = shiftGroup B D l z i - p := by
        funext c
        have h2 := hlv c
        simp only [b, add_smul, Pi.add_apply, Pi.sub_apply, shiftGroup, hi, true_and, h2]
        ring
      change spin (σ (b i + (n + l) • v)) = _
      rw [h1]
  have hzero : shiftGroup B D ((0 : ℕ) : ℤ) z = z := by
    funext i c
    simp [shiftGroup]
  -- the two norms are moments of doubled lists
  have hnorm : ∀ (I : Finset (Fin k)) (x : Fin k → Site),
      (∀ i ∈ I, δ * R ≤ (height D (x i) : ℝ)) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → δ * R ≤ ‖x i - x j‖) →
      bScale criticalScale R ^ (2 * I.card) *
        shiftForm criticalCoupling h θ v (fun σ => ∏ i ∈ I, spin (σ (x i)))
          (fun σ => ∏ i ∈ I, spin (σ (x i))) 0 ≤ K := by
    intro I x hx hxx
    rw [IsShiftReflection.shiftForm_zero]
    refine hdouble R hR I (fun i => θ (x i)) x (fun i hi j hj hij => ?_) hxx fun i hi j hj => ?_
    · exact (hxx i hi j hj hij).trans (hθ.le_norm _ _)
    · have h1 := abs_height_le hD (θ (x i) - x j)
      rw [height_sub, hθ.height_reflect] at h1
      push_cast at h1
      have h2 := (abs_le.mp h1).1
      have h3 := hx i hi
      have h4 := hx j hj
      linarith
  have hFnorm := hnorm Bᶜ a ha fun i _ j _ hij => by
    refine (hsep i j hij).trans (le_trans (le_of_eq ?_) (hθ.le_norm (z i - p) (z j - p)))
    rw [sub_sub_sub_cancel_right]
  have hGnorm := hnorm B b hb fun i _ j _ hij => by
    refine (hsep i j hij).trans (le_of_eq ?_)
    simp only [b, sub_sub_sub_cancel_right]
  -- the shift bound
  have key := (hθ.shift h).abs_sub_le hβ hplus hFdep hFc hGdep hGc n m
  have h0 := hmoment 0
  rw [add_zero, hzero] at h0
  rw [h0, hmoment m] at key
  set X := shiftForm criticalCoupling h θ v F F 0
  set Y := shiftForm criticalCoupling h θ v G G 0
  set s := bScale criticalScale R
  have hs : 0 ≤ s := bScale_nonneg hR0.le
  have hcard : (Finset.univ : Finset (Fin k)).card = Bᶜ.card + B.card := by
    rw [Finset.card_compl, Finset.card_univ]
    have := Finset.card_le_univ B
    omega
  have hroot : ∀ (j : ℕ) (x : ℝ), s ^ (2 * j) * x ≤ K → s ^ j * √x ≤ √K := fun j x hx => by
    have h1 : s ^ j * √x = √(s ^ (2 * j) * x) := by
      rw [Real.sqrt_mul (by positivity), mul_comm 2 j, pow_mul, Real.sqrt_sq (by positivity)]
    rw [h1]
    exact Real.sqrt_le_sqrt hx
  have hmn : (0 : ℝ) ≤ m / (n + 1) := by positivity
  have hstate : ∀ z' : Fin k → Site, scaledMoment R t z' Finset.univ
      = s ^ (Finset.univ : Finset (Fin k)).card * stateExpect criticalCoupling (constField h)
          fun σ => ∏ i, spin (σ (z' i)) := fun z' => rfl
  rw [hstate, hstate, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
  calc s ^ (Finset.univ : Finset (Fin k)).card * |_|
      ≤ s ^ (Finset.univ : Finset (Fin k)).card * (m / (n + 1) * √X * √Y) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = (s ^ Bᶜ.card * √X) * (s ^ B.card * √Y) * (m / (n + 1)) := by rw [hcard, pow_add]; ring
    _ ≤ √K * √K * (m / (n + 1)) := mul_le_mul_of_nonneg_right
        (mul_le_mul (hroot _ _ hFnorm) (hroot _ _ hGnorm) (by positivity) (Real.sqrt_nonneg _)) hmn
    _ = K * (m / (n + 1)) := by rw [Real.mul_self_sqrt hK]

theorem moment_shift_of_nonneg (hin : CriticalInputs Δ) {t : ℝ} (ht : 0 ≤ t) (y : Fin k → Fin 3 → ℝ)
    (hy : Function.Injective y) (D : Finset (Fin 3)) (hne : D.Nonempty) (hD : D.card ≤ 2) (a : ℝ)
    (ha : ∀ i, ∑ c ∈ D, y i c ≠ a) :
    ShiftBound (fun R z => scaledMoment R t z Finset.univ) y D a := by
  set q : Fin k → ℝ := fun i => ∑ c ∈ D, y i c
  obtain ⟨γ, hγ, hγq⟩ := exists_pos_le (fun i => |q i - a|) fun i => abs_pos.mpr (sub_ne_zero.mpr (ha i))
  obtain ⟨δ, hδ, hδy⟩ := exists_pos_le (fun p : {p : Fin k × Fin k // p.1 ≠ p.2} =>
    ‖y p.1.1 - y p.1.2‖) fun p => norm_pos_iff.mpr (sub_ne_zero.mpr (hy.ne p.2))
  set d : ℝ := min (γ / 8) (δ / 2) with hd
  have hd0 : 0 < d := lt_min (by positivity) (by positivity)
  obtain ⟨K, hK, hshift⟩ := shift_of_gap_of_nonneg hin ht k hd0
  obtain ⟨c₀, hc₀⟩ := hne
  refine ⟨K * (8 / γ) + 1, min (γ / 8) (δ / 4), max 1 (8 / γ), by positivity,
    lt_min (by positivity) (by positivity), by positivity, fun R hR z hz m _ => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hRγ : 1 ≤ γ / 8 * R := by
    have h1 := (le_max_right _ _).trans hR
    rw [div_le_iff₀ hγ] at h1
    linarith
  have hη1 : min (γ / 8) (δ / 4) * R ≤ γ / 8 * R :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hR0.le
  have hη2 : min (γ / 8) (δ / 4) * R ≤ δ / 4 * R :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hR0.le
  have hd1 : d * R ≤ γ / 8 * R := mul_le_mul_of_nonneg_right (min_le_left _ _) hR0.le
  have hd2 : d * R ≤ δ / 2 * R := mul_le_mul_of_nonneg_right (min_le_right _ _) hR0.le
  -- the heights of the sites
  have hheight : ∀ i, |(height D (z i) : ℝ) - R * q i| ≤ γ / 4 * R := fun i => by
    have h1 : (height D (z i) : ℝ) - R * q i = ∑ c ∈ D, ((z i c : ℝ) - R * y i c) := by
      simp only [height, q, Finset.sum_sub_distrib, Finset.mul_sum]
      push_cast
      rfl
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul D _ (γ / 8 * R)
      fun c _ => (hz i c).trans hη1).trans ?_)
    rw [nsmul_eq_mul]
    have h2 : (D.card : ℝ) ≤ 2 := by exact_mod_cast hD
    have h3 : 0 ≤ γ / 8 * R := by positivity
    nlinarith
  -- the plane and the number of steps
  set H : ℤ := ⌊(a - γ / 4) * R⌋
  let p : Site := Pi.single c₀ H
  have hp : height D p = H := by
    simp only [height, p]
    rw [Finset.sum_eq_single c₀ (fun c _ hc => Pi.single_eq_of_ne hc _) fun h => absurd hc₀ h,
      Pi.single_eq_same]
  have hH1 : (H : ℝ) ≤ (a - γ / 4) * R := Int.floor_le _
  have hH2 : (a - γ / 4) * R < H + 1 := Int.lt_floor_add_one _
  set n : ℕ := ⌊γ / 8 * R⌋₊
  have hn1 : (n : ℝ) ≤ γ / 8 * R := Nat.floor_le (by positivity)
  have hn2 : γ / 8 * R < n + 1 := Nat.lt_floor_add_one _
  have key := hshift R hR1 D ⟨c₀, hc₀⟩ hD (beyond y D a) z p n (fun i j hij => ?_) (fun i hi => ?_)
    (fun i hi => ?_) m
  · refine key.trans ?_
    have h1 : (m : ℝ) / (n + 1) ≤ 8 / γ * (m / R) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : γ * R ≤ 8 * (n + 1) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h2 : (0 : ℝ) ≤ m / R := by positivity
    calc K * (m / (n + 1)) ≤ K * (8 / γ * (m / R)) := mul_le_mul_of_nonneg_left h1 hK
      _ ≤ (K * (8 / γ) + 1) * (m / R) := by rw [add_mul, mul_assoc]; linarith
  · -- distances
    have h1 : δ ≤ ‖y i - y j‖ := hδy ⟨(i, j), hij⟩
    obtain ⟨c, hc⟩ : ∃ c, δ ≤ |y i c - y j c| := by
      by_contra hno
      push Not at hno
      exact absurd h1 (not_le.mpr ((pi_norm_lt_iff hδ).mpr fun c => hno c))
    have h2 : |(z i c : ℝ) - z j c| ≤ ‖z i - z j‖ := by
      have h3 := norm_le_pi_norm (z i - z j) c
      rw [Int.norm_eq_abs, Pi.sub_apply] at h3
      push_cast at h3
      exact h3
    have h4 := abs_le.mp ((hz i c).trans hη2)
    have h5 := abs_le.mp ((hz j c).trans hη2)
    have h6 : R * |y i c - y j c| ≤ |(z i c : ℝ) - z j c| + δ / 2 * R := by
      rw [← abs_of_pos hR0, ← abs_mul, abs_of_pos hR0]
      have h7 : R * (y i c - y j c) = ((z i c : ℝ) - z j c)
          - (((z i c : ℝ) - R * y i c) - ((z j c : ℝ) - R * y j c)) := by ring
      rw [h7]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_le]
      constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
    have h8 : R * δ ≤ R * |y i c - y j c| := mul_le_mul_of_nonneg_left hc hR0.le
    linarith
  · -- the group on this side
    have h1 : q i < a := lt_of_le_of_ne (not_lt.mp fun h => hi (by simpa [beyond] using h)) (ha i)
    have h2 : q i ≤ a - γ := by
      have h3 := hγq i
      rw [abs_of_neg (by linarith)] at h3
      linarith
    have h4 := (abs_le.mp (hheight i)).2
    rw [hp]
    nlinarith [mul_le_mul_of_nonneg_left h2 hR0.le]
  · -- the group beyond the plane
    have h1 : a < q i := by simpa [beyond] using hi
    have h2 : a + γ ≤ q i := by
      have h3 := hγq i
      rw [abs_of_pos (by linarith)] at h3
      linarith
    have h4 := (abs_le.mp (hheight i)).1
    rw [hp]
    nlinarith [mul_le_mul_of_nonneg_left h2 hR0.le]

/-- The scaled moments at a nonnegative field satisfy the two hypotheses of `exists_limit_near`. -/
theorem moment_shiftFamily_of_nonneg (hin : CriticalInputs Δ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ShiftFamily fun R (z : Fin k → Site) => scaledMoment R t z Finset.univ :=
  ⟨moment_shift_of_nonneg hin ht, moment_average hin t⟩

end IsingMag
