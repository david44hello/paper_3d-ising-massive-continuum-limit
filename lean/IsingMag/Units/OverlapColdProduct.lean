-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.OverlapBracket
public import IsingMag.Radial.Mixing

/-!
# Products of overlaps of two copies close to the critical state

Products of overlaps with tests in separated balls are close to products of sums of products of smears, with the
same polynomials for the field and for the lattice, along every family close to the critical state.  Functions of the
spins in separated balls are independent up to a constant, for both copies and at all couplings up to `β_c`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E : ℝ}

/-- A conditional-mean bound gives a bound for a joint mean against a nonnegative local function. -/
private theorem overlap_couplingMean_mul_le_of_predict
    {J : Site → Site → ℝ} (hJ : IsCoupling 0 criticalCoupling J)
    {S : Finset Site} {f g : (Site → Bool) → ℝ}
    (hf : IsLocal f) (hg : IsLocal g)
    (hgS : DependsOn g (S : Set Site)) (hg0 : ∀ σ, 0 ≤ g σ)
    {C : ℝ}
    (hpred : ∀ τ, |predict J S f τ| ≤ C * couplingMean J (fun σ => |f σ|)) :
    (couplingMean J fun σ => f σ * g σ)
      ≤ C * (couplingMean J (fun σ => |f σ|) * couplingMean J g) := by
  calc
    (couplingMean J fun σ => f σ * g σ)
        = couplingMean J (fun σ => predict J S f σ * g σ) :=
      (couplingMean_predict_mul hJ hf hgS).symm
    _ ≤ couplingMean J
        (fun σ => (C * couplingMean J (fun τ => |f τ|)) * g σ) := by
      refine couplingMean_mono J
        ((isLocal_predict J S f).mul' hg)
        (hg.const_mul' (C * couplingMean J (fun τ => |f τ|))) ?_
      intro σ
      exact mul_le_mul_of_nonneg_right
        ((le_abs_self (predict J S f σ)).trans (hpred σ)) (hg0 σ)
    _ = C * (couplingMean J (fun σ => |f σ|) * couplingMean J g) := by
      rw [couplingMean_const_mul, mul_assoc]

/-- The supplied odds bound controls the joint mean of two separated nonnegative local functions,
uniformly over the admissible couplings. -/
private theorem overlap_exists_couplingMean_mul_le
    (hodds : WeakOdds) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) :
    ∃ C : ℝ, 0 < C ∧
      ∀ J, IsCoupling 0 criticalCoupling J →
      ∀ (B S : Finset Site) (L : ℕ), 1 ≤ L →
        (∀ b ∈ B, ∀ b' ∈ B, dist b b' ≤ C₁ * L) →
        (∀ b ∈ B, ∀ d ∈ S, c₁ * L ≤ dist b d) →
        ∀ f g : (Site → Bool) → ℝ,
          IsLocal f → IsLocal g →
          DependsOn f (B : Set Site) → DependsOn g (S : Set Site) →
          (∀ σ, 0 ≤ f σ) → (∀ σ, 0 ≤ g σ) →
          (couplingMean J fun σ => f σ * g σ)
            ≤ C * (couplingMean J f * couplingMean J g) := by
  obtain ⟨C, hC, hpred⟩ := exists_predict_le_bounded hodds hc₁ hC₁
  refine ⟨C, hC, ?_⟩
  intro J hJ B S L hL hdiam hsep f g hf hg hfB hgS hf0 hg0
  have hbound := overlap_couplingMean_mul_le_of_predict hJ hf hg hgS hg0
    (hpred J hJ B S L hL hdiam hsep f hfB)
  have habs : (fun σ => |f σ|) = f :=
    funext fun σ => abs_of_nonneg (hf0 σ)
  simpa only [habs] using hbound

/-- Iterating a joint-mean bound gives a product bound. The step hypothesis is stated for every
subfamily so that this applies after establishing the two-copy spatial mixing estimate. -/
private theorem overlap_integral_prod_le
    {Ω κ : Type*} [MeasurableSpace Ω] [DecidableEq κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : κ → Ω → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ j ω, 0 ≤ F j ω)
    (hstep : ∀ (s : Finset κ) (j : κ), j ∉ s →
      (∫ ω, F j ω * (∏ k ∈ s, F k ω) ∂μ) ≤
        C * ((∫ ω, F j ω ∂μ) * (∫ ω, (∏ k ∈ s, F k ω) ∂μ)))
    (s : Finset κ) :
    (∫ ω, (∏ j ∈ s, F j ω) ∂μ) ≤
      C ^ s.card * ∏ j ∈ s, (∫ ω, F j ω ∂μ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert j s hj ih =>
      have hmean : 0 ≤ ∫ ω, F j ω ∂μ :=
        integral_nonneg (hF j)
      calc
        (∫ ω, (∏ k ∈ insert j s, F k ω) ∂μ)
            = ∫ ω, F j ω * (∏ k ∈ s, F k ω) ∂μ := by
              simp only [Finset.prod_insert hj]
        _ ≤ C * ((∫ ω, F j ω ∂μ) *
            (∫ ω, (∏ k ∈ s, F k ω) ∂μ)) :=
          hstep s j hj
        _ ≤ C * ((∫ ω, F j ω ∂μ) *
            (C ^ s.card * ∏ k ∈ s, (∫ ω, F k ω ∂μ))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ih hmean) hC
        _ = C ^ (insert j s).card *
            ∏ k ∈ insert j s, (∫ ω, F k ω ∂μ) := by
          rw [Finset.card_insert_of_notMem hj, Finset.prod_insert hj, pow_succ]
          ring

/-! ### Functions of two copies in separated balls -/

theorem FarPair.mono {S T : Set Site} {H : (Fin 2 → Site → Bool) → ℝ} (h : FarPair S H) (hST : S ⊆ T) : FarPair T H where
  cont := h.cont
  loc_left := h.loc_left
  dep_left τ := dependsOn_mono (h.dep_left τ) hST
  loc_right := h.loc_right
  dep_right σ := dependsOn_mono (h.dep_right σ) hST

theorem farPair_const (S : Set Site) (c : ℝ) : FarPair S fun _ => c where
  cont := continuous_const
  loc_left _ := isLocal_const c
  dep_left _ := fun _ _ _ => rfl
  loc_right _ := isLocal_const c
  dep_right _ := fun _ _ _ => rfl

theorem FarPair.prod {κ : Type*} {S : Set Site} (s : Finset κ) {H : κ → (Fin 2 → Site → Bool) → ℝ}
    (h : ∀ k ∈ s, FarPair S (H k)) : FarPair S fun σ => ∏ k ∈ s, H k σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using farPair_const S 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).comp₂ (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
      (φ := fun x y => x * y) (by fun_prop)

theorem FarPair.sq {S : Set Site} {H : (Fin 2 → Site → Bool) → ℝ} (h : FarPair S H) : FarPair S fun σ => H σ ^ 2 :=
  h.comp₂ h (φ := fun x _ => x ^ 2) (by fun_prop)

/-- Two nonnegative functions of two copies in separated sets. -/
private theorem overlap_pair_mixing (hodds : WeakOdds) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 ≤ β → β ≤ criticalCoupling → ∀ (B S : Finset Site) (L : ℕ), 1 ≤ L →
      (∀ b ∈ B, ∀ b' ∈ B, dist b b' ≤ C₁ * L) → (∀ b ∈ B, ∀ d ∈ S, c₁ * L ≤ dist b d) →
        ∀ H K : (Fin 2 → Site → Bool) → ℝ, FarPair (B : Set Site) H → FarPair (S : Set Site) K →
          (∀ σ, 0 ≤ H σ) → (∀ σ, 0 ≤ K σ) →
            ∫ σ, H σ * K σ ∂pairLaw β ≤ C * ((∫ σ, H σ ∂pairLaw β) * ∫ σ, K σ ∂pairLaw β) := by
  classical
  obtain ⟨C, hC, hmix⟩ := overlap_exists_couplingMean_mul_le hodds hc₁ hC₁
  refine ⟨C * C, by positivity, fun β h0 h1 B S L hL hdiam hsep H K hH hK hH0 hK0 => ?_⟩
  have hJ : IsCoupling 0 criticalCoupling (coupling β) := isCoupling_coupling h0 h1
  have hm := hmix _ hJ B S L hL hdiam hsep
  set h : (Site → Bool) → ℝ := fun σ => couplingMean (coupling β) fun τ => H (twoConf σ τ) with hh
  set k : (Site → Bool) → ℝ := fun σ => couplingMean (coupling β) fun τ => K (twoConf σ τ) with hk
  have hhB : DependsOn h (B : Set Site) := fun σ σ' hs =>
    congrArg (couplingMean (coupling β)) (funext fun τ => hH.dep_left τ hs)
  have hkS : DependsOn k (S : Set Site) := fun σ σ' hs =>
    congrArg (couplingMean (coupling β)) (funext fun τ => hK.dep_left τ hs)
  have hHK : DependsOn (fun σ => couplingMean (coupling β) fun τ => H (twoConf σ τ) * K (twoConf σ τ))
      ((B ∪ S : Finset Site) : Set Site) := fun σ σ' hs =>
    congrArg (couplingMean (coupling β)) (funext fun τ => by
      rw [show H (twoConf σ τ) = H (twoConf σ' τ) from hH.dep_left τ fun x hx => hs x (by
          rw [Finset.coe_union]; exact Or.inl hx),
        show K (twoConf σ τ) = K (twoConf σ' τ) from hK.dep_left τ fun x hx => hs x (by
          rw [Finset.coe_union]; exact Or.inr hx)])
  have hhl := isLocal_of_dependsOn hhB
  have hkl := isLocal_of_dependsOn hkS
  rw [integral_pairLaw (F := fun σ => H σ * K σ) (hH.cont.mul hK.cont), integral_pairLaw hH.cont, integral_pairLaw hK.cont]
  calc (couplingMean (coupling β) fun σ => couplingMean (coupling β) fun τ => H (twoConf σ τ) * K (twoConf σ τ))
      ≤ couplingMean (coupling β) fun σ => C * (h σ * k σ) :=
        couplingMean_mono _ (isLocal_of_dependsOn hHK) ((hhl.mul' hkl).const_mul' C) fun σ =>
          hm _ _ (hH.loc_right σ) (hK.loc_right σ) (hH.dep_right σ) (hK.dep_right σ) (fun τ => hH0 _) fun τ => hK0 _
    _ = C * couplingMean (coupling β) fun σ => h σ * k σ := couplingMean_const_mul _ _ _
    _ ≤ C * (C * (couplingMean (coupling β) h * couplingMean (coupling β) k)) :=
        mul_le_mul_of_nonneg_left (hm h k hhl hkl hhB hkS (fun σ => couplingMean_nonneg _ fun τ => hH0 _)
          fun σ => couplingMean_nonneg _ fun τ => hK0 _) hC.le
    _ = _ := by ring

/-- The sites of a scaled ball. -/
private theorem overlap_exists_ballSites (x : Space) (r : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ B : Finset Site, ∀ y, y ∈ B ↔ scaled R y ∈ Metric.ball x r := by
  classical
  refine ⟨(siteBall 0 (‖x‖ + r) R).filter fun y => scaled R y ∈ Metric.ball x r, fun y => ?_⟩
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro hy
  refine mem_siteBall hR ?_
  rw [sub_zero]
  have h1 := mem_ball_iff_norm.mp hy
  calc ‖scaled R y‖ = ‖x + (scaled R y - x)‖ := by rw [add_sub_cancel]
    _ ≤ ‖x‖ + ‖scaled R y - x‖ := norm_add_le _ _
    _ ≤ ‖x‖ + r := by linarith

/-- Products of nonnegative functions of two copies in separated balls. -/
private theorem overlap_prod_mixing (hodds : WeakOdds) {m : ℕ} {x : Fin m → Space} {r : ℝ} (hr : 0 < r)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (x i) (2 * r)) (Metric.closedBall (x j) (2 * r))) :
    ∃ C : ℝ, 0 < C ∧ ∀ β R : ℝ, 0 ≤ β → β ≤ criticalCoupling → 1 ≤ R → ∀ H : Fin m → (Fin 2 → Site → Bool) → ℝ,
      (∀ j, FarPair {y | scaled R y ∈ Metric.ball (x j) r} (H j)) → (∀ j σ, 0 ≤ H j σ) →
        ∫ σ, ∏ j, H j σ ∂pairLaw β ≤ C * ∏ j, ∫ σ, H j σ ∂pairLaw β := by
  classical
  obtain ⟨δ, hδ, hgap⟩ := exists_ball_gap x hdisj
  obtain ⟨C, hC, hmix⟩ := overlap_pair_mixing hodds (c₁ := δ / 4) (C₁ := 2 * r) (by positivity) (by positivity)
  refine ⟨C ^ (Finset.univ : Finset (Fin m)).card, by positivity, fun β R h0 h1 hR H hH hH0 => ?_⟩
  have hR0 : 0 < R := by linarith
  choose B hB using fun j => overlap_exists_ballSites (x j) r hR0
  have hBs : ∀ j, (B j : Set Site) = {y | scaled R y ∈ Metric.ball (x j) r} := fun j => by
    ext y
    exact hB j y
  have hH' : ∀ j, FarPair (B j : Set Site) (H j) := fun j => by rw [hBs]; exact hH j
  have hL1 : R ≤ ⌈R⌉₊ := Nat.le_ceil R
  have hL2 : (⌈R⌉₊ : ℝ) ≤ 2 * R := by linarith [(Nat.ceil_lt_add_one hR0.le).le]
  refine overlap_integral_prod_le H hC.le hH0 (fun s j hj => ?_) Finset.univ
  refine hmix β h0 h1 (B j) (s.biUnion B) ⌈R⌉₊ (Nat.one_le_ceil_iff.mpr hR0) (fun b hb b' hb' => ?_)
    (fun b hb d hd => ?_) (H j) _ (hH' j)
    (FarPair.prod s fun k hk => (hH' k).mono fun y hy => Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨k, hk, hy⟩)) (hH0 j)
    fun σ => Finset.prod_nonneg fun k _ => hH0 k σ
  · have h2 := (dist_scaled_bounds hR0 b b').1
    have h3 : dist (scaled R b) (scaled R b') ≤ 2 * r := by
      have h4 := Metric.mem_ball.mp ((hB j b).mp hb)
      have h5 := Metric.mem_ball.mp ((hB j b').mp hb')
      linarith [dist_triangle_right (scaled R b) (scaled R b') (x j)]
    calc dist b b' ≤ R * (2 * r) := h2.trans (mul_le_mul_of_nonneg_left h3 hR0.le)
      _ = 2 * r * R := by ring
      _ ≤ 2 * r * ⌈R⌉₊ := mul_le_mul_of_nonneg_left hL1 (by positivity)
  · obtain ⟨k, hk, hdk⟩ := Finset.mem_biUnion.mp hd
    have hjk : j ≠ k := fun h => hj (h ▸ hk)
    have hsub : ∀ i, Metric.ball (x i) r ⊆ Metric.closedBall (x i) (2 * r) := fun i =>
      Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
    have h2 := hgap j k hjk _ (hsub j ((hB j b).mp hb)) _ (hsub k ((hB k d).mp hdk))
    have h3 := (dist_scaled_bounds hR0 b d).2
    have h4 : R * δ ≤ 2 * dist b d := (mul_le_mul_of_nonneg_left h2 hR0.le).trans h3
    calc δ / 4 * ⌈R⌉₊ ≤ δ / 4 * (2 * R) := mul_le_mul_of_nonneg_left hL2 (by positivity)
      _ = R * δ / 2 := by ring
      _ ≤ dist b d := by linarith

/-- The mean square distance of two products from the ones of the factors. -/
private theorem overlap_prod_diff_sq_le {β C M ε : ℝ} {m : ℕ} {S : Fin m → Set Site} {F D : Fin m → (Fin 2 → Site → Bool) → ℝ}
    (hF : ∀ j, FarPair (S j) (F j)) (hD : ∀ j, FarPair (S j) (D j)) (hC : 0 < C) (hM : 1 ≤ M) (hε0 : 0 ≤ ε) (hε : ε ≤ 1)
    (hmix : ∀ H : Fin m → (Fin 2 → Site → Bool) → ℝ, (∀ j, FarPair (S j) (H j)) → (∀ j σ, 0 ≤ H j σ) →
      ∫ σ, ∏ j, H j σ ∂pairLaw β ≤ C * ∏ j, ∫ σ, H j σ ∂pairLaw β)
    (hFM : ∀ j, ∫ σ, F j σ ^ 2 ∂pairLaw β ≤ M) (hDε : ∀ j, ∫ σ, D j σ ^ 2 ∂pairLaw β ≤ ε) :
    ∫ σ, (∏ j, (D j σ + F j σ) - ∏ j, F j σ) ^ 2 ∂pairLaw β ≤ 2 ^ m * (2 ^ m * (C * (ε * M ^ m))) := by
  classical
  set P := (Finset.univ : Finset (Fin m)).powerset.erase ∅ with hP
  let h : Finset (Fin m) → Fin m → (Fin 2 → Site → Bool) → ℝ := fun s j => if j ∈ s then D j else F j
  have hh : ∀ s j, FarPair (S j) (h s j) := fun s j => by
    by_cases hj : j ∈ s
    · simp only [h, hj, if_true]; exact hD j
    · simp only [h, hj, if_false]; exact hF j
  have hcard : (P.card : ℝ) ≤ 2 ^ m := by
    have h1 : P.card ≤ 2 ^ m := by
      refine (Finset.card_erase_le).trans (le_of_eq ?_)
      rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast h1
  have hexp : ∀ σ, ∏ j, (D j σ + F j σ) - ∏ j, F j σ = ∑ s ∈ P, ∏ j, h s j σ := fun σ => by
    have h1 : ∏ j, (D j σ + F j σ) = ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset, ∏ j, h s j σ := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.prod_sdiff (Finset.subset_univ s), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun j hj => ?_
        simp only [h, (Finset.mem_sdiff.mp hj).2, if_false]
      · refine Finset.prod_congr rfl fun j hj => ?_
        simp only [h, hj, if_true]
    rw [h1, hP, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
    simp [h]
  have hprodc : ∀ s, Continuous fun σ => (∏ j, h s j σ) ^ 2 := fun s =>
    (continuous_finsetProd _ fun j _ => (hh s j).cont).pow 2
  have hterm : ∀ s ∈ P, ∫ σ, (∏ j, h s j σ) ^ 2 ∂pairLaw β ≤ C * (ε * M ^ m) := fun s hs => by
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hs)
    simp only [← Finset.prod_pow]
    refine (hmix (fun j σ => h s j σ ^ 2) (fun j => (hh s j).sq) fun j σ => sq_nonneg _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    have hn : ∀ j, 0 ≤ ∫ σ, h s j σ ^ 2 ∂pairLaw β := fun j => integral_nonneg fun σ => sq_nonneg _
    have hb : ∀ j, ∫ σ, h s j σ ^ 2 ∂pairLaw β ≤ M := fun j => by
      by_cases hj : j ∈ s
      · simp only [h, hj, if_true]; exact (hDε j).trans (hε.trans hM)
      · simp only [h, hj, if_false]; exact hFM j
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have h1 : ∫ σ, h s i σ ^ 2 ∂pairLaw β ≤ ε := by
      simp only [h, hi, if_true]; exact hDε i
    have h2 : ∏ j ∈ Finset.univ.erase i, ∫ σ, h s j σ ^ 2 ∂pairLaw β ≤ M ^ m := by
      calc ∏ j ∈ Finset.univ.erase i, ∫ σ, h s j σ ^ 2 ∂pairLaw β ≤ ∏ _j ∈ Finset.univ.erase i, M :=
            Finset.prod_le_prod₀ (fun j _ => hn j) fun j _ => hb j
        _ = M ^ (Finset.univ.erase i).card := Finset.prod_const M
        _ ≤ M ^ m := pow_le_pow_right₀ hM (by
            refine (Finset.card_erase_le).trans (le_of_eq ?_)
            rw [Finset.card_univ, Fintype.card_fin])
    exact mul_le_mul h1 h2 (Finset.prod_nonneg fun j _ => hn j) hε0
  calc ∫ σ, (∏ j, (D j σ + F j σ) - ∏ j, F j σ) ^ 2 ∂pairLaw β
      ≤ ∫ σ, (P.card : ℝ) * ∑ s ∈ P, (∏ j, h s j σ) ^ 2 ∂pairLaw β := by
        refine integral_mono (integrable_pairLaw (((continuous_finsetProd _ fun j _ =>
          (hD j).cont.add (hF j).cont).sub (continuous_finsetProd _ fun j _ => (hF j).cont)).pow 2))
          (integrable_pairLaw (continuous_const.mul (continuous_finsetSum _ fun s _ => hprodc s))) fun σ => ?_
        change (∏ j, (D j σ + F j σ) - ∏ j, F j σ) ^ 2 ≤ _
        rw [hexp]
        exact sq_sum_le_card_mul_sum_sq
    _ = (P.card : ℝ) * ∑ s ∈ P, ∫ σ, (∏ j, h s j σ) ^ 2 ∂pairLaw β := by
        rw [integral_const_mul, integral_finsetSum _ fun s _ => integrable_pairLaw (hprodc s)]
    _ ≤ (P.card : ℝ) * (P.card * (C * (ε * M ^ m))) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ hterm
    _ ≤ 2 ^ m * (2 ^ m * (C * (ε * M ^ m))) := by gcongr

/-- The mean square of a lattice overlap is bounded. -/
private theorem overlap_eventually_sq_le (hin : ThermalInputs Δ E) {c : ℝ} (hc : IsPairConstant Δ c) (φ : OffTest) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {ι : Type} {l : Filter ι} {β R : ι → ℝ}, ColdFamily l β R →
      ∀ᶠ i in l, ∫ σ, radial_latticeOverlap (R i) φ.1 σ ^ 2 ∂pairLaw (β i) ≤ M := by
  set e := overlapError Δ c φ.1 (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → OffTest) (Fin.elim0 : Fin 0 → OffTest) with he
  refine ⟨|e| + 1, by linarith [abs_nonneg e], fun {ι l β R} h => ?_⟩
  filter_upwards [(h.tendsto_overlapError hin hc φ (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → OffTest)
    (Fin.elim0 : Fin 0 → OffTest)).eventually_lt_const (show e < |e| + 1 by linarith [le_abs_self e])] with i hi
  refine le_trans (le_of_eq ?_) hi.le
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  change _ = (radial_latticeOverlap (R i) φ.1 σ - fieldEval (pairPoly _ _ _) (blockPair (R i) σ)) ^ 2
  rw [fieldEval_pairPoly, Fin.sum_univ_zero, sub_zero]

/-- Products of overlaps in separated balls and one approximation by polynomials for the lattice and the
field. -/
theorem exists_overlap_product_near (hin : ThermalInputs Δ E) {m : ℕ} {x : Fin m → Space} {r : ℝ} (hr : 0 < r)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (x i) (2 * r)) (Metric.closedBall (x j) (2 * r)))
    {φ : Fin m → OffTest} (hφ : ∀ j, tsupport ((φ j).1 : Space → ℝ) ⊆ Metric.ball (x j) r)
    {Q : Fin m → (Fin 2 → TemperedField) → ℝ} (hQ : ∀ j, IsOverlapLimit (φ j) (Q j)) {η : ℝ} (hη : 0 < η) :
    ∃ q : Fin m → FieldPoly (Fin 2), (∀ j, IsPairSum (Metric.ball (x j) r) (q j)) ∧
      ∫ ω, (∏ j, Q j ω - fieldEval (∏ j, q j) ω) ^ 2 ∂copiesLaw (Fin 2) ≤ η ∧
      ∀ {ι : Type} {l : Filter ι} {β R : ι → ℝ}, ColdFamily l β R →
        ∀ᶠ i in l, ∫ σ, (∏ j, radial_latticeOverlap (R i) (φ j).1 σ
          - fieldEval (∏ j, q j) (blockPair (R i) σ)) ^ 2 ∂pairLaw (β i) ≤ η := by
  classical
  obtain ⟨c, hc⟩ := exists_pairConstant hin.critical
  obtain ⟨C, hC, hmix⟩ := overlap_prod_mixing hin.odds hr hdisj
  choose M₀ hM₀ hM using fun j => overlap_eventually_sq_le hin hc (φ j)
  set M : ℝ := 1 + ∑ j, M₀ j with hMdef
  have hM₀' : ∀ j ∈ Finset.univ, 0 ≤ M₀ j := fun j _ => by linarith [hM₀ j]
  have hMj : ∀ j, M₀ j ≤ M := fun j => by linarith [Finset.single_le_sum hM₀' (Finset.mem_univ j)]
  have hM1 : 1 ≤ M := by linarith [Finset.sum_nonneg hM₀']
  set A : ℝ := 2 ^ m * (2 ^ m * (C * M ^ m)) with hA
  have hA0 : 0 < A := by positivity
  set ε : ℝ := min 1 (η / A) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  -- the approximation of the field
  choose N a f g hfg hlt using fun (j : Fin m) (n : ℕ) => overlap_limit_near hin.critical (hQ j) Metric.isOpen_ball
    (hφ j) (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsub : ∀ j, Metric.closedBall (x j) r ⊆ Metric.closedBall (x j) (2 * r) := fun j =>
    Metric.closedBall_subset_closedBall (by linarith)
  obtain ⟨C', -, hC'⟩ := separated_mixing hin.critical 2 m x r hr fun i j hij => (hdisj i j hij).mono (hsub i) (hsub j)
  have hreg : ∀ j n, InRegion (Metric.ball (x j) r) (pairPoly (a j n) (f j n) (g j n)) := fun j n =>
    inRegion_pairPoly _ _ _ (hfg j n)
  have hfield := tendsto_prod_sq hin.critical (C := C') hC'
    (fun j => (isSqLimit_overlap hin.critical (hQ j) Metric.isOpen_ball (hφ j)).mono Metric.ball_subset_closedBall)
    (F := fun j n => fieldEval (pairPoly (a j n) (f j n) (g j n)))
    (fun j n => ⟨memLp_fieldEval hin.critical _, fun δ hδ => ⟨_, (hreg j n).mono Metric.ball_subset_closedBall, by
      simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero] using hδ⟩⟩)
    (fun j => by
      refine squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) (fun n => ?_) hinv
      refine le_trans (le_of_eq ?_) (hlt j n).le
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      exact sub_sq_comm _ _)
  obtain ⟨n, hn1, hn2⟩ := ((hfield.eventually (gt_mem_nhds hη)).and (hinv.eventually (gt_mem_nhds hε0))).exists
  refine ⟨fun j => pairPoly (a j n) (f j n) (g j n), fun j => ⟨_, _, _, _, hfg j n, rfl⟩, ?_, fun {ι l β R} h => ?_⟩
  · refine le_trans (le_of_eq ?_) hn1.le
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change (∏ j, Q j ω - fieldEval (∏ j, pairPoly (a j n) (f j n) (g j n)) ω) ^ 2 = _
    rw [fieldEval_prod]
    exact sub_sq_comm _ _
  · have herr : ∀ j, ∀ᶠ i in l, ∫ σ, (radial_latticeOverlap (R i) (φ j).1 σ
        - fieldEval (pairPoly (a j n) (f j n) (g j n)) (blockPair (R i) σ)) ^ 2 ∂pairLaw (β i) ≤ ε := fun j => by
      refine (h.tendsto_overlapError hin hc (φ j) (a j n) (f j n) (g j n)).eventually_le_const ?_
      rw [← overlap_limit_formula hin.critical hc (hQ j)]
      exact (hlt j n).trans hn2
    filter_upwards [h.nonneg, h.le, h.scale.eventually_ge_atTop 1, eventually_all.mpr herr,
      eventually_all.mpr fun j => hM j h] with i h0 h1 hR hi hiM
    have hR0 : 0 < R i := by linarith
    have hO : ∀ j, FarPair {y | scaled (R i) y ∈ Metric.ball (x j) r} fun σ => radial_latticeOverlap (R i) (φ j).1 σ :=
      fun j => by
        simp only [latticeOverlap_eq]
        exact farPair_overlap (isLocal_overlapSum _ _) (dependsOn_overlapSum _ _ (hφ j))
    have hP : ∀ j, FarPair {y | scaled (R i) y ∈ Metric.ball (x j) r} (pairAt (R i) (pairPoly (a j n) (f j n) (g j n))) :=
      fun j => farPair_pairAt hR0 (hreg j n) fun y hy => hy
    have h2 := overlap_prod_diff_sq_le (β := β i) (C := C) (M := M) (ε := ε)
      (F := fun j σ => radial_latticeOverlap (R i) (φ j).1 σ)
      (D := fun j σ => pairAt (R i) (pairPoly (a j n) (f j n) (g j n)) σ - radial_latticeOverlap (R i) (φ j).1 σ)
      hO (fun j => (hP j).comp₂ (hO j) (φ := fun x y => x - y) (by fun_prop)) hC hM1 hε0.le (min_le_left _ _)
      (hmix (β i) (R i) h0 h1 hR) (fun j => (hiM j).trans (hMj j)) fun j => by
        refine le_trans (le_of_eq ?_) (hi j)
        refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
        change (pairAt (R i) (pairPoly (a j n) (f j n) (g j n)) σ - radial_latticeOverlap (R i) (φ j).1 σ) ^ 2 = _
        rw [← fieldEval_blockPair hR]
        exact sub_sq_comm _ _
    refine le_trans (le_of_eq ?_) (h2.trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      change (∏ j, radial_latticeOverlap (R i) (φ j).1 σ - fieldEval (∏ j, pairPoly (a j n) (f j n) (g j n)) (blockPair (R i) σ)) ^ 2 = _
      rw [fieldEval_prod]
      simp only [sub_add_cancel, fieldEval_blockPair hR]
      exact sub_sq_comm _ _
    · calc 2 ^ m * (2 ^ m * (C * (ε * M ^ m))) = A * ε := by rw [hA]; ring
        _ ≤ A * (η / A) := mul_le_mul_of_nonneg_left (min_le_right _ _) hA0.le
        _ = η := by field_simp

end IsingMag
