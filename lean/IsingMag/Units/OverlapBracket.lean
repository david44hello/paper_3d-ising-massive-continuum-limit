-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.PairBounds
public import IsingMag.Units.BondFactor

/-!
# Brackets of overlaps

For a function `f` of the products of the spins of two copies the bracket with the bond and `G` is nonnegative if
`f` is.  So it is at most `K` times the bracket of `1`, which is small, and the bracket of the part of `|f|`
above `K`, which is small by the bound of the bond.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

/-! ### Functions of the products of the spins -/

/-- The products of the spins of the two copies. -/
def spinOverlap (σ : Fin 2 → Site → Bool) : Site → Bool := fun v => σ 0 v == σ 1 v

theorem continuous_spinOverlap : Continuous spinOverlap := by
  refine continuous_pi fun v => ?_
  have h1 : Continuous fun p : Bool × Bool => p.1 == p.2 := continuous_of_discreteTopology
  have h2 : Continuous fun σ : Fin 2 → Site → Bool => (σ 0 v, σ 1 v) :=
    ((continuous_apply v).comp (continuous_apply 0)).prodMk ((continuous_apply v).comp (continuous_apply 1))
  exact h1.comp h2

theorem farPair_overlap {S : Set Site} {f : (Site → Bool) → ℝ} (hf : IsLocal f) (hS : DependsOn f S) :
    FarPair S fun σ => f (spinOverlap σ) := by
  have hdl : ∀ (T : Set Site), DependsOn f T → ∀ τ, DependsOn (fun σ => f (spinOverlap (twoConf σ τ))) T :=
    fun T hT τ σ σ' h => hT fun v hv => congrArg (· == τ v) (h v hv)
  have hdr : ∀ (T : Set Site), DependsOn f T → ∀ σ, DependsOn (fun τ => f (spinOverlap (twoConf σ τ))) T :=
    fun T hT σ τ τ' h => hT fun v hv => congrArg (σ v == ·) (h v hv)
  obtain ⟨n, hn⟩ := id hf
  exact
    { cont := hf.continuous.comp continuous_spinOverlap
      loc_left := fun τ => ⟨n, hdl _ hn τ⟩
      dep_left := hdl S hS
      loc_right := fun σ => ⟨n, hdr _ hn σ⟩
      dep_right := hdr S hS }

/-- The lattice overlap as a function of the products of the spins. -/
noncomputable def overlapSum (r : ℝ) (φ : Space → ℝ) (ω : Site → Bool) : ℝ :=
  ∑ z ∈ testSites φ r, r ^ 3 / criticalScale r ^ 2 * φ (scaled r z) * spin (ω z)

theorem latticeOverlap_eq (r : ℝ) (φ : Space → ℝ) (σ : Fin 2 → Site → Bool) :
    radial_latticeOverlap r φ σ = overlapSum r φ (spinOverlap σ) := by
  rw [radial_latticeOverlap, overlapSum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [spin_mul_spin]
  rfl

theorem isLocal_overlapSum (r : ℝ) (φ : Space → ℝ) : IsLocal (overlapSum r φ) :=
  isLocal_finsetSum' _ fun z _ => (isLocal_spin z).const_mul' _

theorem dependsOn_overlapSum (r : ℝ) (φ : Space → ℝ) {U : Set Space} (hφ : tsupport φ ⊆ U) :
    DependsOn (overlapSum r φ) {y | scaled r y ∈ U} := fun ω ω' h => by
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : scaled r z ∈ U
  · rw [h z hz]
  · rw [image_eq_zero_of_notMem_tsupport fun h2 => hz (hφ h2), mul_zero, zero_mul, zero_mul]

theorem isLocal_overlapProd {m : ℕ} (r : ℝ) (φ : Fin m → OffTest) :
    IsLocal fun ω => ∏ j, overlapSum r (φ j).1 ω := isLocal_prod_family _ fun j => isLocal_overlapSum r _

theorem dependsOn_overlapProd {m : ℕ} (r : ℝ) (φ : Fin m → OffTest) {U : Set Space}
    (hφ : ∀ j, tsupport ((φ j).1 : Space → ℝ) ⊆ U) :
    DependsOn (fun ω => ∏ j, overlapSum r (φ j).1 ω) {y | scaled r y ∈ U} := fun _ _ h =>
  Finset.prod_congr rfl fun j _ => dependsOn_overlapSum r _ (hφ j) h

/-! ### The bound for one law -/

section OneLaw

variable {S S₂ : Set Site} {β C₁ M N K m : ℝ} {A G f : (Site → Bool) → ℝ}

theorem continuous_excess (K : ℝ) : Continuous fun x : ℝ => max (|x| - K) 0 := by fun_prop

/-- The bracket of a function of the products of the spins. -/
theorem abs_overlap_bracket_le (hA : Continuous A) (hG : IsLocal G) (hGS : DependsOn G S) (hC : 0 < C₁)
    (hGC : ∀ σ, |G σ| ≤ C₁) (hM : 0 ≤ M) (hN : 0 < N)
    (hAM : ∀ F, IsLocal F → DependsOn F S → |couplingMean (coupling β) fun σ => A σ * F σ| ≤ M * couplingNorm (coupling β) F)
    (hf : IsLocal f) (hfS : DependsOn f S) (hfS₂ : DependsOn f S₂)
    (hpos : ∀ f : (Site → Bool) → ℝ, (∀ ω, 0 ≤ f ω) → DependsOn f S₂ →
      0 ≤ ∫ σ, f (spinOverlap σ) * ((A (σ 0) - A (σ 1)) * (G (σ 0) - G (σ 1))) ∂pairLaw β)
    (hone : ∫ σ, (A (σ 0) - A (σ 1)) * (G (σ 0) - G (σ 1)) ∂pairLaw β ≤ m) (hK : 0 ≤ K)
    (hfN : ∫ σ, max (|f (spinOverlap σ)| - K) 0 ^ 2 ∂pairLaw β ≤ N ^ 2) :
    |∫ σ, f (spinOverlap σ) * ((A (σ 0) - A (σ 1)) * (G (σ 0) - G (σ 1))) ∂pairLaw β| ≤ K * m + 4 * C₁ * M * N := by
  set X : (Fin 2 → Site → Bool) → ℝ := fun σ => (A (σ 0) - A (σ 1)) * (G (σ 0) - G (σ 1)) with hX
  have hXc : Continuous X := (continuous_diff hA).mul (continuous_diff hG.continuous)
  have hfc : Continuous fun σ : Fin 2 → Site → Bool => f (spinOverlap σ) := hf.continuous.comp continuous_spinOverlap
  set g : (Site → Bool) → ℝ := fun ω => max (|f ω| - K) 0 with hg
  have hgl : IsLocal g := hf.comp_real fun x => max (|x| - K) 0
  have hgS : DependsOn g S := fun ω ω' h => by simp only [hg, show f ω = f ω' from hfS h]
  have hgc : Continuous fun σ : Fin 2 → Site → Bool => g (spinOverlap σ) := hgl.continuous.comp continuous_spinOverlap
  have hgb := abs_bracket_le hA hG hGS hC hGC hM hN hAM (farPair_overlap hgl hgS) hfN
  have hle : ∀ x : ℝ, |x| ≤ K + max (|x| - K) 0 := fun x => by linarith [le_max_left (|x| - K) 0]
  have hsum : ∀ s : ℝ, |s| ≤ 1 → 0 ≤ K * (∫ σ, X σ ∂pairLaw β) + (∫ σ, g (spinOverlap σ) * X σ ∂pairLaw β)
      + s * ∫ σ, f (spinOverlap σ) * X σ ∂pairLaw β := fun s hs => by
    have h1 := hpos (fun ω => K + g ω + s * f ω) (fun ω => by
      have h2 : |s * f ω| ≤ |f ω| := by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hs
      linarith [hle (f ω), (abs_le.mp h2).1]) (fun ω ω' h => by
        simp only [hg, show f ω = f ω' from hfS₂ h])
    have h2 : ∫ σ, (K + g (spinOverlap σ) + s * f (spinOverlap σ)) * X σ ∂pairLaw β
        = K * (∫ σ, X σ ∂pairLaw β) + (∫ σ, g (spinOverlap σ) * X σ ∂pairLaw β)
          + s * ∫ σ, f (spinOverlap σ) * X σ ∂pairLaw β := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← pairLaw_integral_add (F := fun σ => K * X σ) (K := fun σ => g (spinOverlap σ) * X σ)
          (continuous_const.mul hXc) (hgc.mul hXc),
        ← pairLaw_integral_add (F := fun σ => K * X σ + g (spinOverlap σ) * X σ)
          (K := fun σ => s * (f (spinOverlap σ) * X σ)) ((continuous_const.mul hXc).add (hgc.mul hXc))
          (continuous_const.mul (hfc.mul hXc))]
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      ring
    rw [← h2]
    exact h1
  have h1 := hsum 1 (by simp)
  have h2 := hsum (-1) (by simp)
  have h3 := (abs_le.mp hgb).2
  have h4 : K * (∫ σ, X σ ∂pairLaw β) ≤ K * m := mul_le_mul_of_nonneg_left hone hK
  rw [abs_le]
  constructor <;> linarith

/-- The bracket of `1`. -/
theorem integral_diff_mul (hA : Continuous A) (hG : Continuous G) (hG0 : couplingMean (coupling β) G = 0) :
    ∫ σ, (A (σ 0) - A (σ 1)) * (G (σ 0) - G (σ 1)) ∂pairLaw β = 2 * couplingMean (coupling β) fun σ => A σ * G σ := by
  have h0 : Continuous fun σ : Fin 2 → Site → Bool => σ 0 := continuous_apply 0
  have h1 : Continuous fun σ : Fin 2 → Site → Bool => σ 1 := continuous_apply 1
  have e1 := integral_pairLaw_mul (β := β) (fun σ => A σ * G σ) fun _ => 1
  have e2 := integral_pairLaw_mul (β := β) (fun _ => 1) fun σ => A σ * G σ
  have e3 := integral_pairLaw_mul (β := β) A G
  have e4 := integral_pairLaw_mul (β := β) G A
  rw [couplingMean_const, mul_one] at e1
  rw [couplingMean_const, one_mul] at e2
  rw [hG0, mul_zero] at e3
  rw [hG0, zero_mul] at e4
  have c1 : Continuous fun σ : Fin 2 → Site → Bool => A (σ 0) * G (σ 0) * 1 :=
    ((hA.comp h0).mul (hG.comp h0)).mul continuous_const
  have c2 : Continuous fun σ : Fin 2 → Site → Bool => 1 * (A (σ 1) * G (σ 1)) :=
    continuous_const.mul ((hA.comp h1).mul (hG.comp h1))
  have c3 : Continuous fun σ : Fin 2 → Site → Bool => A (σ 0) * G (σ 1) := (hA.comp h0).mul (hG.comp h1)
  have c4 : Continuous fun σ : Fin 2 → Site → Bool => G (σ 0) * A (σ 1) := (hG.comp h0).mul (hA.comp h1)
  have e5 := pairLaw_integral_add (β := β) c1 c2
  have e6 := pairLaw_integral_add (β := β) c3 c4
  have c5 : Continuous fun σ : Fin 2 → Site → Bool => A (σ 0) * G (σ 0) * 1 + 1 * (A (σ 1) * G (σ 1)) := c1.add c2
  have c6 : Continuous fun σ : Fin 2 → Site → Bool => A (σ 0) * G (σ 1) + G (σ 0) * A (σ 1) := c3.add c4
  have e7 := pairLaw_integral_sub (β := β) c5 c6
  rw [e5, e6, e1, e2, e3, e4] at e7
  rw [show (2 * couplingMean (coupling β) fun σ => A σ * G σ)
    = (couplingMean (coupling β) fun σ => A σ * G σ) + (couplingMean (coupling β) fun σ => A σ * G σ) - (0 + 0) by ring,
    ← e7]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  ring

/-- The part above `K`. -/
theorem excess_sq_le {F q K : ℝ} (hK : 0 < K) :
    max (|F| - K) 0 ^ 2 ≤ 2 * (F - q) ^ 2 + 2 / K ^ 2 * q ^ 4 := by
  have h1 : max (|F| - K) 0 ≤ |F - q| + q ^ 2 / K := by
    refine max_le ?_ (by positivity)
    have h2 : |F| ≤ |F - q| + |q| := by
      calc |F| = |(F - q) + q| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add_le _ _
    have h3 : |q| ≤ K + q ^ 2 / K := by
      rw [← sub_le_iff_le_add', le_div_iff₀ hK]
      nlinarith [sq_abs q, sq_nonneg (|q| - K), abs_nonneg q, mul_nonneg hK.le (abs_nonneg q)]
    linarith
  calc max (|F| - K) 0 ^ 2 ≤ (|F - q| + q ^ 2 / K) ^ 2 := pow_le_pow_left₀ (le_max_right _ _) h1 2
    _ ≤ 2 * |F - q| ^ 2 + 2 * (q ^ 2 / K) ^ 2 := by nlinarith [sq_nonneg (|F - q| - q ^ 2 / K)]
    _ = _ := by rw [sq_abs]; field_simp

/-- The bracket of a function near a function of the products of the spins. -/
theorem abs_near_bracket_le (hA : Continuous A) (hG : IsLocal G) (hGS : DependsOn G S) (hC : 0 < C₁)
    (hGC : ∀ σ, |G σ| ≤ C₁) (hM : 0 ≤ M)
    (hAM : ∀ F, IsLocal F → DependsOn F S → |couplingMean (coupling β) fun σ => A σ * F σ| ≤ M * couplingNorm (coupling β) F)
    (hf : IsLocal f) (hfS : DependsOn f S) (hfS₂ : DependsOn f S₂)
    (hpos : ∀ f : (Site → Bool) → ℝ, (∀ ω, 0 ≤ f ω) → DependsOn f S₂ →
      0 ≤ ∫ σ, f (spinOverlap σ) * ((A (σ 0) - A (σ 1)) * (G (σ 0) - G (σ 1))) ∂pairLaw β)
    (hone : ∫ σ, (A (σ 0) - A (σ 1)) * (G (σ 0) - G (σ 1)) ∂pairLaw β ≤ m)
    {q : (Fin 2 → Site → Bool) → ℝ} (hq : FarPair S q) {η : ℝ} (hη : 0 < η) (hK : 0 < K)
    (hq4 : ∫ σ, q σ ^ 4 ∂pairLaw β ≤ (K * η) ^ 2)
    (hnear : ∫ σ, (f (spinOverlap σ) - q σ) ^ 2 ∂pairLaw β ≤ η ^ 2) (hm : K * m ≤ η * M) :
    |∫ σ, q σ * ((A (σ 0) - A (σ 1)) * (G (σ 0) - G (σ 1))) ∂pairLaw β| ≤ (12 * C₁ + 1) * η * M := by
  have hF := farPair_overlap hf hfS
  have hX : Continuous fun σ : Fin 2 → Site → Bool => (A (σ 0) - A (σ 1)) * (G (σ 0) - G (σ 1)) :=
    (continuous_diff hA).mul (continuous_diff hG.continuous)
  have hd : FarPair S fun σ => f (spinOverlap σ) - q σ := hF.comp₂ hq (φ := fun x y => x - y) (by fun_prop)
  have h1 := abs_bracket_le hA hG hGS hC hGC hM hη hAM hd hnear
  have hexc : ∫ σ, max (|f (spinOverlap σ)| - K) 0 ^ 2 ∂pairLaw β ≤ (2 * η) ^ 2 := by
    calc ∫ σ, max (|f (spinOverlap σ)| - K) 0 ^ 2 ∂pairLaw β
        ≤ ∫ σ, (2 * (f (spinOverlap σ) - q σ) ^ 2 + 2 / K ^ 2 * q σ ^ 4) ∂pairLaw β :=
          integral_mono (integrable_pairLaw (((continuous_excess K).comp hF.cont).pow 2))
            (integrable_pairLaw ((continuous_const.mul (hd.cont.pow 2)).add (continuous_const.mul (hq.cont.pow 4))))
            fun σ => excess_sq_le hK
      _ = 2 * (∫ σ, (f (spinOverlap σ) - q σ) ^ 2 ∂pairLaw β) + 2 / K ^ 2 * ∫ σ, q σ ^ 4 ∂pairLaw β := by
          rw [← integral_const_mul, ← integral_const_mul]
          exact pairLaw_integral_add (continuous_const.mul (hd.cont.pow 2)) (continuous_const.mul (hq.cont.pow 4))
      _ ≤ 2 * η ^ 2 + 2 / K ^ 2 * (K * η) ^ 2 := by gcongr
      _ = (2 * η) ^ 2 := by field_simp; ring
  have h2 := abs_overlap_bracket_le hA hG hGS hC hGC hM (by positivity) hAM hf hfS hfS₂ hpos hone hK.le hexc
  have h3 := pairLaw_integral_sub (β := β) (F := fun σ => f (spinOverlap σ) * ((A (σ 0) - A (σ 1)) * (G (σ 0) - G (σ 1))))
    (K := fun σ => (f (spinOverlap σ) - q σ) * ((A (σ 0) - A (σ 1)) * (G (σ 0) - G (σ 1))))
    (hF.cont.mul hX) (hd.cont.mul hX)
  have h4 : ∫ σ, q σ * ((A (σ 0) - A (σ 1)) * (G (σ 0) - G (σ 1))) ∂pairLaw β
      = ∫ σ, f (spinOverlap σ) * ((A (σ 0) - A (σ 1)) * (G (σ 0) - G (σ 1))) ∂pairLaw β
        - ∫ σ, (f (spinOverlap σ) - q σ) * ((A (σ 0) - A (σ 1)) * (G (σ 0) - G (σ 1))) ∂pairLaw β := by
    rw [← h3]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    ring
  rw [h4]
  refine (abs_sub _ _).trans ?_
  linarith

end OneLaw

/-! ### The norm of the bond at a comparable distance -/

variable {Δ E : ℝ} {ι : Type} {l : Filter ι} {β R : ι → ℝ} {C₁ : ℝ} {G : ι → (Site → Bool) → ℝ}

/-- The critical norm of the bond is at most a constant times the norm at the coupling `β i` at a comparable
distance. -/
theorem ColdFamily.critNorm_le (h : ColdFamily l β R) (hin : ThermalInputs Δ E) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, critNorm (R i / 4) ≤ C * predNorm (coupling (β i)) 0 (axisPoint 1) (s * R i) := by
  obtain ⟨δ₀, t₁, R₁, C₂, hrb⟩ := exists_responseBounds hin
  obtain ⟨c₀, C, r₀, hP⟩ := exists_predictionBounds hin.critical hin.odds hin.bond hrb zero_le_one
  have hc₀ := hP.c_pos
  have hC1 := hP.one_le
  have hC2 := hrb.one_le
  set u := min (1 / 4) s with hu
  have hu0 : 0 < u := lt_min (by norm_num) hs
  obtain ⟨D, hD, hcomp⟩ := mass_critWeight_compare hin (a := u / c₀ + 1) (by have := div_pos hu0 hc₀; linarith)
  refine ⟨C * (C₂ * (s / u) ^ (E + 1 / 100)), by positivity, ?_⟩
  have htime := h.time.const_mul D
  rw [mul_zero] at htime
  filter_upwards [h.nonneg, h.le, h.scale.eventually_ge_atTop 1, h.scale.eventually_ge_atTop (4 / u),
    h.scale.eventually_ge_atTop (r₀ * (c₀ / u)), htime.eventually (gt_mem_nhds zero_lt_one),
    (h.near hin).admissible hrb.delta_pos hrb.time_pos R₁ (C₂ * s)] with i hi0 hi hR1 hR4 hRr hsmall hadm
  obtain ⟨n, hn, hn'⟩ := hadm
  have hR0 : 0 < R i := by linarith
  have h4 : 4 ≤ u * R i := by rwa [div_le_iff₀' hu0] at hR4
  set r := ⌈u * R i / c₀⌉₊ with hr
  have hur : u * R i / c₀ ≤ r := Nat.le_ceil _
  have hr0 : r₀ ≤ r := by
    have h5 : (r₀ : ℝ) ≤ u * R i / c₀ := by
      rw [le_div_iff₀ hc₀]
      calc (r₀ : ℝ) * c₀ = u * (r₀ * (c₀ / u)) := by field_simp
        _ ≤ u * R i := mul_le_mul_of_nonneg_left hRr hu0.le
    exact_mod_cast h5.trans hur
  have hr1 : (1 : ℝ) ≤ r := by
    refine le_trans ?_ hur
    rw [le_div_iff₀ hc₀]
    linarith [hP.c_lt]
  have hrR : (r : ℝ) ≤ (u / c₀ + 1) * R i := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ u * R i / c₀)).le
    calc (r : ℝ) ≤ u * R i / c₀ + 1 := this
      _ ≤ (u / c₀ + 1) * R i := by rw [add_mul, one_mul, div_mul_eq_mul_div]; linarith
  have hW : 0 < critWeight r := by
    rw [critWeight]
    have := critNorm_pos hrb r
    positivity
  have hW1 : (criticalCoupling - β i) * critWeight r ≤ 1 := by
    calc (criticalCoupling - β i) * critWeight r ≤ (criticalCoupling - β i) * (D * critWeight (R i)) :=
          mul_le_mul_of_nonneg_left (hcomp r (R i) hr1 hR1 hrR) (by linarith)
      _ = D * ((criticalCoupling - β i) * critWeight (R i)) := by ring
      _ ≤ 1 := hsmall.le
  have hJ : IsCoupling (criticalCoupling - 1 / critWeight r) criticalCoupling (coupling (β i)) := by
    refine isCoupling_coupling ?_ hi
    have := (le_div_iff₀ hW).mpr hW1
    linarith
  have h6 := (hP.comparable r hr0 _ hJ 0 (axisPoint 1) adjacent_zero_axisPoint (u * R i) (by linarith) (by
    rwa [div_le_iff₀' hc₀] at hur)).1
  have h7 := hrb.ratio_lower _ n hn' _ (isCoupling_family hi) 0 (axisPoint 1) adjacent_zero_axisPoint (u * R i) (s * R i)
    h4 (mul_le_mul_of_nonneg_right (min_le_right _ _) hR0.le) (by rw [← mul_assoc]; exact hn)
  rw [mul_div_mul_right _ _ hR0.ne'] at h7
  have h8 : critNorm (R i / 4) ≤ critNorm (u * R i) :=
    predNorm_antitone (isCoupling_coupling criticalCoupling_nonneg le_rfl) adjacent_zero_axisPoint (by
      have : u ≤ 1 / 4 := min_le_left _ _
      nlinarith)
  calc critNorm (R i / 4) ≤ C * predNorm (coupling (β i)) 0 (axisPoint 1) (u * R i) := h8.trans h6
    _ ≤ C * (C₂ * (s / u) ^ (E + 1 / 100) * predNorm (coupling (β i)) 0 (axisPoint 1) (s * R i)) :=
        mul_le_mul_of_nonneg_left h7 (by linarith)
    _ = _ := by ring

end IsingMag
