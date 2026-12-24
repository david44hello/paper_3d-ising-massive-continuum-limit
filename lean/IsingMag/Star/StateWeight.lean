-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Star.ScaleData
public import IsingMag.Thermal.PredictionBounds
public import IsingMag.Thermal.BondPair

/-!
# The law of the spins in a finite box under an infinite-volume state

The probabilities of the assignments of a finite box are a `CellWeight`, and the bounds of Section 3 for
predictions are the contraction bounds `CellContraction` of this weight.  The critical response and the
critical average have the growth `ScaleGrowth`.
-/

@[expose] public section

open Finset MeasureTheory

namespace IsingMag

variable {J : Site → Site → ℝ} {box : Finset Site}

/-- A function of the spins in the box, as a function of all spins. -/
def boxLift (box : Finset Site) (f : (box → Bool) → ℝ) (σ : Site → Bool) : ℝ := f fun v => σ v

/-- The probability of an assignment of the box. -/
noncomputable def stateWeight (J : Site → Site → ℝ) (box : Finset Site) (τ : box → Bool) : ℝ :=
  couplingMean J (agreeOn (box : Set Site) (extend box τ))

theorem dependsOn_boxLift (f : (box → Bool) → ℝ) : DependsOn (boxLift box f) (box : Set Site) :=
  fun _ _ h => congrArg f (funext fun v => h v v.2)

theorem isLocal_boxLift (f : (box → Bool) → ℝ) : IsLocal (boxLift box f) :=
  isLocal_of_dependsOn (dependsOn_boxLift f)

theorem extend_apply_mem (τ : box → Bool) (v : box) : extend box τ v = τ v := by
  simp only [extend, Finset.coe_mem, dite_true]

theorem boxLift_extend (f : (box → Bool) → ℝ) (τ : box → Bool) : boxLift box f (extend box τ) = f τ :=
  congrArg f (funext fun v => extend_apply_mem τ v)

theorem sum_stateWeight_mul (J : Site → Site → ℝ) (f : (box → Bool) → ℝ) :
    ∑ τ, stateWeight J box τ * f τ = couplingMean J (boxLift box f) := by
  rw [couplingMean_eq_sum J box (isLocal_boxLift f)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h : (fun σ => agreeOn (box : Set Site) (extend box τ) σ * boxLift box f σ)
      = fun σ => f τ * agreeOn (box : Set Site) (extend box τ) σ := funext fun σ => by
    rw [agreeOn_mul_of_dependsOn (dependsOn_boxLift f), boxLift_extend, mul_comm]
  rw [h, couplingMean_const_mul, stateWeight, mul_comm]

theorem sum_pinWeight_stateWeight (J : Site → Site → ℝ) (U : Finset Site) (τ : box → Bool)
    (f : (box → Bool) → ℝ) :
    ∑ σ, pinWeight (stateWeight J box) {v : box | (v : Site) ∉ U} τ σ * f σ
      = couplingMean J fun σ => agreeOn ((box \ U : Finset Site) : Set Site) (extend box τ) σ
          * boxLift box f σ := by
  classical
  set g : (box → Bool) → ℝ := fun σ => (if ∀ v ∈ {v : box | (v : Site) ∉ U}, σ v = τ v then 1 else 0) * f σ
    with hg
  have h1 : ∀ σ, pinWeight (stateWeight J box) {v : box | (v : Site) ∉ U} τ σ * f σ
      = stateWeight J box σ * g σ := fun σ => by
    by_cases h : ∀ v ∈ {v : box | (v : Site) ∉ U}, σ v = τ v
    · rw [pinWeight_of_agree _ h, hg]; simp only [if_pos h, one_mul]
    · rw [pinWeight_of_not _ h, hg]; simp only [if_neg h, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, sum_stateWeight_mul]
  refine congrArg _ (funext fun σ => ?_)
  have h2 : (∀ v ∈ {v : box | (v : Site) ∉ U}, (fun v : box => σ v) v = τ v)
      ↔ ∀ x ∈ ((box \ U : Finset Site) : Set Site), σ x = extend box τ x := by
    constructor
    · intro h x hx
      have hx' := Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)
      have := h ⟨x, hx'.1⟩ hx'.2
      rw [← extend_apply_mem τ ⟨x, hx'.1⟩] at this
      exact this
    · intro h v hv
      have := h v (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨v.2, hv⟩))
      rw [extend_apply_mem] at this
      exact this
  change (if _ then (1 : ℝ) else 0) * _ = _
  by_cases h : ∀ x ∈ ((box \ U : Finset Site) : Set Site), σ x = extend box τ x
  · rw [if_pos (h2.mpr h), agreeOn_of_agree h]; rfl
  · rw [if_neg fun hh => h (h2.mp hh), agreeOn_of_not h, zero_mul, zero_mul]

/-- The mean over the spins in a cell is a prediction. -/
theorem cellMean_stateWeight (J : Site → Site → ℝ) (U : Finset Site) (f : (box → Bool) → ℝ)
    (τ : box → Bool) :
    cellMean (stateWeight J box) U f τ = predict J (box \ U) (boxLift box f) (extend box τ) := by
  have h1 := sum_pinWeight_stateWeight J U τ (fun _ => 1)
  simp only [mul_one, boxLift] at h1
  rw [cellMean, pinMean, sum_pinWeight_stateWeight, h1, predict_eq]

theorem agreeOn_empty (τ : Site → Bool) : agreeOn ((∅ : Finset Site) : Set Site) τ = fun _ => 1 :=
  funext fun σ => agreeOn_of_agree fun x hx => absurd (Finset.mem_coe.mp hx) (Finset.notMem_empty x)

theorem cellMean_stateWeight_box (J : Site → Site → ℝ) (f : (box → Bool) → ℝ) (τ : box → Bool) :
    cellMean (stateWeight J box) box f τ = couplingMean J (boxLift box f) := by
  rw [cellMean_stateWeight, Finset.sdiff_self, predict_eq, agreeOn_empty, couplingMean_const, div_one]
  exact congrArg _ (funext fun σ => one_mul _)

theorem adjacent_neighbour {x y : Site} (h : Adjacent x y) : y ∈ neighbours x := by
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, h⟩
  have h1 : |x i - y i| ≤ 1 := by
    have h2 : ∑ j, |x j - y j| = 1 := h
    rw [← h2]
    exact Finset.single_le_sum (f := fun j => |x j - y j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h3 := abs_le.mp h1
  rw [Finset.mem_Icc]
  constructor <;> linarith [h3.1, h3.2]

theorem encloses_outerShell (U : Finset Site) : Encloses (outerShell U) U where
  disjoint := Finset.disjoint_left.mpr fun _ hx hx' => (Finset.mem_sdiff.mp hx').2 hx
  mem x hx y hxy := by
    by_cases hy : y ∈ U
    · exact Finset.mem_union_left _ hy
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨x, hx, adjacent_neighbour hxy⟩, hy⟩)

theorem dependsOn_boxLift_of_mem {T : Finset Site} {f : (box → Bool) → ℝ} (hf : f ∈ localRing box T) :
    DependsOn (boxLift box f) (T : Set Site) :=
  fun _ _ h => mem_localRing.mp hf _ _ fun v hv => h v (Finset.mem_coe.mpr hv)

/-- The law of the spins in a finite box is a weight with the Markov property. -/
theorem cellWeight_stateWeight (hJ : IsCoupling 0 criticalCoupling J) (box : Finset Site) :
    CellWeight box (stateWeight J box) where
  pos τ := couplingMean_agreeOn_pos hJ box _
  flip τ := by
    have h1 : agreeOn (box : Set Site) (extend box fun v => !τ v)
        = fun σ => agreeOn (box : Set Site) (extend box τ) fun x => !σ x := by
      funext σ
      have hiff : (∀ x ∈ (box : Set Site), σ x = extend box (fun v => !τ v) x)
          ↔ ∀ x ∈ (box : Set Site), (fun x => !σ x) x = extend box τ x := by
        refine forall₂_congr fun x hx => ?_
        have hx' := Finset.mem_coe.mp hx
        have e1 := extend_apply_mem (fun v => !τ v) ⟨x, hx'⟩
        have e2 := extend_apply_mem τ ⟨x, hx'⟩
        simp only at e1 e2
        rw [e1, e2]
        change σ x = (!τ ⟨x, hx'⟩) ↔ (!σ x) = τ ⟨x, hx'⟩
        generalize σ x = a
        generalize τ ⟨x, hx'⟩ = b
        revert a b
        decide
      by_cases h : ∀ x ∈ (box : Set Site), σ x = extend box (fun v => !τ v) x
      · rw [agreeOn_of_agree h, agreeOn_of_agree (hiff.mp h)]
      · rw [agreeOn_of_not h, agreeOn_of_not fun hh => h (hiff.mpr hh)]
    rw [stateWeight, h1, couplingMean_flip hJ (isLocal_of_dependsOn (dependsOn_agreeOn _ _)), stateWeight]
  markov U hU f hf := by
    refine mem_localRing.mpr fun σ σ' h => ?_
    have hsub : outerShell U ⊆ box \ U := fun x hx =>
      Finset.mem_sdiff.mpr ⟨hU (Finset.mem_union_right _ hx), (Finset.mem_sdiff.mp hx).2⟩
    have hd := dependsOn_predict J (outerShell U) (boxLift box f)
    have h1 : predict J (box \ U) (boxLift box f) = predict J (outerShell U) (boxLift box f) := by
      rw [predict_eq_predict_predict hJ (encloses_outerShell U) (dependsOn_boxLift_of_mem hf)
        Finset.sdiff_disjoint]
      exact predict_of_dependsOn hJ (dependsOn_mono_set (Finset.coe_subset.mpr hsub) hd)
    rw [cellMean_stateWeight, cellMean_stateWeight, h1]
    refine hd fun x hx => ?_
    have hx' := Finset.mem_coe.mp hx
    have hb := hU (Finset.mem_union_right _ hx')
    rw [extend_apply_mem σ ⟨x, hb⟩, extend_apply_mem σ' ⟨x, hb⟩]
    exact h ⟨x, hb⟩ hx'

/-! ### Growth of the two scales -/

theorem sqrt_average_le {ε K : ℝ} (hA : AvgBounds criticalCoupling ε K) {u ρ : ℕ} (hu : 1 ≤ u) (h : u ≤ ρ) :
    √(cubeAverage criticalCorr u)
        ≤ K * ((ρ : ℝ) / u) ^ (3 / 4 : ℝ) * √(cubeAverage criticalCorr ρ) ∧
      √(cubeAverage criticalCorr ρ) ≤ K * √(cubeAverage criticalCorr u) := by
  have hK := hA.one_le
  have hsK : √K ≤ K := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
  have hu0 : (0 : ℝ) < u := by exact_mod_cast hu
  have hq : 0 ≤ (ρ : ℝ) / u := by positivity
  constructor
  · have h1 : cubeAverage criticalCorr u ≤ K * ((ρ : ℝ) / u) ^ (3 / 2 : ℝ) * cubeAverage criticalCorr ρ :=
      hA.growth u ρ hu h
    refine (Real.sqrt_le_sqrt h1).trans ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by linarith), Real.sqrt_eq_rpow (((ρ : ℝ) / u) ^ _),
      ← Real.rpow_mul hq, show (3 / 2 * (1 / 2) : ℝ) = 3 / 4 by norm_num]
    gcongr
  · have h1 : cubeAverage criticalCorr ρ ≤ K * cubeAverage criticalCorr u :=
      hA.avg_le criticalCoupling_nonneg hu h
    refine (Real.sqrt_le_sqrt h1).trans ?_
    rw [Real.sqrt_mul (by linarith)]
    gcongr

variable {Δ E δ₀ t₁ C₁ : ℝ} {R₁ : ℕ}

theorem exists_scaleGrowth (hin : CriticalInputs Δ) (hE : BondLower E) (h : ResponseBounds E δ₀ t₁ R₁ C₁) :
    ∃ Cg : ℝ, ScaleGrowth (fun n => critNorm n) (cubeAverage criticalCorr) Cg := by
  obtain ⟨ε, K, hA⟩ := exists_avgBounds criticalCoupling_nonneg hin.pair hin.ratio
  obtain ⟨C, hC, hW⟩ := critWeight_growth hE h
  have hK := hA.one_le
  refine ⟨max C K, hC.trans (le_max_left _ _), fun ρ _ => critNorm_pos h ρ,
    fun ρ hρ => avg_pos criticalCoupling_nonneg hρ, ?_, ?_, ?_, ?_⟩
  · intro u ρ hu hρ
    have h1 := (hW u ρ (by exact_mod_cast hu) (by exact_mod_cast hρ)).1
    have h2 : 0 ≤ critWeight ρ := critWeight_nonneg h (Nat.cast_nonneg _)
    refine h1.trans ?_
    change _ ≤ max C K * _ * critWeight ρ
    gcongr
    exact le_max_left _ _
  · intro u ρ hu hρ
    have h1 := (hW u ρ (by exact_mod_cast hu) (by exact_mod_cast hρ)).2
    have h2 : 0 ≤ critWeight u := critWeight_nonneg h (Nat.cast_nonneg _)
    refine h1.trans ?_
    change _ ≤ max C K * _ * critWeight u
    gcongr
    exact le_max_left _ _
  · intro u ρ hu hρ
    have hu0 : (0 : ℝ) < u := by exact_mod_cast hu
    have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast hu.trans hρ
    have h1 := (sqrt_average_le hA hu hρ).1
    have hpow : (u : ℝ) ^ 3 * ((ρ : ℝ) / u) ^ (3 / 4 : ℝ) = ((u : ℝ) / ρ) ^ (225 / 100 : ℝ) * (ρ : ℝ) ^ 3 := by
      have e1 : ((ρ : ℝ) / u) ^ (3 / 4 : ℝ) = ((u : ℝ) / ρ) ^ (-(3 / 4) : ℝ) := by
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      have e2 : (u : ℝ) ^ 3 = ((u : ℝ) / ρ) ^ ((3 : ℕ) : ℝ) * (ρ : ℝ) ^ 3 := by
        rw [Real.rpow_natCast, ← mul_pow, div_mul_cancel₀ _ hρ0.ne']
      rw [e1, e2, mul_right_comm, ← Real.rpow_add (by positivity)]
      norm_num
    have h3 := Real.sqrt_nonneg (cubeAverage criticalCorr ρ)
    calc spinScale (cubeAverage criticalCorr) u
        ≤ (u : ℝ) ^ 3 * (K * ((ρ : ℝ) / u) ^ (3 / 4 : ℝ) * √(cubeAverage criticalCorr ρ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = K * ((u : ℝ) ^ 3 * ((ρ : ℝ) / u) ^ (3 / 4 : ℝ)) * √(cubeAverage criticalCorr ρ) := by ring
      _ = K * ((u : ℝ) / ρ) ^ (225 / 100 : ℝ) * ((ρ : ℝ) ^ 3 * √(cubeAverage criticalCorr ρ)) := by
          rw [hpow]; ring
      _ ≤ _ := by
          unfold spinScale
          gcongr
          exact le_max_right _ _
  · intro u ρ hu hρ
    have hu0 : (0 : ℝ) < u := by exact_mod_cast hu
    have h1 := (sqrt_average_le hA hu hρ).2
    have hpow : ((ρ : ℝ) / u) ^ (300 / 100 : ℝ) * (u : ℝ) ^ 3 = (ρ : ℝ) ^ 3 := by
      rw [show (300 / 100 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← mul_pow,
        div_mul_cancel₀ _ hu0.ne']
    have h3 := Real.sqrt_nonneg (cubeAverage criticalCorr u)
    calc spinScale (cubeAverage criticalCorr) ρ
        ≤ (ρ : ℝ) ^ 3 * (K * √(cubeAverage criticalCorr u)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = K * ((ρ : ℝ) / u) ^ (300 / 100 : ℝ) * ((u : ℝ) ^ 3 * √(cubeAverage criticalCorr u)) := by
          rw [← hpow]; ring
      _ ≤ _ := by
          unfold spinScale
          gcongr
          exact le_max_right _ _

/-! ### Contraction -/

theorem abs_boxLift_le (f : (box → Bool) → ℝ) (σ : Site → Bool) : |boxLift box f σ| ≤ ‖f‖ := by
  rw [← Real.norm_eq_abs]; exact norm_le_pi_norm f _

theorem norm_cellMean_le_of (J : Site → Site → ℝ) {U : Finset Site} {f : (box → Bool) → ℝ} {M : ℝ}
    (h : ∀ τ, |predict J (box \ U) (boxLift box f) τ| ≤ M) : ‖cellMean (stateWeight J box) U f‖ ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h fun _ => true)
  refine (pi_norm_le_iff_of_nonneg hM).mpr fun τ => ?_
  rw [cellMean_stateWeight, Real.norm_eq_abs]
  exact h _

/-- The predictions contract, for every coupling near the critical one and up to a multiple of the
radius `r`. -/
theorem exists_cellContraction (hin : CriticalInputs Δ) (hodds : WeakOdds) (hE : BondLower E)
    (h : ResponseBounds E δ₀ t₁ R₁ C₁) {S : ℝ} (hS : 0 ≤ S) :
    ∃ (c₀ CH : ℝ) (r₀ : ℕ), 0 < c₀ ∧ c₀ < 1 ∧ 1 ≤ CH ∧
      (∀ r : ℕ, r₀ ≤ r → 0 ≤ criticalCoupling - S / critWeight r) ∧
      ∀ r : ℕ, r₀ ≤ r → ∀ J, IsCoupling (criticalCoupling - S / critWeight r) criticalCoupling J →
        ∀ (box : Finset Site) (top : ℕ), (top : ℝ) ≤ c₀ * r →
          CellContraction box (stateWeight J box) (fun n => critNorm n) (cubeAverage criticalCorr) CH top := by
  obtain ⟨c₀, C, r₀, hP⟩ := exists_predictionBounds hin hodds hE h hS
  obtain ⟨K₀, hK₀, C', hC', hodd⟩ := exists_predict_le_exterior hin hodds
  obtain ⟨ε, K, hA⟩ := exists_avgBounds criticalCoupling_nonneg hin.pair hin.ratio
  obtain ⟨Cg, hg⟩ := exists_scaleGrowth hin hE h
  have hK := hA.one_le
  have hCg := hg.one_le
  have hK₀1 : (1 : ℝ) ≤ K₀ := by exact_mod_cast (by omega : 1 ≤ K₀)
  set CH : ℝ := max C (max C' (max (8 * Cg) (K * K₀ ^ 2))) with hCH
  have hCH1 : 1 ≤ CH := hP.one_le.trans (le_max_left _ _)
  have hCH2 : C' ≤ CH := (le_max_left _ _).trans (le_max_right _ _)
  have hCH3 : 8 * Cg ≤ CH := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCH4 : K * K₀ ^ 2 ≤ CH := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨c₀, CH, r₀, hP.c_pos, hP.c_lt, hCH1, hP.coupling_nonneg, fun r hr J hJ box top htop => ?_⟩
  have hJ0 : IsCoupling 0 criticalCoupling J := hJ.mono (hP.coupling_nonneg r hr) le_rfl
  have hmean : ∀ f : (box → Bool) → ℝ, cellMean (stateWeight J box) box f = 0 →
      couplingMean J (boxLift box f) = 0 := fun f hf => by
    have := congrFun hf fun _ => true
    rwa [cellMean_stateWeight_box] at this
  have htriv : ∀ (U : Finset Site) (f : (box → Bool) → ℝ) (τ : Site → Bool),
      |predict J (box \ U) (boxLift box f) τ| ≤ ‖f‖ := fun U f τ =>
    abs_predict_le hJ0 _ (isLocal_boxLift f) (abs_boxLift_le f) τ
  refine ⟨hCH1, ?_, ?_⟩
  · intro x u ρ hu huρ hρ hbox f hf h0
    have hρ1 : 1 ≤ ρ := hu.trans huρ
    have hau : 0 < cubeAverage criticalCorr u := avg_pos criticalCoupling_nonneg hu
    have haρ : 0 < cubeAverage criticalCorr ρ := avg_pos criticalCoupling_nonneg hρ1
    refine norm_cellMean_le_of J fun τ => ?_
    by_cases hfar : K₀ * u < ρ
    · have h1 := hodd J hJ0 x u ρ hu hfar (boxLift box f) (dependsOn_boxLift_of_mem hf) (hmean f h0)
        (box \ openCube x ρ) (fun y hy => le_dist_of_notMem_openCube hρ1 (Finset.mem_sdiff.mp hy).2) τ
      have h2 : couplingMean J (fun σ => |boxLift box f σ|) ≤ ‖f‖ := by
        refine (couplingMean_mono J (isLocal_boxLift fun s => |f s|) (isLocal_const ‖f‖) fun σ =>
          abs_boxLift_le f σ).trans (couplingMean_const J _).le
      refine h1.trans ?_
      rw [Real.sqrt_div haρ.le]
      have h3 := couplingMean_nonneg J fun σ => abs_nonneg (boxLift box f σ)
      gcongr
    · refine (htriv _ f τ).trans ?_
      have h1 : cubeAverage criticalCorr u ≤ K * (K₀ : ℝ) ^ 2 * cubeAverage criticalCorr ρ :=
        avg_comparable hA hu hρ1 hK₀1 (by exact_mod_cast not_lt.mp hfar)
      have h2 : √(cubeAverage criticalCorr u) ≤ CH * √(cubeAverage criticalCorr ρ) := by
        have h3 : cubeAverage criticalCorr u ≤ CH ^ 2 * cubeAverage criticalCorr ρ :=
          h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) haρ.le)
        refine (Real.sqrt_le_sqrt h3).trans ?_
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
      have h4 : 1 ≤ CH * (√(cubeAverage criticalCorr ρ) / √(cubeAverage criticalCorr u)) := by
        rw [← mul_div_assoc, one_le_div (Real.sqrt_pos.mpr hau)]; exact h2
      exact le_mul_of_one_le_left (norm_nonneg _) h4
  · intro x u ρ hu huρ hρ hbox f hf h0 heven
    have hρ1 : 1 ≤ ρ := hu.trans huρ
    have hdu := critNorm_pos h u
    have hdρ := critNorm_pos h ρ
    refine norm_cellMean_le_of J fun τ => ?_
    by_cases hfar : 2 * u ≤ ρ
    · have hc : IsCentredEven (couplingState J : Measure (Site → Bool)) (closedCube x u : Set Site)
          (boxLift box f) := ⟨dependsOn_boxLift_of_mem hf, fun σ => congrFun heven fun v => σ v, hmean f h0⟩
      have h1 := hP.even r hr J hJ x u ρ hu hfar
        ((by exact_mod_cast hρ : (ρ : ℝ) ≤ top).trans htop) (boxLift box f) hc
        (box \ openCube x ρ) Finset.sdiff_disjoint τ
      refine h1.trans ?_
      have h2 := couplingNorm_le_const (J := J) (isLocal_boxLift f) (norm_nonneg f) (abs_boxLift_le f)
      gcongr
      · exact couplingNorm_nonneg _ _
      · exact le_max_left _ _
    · refine (htriv _ f τ).trans ?_
      have h1 := hg.bond_mono hu huρ
      have hu0 : (0 : ℝ) < u := by exact_mod_cast hu
      have h2 : (ρ : ℝ) ≤ 2 * u := by exact_mod_cast (not_le.mp hfar).le
      have h3 : critNorm u ≤ CH * critNorm ρ := by
        have h4 : (u : ℝ) ^ 3 * critNorm u ≤ (u : ℝ) ^ 3 * (8 * Cg * critNorm ρ) := by
          calc (u : ℝ) ^ 3 * critNorm u ≤ Cg * ((ρ : ℝ) ^ 3 * critNorm ρ) := h1
            _ ≤ Cg * ((2 * (u : ℝ)) ^ 3 * critNorm ρ) := by gcongr
            _ = _ := by ring
        exact (le_of_mul_le_mul_left h4 (by positivity)).trans
          (mul_le_mul_of_nonneg_right hCH3 hdρ.le)
      have h4 : 1 ≤ CH * (critNorm ρ / critNorm u) := by
        rw [← mul_div_assoc, one_le_div hdu]; exact h3
      exact le_mul_of_one_le_left (norm_nonneg _) h4

end IsingMag
