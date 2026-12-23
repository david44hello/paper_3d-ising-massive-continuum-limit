-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Units.BondVector
public import IsingMag.Units.ReturnVector

/-!
# The vectors of a return family

By the cited factorization through finite readings the limit of the means of `U · g i`, `U` near the point `a`,
is at most `2 C₁` times the norm of the vector of `U`.  So it is the inner product with a vector `w a`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

variable {Δ E : ℝ} {ι : Type} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

theorem region_inv_collar (hm : TestMaps Δ) {p : FieldPoly (Fin 1)} (hp : InRegion collarRegion p) :
    InRegion unitBall (mapTests (invTest Δ) p) :=
  InRegion.map (fun f hf x hx => by
    obtain ⟨h0, h1⟩ := mem_tsupport_invTest hm hx
    have h2 : 1 < ‖invPoint x‖ := (hf h1).1
    rw [norm_invPoint] at h2
    have h3 : 0 < ‖x‖ := norm_pos_iff.mpr h0
    exact (one_lt_inv₀ h3).mp h2) hp

/-- The mean of a polynomial in the ball times a polynomial outside. -/
theorem abs_fieldMean_collar_le (h : RadialSetup Δ E vec Ψ Ψ₂ Q) {U q : FieldPoly (Fin 1)}
    (hU : InRegion unitBall U) (hq : InRegion collarRegion q) {K : ℝ} (hK : 0 ≤ K) (hqK : fieldMean (q * q) ≤ K ^ 2) :
    |fieldMean (U * q)| ≤ K * ‖Ψ U‖ := by
  have hm := h.maps
  set V := mapTests (invTest Δ) q with hV
  have hVr : InRegion unitBall V := region_inv_collar hm hq
  have hVV : mapTests (invTest Δ) V = q := by
    rw [hV, mapTests_comp]
    simp only [invTest_invTest hm]
    exact mapTests_id _
  have h1 : fieldMean (U * q) = ⟪Ψ V, Ψ U⟫_ℝ := by
    rw [inner_realization hm h.one hVr hU, hVV, mul_comm]
  have hnorm : ‖Ψ V‖ ^ 2 ≤ K ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_realization hm h.one hVr hVr, hVV]
    have h2 : fieldMean (V * V) = fieldMean (q * q) := by
      rw [hV, ← map_mul]
      exact (h.invariance 1 _ (Or.inl (isInversionMap_invTest hm)) _).1
    have h3 := point_integrable_fieldEval h.integrable (q * V)
    have h4 := point_integrable_fieldEval h.integrable (q * q)
    have h5 := point_integrable_fieldEval h.integrable (V * V)
    have h6 : fieldMean (q * V) ≤ (fieldMean (q * q) + fieldMean (V * V)) / 2 := by
      rw [fieldMean, fieldMean, fieldMean, ← integral_add h4 h5, ← integral_div]
      refine integral_mono h3 ((h4.add h5).div_const 2) fun ω => ?_
      simp only [Pi.add_apply, point_fieldEval_mul]
      nlinarith [sq_nonneg (fieldEval q ω - fieldEval V ω)]
    linarith
  have h7 : ‖Ψ V‖ ≤ K := (sq_le_sq₀ (norm_nonneg _) hK).mp hnorm
  rw [h1]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h7 (norm_nonneg _))

theorem isLocal_sub' {F G : (Site → Bool) → ℝ} (hF : IsLocal F) (hG : IsLocal G) : IsLocal fun σ => F σ - G σ := by
  have h1 := hF.add' (hG.const_mul' (-1))
  refine (congrArg IsLocal ?_).mp h1
  funext σ
  ring

theorem couplingNorm_le_of_sq {J : Site → Site → ℝ} {f : (Site → Bool) → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (h : (couplingMean J fun σ => f σ ^ 2) ≤ η ^ 2) : couplingNorm J f ≤ η := by
  refine (sq_le_sq₀ (couplingNorm_nonneg _ _) hη).mp ?_
  rw [couplingNorm_sq]
  exact h

namespace ReturnFamily

variable {β : ι → ℝ} {ρ : ι → ℕ} {C₁ : ℝ} {g : ι → (Site → Bool) → ℝ} {𝒰 : Ultrafilter ι}

/-- Moments about moving sites converge. -/
theorem tendsto_poly {l : Filter ι} (h : ReturnFamily l β ρ C₁ g) (hin : ThermalInputs Δ E) (P : FieldPoly (Fin 1))
    (x : ι → Site) : Tendsto (fun i => couplingMean (coupling (β i)) (polyAt ((4 * ρ i : ℕ) : ℝ) (x i) (toTest P))) l
      (𝓝 (fieldMean P)) := by
  have h1 := ((h.cold_four hin).near hin).limit.tendsto_polyAt hin.critical (toTest P)
  rw [limitMean_toTest] at h1
  refine h1.congr' ?_
  filter_upwards [h.eventually_goodAt] with i hg
  exact (couplingMean_polyAt_shift hg.nonneg hg.radius_pos _ _).symm

/-- **The limit functional is bounded by the norm of the radial space.** -/
theorem value_bound (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) (hin : ThermalInputs Δ E) (hread : FiniteReadings)
    (h : ReturnFamily (𝒰 : Filter ι) β ρ C₁ g) {a : Space} (ha : ‖a‖ ≤ 1 / 2) {U : FieldPoly (Fin 1)}
    (hU : InRegion unitBall U) {L : ℝ} (hL : Tendsto (value β ρ g a U) 𝒰 (𝓝 L)) : |L| ≤ 2 * C₁ * ‖Ψ U‖ := by
  classical
  have hC := h.const_pos
  refine le_of_forall_pos_le_add fun ε' hε' => ?_
  obtain ⟨M, hM, hnorm⟩ := h.exists_norm_bound hin (toTest U)
  set ε := ε' / (2 * C₁ * M) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨m, I, u, w, p, hp, δ₀, β₀, r₀, K, hδ₀, hβ₀, hR⟩ := hread ε hε
  obtain ⟨κ, n₀, hκ, hlow⟩ := exists_reading_lower hin.critical hp
  set η₁ := min ε 1 / (I + 1) with hη₁
  have hI1 : (0 : ℝ) < I + 1 := by positivity
  have hη₁0 : 0 < η₁ := div_pos (lt_min hε one_pos) hI1
  have hη₁ε : I * η₁ ≤ ε := by
    rw [hη₁, mul_div_assoc', div_le_iff₀ hI1]
    have h1 := min_le_left ε 1
    have h2 : (0 : ℝ) ≤ I := Nat.cast_nonneg I
    nlinarith
  have hη₁1 : I * η₁ ≤ 1 := by
    rw [hη₁, mul_div_assoc', div_le_iff₀ hI1]
    have h1 := min_le_right ε 1
    have h2 : (0 : ℝ) ≤ I := Nat.cast_nonneg I
    nlinarith
  choose q hq hqa using fun k => exists_reading_poly hin hp k (show 0 < η₁ ^ 2 by positivity)
  have hcold := h.cold_four hin
  have hqa' : ∀ᶠ i in (𝒰 : Filter ι), ∀ k, ∀ x : Site, IsLocal (readingAt u w p (4 * ρ i) x k) ∧
      (couplingMean (coupling (β i)) fun σ => (readingAt u w p (4 * ρ i) x k σ
        - polyAt ((4 * ρ i : ℕ) : ℝ) x (toTest (q k)) σ) ^ 2) ≤ η₁ ^ 2 :=
    eventually_all.mpr fun k => hqa k (r := fun i => 4 * ρ i) hcold
  have hstab : ∀ᶠ i in (𝒰 : Filter ι), IsStableThrough (β i) δ₀ (K * (4 * ρ i)) := by
    filter_upwards [(hcold.near hin).stable δ₀ K hδ₀] with i ⟨N, hN, hs⟩
    refine unit_isStableThrough_anti ?_ hs
    exact_mod_cast hN
  let x : ι → Site := fun i => siteAt (ρ i) a
  let y : Fin I → ι → ℝ := fun k i => (couplingMean (coupling (β i)) fun σ => readingAt u w p (4 * ρ i) (x i) k σ * g i σ)
    / couplingMean (coupling (β i)) (readingAt u w p (4 * ρ i) (x i) k)
  have hyb : ∀ᶠ i in (𝒰 : Filter ι), ∀ k, |y k i| ≤ C₁ := by
    filter_upwards [h.eventually_goodAt, hqa', h.radius_ge n₀] with i hg hqi hn k
    exact hg.reading_value hp (hqi k (x i)).1
      (hκ.trans_le (hlow (β i) hg.nonneg hg.le (4 * ρ i) (by omega) (x i) k))
  choose Y hYb hY using fun k => exists_ultra_limit 𝒰 (hyb.mono fun i hi => hi k)
  let qs : FieldPoly (Fin 1) := ∑ k, MvPolynomial.C (Y k) * q k
  have hqs : InRegion collarRegion qs := InRegion.sum fun k _ => (InRegion.C _).mul (hq k)
  have hpolyqs : ∀ (r : ℝ) (z : Site) (σ : Site → Bool),
      polyAt r z (toTest qs) σ = ∑ k, Y k * polyAt r z (toTest (q k)) σ := fun r z σ => by
    simp only [qs, map_sum, map_mul, toTest_C, polyAt, MvPolynomial.eval_C]
  -- the square of the combined polynomial
  have hsq : fieldMean (qs * qs) ≤ (2 * C₁) ^ 2 := by
    refine le_of_tendsto (h.tendsto_poly hin (qs * qs) x) ?_
    filter_upwards [h.eventually_goodAt, hqa'] with i hg hqi
    set r : ℝ := ((4 * ρ i : ℕ) : ℝ) with hr
    have hlq : ∀ k, IsLocal (polyAt r (x i) (toTest (q k))) := fun k => isLocal_polyAt hg.radius_pos _ _
    have hle : ∀ k, IsLocal fun σ => (readingAt u w p (4 * ρ i) (x i) k σ - polyAt r (x i) (toTest (q k)) σ) ^ 2 :=
      fun k => (isLocal_sub' (hqi k (x i)).1 (hlq k)).comp_real fun z => z ^ 2
    have hpt : ∀ σ, polyAt r (x i) (toTest (qs * qs)) σ ≤ 2 * C₁ ^ 2 + 2 * (I * C₁ ^ 2)
        * ∑ k, (readingAt u w p (4 * ρ i) (x i) k σ - polyAt r (x i) (toTest (q k)) σ) ^ 2 := by
      intro σ
      have e1 : polyAt r (x i) (toTest (qs * qs)) σ = (∑ k, Y k * polyAt r (x i) (toTest (q k)) σ) ^ 2 := by
        rw [map_mul, polyAt_mul]
        change polyAt r (x i) (toTest qs) σ * polyAt r (x i) (toTest qs) σ = _
        rw [hpolyqs, sq]
      have e2 : ∑ k, Y k * polyAt r (x i) (toTest (q k)) σ
          = (∑ k, Y k * readingAt u w p (4 * ρ i) (x i) k σ)
            + ∑ k, -(Y k * (readingAt u w p (4 * ρ i) (x i) k σ - polyAt r (x i) (toTest (q k)) σ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      have e3 : |∑ k, Y k * readingAt u w p (4 * ρ i) (x i) k σ| ≤ C₁ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ k, |Y k * readingAt u w p (4 * ρ i) (x i) k σ|
            ≤ ∑ k, C₁ * readingAt u w p (4 * ρ i) (x i) k σ := Finset.sum_le_sum fun k _ => by
              rw [abs_mul, abs_of_pos (a := readingAt u w p (4 * ρ i) (x i) k σ) (hp.pos k _)]
              exact mul_le_mul_of_nonneg_right (hYb k) (hp.pos k _).le
          _ = C₁ := by
              rw [← Finset.mul_sum]
              have := hp.sum fun j => boxReading (u j) (w j) (4 * ρ i) (x i) σ
              simp only [readingAt, this, mul_one]
      have e4 : (∑ k, -(Y k * (readingAt u w p (4 * ρ i) (x i) k σ - polyAt r (x i) (toTest (q k)) σ))) ^ 2
          ≤ I * C₁ ^ 2 * ∑ k, (readingAt u w p (4 * ρ i) (x i) k σ - polyAt r (x i) (toTest (q k)) σ) ^ 2 := by
        refine sq_sum_le_card_mul_sum_sq.trans ?_
        rw [Finset.card_univ, Fintype.card_fin, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg I)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [neg_sq, mul_pow]
        exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [(abs_le.mp (hYb k)).1]) (abs_le.mp (hYb k)).2)
          (sq_nonneg _)
      have e5 : (∑ k, Y k * readingAt u w p (4 * ρ i) (x i) k σ) ^ 2 ≤ C₁ ^ 2 :=
        sq_le_sq' (by linarith [(abs_le.mp e3).1]) (abs_le.mp e3).2
      rw [e1, e2]
      have e6 := add_sq_le' (∑ k, Y k * readingAt u w p (4 * ρ i) (x i) k σ)
        (∑ k, -(Y k * (readingAt u w p (4 * ρ i) (x i) k σ - polyAt r (x i) (toTest (q k)) σ)))
      linarith
    have hls : IsLocal fun σ => ∑ k, (readingAt u w p (4 * ρ i) (x i) k σ - polyAt r (x i) (toTest (q k)) σ) ^ 2 :=
      isLocal_finsetSum' _ fun k _ => hle k
    refine (couplingMean_mono _ (isLocal_polyAt hg.radius_pos _ _) ((isLocal_const _).add' (hls.const_mul' _)) hpt).trans ?_
    rw [couplingMean_add _ (isLocal_const _) (hls.const_mul' _), couplingMean_const, couplingMean_const_mul,
      couplingMean_sum _ _ (fun k σ => (readingAt u w p (4 * ρ i) (x i) k σ - polyAt r (x i) (toTest (q k)) σ) ^ 2)
        fun k _ => hle k]
    have h1 : ∑ k, (couplingMean (coupling (β i)) fun σ =>
        (readingAt u w p (4 * ρ i) (x i) k σ - polyAt r (x i) (toTest (q k)) σ) ^ 2) ≤ I * η₁ ^ 2 := by
      refine (Finset.sum_le_sum fun k _ => (hqi k (x i)).2).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : (I : ℝ) * (I * η₁ ^ 2) ≤ 1 := by
      have h3 : (I : ℝ) * (I * η₁ ^ 2) = (I * η₁) ^ 2 := by ring
      rw [h3]
      exact pow_le_one₀ (by positivity) hη₁1
    have h3 : 2 * (I * C₁ ^ 2) * ∑ k, (couplingMean (coupling (β i)) fun σ =>
        (readingAt u w p (4 * ρ i) (x i) k σ - polyAt r (x i) (toTest (q k)) σ) ^ 2)
          ≤ 2 * (I * C₁ ^ 2) * (I * η₁ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : 2 * (I * C₁ ^ 2) * (I * η₁ ^ 2) = 2 * C₁ ^ 2 * (I * (I * η₁ ^ 2)) := by ring
    have h5 : 2 * C₁ ^ 2 * ((I : ℝ) * (I * η₁ ^ 2)) ≤ 2 * C₁ ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  -- the value is close to a sum over the readings
  have hclose : ∀ᶠ i in (𝒰 : Filter ι), |value β ρ g a U i - ∑ k, couplingMean (coupling (β i))
      (polyAt ((4 * ρ i : ℕ) : ℝ) (x i) (toTest (U * q k))) * y k i| ≤ ε' := by
    filter_upwards [h.eventually_goodAt, hqa', hyb, hnorm, hstab, h.radius_ge (max r₀ 1),
      (hcold.tendsto_beta hin).eventually (lt_mem_nhds hβ₀)] with i hg hqi hy hMi hst hr hβ
    set r : ℝ := ((4 * ρ i : ℕ) : ℝ) with hrdef
    have hr0 : r₀ ≤ 4 * ρ i := by have := (le_max_left r₀ 1).trans hr; omega
    have hfl : IsLocal (polyAt r (x i) (toTest U)) := isLocal_polyAt hg.radius_pos _ _
    have h1 := hg.reading hC.le hε.le (x := x i) le_rfl (norm_siteAt_le hg.one_le ha)
      (hR (β i) hβ.le hg.le (4 * ρ i) hr0 hst)
      (dependsOn_toTest (by have := hg.one_le; omega) (x i) hU)
    have h2 : ε * C₁ * (couplingMean (coupling (β i)) fun σ => |polyAt r (x i) (toTest U) σ|) ≤ ε * C₁ * M :=
      mul_le_mul_of_nonneg_left ((couplingMean_abs_le_norm _ hfl).trans (hMi _)) (by positivity)
    have h3 : |∑ k, (couplingMean (coupling (β i)) fun σ => polyAt r (x i) (toTest U) σ
          * readingAt u w p (4 * ρ i) (x i) k σ) * y k i
        - ∑ k, couplingMean (coupling (β i)) (polyAt r (x i) (toTest (U * q k))) * y k i| ≤ M * ε * C₁ := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h4 : ∀ k, |(couplingMean (coupling (β i)) fun σ => polyAt r (x i) (toTest U) σ
          * readingAt u w p (4 * ρ i) (x i) k σ) * y k i
          - couplingMean (coupling (β i)) (polyAt r (x i) (toTest (U * q k))) * y k i| ≤ M * η₁ * C₁ := fun k => by
        have hlp := (hqi k (x i)).1
        have hlq : IsLocal (polyAt r (x i) (toTest (q k))) := isLocal_polyAt hg.radius_pos _ _
        rw [← sub_mul, abs_mul]
        refine mul_le_mul ?_ (hy k) (abs_nonneg _) (by positivity)
        rw [map_mul, polyAt_mul, ← couplingMean_sub _ (hfl.mul' hlp) (hfl.mul' hlq)]
        simp only [← mul_sub]
        refine (abs_couplingMean_mul_le _ hfl (isLocal_sub' hlp hlq)).trans ?_
        exact mul_le_mul (hMi _) (couplingNorm_le_of_sq hη₁0.le (hqi k (x i)).2) (couplingNorm_nonneg _ _) hM.le
      refine (Finset.sum_le_sum fun k _ => h4 k).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (I : ℝ) * (M * η₁ * C₁) = M * (I * η₁) * C₁ := by ring
        _ ≤ M * ε * C₁ := by gcongr
    have h5 : ε * C₁ * M + M * ε * C₁ = ε' := by
      rw [hεdef]
      field_simp
      ring
    calc _ ≤ |value β ρ g a U i - ∑ k, (couplingMean (coupling (β i)) fun σ => polyAt r (x i) (toTest U) σ
          * readingAt u w p (4 * ρ i) (x i) k σ) * y k i| + _ := abs_sub_le _ _ _
      _ ≤ ε * C₁ * M + M * ε * C₁ := add_le_add (h1.trans h2) h3
      _ = ε' := h5
  have hlim : Tendsto (fun i => ∑ k, couplingMean (coupling (β i))
      (polyAt ((4 * ρ i : ℕ) : ℝ) (x i) (toTest (U * q k))) * y k i) 𝒰 (𝓝 (fieldMean (U * qs))) := by
    have h1 : fieldMean (U * qs) = ∑ k, fieldMean (U * q k) * Y k := by
      simp only [qs, Finset.mul_sum, fieldMean]
      simp only [point_fieldEval_sum]
      rw [integral_finset_sum _ fun k _ => point_integrable_fieldEval hS.integrable _]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [point_fieldEval_mul, point_fieldEval_C]
      ring
    rw [h1]
    exact tendsto_finset_sum _ fun k _ => (h.tendsto_poly hin (U * q k) x).mul (hY k)
  have hfin : |L - fieldMean (U * qs)| ≤ ε' := le_of_tendsto ((hL.sub hlim).abs) hclose
  have h1 := abs_fieldMean_collar_le hS hU hqs (by positivity : 0 ≤ 2 * C₁) hsq
  have h2 := abs_sub_abs_le_abs_sub L (fieldMean (U * qs))
  linarith

/-- The vectors of the limit functionals. -/
theorem exists_vectors (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) (hin : ThermalInputs Δ E) (hread : FiniteReadings)
    (h : ReturnFamily (𝒰 : Filter ι) β ρ C₁ g) : ∃ w : Space → H, ∀ a : Space, ‖a‖ ≤ 1 / 2 →
      ∀ U : FieldPoly (Fin 1), InRegion unitBall U → Tendsto (value β ρ g a U) 𝒰 (𝓝 ⟪w a, Ψ U⟫_ℝ) := by
  classical
  choose L hL using fun (a : Space) (U : FieldPoly (Fin 1)) => h.exists_value_limit hin a U
  have hadd : ∀ a U U', L a (U + U') = L a U + L a U' := fun a U U' => by
    refine tendsto_nhds_unique (hL a _) (((hL a U).add (hL a U')).congr' ?_)
    filter_upwards [h.eventually_goodAt] with i hg
    have h1 := isLocal_polyAt hg.radius_pos (siteAt (ρ i) a) (toTest U)
    have h2 := isLocal_polyAt hg.radius_pos (siteAt (ρ i) a) (toTest U')
    simp only [value]
    rw [← couplingMean_add _ (h1.mul' hg.loc) (h2.mul' hg.loc), map_add, polyAt_add]
    simp only [add_mul]
  have hsmul : ∀ a (c : ℝ) U, L a (c • U) = c * L a U := fun a c U => by
    refine tendsto_nhds_unique (hL a _) (((hL a U).const_mul c).congr fun i => ?_)
    simp only [value]
    rw [← couplingMean_const_mul, map_smul, MvPolynomial.smul_eq_C_mul, polyAt_mul, polyAt_C]
    simp only [mul_assoc]
  have key : ∀ a : Space, ‖a‖ ≤ 1 / 2 → ∃ w : H, ∀ U : FieldPoly (Fin 1), InRegion unitBall U → L a U = ⟪w, Ψ U⟫_ℝ := by
    intro a ha
    let S : Submodule ℝ (FieldPoly (Fin 1)) := Subalgebra.toSubmodule (MvPolynomial.supported ℝ
      {x : Fin 1 × OffTest | tsupport (x.2.1 : Space → ℝ) ⊆ unitBall})
    let Λ : S →ₗ[ℝ] ℝ :=
      { toFun := fun U => L a U.1
        map_add' := fun U U' => hadd a U.1 U'.1
        map_smul' := fun c U => hsmul a c U.1 }
    obtain ⟨w, hw⟩ := exists_riesz_of_bound (Ψ.domRestrict S) Λ (K := 2 * C₁) fun U =>
      value_bound hS hin hread h ha U.2 (hL a U.1)
    exact ⟨w, fun U hU => hw ⟨U, hU⟩⟩
  refine ⟨fun a => if ha : ‖a‖ ≤ 1 / 2 then (key a ha).choose else 0, fun a ha U hU => ?_⟩
  simp only [dif_pos ha]
  rw [← (key a ha).choose_spec U hU]
  exact hL a U

/-! ### Properties of the vectors -/

variable {w : Space → H}

/-- Small differences do not count. -/
theorem tendsto_of_near {l : Filter ι} (h : ReturnFamily l β ρ C₁ g) {A B : ι → (Site → Bool) → ℝ}
    (hAB : IsNear l (fun i => coupling (β i)) A B) (hA : ∀ᶠ i in l, IsLocal (A i)) (hB : ∀ᶠ i in l, IsLocal (B i)) :
    Tendsto (fun i => (couplingMean (coupling (β i)) fun σ => A i σ * g i σ)
      - couplingMean (coupling (β i)) fun σ => B i σ * g i σ) l (𝓝 0) := by
  have h1 := (hAB.lim 1 le_rfl).const_mul C₁
  rw [mul_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [h.eventually_goodAt, hA, hB] with i hg ha hb
  rw [← couplingMean_sub _ (ha.mul' hg.loc) (hb.mul' hg.loc), Real.norm_eq_abs]
  simp only [← sub_mul, pow_one]
  exact hg.abs_mean_le_one (isLocal_sub' ha hb)

theorem moveTest_one_toC {a : Space} {f f' : OffTest} (hff : ∀ x, f'.1 x = f.1 (x - a)) :
    moveTest Δ 1 a f.toC = f'.toC := by
  refine Subtype.ext (SchwartzMap.ext fun x => ?_)
  rw [moveTest_apply Δ one_pos, Real.one_rpow, one_mul, inv_one, one_smul]
  exact (hff x).symm

theorem same_values (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) (hin : ThermalInputs Δ E)
    (h : ReturnFamily (𝒰 : Filter ι) β ρ C₁ g) (hw : ∀ a : Space, ‖a‖ ≤ 1 / 2 →
      ∀ U : FieldPoly (Fin 1), InRegion unitBall U → Tendsto (value β ρ g a U) 𝒰 (𝓝 ⟪w a, Ψ U⟫_ℝ)) :
    RadialSetup.SameValues Ψ w := by
  intro a ha k X hX hX'
  have hzero : ‖(0 : Space)‖ ≤ 1 / 2 := by rw [norm_zero]; norm_num
  have key : ∀ f f' : Fin k → OffTest, (∀ i, tsupport ((f i).1 : Space → ℝ) ⊆ unitBall) →
      (∀ i, tsupport ((f' i).1 : Space → ℝ) ⊆ unitBall) → (∀ i x, (f' i).1 x = (f i).1 (x - a)) →
        ⟪w a, Ψ (spinProduct f)⟫_ℝ = ⟪w 0, Ψ (spinProduct f')⟫_ℝ := by
    intro f f' hf hf' hff
    have hsc := (h.cold_four hin).scale
    have hsf := ((h.cold_four hin).near hin).limit.toScaledFamily
    have h1 := hw a ha _ (inRegion_spinProduct hf)
    have h2 := hw 0 hzero _ (inRegion_spinProduct hf')
    have hne : ∀ᶠ i in (𝒰 : Filter ι), ((4 * ρ i : ℕ) : ℝ) ≠ 0 := by
      filter_upwards [h.eventually_goodAt] with i hg using hg.radius_pos.ne'
    have hnear := hsf.near_polyAt_move hin.critical (ρ := fun i => ((4 * ρ i : ℕ) : ℝ))
      (x := fun i => siteAt (ρ i) a) one_pos
      ((tendsto_const_nhds (x := (1 : ℝ))).congr' (hne.mono fun i hi => (div_self hi).symm))
      ((tendsto_latticePoint a).comp hsc) (toTest (spinProduct f))
    have hren : MvPolynomial.rename (moveTest Δ 1 a) (toTest (spinProduct f)) = toTest (spinProduct f') := by
      simp only [spinProduct, map_prod, toTest, MvPolynomial.rename_X]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [moveTest_one_toC (hff i)]
    rw [hren] at hnear
    have hloc : ∀ (P : TestPoly) (z : ι → Site), ∀ᶠ i in (𝒰 : Filter ι), IsLocal (polyAt ((4 * ρ i : ℕ) : ℝ) (z i) P) :=
      fun P z => h.eventually_goodAt.mono fun i hg => isLocal_polyAt hg.radius_pos _ _
    have h3 := h.tendsto_of_near hnear (hloc _ _) (hloc _ fun _ => 0)
    have h4 : ∀ i, siteAt (ρ i) 0 = 0 := fun i => latticePoint_zero _
    change Tendsto (fun i => value β ρ g a _ i) _ _ at h1
    change Tendsto (fun i => value β ρ g 0 _ i) _ _ at h2
    simp only [value, h4] at h1 h2
    have h5 := h1.sub h2
    exact sub_eq_zero.mp (tendsto_nhds_unique h5 h3)
  obtain ⟨f', hf', heq⟩ := (concentrates_pointBumps hX).exists_shift a fun i => (hX'.2 i).1
  have h1 := (tendsto_const_nhds (x := w 0)).inner (𝕜 := ℝ)
    (hf'.tendsto_pointVector hS.inputs hS.correlations hS.maps hS.one hX')
  have h2 := (tendsto_const_nhds (x := w a)).inner (𝕜 := ℝ)
    (tendsto_pointBumps hS.inputs hS.correlations hS.maps hS.one hX)
  rw [Finset.prod_const_one, one_smul] at h1
  refine tendsto_nhds_unique h2 (h1.congr' ?_)
  filter_upwards [heq, hf'.eventually_subset isOpen_puncturedBall hX'.2,
    (concentrates_pointBumps hX).eventually_subset isOpen_puncturedBall hX.2] with n h3 h4 h5
  exact (key _ _ (fun i => (h5 i).trans fun x hx => hx.2) (fun i => (h4 i).trans fun x hx => hx.2) h3).symm

theorem smearAt_flip (r : ℝ) (x : Site) (f : Space → ℝ) (σ : Site → Bool) :
    smearAt r x f (fun y => !σ y) = -smearAt r x f σ := by
  simp only [smearAt, spin_not, mul_neg, tsum_neg]

theorem even_zero (hS : RadialSetup Δ E vec Ψ Ψ₂ Q)
    (h : ReturnFamily (𝒰 : Filter ι) β ρ C₁ g) (hw : ∀ U : FieldPoly (Fin 1), InRegion unitBall U →
      Tendsto (value β ρ g 0 U) 𝒰 (𝓝 ⟪w 0, Ψ U⟫_ℝ)) : IsSpinEven vec (w 0) := by
  intro k f hk hf
  have h1 := hw (spinProduct fun i => ballOff (f i) (hf i)) (inRegion_spinProduct fun i => tsupport_ballOff (hf i))
  have h2 : Ψ (spinProduct fun i => ballOff (f i) (hf i)) = vec k f := hS.one_apply k _ hf
  rw [h2] at h1
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [h.eventually_goodAt, h.even] with i hg he
  have hl := isLocal_polyAt hg.radius_pos (siteAt (ρ i) 0) (toTest (spinProduct fun i => ballOff (f i) (hf i)))
  have hval : ∀ σ, polyAt ((4 * ρ i : ℕ) : ℝ) (siteAt (ρ i) 0) (toTest (spinProduct fun i => ballOff (f i) (hf i))) σ
      = ∏ j, smearAt ((4 * ρ i : ℕ) : ℝ) (siteAt (ρ i) 0) (f j) σ := fun σ => by
    simp only [spinProduct, map_prod, toTest, MvPolynomial.rename_X, polyAt, MvPolynomial.eval_X]
    rfl
  have h3 := couplingMean_flip hg.coupled (hl.mul' hg.loc)
  have h4 : ∀ σ, polyAt ((4 * ρ i : ℕ) : ℝ) (siteAt (ρ i) 0) (toTest (spinProduct fun i => ballOff (f i) (hf i)))
        (fun x => !σ x) * g i (fun x => !σ x)
      = -1 * (polyAt ((4 * ρ i : ℕ) : ℝ) (siteAt (ρ i) 0) (toTest (spinProduct fun i => ballOff (f i) (hf i))) σ
        * g i σ) := fun σ => by
    rw [hval, hval, he]
    simp only [smearAt_flip]
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hk.neg_one_pow]
    ring
  simp only [h4, couplingMean_const_mul] at h3
  simp only [value]
  linarith

theorem vacuum_zero (h : ReturnFamily (𝒰 : Filter ι) β ρ C₁ g) (hw : ∀ U : FieldPoly (Fin 1), InRegion unitBall U →
    Tendsto (value β ρ g 0 U) 𝒰 (𝓝 ⟪w 0, Ψ U⟫_ℝ)) : ⟪w 0, Ψ 1⟫_ℝ = 0 := by
  refine tendsto_nhds_unique (hw 1 InRegion.one) (tendsto_const_nhds.congr' ?_)
  filter_upwards [h.mean] with i hi
  simp only [value, map_one, polyAt, one_mul]
  exact hi.symm

/-- If the limit functional about the origin vanishes, there is no such family. -/
theorem false_of_zero (hin : ThermalInputs Δ E) (hm : TestMaps Δ) (hread : FiniteReadings)
    (h : ReturnFamily (𝒰 : Filter ι) β ρ C₁ g) (hzero : ∀ U : FieldPoly (Fin 1), InRegion unitBall U →
      Tendsto (value β ρ g 0 U) 𝒰 (𝓝 0)) : False := by
  classical
  have hC := h.const_pos
  set ε := 1 / (4 * C₁) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨m, I, u, v, p, hp, δ₀, β₀, r₀, K, hδ₀, hβ₀, hR⟩ := hread ε hε
  obtain ⟨κ, n₀, hκ, hlow⟩ := exists_reading_lower hin.critical hp
  set η := κ / (16 * C₁) with hη
  have hη0 : 0 < η := by positivity
  choose q hq hqa using fun k => exists_reading_poly hin hp k (show 0 < η ^ 2 by positivity)
  have hcold := h.cold
  have hqa' : ∀ᶠ i in (𝒰 : Filter ι), ∀ k, ∀ x : Site, IsLocal (readingAt u v p (ρ i) x k) ∧
      (couplingMean (coupling (β i)) fun σ => (readingAt u v p (ρ i) x k σ
        - polyAt (ρ i) x (toTest (q k)) σ) ^ 2) ≤ η ^ 2 := eventually_all.mpr fun k => hqa k hcold
  -- the polynomials of the readings do not see `g`
  have hsmall : ∀ᶠ i in (𝒰 : Filter ι), ∀ k,
      |couplingMean (coupling (β i)) fun σ => polyAt (ρ i) 0 (toTest (q k)) σ * g i σ| ≤ κ / 16 := by
    refine eventually_all.mpr fun k => ?_
    have hquarter : (0 : ℝ) < 1 / 4 := by norm_num
    have hreg : InRegion unitBall (mapTests (scaleTest Δ (1 / 4)) (q k)) :=
      InRegion.map (fun f hf x hx => by
        have h1 := (hf (mem_tsupport_scaleTest hm hquarter hx)).2
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hquarter.le, inv_mul_lt_iff₀ hquarter] at h1
        change ‖x‖ < 1
        linarith) (hq k)
    have h1 := hzero _ hreg
    have hsf := ((h.cold_four hin).near hin).limit.toScaledFamily
    have hnear := hsf.near_polyAt_move hin.critical (ρ := fun i => (ρ i : ℝ)) (x := fun _ => 0) (y := 0) hquarter
      ((tendsto_const_nhds (x := (1 / 4 : ℝ))).congr' (by
        filter_upwards [h.eventually_goodAt] with i hg
        have h2 : (0 : ℝ) < ρ i := by exact_mod_cast hg.one_le
        push_cast
        field_simp))
      ((tendsto_const_nhds (x := (0 : Space))).congr fun i => (scaled_zero _).symm) (toTest (q k))
    rw [← toTest_scale hm hquarter] at hnear
    have h3 := h.tendsto_of_near hnear
      (h.eventually_goodAt.mono fun i hg => isLocal_polyAt (by exact_mod_cast hg.one_le) _ _)
      (h.eventually_goodAt.mono fun i hg => isLocal_polyAt hg.radius_pos _ _)
    have h4 : ∀ i, siteAt (ρ i) 0 = 0 := fun i => latticePoint_zero _
    change Tendsto (fun i => value β ρ g 0 _ i) _ _ at h1
    simp only [value, h4] at h1
    have h5 := (h3.add h1).abs
    simp only [sub_add_cancel, add_zero, abs_zero] at h5
    exact (h5.eventually (gt_mem_nhds (show 0 < κ / 16 by positivity))).mono fun i hi => hi.le
  have hstab : ∀ᶠ i in (𝒰 : Filter ι), IsStableThrough (β i) δ₀ (K * ρ i) := by
    filter_upwards [(hcold.near hin).stable δ₀ K hδ₀] with i ⟨N, hN, hs⟩
    refine unit_isStableThrough_anti ?_ hs
    exact_mod_cast hN
  obtain ⟨i, ⟨⟨⟨⟨⟨hg, hqi⟩, hsi⟩, hst⟩, hβ⟩, hr⟩, F, hF, hF1, hF2⟩ :=
    (((((((h.eventually_goodAt.and hqa').and hsmall).and hstab).and
      ((hcold.tendsto_beta hin).eventually (lt_mem_nhds hβ₀))).and (h.radius_ge (max r₀ n₀)))).and h.witness).exists
  have hFl : IsLocal F := isLocal_of_dependsOn hF
  have h1 := hg.reading hC.le hε.le (x := 0) (by omega : ρ i ≤ 4 * ρ i) (by rw [norm_zero]; positivity)
    (hR (β i) hβ.le hg.le (ρ i) ((le_max_left _ _).trans hr) hst) hF
  have h2 : ∀ k, |(couplingMean (coupling (β i)) fun σ => readingAt u v p (ρ i) 0 k σ * g i σ)
      / couplingMean (coupling (β i)) (readingAt u v p (ρ i) 0 k)| ≤ 1 / 8 := fun k => by
    have hκi := hlow (β i) hg.nonneg hg.le (ρ i) ((le_max_right _ _).trans hr) 0 k
    have hlp := (hqi k 0).1
    have hlq : IsLocal (polyAt (ρ i) 0 (toTest (q k))) := isLocal_polyAt (by exact_mod_cast hg.one_le) _ _
    have h3 : |(couplingMean (coupling (β i)) fun σ => readingAt u v p (ρ i) 0 k σ * g i σ)
        - couplingMean (coupling (β i)) fun σ => polyAt (ρ i) 0 (toTest (q k)) σ * g i σ| ≤ κ / 16 := by
      rw [← couplingMean_sub _ (hlp.mul' hg.loc) (hlq.mul' hg.loc)]
      simp only [← sub_mul]
      refine (hg.abs_mean_le hC.le (isLocal_sub' hlp hlq)).trans ?_
      calc _ ≤ η * C₁ := mul_le_mul_of_nonneg_right (couplingNorm_le_of_sq hη0.le (hqi k 0).2) hC.le
        _ = κ / 16 := by rw [hη]; field_simp
    have h4 := abs_sub_abs_le_abs_sub (couplingMean (coupling (β i)) fun σ => readingAt u v p (ρ i) 0 k σ * g i σ)
      (couplingMean (coupling (β i)) fun σ => polyAt (ρ i) 0 (toTest (q k)) σ * g i σ)
    have h5 := hsi k
    rw [abs_div, abs_of_pos (hκ.trans_le hκi), div_le_iff₀ (hκ.trans_le hκi)]
    linarith
  have h3 : |∑ k, (couplingMean (coupling (β i)) fun σ => F σ * readingAt u v p (ρ i) 0 k σ)
      * ((couplingMean (coupling (β i)) fun σ => readingAt u v p (ρ i) 0 k σ * g i σ)
        / couplingMean (coupling (β i)) (readingAt u v p (ρ i) 0 k))| ≤ 1 / 8 := by
    have hla : ∀ k, IsLocal fun σ => |F σ| * readingAt u v p (ρ i) 0 k σ := fun k =>
      (hFl.comp_real fun z => |z|).mul' (hqi k 0).1
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ k, (couplingMean (coupling (β i)) fun σ => |F σ| * readingAt u v p (ρ i) 0 k σ) * (1 / 8) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          refine mul_le_mul ?_ (h2 k) (abs_nonneg _) (couplingMean_nonneg _ fun σ =>
            mul_nonneg (abs_nonneg _) (hp.pos k _).le)
          refine (abs_couplingMean_le _ _).trans (le_of_eq ?_)
          congr 1
          funext σ
          rw [abs_mul, abs_of_pos (a := readingAt u v p (ρ i) 0 k σ) (hp.pos k _)]
      _ = (couplingMean (coupling (β i)) fun σ => |F σ|) * (1 / 8) := by
          rw [← Finset.sum_mul, ← couplingMean_sum _ _ (fun k σ => |F σ| * readingAt u v p (ρ i) 0 k σ) fun k _ => hla k]
          congr 2
          funext σ
          rw [← Finset.mul_sum]
          have := hp.sum fun j => boxReading (u j) (v j) (ρ i) 0 σ
          simp only [readingAt, this, mul_one]
      _ ≤ 1 / 8 := by linarith
  have h4 : ε * C₁ * (couplingMean (coupling (β i)) fun σ => |F σ|) ≤ 1 / 4 := by
    have h5 : ε * C₁ = 1 / 4 := by rw [hεdef]; field_simp
    rw [h5]
    linarith
  have h5 := (abs_le.mp (h1.trans h4)).2
  have h6 := (abs_le.mp h3).2
  linarith

end ReturnFamily

end IsingMag
