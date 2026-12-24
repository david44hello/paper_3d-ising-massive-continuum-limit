-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.BondPolynomial

/-!
# A bond acts like one polynomial in smears: the main statement
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E : ℝ}

/-- All constants of the comparison, for the ring data `D` and the shell test `φ`. -/
structure BondSetup (Δ E : ℝ) (D : RingData) (φ : CTest) (t₁ : ℝ) (R₁ : ℕ) (C ω c₀ c₁ K r₀ : ℝ) : Prop where
  shape : D.Shape
  shell : IsShellTest D.shellRadius φ
  shell_two : 2 ≤ D.shellRadius
  delta_pos : 0 < D.delta
  time_pos : 0 < t₁
  beta_lt : D.beta < criticalCoupling
  resp : ResponseBounds E D.delta t₁ R₁ C
  resp_line : ResponseLine D.delta t₁ R₁ C ω
  low : 0 < c₀ ∧ 0 < c₁ ∧ 1 ≤ K ∧ 4 ≤ r₀
  variance : ∀ t N, Admissible D.delta t₁ R₁ t N → D.beta ≤ criticalCoupling - t →
    ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J → ∀ s : ℝ, D.base ≤ s → K * s ≤ N →
      1 / 2 ≤ ProbabilityTheory.variance (smearPoly D.poly D.test s 0) (couplingState J : Measure (Site → Bool))
  pair : ∀ t N, Admissible D.delta t₁ R₁ t N → D.beta ≤ criticalCoupling - t →
    ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J → ∀ r : ℝ, r₀ ≤ r → K * r ≤ N →
      ∀ x', Adjacent 0 x' → c₁ * predNorm J 0 x' r ≤ bondPair J x' φ r
  top : ∀ t N, Admissible D.delta t₁ R₁ t N → D.beta ≤ criticalCoupling - t →
    ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J → ∀ s ρ : ℝ, D.base ≤ s → K * s ≤ ρ → K * ρ ≤ N →
      ∀ x x', Adjacent x x' → ∃ b : ℝ, c₀ ≤ |b| * predNorm J x x' (2 * s) ∧
        ∀ r : ℝ, 2 * s ≤ r → r ≤ ρ → ∀ g : (Site → Bool) → ℝ, IsLocal g →
          DependsOn g {y | r ≤ ‖scaled 1 (y - x)‖} →
            |couplingMean J fun σ => ((D.withBase s).unit J x 0 σ - b * centred J (bondSpin x x') σ) * g σ|
              ≤ 3 * C * (2 * s / r) ^ ω * (predNorm J x x' r / predNorm J x x' (2 * s)) * couplingNorm J g

theorem exists_bondSetup (hin : ThermalInputs Δ E) :
    ∃ (D : RingData) (φ : CTest) (t₁ : ℝ) (R₁ : ℕ) (C ω c₀ c₁ K r₀ : ℝ), BondSetup Δ E D φ t₁ R₁ C ω c₀ c₁ K r₀ := by
  obtain ⟨D, t₁, R₁, m₁, c, h⟩ := exists_setup hin
  have hs := h.valid.toShape
  have hE1 := hin.bond.one_lt
  obtain ⟨C₂, hC₂⟩ := h.responseBounds hE1 hin.odds
  obtain ⟨C₃, hC₃⟩ := h.responseLine (by linarith)
  have hrb := hC₂ (max C₂ C₃) (le_max_left _ _)
  have hrl := hC₃ (max C₂ C₃) (le_max_right _ _)
  have h2 : 2 ≤ D.shellRadius := by
    have h1 : (1 : ℝ) ≤ (D.ratio : ℝ) ^ 2 := one_le_pow₀ (by linarith [hs.ratio_ge'])
    have h3 := hs.base_ge
    rw [RingData.shellRadius]
    nlinarith
  obtain ⟨φ, hφ⟩ := exists_bondShellTest h2
  obtain ⟨c₁, r₀, K₁, hc₁, hr₀, hK₁, hpair⟩ := h.exists_pair_lower hin.critical hφ
  obtain ⟨c₀, K₂, hc₀, hK₂, htop⟩ := h.exists_top_multiple hin.bond hrb hrl
  have hrat : 0 ≤ 100 * (D.ratio : ℝ) := by positivity
  set K := max (max K₁ K₂) (100 * D.ratio) with hK
  have hK₁K : K₁ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK₂K : K₂ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨D, φ, t₁, R₁, max C₂ C₃, D.lineExp, c₀, c₁, K, r₀, hs, hφ, h2, h.valid.delta_pos, h.time_pos,
    h.valid.beta_lt, hrb, hrl, ⟨hc₀, hc₁, hK₁.trans hK₁K, hr₀⟩, ?_, ?_, ?_⟩
  · intro t N ht hβ J hJ s hs' hsN
    have hg := h.valid.good (criticalCoupling - t) (by linarith [ht.le, h.time_le]) hβ (by linarith [ht.nonneg]) J hJ N
      ht.stable
    refine (hg.step 0 s hs' (le_trans ?_ hsN)).2
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [hs.base_ge])
  · intro t N ht hβ J hJ r hr hrN x' hx
    exact hpair t N ht hβ J hJ r hr ((mul_le_mul_of_nonneg_right hK₁K (by linarith)).trans hrN) x' hx
  · intro t N ht hβ J hJ s ρ hs' hsρ hρN x x' hx
    have hs0 : 0 ≤ s := by linarith [hs.base_ge]
    have h1 : 1 * s ≤ K * s := mul_le_mul_of_nonneg_right (hK₁.trans hK₁K) hs0
    exact htop t N ht hβ J hJ s ρ hs' ((mul_le_mul_of_nonneg_right hK₂K hs0).trans hsρ)
      ((mul_le_mul_of_nonneg_right hK₂K (by linarith)).trans hρN) x x' hx

/-- The rotated polynomial of the bond, from the shrunk polynomial of the ring. -/
noncomputable def bondPoly (D : RingData) (hD : D.Shape) (Δ Λ : ℝ) (φ : CTest) : TestPoly :=
  MvPolynomial.C (D.ringFactor hD Δ Λ φ)⁻¹
    * (D.ringPoly hD Δ Λ (LinearIsometryEquiv.refl ℝ Space) - MvPolynomial.C (limitMean (D.basePoly hD)))

theorem polyAt_bondPoly {D : RingData} (hD : D.Shape) (Δ Λ : ℝ) (φ : CTest) (g : Space ≃ₗᵢ[ℝ] Space) (r : ℝ) (x : Site) :
    polyAt r x (MvPolynomial.rename (pullCTest g.toAffineIsometryEquiv) (bondPoly D hD Δ Λ φ))
      = fun σ => (D.ringFactor hD Δ Λ φ)⁻¹ * (polyAt r x (D.ringPoly hD Δ Λ g) σ - limitMean (D.basePoly hD)) := by
  rw [bondPoly, map_mul, map_sub, MvPolynomial.rename_C, MvPolynomial.rename_C, RingData.ringPoly_pull]
  simp only [polyAt_mul, polyAt_sub, polyAt_C]

section Main

variable {D : RingData} {φ : CTest} {t₁ C ω c₀ c₁ K r₀ : ℝ} {R₁ : ℕ}

/-- The choice of the factor `Λ`. -/
theorem exists_shrink (hω : 0 < ω) {X ε : ℝ} (hε : 0 < ε) (hX : 0 ≤ X) (K : ℝ) :
    ∃ Λ : ℝ, 2 ≤ Λ ∧ K ≤ Λ ∧ (2 / Λ) ^ ω * X ≤ ε := by
  have h1 : Tendsto (fun Λ : ℝ => 2 / Λ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 := (h1.rpow_const (p := ω) (Or.inr hω.le)).mul_const X
  rw [Real.zero_rpow hω.ne', zero_mul] at h2
  obtain ⟨Λ, h3, h4, h5⟩ := ((h2.eventually_lt_const hε).and
    ((eventually_ge_atTop 2).and (eventually_ge_atTop K))).exists
  exact ⟨Λ, h4, h5, h3.le⟩

/-- What holds at one member of the family, far enough along the filter. -/
structure GoodRadius (D : RingData) (φ : CTest) (t₁ : ℝ) (R₁ : ℕ) (C K r₀ Λ β r : ℝ) (N : ℕ) : Prop where
  adm : Admissible D.delta t₁ R₁ (criticalCoupling - β) N
  le : β ≤ criticalCoupling
  beta : D.beta ≤ β
  reach : (K + C) * r ≤ N
  large : r₀ + D.base * Λ ≤ r

theorem BondSetup.eventually_good (h : BondSetup Δ E D φ t₁ R₁ C ω c₀ c₁ K r₀) (Λ : ℝ) {ι : Type*} {l : Filter ι}
    {β R : ι → ℝ} (hf : NearCritical l β R) :
    ∀ᶠ i in l, ∃ N, GoodRadius D φ t₁ R₁ C K r₀ Λ (β i) (R i) N := by
  filter_upwards [hf.admissible h.delta_pos h.time_pos R₁ (K + C), hf.le,
    hf.tends.eventually (lt_mem_nhds h.beta_lt), hf.limit.scale.eventually_ge_atTop (r₀ + D.base * Λ)]
    with i ⟨N, hN, ha⟩ hle hb hR
  exact ⟨N, ha, hle, hb.le, hN, hR⟩

/-- Numbers at one radius, for every bond at the origin. -/
theorem BondSetup.numbers (h : BondSetup Δ E D φ t₁ R₁ C ω c₀ c₁ K r₀) (hE : BondLower E) {Λ β r : ℝ} {N : ℕ}
    (hΛ : 2 ≤ Λ) (hg : GoodRadius D φ t₁ R₁ C K r₀ Λ β r N) :
    0 < r ∧ 4 ≤ r ∧ D.base ≤ r / Λ ∧ 4 ≤ 2 / Λ * r ∧ 2 / Λ * r ≤ r ∧ C * r ≤ N ∧ K * r ≤ N ∧
      ∀ x', Adjacent 0 x' → 0 < predNorm (coupling β) 0 x' r ∧ 0 < predNorm (coupling β) 0 x' (2 / Λ * r) ∧
        c₁ * predNorm (coupling β) 0 x' r ≤ bondPair (coupling β) x' φ r ∧
        (C * Λ ^ 3)⁻¹ ≤ predNorm (coupling β) 0 x' r / predNorm (coupling β) 0 x' (2 / Λ * r) := by
  obtain ⟨-, -, hK, hr₀⟩ := h.low
  have hC := h.resp.one_le
  have hb := h.shape.base_ge
  have hΛ0 : 0 < Λ := by linarith
  have hbΛ : 0 ≤ D.base * Λ := by positivity
  have hr4 : 4 ≤ r := by linarith [hg.large]
  have hr0 : 0 < r := by linarith
  have hs : D.base ≤ r / Λ := by rw [le_div_iff₀ hΛ0]; linarith [hg.large]
  have hu : 2 / Λ * r = 2 * (r / Λ) := by ring
  have hur : 2 / Λ * r ≤ r := mul_le_of_le_one_left hr0.le ((div_le_one hΛ0).mpr hΛ)
  have hCN : C * r ≤ N := (mul_le_mul_of_nonneg_right (by linarith) hr0.le).trans hg.reach
  have hKN : K * r ≤ N := (mul_le_mul_of_nonneg_right (by linarith) hr0.le).trans hg.reach
  have hu4 : 4 ≤ 2 / Λ * r := by rw [hu]; linarith
  have hJ := isCoupling_family hg.le
  refine ⟨hr0, hr4, hs, hu4, hur, hCN, hKN, fun x' hx => ?_⟩
  have h1 := h.resp.predNorm_pos hg.adm hJ hx hCN
  have h2 := h.resp.predNorm_pos hg.adm hJ hx ((mul_le_mul_of_nonneg_left hur (by linarith)).trans hCN)
  refine ⟨h1, h2, h.pair _ N hg.adm (by linarith [hg.beta]) _ hJ r (by linarith [hg.large]) hKN x' hx, ?_⟩
  have h3 := h.resp.predNorm_le hE hg.adm hJ hx hu4 hr4 hCN (show 1 ≤ Λ by linarith) (by
    rw [← mul_assoc, mul_div_cancel₀ _ hΛ0.ne']; linarith)
  rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ h2, one_mul]
  linarith

/-- The factor `a` is at least a constant times the ratio of the prediction norms. -/
theorem BondSetup.factor_lower (h : BondSetup Δ E D φ t₁ R₁ C ω c₀ c₁ K r₀) (hin : ThermalInputs Δ E)
    {Λ CF : ℝ} (hΛ : 2 ≤ Λ) (hKΛ : K ≤ Λ) (hCF : |limitMean (squarePoly φ * squarePoly φ)| + 2 ≤ CF)
    (hη : 3 * C * (2 / Λ) ^ ω * CF ≤ c₀ * c₁ / 2) {ι : Type*} {l : Filter ι} {β R : ι → ℝ} (hf : NearCritical l β R) :
    ∀ᶠ i in l, ∀ x', Adjacent 0 x' → c₀ * c₁ / 8 * (predNorm (coupling (β i)) 0 x' (R i)
      / predNorm (coupling (β i)) 0 x' (2 / Λ * R i)) ≤ |D.ringFactor h.shape Δ Λ φ| := by
  obtain ⟨hc₀, hc₁, hK, hr₀⟩ := h.low
  have hC := h.resp.one_le
  have hΛ0 : 0 < Λ := by linarith
  have hν : 0 < c₀ * c₁ / 8 * (C * Λ ^ 3)⁻¹ := by positivity
  have ht := RingData.tendsto_ringFactor_base hin.critical h.shape hΛ0 h.shell hf.limit
  filter_upwards [h.eventually_good Λ hf, (Metric.tendsto_nhds.mp ht) _ hν,
    hf.limit.eventually_norm_le hin.critical (squarePoly φ)] with i ⟨N, hg⟩ hA hF x' hx
  obtain ⟨hr0, hr4, hs, hu4, hur, hCN, hKN, hx'⟩ := h.numbers hin.bond hΛ hg
  obtain ⟨hd, hdu, hD, hm⟩ := hx' x' hx
  have hJ := isCoupling_family hg.le
  have hJ0 := h.resp.isCoupling hg.adm hJ
  have hu : 2 / Λ * R i = 2 * (R i / Λ) := by ring
  have hbeta : D.beta ≤ criticalCoupling - (criticalCoupling - β i) := by linarith [hg.beta]
  have hKs : K * (R i / Λ) ≤ R i := by
    rw [mul_div_assoc', div_le_iff₀ hΛ0, mul_comm]
    exact mul_le_mul_of_nonneg_left hKΛ hr0.le
  have hvar := h.variance _ N hg.adm hbeta _ hJ (R i / Λ) hs (hKs.trans
    ((le_mul_of_one_le_left hr0.le hK).trans hKN))
  obtain ⟨b, hb, hline⟩ := h.top _ N hg.adm hbeta _ hJ (R i / Λ) (R i) hs hKs hKN 0 x' hx
  have hsq := isLocal_polyAt hr0 0 (squarePoly φ)
  have hdep : DependsOn (polyAt (R i) 0 (squarePoly φ)) {y | R i ≤ ‖scaled 1 (y - 0)‖} := dependsOn_squarePoly hr0 h.shell
  have h1 := hline (R i) (by rw [← hu]; exact hur) le_rfl _ hsq hdep
  have hs' := (h.shape)
  set v := √(ProbabilityTheory.variance (smearPoly D.poly D.test (R i / Λ) 0)
    (couplingState (coupling (β i)) : Measure (Site → Bool))) with hv
  have hv2 : 1 / 2 ≤ v := by
    rw [hv]
    refine Real.le_sqrt_of_sq_le ?_
    norm_num
    linarith
  set p := smearPoly D.poly D.test (R i / Λ) 0 with hp
  have hpl : IsLocal p := by
    have h2 := isLocal_polyAt (div_pos hr0 hΛ0) 0 (D.basePoly h.shape)
    rwa [RingData.basePoly, polyAt_rename] at h2
  have hq : (D.withBase (R i / Λ)).unit (coupling (β i)) 0 0 = fun σ => v⁻¹ * centred (coupling (β i)) p σ := by
    funext σ
    rw [RingData.unit, RingData.scale_zero, unitFunction, div_eq_inv_mul]
    rfl
  have hB : IsLocal (centred (coupling (β i)) (bondSpin 0 x')) := isLocal_centred_bondSpin _ _ _
  have hpc := isLocal_centred (coupling (β i)) hpl
  have e1 : (couplingMean (coupling (β i)) fun σ => ((D.withBase (R i / Λ)).unit (coupling (β i)) 0 0 σ
      - b * centred (coupling (β i)) (bondSpin 0 x') σ) * polyAt (R i) 0 (squarePoly φ) σ)
      = (couplingMean (coupling (β i)) fun σ => centred (coupling (β i)) p σ * polyAt (R i) 0 (squarePoly φ) σ) / v
        - b * bondPair (coupling (β i)) x' φ (R i) := by
    rw [hq, couplingMean_sub_mul _ (hpc.const_mul' _) hB hsq, bondPair, polyAt_squarePoly, div_eq_inv_mul,
      ← couplingMean_const_mul _ v⁻¹]
    simp only [mul_assoc]
  rw [e1] at h1
  have hη0 : 0 ≤ 3 * C * (2 / Λ) ^ ω := by positivity
  have hratio : 0 ≤ predNorm (coupling (β i)) 0 x' (R i) / predNorm (coupling (β i)) 0 x' (2 / Λ * R i) := by positivity
  have hexp : 2 * (R i / Λ) / R i = 2 / Λ := by field_simp
  rw [hexp, ← hu] at h1
  rw [← hu] at hb
  refine bond_factor_lower (η := 3 * C * (2 / Λ) ^ ω) (CF := CF) (m₀ := (C * Λ ^ 3)⁻¹) hv2 (h1.trans ?_) hb hD hd hdu rfl
    hm hc₀ hc₁ ?_ hη le_rfl
  · exact mul_le_mul_of_nonneg_left (hF.trans hCF) (by positivity)
  · rw [abs_sub_comm, ← Real.dist_eq]
    exact hA.le

/-- **A bond acts like one polynomial in smears.**  The constant `CF` bounds the norm of the square. -/
theorem BondSetup.main (h : BondSetup Δ E D φ t₁ R₁ C ω c₀ c₁ K r₀) (hin : ThermalInputs Δ E)
    {Λ CF Mp κ : ℝ} (hΛ : 2 ≤ Λ) (hKΛ : K ≤ Λ) (hκ : 0 < κ) (hCF : |limitMean (squarePoly φ * squarePoly φ)| + 2 = CF)
    (hMp : |limitMean (D.basePoly h.shape * D.basePoly h.shape)| + 2 = Mp)
    (hη : 3 * C * (2 / Λ) ^ ω * CF ≤ c₀ * c₁ / 2)
    (hη' : 2 * (3 * C * (2 / Λ) ^ ω) * Mp * CF ≤ κ * (c₀ * c₁ / 8) * c₁ / 2) (g : Space ≃ₗᵢ[ℝ] Space)
    {ι : Type*} {l : Filter ι} {β R : ι → ℝ} (hf : NearCritical l β R) :
    ∀ᶠ i in l, ∀ x', Adjacent 0 x' → ∀ F : (Site → Bool) → ℝ, IsLocal F →
      DependsOn F {y | R i ≤ ‖scaled 1 (y - 0)‖} →
        |(couplingMean (coupling (β i)) fun σ => centred (coupling (β i)) (bondSpin 0 x') σ * F σ)
          - bondPair (coupling (β i)) x' φ (R i) * couplingMean (coupling (β i)) fun σ =>
            polyAt (R i) 0 (MvPolynomial.rename (pullCTest g.toAffineIsometryEquiv) (bondPoly D h.shape Δ Λ φ)) σ * F σ|
          ≤ κ * bondPair (coupling (β i)) x' φ (R i) * couplingNorm (coupling (β i)) F := by
  obtain ⟨hc₀, hc₁, hK, hr₀⟩ := h.low
  have hC := h.resp.one_le
  have hΛ0 : 0 < Λ := by linarith
  have hCF0 : 0 < CF := by rw [← hCF]; positivity
  have hMp0 : 0 < Mp := by rw [← hMp]; positivity
  set P := D.ringPoly h.shape Δ Λ g with hP
  set M₀ := limitMean (D.basePoly h.shape) with hM₀
  obtain ⟨ν, hν⟩ : ∃ ν, ν = κ * (c₀ * c₁ / 8) * c₁ * (C * Λ ^ 3)⁻¹ / 2 / (1 + CF) := ⟨_, rfl⟩
  have hν0 : 0 < ν := by rw [hν]; positivity
  have ht := RingData.tendsto_ringFactor hin.critical h.shape hΛ0 h.shell g hf.limit
  have hmean := hf.limit.tendsto_polyAt hin.critical P
  rw [hP, RingData.limitMean_ringPoly hin.critical h.shape hΛ0] at hmean
  have hnorm := hf.limit.eventually_centred_norm_le hin.critical P
  rw [hP, RingData.limitMean_ringPoly_sq hin.critical h.shape hΛ0, hMp] at hnorm
  filter_upwards [h.eventually_good Λ hf, (Metric.tendsto_nhds.mp ht) _ hν0, (Metric.tendsto_nhds.mp hmean) _ hν0, hnorm,
    hf.limit.eventually_norm_le hin.critical (squarePoly φ), h.factor_lower hin hΛ hKΛ hCF.le hη hf]
    with i ⟨N, hg⟩ hA hm hpn hF hlow x' hx F hFl hFd
  obtain ⟨hr0, hr4, hs, hu4, hur, hCN, hKN, hx'⟩ := h.numbers hin.bond hΛ hg
  obtain ⟨hd, hdu, hD, hm₀⟩ := hx' x' hx
  have hJ := isCoupling_family hg.le
  have hJ0 := h.resp.isCoupling hg.adm hJ
  rw [hCF] at hF
  have hsq := isLocal_polyAt hr0 0 (squarePoly φ)
  have hdep : DependsOn (polyAt (R i) 0 (squarePoly φ)) {y | R i ≤ ‖scaled 1 (y - 0)‖} := dependsOn_squarePoly hr0 h.shell
  have hPl := isLocal_polyAt hr0 0 P
  have hpc := isLocal_centred (coupling (β i)) hPl
  have hB : IsLocal (centred (coupling (β i)) (bondSpin 0 x')) := isLocal_centred_bondSpin _ _ _
  have hev := RingData.isCentredEven_ringPoly h.shape Δ hΛ0 hr0 g (coupling (β i))
  obtain ⟨b, -, hb⟩ := h.resp_line.multiple_below hg.adm hJ hJ0 hx hu4 hur hCN hdu hd hev hpc
  have hexp : 2 / Λ * R i / R i = 2 / Λ := by field_simp
  have hη0 : 0 ≤ 3 * C * (2 / Λ) ^ ω := by positivity
  -- the estimates with the square and with `F`
  have b1 := hb (R i) hur le_rfl _ hsq hdep
  have b2 := hb (R i) hur le_rfl F hFl hFd
  rw [hexp, couplingMean_sub_mul _ hpc hB hsq] at b1
  rw [hexp, couplingMean_sub_mul _ hpc hB hFl] at b2
  have hratio : 0 < predNorm (coupling (β i)) 0 x' (R i) / predNorm (coupling (β i)) 0 x' (2 / Λ * R i) := by positivity
  have e1 : (couplingMean (coupling (β i)) fun σ => centred (coupling (β i)) (bondSpin 0 x') σ
      * polyAt (R i) 0 (squarePoly φ) σ) = bondPair (coupling (β i)) x' φ (R i) := by rw [bondPair, polyAt_squarePoly]
  rw [e1] at b1
  have hDabs := (abs_bondPair_le hJ0 hx hr4 h.shell).trans (mul_le_mul_of_nonneg_left hF hd.le)
  have hFn := couplingNorm_nonneg (coupling (β i)) F
  have e2 : (couplingMean (coupling (β i)) fun σ => polyAt (R i) 0 (MvPolynomial.rename
      (pullCTest g.toAffineIsometryEquiv) (bondPoly D h.shape Δ Λ φ)) σ * F σ) = (D.ringFactor h.shape Δ Λ φ)⁻¹
        * ((couplingMean (coupling (β i)) fun σ => centred (coupling (β i)) (polyAt (R i) 0 P) σ * F σ)
          + (couplingMean (coupling (β i)) (polyAt (R i) 0 P) - M₀) * couplingMean (coupling (β i)) F) := by
    rw [polyAt_bondPoly, unit_couplingMean_centred_mul _ hPl hFl]
    have e3 : (fun σ => (D.ringFactor h.shape Δ Λ φ)⁻¹ * (polyAt (R i) 0 P σ - M₀) * F σ)
        = fun σ => (D.ringFactor h.shape Δ Λ φ)⁻¹ * (polyAt (R i) 0 P σ * F σ - M₀ * F σ) := funext fun σ => by ring
    rw [e3, couplingMean_const_mul, couplingMean_sub _ (hPl.mul' hFl) (hFl.const_mul' _), couplingMean_const_mul]
    ring
  rw [e2]
  refine bond_algebra (η := 3 * C * (2 / Λ) ^ ω) (CF := CF) (Mp := Mp) (ν := ν) (c₁ := c₁) (c₃ := c₀ * c₁ / 8)
    (m₀ := (C * Λ ^ 3)⁻¹) (b1.trans ?_) (b2.trans ?_) (abs_bond_pair_le hJ0 hx hr4 hFl hFd) hDabs hD ?_ ?_ ?_ hFn hd hratio hm₀
    (hlow x' hx) hc₁ (by positivity) hκ hCF0.le hMp0.le hη0 hν0.le ?_ hη'
  · gcongr
    exact couplingNorm_nonneg _ _
  · gcongr
  · rw [abs_sub_comm, ← Real.dist_eq]
    exact hA.le
  · rw [← Real.dist_eq]
    exact hm.le
  · exact ((abs_couplingMean_le _ F).trans (couplingMean_abs_le_norm _ hFl))
  · rw [hν, div_mul_cancel₀ _ (by positivity)]

end Main

/-- **A bond acts like one polynomial in smears.**  For every `κ > 0` there is one polynomial `P` with tests in
the unit ball, mean zero and correlation one with the square of the radial smear, such that `D(R) P` predicts
a bond at the origin from the distance `R` on, up to `κ D(R)`.  This holds for `P` composed with any linear
isometry, and for all couplings near the critical one. -/
theorem exists_bond_polynomial (hin : ThermalInputs Δ E) : ∃ (φ : CTest) (b c₁ C₁ : ℝ), 2 ≤ b ∧ IsShellTest b φ ∧
    0 < c₁ ∧ 0 < C₁ ∧
    (∀ {ι : Type} (l : Filter ι) (β R : ι → ℝ), NearCritical l β R → ∀ᶠ i in l, ∀ x', Adjacent 0 x' →
      0 < predNorm (coupling (β i)) 0 x' (R i) ∧
      c₁ * predNorm (coupling (β i)) 0 x' (R i) ≤ bondPair (coupling (β i)) x' φ (R i) ∧
      bondPair (coupling (β i)) x' φ (R i) ≤ C₁ * predNorm (coupling (β i)) 0 x' (R i)) ∧
    ∀ κ : ℝ, 0 < κ → ∃ P : TestPoly, P ∈ MvPolynomial.supported ℝ (ballTests 1) ∧ limitMean P = 0 ∧
      limitMean (P * squarePoly φ) = 1 ∧
      ∀ (g : Space ≃ₗᵢ[ℝ] Space) {ι : Type} (l : Filter ι) (β R : ι → ℝ), NearCritical l β R →
        ∀ᶠ i in l, ∀ x', Adjacent 0 x' → ∀ F : (Site → Bool) → ℝ, IsLocal F →
          DependsOn F {y | R i ≤ ‖scaled 1 (y - 0)‖} →
            |(couplingMean (coupling (β i)) fun σ => centred (coupling (β i)) (bondSpin 0 x') σ * F σ)
              - bondPair (coupling (β i)) x' φ (R i) * couplingMean (coupling (β i)) fun σ =>
                polyAt (R i) 0 (MvPolynomial.rename (pullCTest g.toAffineIsometryEquiv) P) σ * F σ|
              ≤ κ * bondPair (coupling (β i)) x' φ (R i) * couplingNorm (coupling (β i)) F := by
  obtain ⟨D, φ, t₁, R₁, C, ω, c₀, c₁, K, r₀, h⟩ := exists_bondSetup hin
  obtain ⟨hc₀, hc₁, hK, hr₀⟩ := h.low
  have hC := h.resp.one_le
  set CF := |limitMean (squarePoly φ * squarePoly φ)| + 2 with hCF
  set Mp := |limitMean (D.basePoly h.shape * D.basePoly h.shape)| + 2 with hMp
  have hCF0 : 0 < CF := by positivity
  have hMp0 : 0 < Mp := by positivity
  refine ⟨φ, D.shellRadius, c₁, CF, h.shell_two, h.shell, hc₁, hCF0, ?_, ?_⟩
  · intro ι l β R hf
    filter_upwards [h.eventually_good 2 hf, hf.limit.eventually_norm_le hin.critical (squarePoly φ)]
      with i ⟨N, hg⟩ hF x' hx
    obtain ⟨hr0, hr4, -, -, -, -, -, hx'⟩ := h.numbers hin.bond le_rfl hg
    obtain ⟨hd, -, hD, -⟩ := hx' x' hx
    have hJ0 := h.resp.isCoupling hg.adm (isCoupling_family hg.le)
    refine ⟨hd, hD, (le_abs_self _).trans ((abs_bondPair_le hJ0 hx hr4 h.shell).trans ?_)⟩
    rw [mul_comm CF]
    exact mul_le_mul_of_nonneg_left hF hd.le
  · intro κ hκ
    obtain ⟨Λ, hΛ, hKΛ, hsmall⟩ := exists_shrink h.resp_line.rate_pos (X := 3 * C * CF + 6 * C * Mp * CF)
      (ε := min (c₀ * c₁ / 2) (κ * (c₀ * c₁ / 8) * c₁ / 2)) (by positivity) (by positivity) K
    have hΛ0 : 0 < Λ := by linarith
    have hw : 0 ≤ (2 / Λ) ^ ω := by positivity
    have hη : 3 * C * (2 / Λ) ^ ω * CF ≤ c₀ * c₁ / 2 := by
      refine le_trans ?_ (hsmall.trans (min_le_left _ _))
      calc 3 * C * (2 / Λ) ^ ω * CF = (2 / Λ) ^ ω * (3 * C * CF) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hw
    have hη' : 2 * (3 * C * (2 / Λ) ^ ω) * Mp * CF ≤ κ * (c₀ * c₁ / 8) * c₁ / 2 := by
      refine le_trans ?_ (hsmall.trans (min_le_right _ _))
      calc 2 * (3 * C * (2 / Λ) ^ ω) * Mp * CF = (2 / Λ) ^ ω * (6 * C * Mp * CF) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hw
    have hcrit : NearCritical atTop (fun _ : ℝ => criticalCoupling) (fun r : ℝ => r) :=
      nearCritical_critical hin.critical tendsto_id
    have ha : D.ringFactor h.shape Δ Λ φ ≠ 0 := by
      obtain ⟨r, hr, N, hg⟩ := ((h.factor_lower hin hΛ hKΛ hCF.symm.le hη hcrit).and (h.eventually_good Λ hcrit)).exists
      obtain ⟨-, -, -, -, -, -, -, hx'⟩ := h.numbers hin.bond hΛ hg
      obtain ⟨hd, hdu, -, -⟩ := hx' (axisPoint 1) adjacent_zero_axisPoint
      exact abs_pos.mp ((by positivity : (0 : ℝ) < _).trans_le (hr (axisPoint 1) adjacent_zero_axisPoint))
    have hPl := hcrit.limit.tendsto_polyAt hin.critical
    refine ⟨bondPoly D h.shape Δ Λ φ, ?_, ?_, ?_, fun g ι l β R hf => h.main hin hΛ hKΛ hκ hCF.symm hMp.symm hη hη' g hf⟩
    · refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.sub_mem _ ?_ (Subalgebra.algebraMap_mem _ _))
      refine MvPolynomial.supported_mono ?_ (RingData.ringPoly_mem h.shape Δ hΛ0 _)
      intro f hf y hy
      exact hf y (lt_of_le_of_lt ((div_le_one hΛ0).mpr hΛ) hy)
    · refine tendsto_nhds_unique (hPl _) ?_
      have h1 := ((hPl (D.ringPoly h.shape Δ Λ (LinearIsometryEquiv.refl ℝ Space))).sub_const
        (limitMean (D.basePoly h.shape))).const_mul (D.ringFactor h.shape Δ Λ φ)⁻¹
      rw [RingData.limitMean_ringPoly hin.critical h.shape hΛ0, sub_self, mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with r hr
      have hl := isLocal_polyAt hr 0 (D.ringPoly h.shape Δ Λ (LinearIsometryEquiv.refl ℝ Space))
      simp only [bondPoly, polyAt_mul, polyAt_sub, polyAt_C]
      rw [couplingMean_const_mul, couplingMean_sub _ hl (isLocal_const _), couplingMean_const]
    · refine tendsto_nhds_unique (hPl _) ?_
      have h1 := ((hPl (D.ringPoly h.shape Δ Λ (LinearIsometryEquiv.refl ℝ Space) * squarePoly φ)).sub
        ((hPl (squarePoly φ)).const_mul (limitMean (D.basePoly h.shape)))).const_mul (D.ringFactor h.shape Δ Λ φ)⁻¹
      have h2 : (D.ringFactor h.shape Δ Λ φ)⁻¹ * (limitMean (D.ringPoly h.shape Δ Λ (LinearIsometryEquiv.refl ℝ Space)
          * squarePoly φ) - limitMean (D.basePoly h.shape) * limitMean (squarePoly φ)) = 1 := inv_mul_cancel₀ ha
      rw [h2] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with r hr
      have hl := isLocal_polyAt hr 0 (D.ringPoly h.shape Δ Λ (LinearIsometryEquiv.refl ℝ Space))
      have hl' := isLocal_polyAt hr 0 (squarePoly φ)
      simp only [bondPoly, polyAt_mul, polyAt_sub, polyAt_C]
      rw [← couplingMean_const_mul (coupling criticalCoupling) (limitMean (D.basePoly h.shape)),
        ← couplingMean_sub _ (hl.mul' hl') (hl'.const_mul' _), ← couplingMean_const_mul]
      congr 1
      funext σ
      ring

end IsingMag
