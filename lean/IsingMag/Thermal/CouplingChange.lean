-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.OddsBounds

/-!
# Changing finitely many couplings, and the continuity at the critical coupling
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {J J' : Site → Site → ℝ}

theorem dependsOn_pairEnergy (Λ : Finset Site) (w : Site → Site → ℝ) :
    DependsOn (pairEnergy Λ w) (Λ : Set Site) := by
  intro σ τ h
  simp only [pairEnergy, bondSpin]
  congr 1
  exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by
    rw [h u (Finset.mem_coe.mpr hu), h v (Finset.mem_coe.mpr hv)]

theorem pairEnergy_isLocal (Λ : Finset Site) (w : Site → Site → ℝ) : IsLocal (pairEnergy Λ w) :=
  isLocal_of_dependsOn (dependsOn_pairEnergy Λ w)

theorem IsLocal.comp_real {F : (Site → Bool) → ℝ} (hF : IsLocal F) (φ : ℝ → ℝ) :
    IsLocal fun σ => φ (F σ) := by
  obtain ⟨m, hm⟩ := hF
  exact ⟨m, fun σ τ h => congrArg φ (hm h)⟩

theorem freeMean_change {Λ Λ' : Finset Site} (hΛ : Λ ⊆ Λ')
    (h : ∀ u v, ¬(u ∈ Λ ∧ v ∈ Λ) → J u v = J' u v) (F : (Site → Bool) → ℝ) :
    freeMean J' Λ' F
        * (freeMean J Λ' fun σ => Real.exp (-pairEnergy Λ (fun u v => J u v - J' u v) σ))
      = freeMean J Λ' fun σ => F σ * Real.exp (-pairEnergy Λ (fun u v => J u v - J' u v) σ) := by
  set g : (Site → Bool) → ℝ := fun σ => Real.exp (-pairEnergy Λ (fun u v => J u v - J' u v) σ) with hg
  have henergy : ∀ σ : Λ' → Bool, pairEnergy Λ (fun u v => J u v - J' u v) (extend Λ' σ)
      = interaction (fun u v : Λ' => J u v) (fun _ => 0) σ
        - interaction (fun u v : Λ' => J' u v) (fun _ => 0) σ := by
    intro σ
    have hs : ∀ u : Λ', extend Λ' σ u = σ u := fun u => by rw [extend, dif_pos u.2]
    have h1 : pairEnergy Λ (fun u v => J u v - J' u v) (extend Λ' σ)
        = (1 / 2) * ∑ u ∈ Λ', ∑ v ∈ Λ', (J u v - J' u v) * bondSpin u v (extend Λ' σ) := by
      rw [pairEnergy]
      congr 1
      refine (Finset.sum_congr rfl fun u _ => Finset.sum_subset hΛ fun v _ hv => ?_).trans
        (Finset.sum_subset hΛ fun u _ hu => Finset.sum_eq_zero fun v _ => ?_)
      · rw [h u v fun hh => hv hh.2, sub_self, zero_mul]
      · rw [h u v fun hh => hu hh.1, sub_self, zero_mul]
    rw [h1]
    simp only [interaction, zero_mul, Finset.sum_const_zero, add_zero]
    rw [← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_coe_sort Λ']
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_coe_sort Λ']
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [bondSpin, hs, hs]
    ring
  have hweight : ∀ σ : Λ' → Bool, weight (fun u v : Λ' => J u v) (fun _ => 0) σ * g (extend Λ' σ)
      = weight (fun u v : Λ' => J' u v) (fun _ => 0) σ := by
    intro σ
    simp only [hg]
    rw [henergy, weight, weight, ← Real.exp_add]
    congr 1
    ring
  set Z := partitionFn (fun u v : Λ' => J u v) (fun _ : Λ' => 0) with hZ
  set Z' := partitionFn (fun u v : Λ' => J' u v) (fun _ : Λ' => 0) with hZ'
  have hZpos : 0 < Z := partitionFn_pos _ _
  have hZpos' : 0 < Z' := partitionFn_pos _ _
  have h1 : freeMean J Λ' g = Z' / Z := by
    rw [freeMean, gibbsMean, ← hZ]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => hweight σ
  have h2 : (freeMean J Λ' fun σ => F σ * g σ)
      = (∑ σ, weight (fun u v : Λ' => J' u v) (fun _ => 0) σ * F (extend Λ' σ)) / Z := by
    rw [freeMean, gibbsMean, ← hZ]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← hweight σ]
    ring
  rw [h1, h2, freeMean, gibbsMean, ← hZ']
  field_simp

/-- Couplings that differ only inside `Λ`: the law changes by a density. -/
theorem couplingMean_change (hJ : IsCoupling 0 criticalCoupling J)
    (hJ' : IsCoupling 0 criticalCoupling J') {Λ : Finset Site}
    (h : ∀ u v, ¬(u ∈ Λ ∧ v ∈ Λ) → J u v = J' u v) {F : (Site → Bool) → ℝ} (hF : IsLocal F) :
    couplingMean J' F
      = (couplingMean J fun σ => F σ * Real.exp (-pairEnergy Λ (fun u v => J u v - J' u v) σ))
        / couplingMean J fun σ => Real.exp (-pairEnergy Λ (fun u v => J u v - J' u v) σ) := by
  set g : (Site → Bool) → ℝ := fun σ => Real.exp (-pairEnergy Λ (fun u v => J u v - J' u v) σ) with hg
  have hgl : IsLocal g := (pairEnergy_isLocal Λ _).comp_real fun x => Real.exp (-x)
  have hpos : 0 < couplingMean J g := by
    have hcont : Continuous g := hgl.continuous
    refine (integral_pos_iff_support_of_nonneg (fun σ => (Real.exp_pos _).le) (hgl.integrable _)).mpr ?_
    have : Function.support g = Set.univ := Set.eq_univ_of_forall fun σ => (Real.exp_pos _).ne'
    rw [this]
    simp
  rw [eq_div_iff hpos.ne']
  obtain ⟨N, hN⟩ := exists_subset_cube Λ
  refine tendsto_nhds_unique ((tendsto_freeMean hJ' hF).mul (tendsto_freeMean hJ hgl))
    ((tendsto_freeMean hJ (hF.mul' hgl)).congr' ((eventually_ge_atTop N).mono fun n hn => ?_))
  exact (freeMean_change (hN n hn) h F).symm

theorem pairEnergy_const_mul (Λ : Finset Site) (c : ℝ) (w : Site → Site → ℝ) (σ : Site → Bool) :
    pairEnergy Λ (fun u v => c * w u v) σ = c * pairEnergy Λ w σ := by
  simp only [pairEnergy, mul_assoc, ← Finset.mul_sum]
  ring

/-- The derivative of a mean along a segment of couplings. -/
theorem hasDerivWithinAt_couplingMean {Λ : Finset Site} {w : Site → Site → ℝ}
    (hw : ∀ u v, ¬(u ∈ Λ ∧ v ∈ Λ) → w u v = 0)
    (hJ : ∀ θ ∈ Icc (0 : ℝ) 1, IsCoupling 0 criticalCoupling fun u v => J u v - θ * w u v)
    {F : (Site → Bool) → ℝ} (hF : IsLocal F) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s : ℝ => couplingMean (fun u v => J u v - s * w u v) F)
      (-(couplingMean (fun u v => J u v - θ * w u v) (fun σ => F σ * pairEnergy Λ w σ)
        - couplingMean (fun u v => J u v - θ * w u v) F
          * couplingMean (fun u v => J u v - θ * w u v) (pairEnergy Λ w)))
      (Icc 0 1) θ := by
  set K : Site → Site → ℝ := fun u v => J u v - θ * w u v with hK
  set H := pairEnergy Λ w with hH
  have hHl : IsLocal H := pairEnergy_isLocal Λ w
  -- the derivative of the mean of a local function times the exponential
  have hexp : ∀ G : (Site → Bool) → ℝ, IsLocal G →
      HasDerivAt (fun s : ℝ => couplingMean K fun σ => G σ * Real.exp (-((s - θ) * H σ)))
        (-(couplingMean K fun σ => G σ * H σ)) θ := by
    intro G hG
    obtain ⟨m, hm⟩ := hG.mul' hHl
    obtain ⟨m₁, hm₁⟩ := hG
    obtain ⟨m₂, hm₂⟩ := id hHl
    set M := max m (max m₁ m₂) with hM
    have hGd : DependsOn G (cube M : Set Site) := dependsOn_mono_set
      (Finset.coe_subset.mpr (cube_mono ((le_max_left _ _).trans (le_max_right _ _)))) hm₁
    have hHd : DependsOn H (cube M : Set Site) := dependsOn_mono_set
      (Finset.coe_subset.mpr (cube_mono ((le_max_right _ _).trans (le_max_right _ _)))) hm₂
    have h1 : ∀ s : ℝ, (couplingMean K fun σ => G σ * Real.exp (-((s - θ) * H σ)))
        = ∑ τ : cube M → Bool, (G (extend (cube M) τ) * Real.exp (-((s - θ) * H (extend (cube M) τ))))
          * couplingMean K (agreeOn (cube M : Set Site) (extend (cube M) τ)) := fun s =>
      couplingMean_eq_sum_mass (f := fun σ => G σ * Real.exp (-((s - θ) * H σ))) fun σ τ h => by
        simp only
        rw [hGd h, hHd h]
    have h2 : (couplingMean K fun σ => G σ * H σ)
        = ∑ τ : cube M → Bool, (G (extend (cube M) τ) * H (extend (cube M) τ))
          * couplingMean K (agreeOn (cube M : Set Site) (extend (cube M) τ)) :=
      couplingMean_eq_sum_mass (f := fun σ => G σ * H σ) fun σ τ h => by
        simp only
        rw [hGd h, hHd h]
    simp only [h1]
    rw [h2, ← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun τ _ => ?_
    have h3 : HasDerivAt (fun s : ℝ => -((s - θ) * H (extend (cube M) τ)))
        (-(1 * H (extend (cube M) τ))) θ :=
      (((hasDerivAt_id θ).sub_const θ).mul_const _).neg
    have h4 := ((h3.exp.const_mul (G (extend (cube M) τ))).mul_const
      (couplingMean K (agreeOn (cube M : Set Site) (extend (cube M) τ))))
    convert h4 using 1
    simp only [sub_self, zero_mul, neg_zero, Real.exp_zero]
    ring
  have hN := hexp F hF
  have hD := hexp (fun _ => 1) (isLocal_const 1)
  simp only [one_mul] at hD
  have hquot := hN.div hD (by simp [couplingMean_const])
  have hval : (fun s : ℝ => couplingMean (fun u v => J u v - s * w u v) F) =ᶠ[𝓝[Icc 0 1] θ]
      (fun s : ℝ => couplingMean K fun σ => F σ * Real.exp (-((s - θ) * H σ)))
        / fun s : ℝ => couplingMean K fun σ => Real.exp (-((s - θ) * H σ)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h1 := couplingMean_change (hJ θ hθ) (hJ s hs) (Λ := Λ) (fun u v huv => by
      rw [hw u v huv, mul_zero, mul_zero]) hF
    have h2 : (fun u v => (fun u v => J u v - θ * w u v) u v - (fun u v => J u v - s * w u v) u v)
        = fun u v => (s - θ) * w u v := by
      funext u v
      simp only
      ring
    rw [h2] at h1
    simp only [pairEnergy_const_mul] at h1
    exact h1
  refine (hquot.hasDerivWithinAt.congr_of_eventuallyEq hval ?_).congr_deriv ?_
  · have := hval.self_of_nhdsWithin hθ
    exact this
  · simp only [sub_self, zero_mul, neg_zero, Real.exp_zero, mul_one, couplingMean_const]
    ring

/-! ### The critical coupling is positive -/

theorem stateCorr_zero_pair {x : Site} (hx : x ≠ 0) : stateCorr 0 2 ![0, x] = 0 := by
  rw [← couplingMean_coupling_prod le_rfl]
  obtain ⟨N, hN⟩ := exists_cube ![0, x]
  refine tendsto_nhds_unique (tendsto_freeMean (isCoupling_coupling le_rfl le_rfl)
    (isLocal_spin_prod ![0, x])) (tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => ?_))
  have hx' : x ∈ cube n := by simpa using hN n hn 1
  have h0' : (0 : Site) ∈ cube n := by simpa using hN n hn 0
  symm
  change freeMean (coupling 0) (cube n) _ = 0
  unfold freeMean gibbsMean
  rw [div_eq_zero_iff]
  left
  set w := weight (fun u v : cube n => coupling 0 u v) (fun _ => 0) with hw
  have hw1 : ∀ σ, w σ = 1 := fun σ => by
    simp [hw, weight, interaction, coupling]
  set f : (cube n → Bool) → ℝ := fun σ => ∏ i, spin (extend (cube n) σ (![0, x] i)) with hf
  let e : Equiv.Perm (cube n → Bool) := Function.Involutive.toPerm (flipAt ⟨x, hx'⟩)
    (flipAt_involutive (⟨x, hx'⟩ : cube n))
  have hflip : ∀ σ, f (e σ) = -f σ := fun σ => by
    have h1 : e σ = flipAt ⟨x, hx'⟩ σ := rfl
    have hne : ¬ (⟨0, h0'⟩ : cube n) = ⟨x, hx'⟩ := fun h => hx (congrArg Subtype.val h).symm
    simp only [hf, h1, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [extend, extend, extend, extend, dif_pos hx', dif_pos h0', dif_pos h0', dif_pos hx']
    simp only [flipAt, if_neg hne, if_true]
    cases σ ⟨x, hx'⟩ <;> norm_num [spin]
  have hsum : ∑ σ, w σ * f σ = -∑ σ, w σ * f σ := by
    conv_lhs => rw [← Equiv.sum_comp e]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ => by rw [hflip, hw1, hw1]; ring
  linarith

theorem criticalCoupling_pos {Δ : ℝ} (hin : CriticalInputs Δ) : 0 < criticalCoupling := by
  refine lt_of_le_of_ne criticalCoupling_nonneg fun h => ?_
  obtain ⟨ε, K, hA⟩ := exists_avgBounds criticalCoupling_nonneg hin.pair hin.ratio
  let x : Site := fun _ => 1
  have hx : x ≠ 0 := fun h => by simpa [x] using congrFun h 0
  have hnorm : ‖x‖ = (1 : ℕ) := by
    change ‖(fun _ => 1 : Fin 3 → ℤ)‖ = _
    rw [pi_norm_const]
    simp
  have h1 := hA.le_pair x 1 le_rfl hnorm
  have h2 := avg_pos criticalCoupling_nonneg (r := 1) le_rfl
  rw [← h, stateCorr_zero_pair hx, mul_zero, h] at h1
  linarith

/-! ### Continuity at the critical coupling -/

theorem continuous_freeMean_coupling (Λ : Finset Site) (F : (Site → Bool) → ℝ) :
    Continuous fun β : ℝ => freeMean (coupling β) Λ F := by
  have hc : ∀ u v : Site, Continuous fun β : ℝ => coupling β u v := fun u v => by
    unfold coupling
    split_ifs
    · exact continuous_id
    · exact continuous_const
  have hw : ∀ σ : Λ → Bool,
      Continuous fun β : ℝ => weight (fun u v : Λ => coupling β u v) (fun _ => 0) σ := fun σ => by
    unfold weight interaction
    fun_prop
  unfold freeMean gibbsMean
  exact (continuous_finset_sum _ fun σ _ => (hw σ).mul continuous_const).div
    (continuous_finset_sum _ fun σ _ => hw σ) fun β => (partitionFn_pos _ _).ne'

/-- The spin products are left continuous at the critical coupling. -/
theorem exists_prod_close (hpos : 0 < criticalCoupling) (A : Finset Site) {ε : ℝ} (hε : 0 < ε) :
    ∃ t' : ℝ, 0 < t' ∧ t' ≤ criticalCoupling ∧ ∀ t, 0 ≤ t → t ≤ t' →
      (couplingMean (coupling criticalCoupling) fun σ => ∏ x ∈ A, spin (σ x)) - ε
        ≤ couplingMean (coupling (criticalCoupling - t)) fun σ => ∏ x ∈ A, spin (σ x) := by
  simp only [prod_finset_eq_prod_fin A]
  set z : Fin A.card → Site := fun i => (A.equivFin.symm i : Site) with hz
  obtain ⟨N, hN⟩ := exists_cube z
  have hc := isCoupling_coupling (b := 0) (b' := criticalCoupling) hpos.le le_rfl
  have h1 : ∀ᶠ n in atTop, (couplingMean (coupling criticalCoupling) fun σ => ∏ i, spin (σ (z i))) - ε / 2
      < freeMean (coupling criticalCoupling) (cube n) fun σ => ∏ i, spin (σ (z i)) :=
    (tendsto_freeMean hc (isLocal_spin_prod z)).eventually_const_lt (by linarith)
  obtain ⟨n, hn, hnN⟩ := (h1.and (eventually_ge_atTop N)).exists
  have h2 := (continuous_freeMean_coupling (cube n) fun σ => ∏ i, spin (σ (z i))).tendsto criticalCoupling
  have h3 : ∀ᶠ β in 𝓝 criticalCoupling,
      (couplingMean (coupling criticalCoupling) fun σ => ∏ i, spin (σ (z i))) - ε
        < freeMean (coupling β) (cube n) fun σ => ∏ i, spin (σ (z i)) :=
    h2.eventually_const_lt (by linarith)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h3
  refine ⟨min (r / 2) criticalCoupling, lt_min (by linarith) hpos, min_le_right _ _, fun t ht ht' => ?_⟩
  have hβ : 0 ≤ criticalCoupling - t := by linarith [ht'.trans (min_le_right _ _)]
  have h4 := hball (y := criticalCoupling - t) (by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg ht]
    linarith [ht'.trans (min_le_left _ _)])
  refine h4.le.trans ?_
  have hJ := isCoupling_coupling (b := 0) (b' := criticalCoupling - t) hβ le_rfl
  refine ge_of_tendsto (tendsto_freeMean hJ (isLocal_spin_prod z))
    ((eventually_ge_atTop n).mono fun m hm => ?_)
  exact freeMean_prod_mono hJ.nonneg hJ.symm (fun _ _ => le_rfl) (cube_mono hm) z (hN n hnN)

/-- The expansion into spin products, with a bound for the coefficients. -/
theorem exists_local_expansion_bounded {F : (Site → Bool) → ℝ} {S : Finset Site}
    (hF : DependsOn F (S : Set Site)) (hb : ∀ σ, |F σ| ≤ 1) :
    ∃ c : Finset Site → ℝ, (∀ A, |c A| ≤ 1) ∧
      ∀ σ, F σ = ∑ A ∈ S.powerset, c A * ∏ x ∈ A, spin (σ x) := by
  refine ⟨fun A => ∑ τ : S → Bool, F (extend S τ) * ((1 / 2) ^ S.card * ∏ x ∈ A, spin (extend S τ x)),
    fun A => ?_, fun σ => ?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ τ : S → Bool, |F (extend S τ) * ((1 / 2) ^ S.card * ∏ x ∈ A, spin (extend S τ x))|
        ≤ ∑ _τ : S → Bool, (1 / 2 : ℝ) ^ S.card := Finset.sum_le_sum fun τ _ => by
          rw [abs_mul, abs_mul, Finset.abs_prod]
          simp only [abs_spin, Finset.prod_const_one, mul_one]
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ S.card)]
          exact mul_le_of_le_one_left (by positivity) (hb _)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_coe, nsmul_eq_mul]
          push_cast
          rw [← mul_pow]
          norm_num
  · rw [← sum_agreeOn_extend S F hF σ]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [agreeOn_eq_prod, Finset.prod_div_distrib, Finset.prod_const, Finset.prod_one_add,
      div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_mul_distrib, one_div, inv_pow]
    ring

theorem couplingMean_prod_finset_mono {b b' : ℝ} (hJ : IsCoupling 0 b J) (hJ' : IsCoupling 0 b' J')
    (h : ∀ u v, J u v ≤ J' u v) (A : Finset Site) :
    (couplingMean J fun σ => ∏ x ∈ A, spin (σ x)) ≤ couplingMean J' fun σ => ∏ x ∈ A, spin (σ x) := by
  simp only [prod_finset_eq_prod_fin A]
  exact couplingMean_prod_mono hJ hJ' h _

theorem couplingMean_coupling_translate {β : ℝ} (hβ : 0 ≤ β) (a : Site) (A : Finset Site) :
    (couplingMean (coupling β) fun σ => ∏ x ∈ A.image fun y => y + a, spin (σ x))
      = couplingMean (coupling β) fun σ => ∏ x ∈ A, spin (σ x) := by
  have h1 : (fun u v => coupling β (u - a) (v - a)) = coupling β := by
    funext u v
    simp only [coupling, adjacent_sub]
  have h2 := couplingMean_prod_finset_translate (isCoupling_coupling hβ le_rfl) a
    (A.image fun y => y + a)
  rw [h1] at h2
  rw [h2]
  congr 1
  funext σ
  rw [Finset.prod_image fun x _ y _ h => add_right_cancel h]
  exact Finset.prod_congr rfl fun x _ => by rw [add_sub_cancel_right]

/-- Local means are close to the critical ones, uniformly in the position. -/
theorem exists_couplingMean_close (hpos : 0 < criticalCoupling) (D : Finset Site) {ε : ℝ}
    (hε : 0 < ε) : ∃ t' : ℝ, 0 < t' ∧ t' ≤ criticalCoupling ∧ ∀ t, 0 ≤ t → t ≤ t' →
      ∀ J, IsCoupling (criticalCoupling - t) criticalCoupling J → ∀ (x : Site)
        (F : (Site → Bool) → ℝ), DependsOn F ((D.image fun y => y + x : Finset Site) : Set Site) →
          (∀ σ, |F σ| ≤ 1) →
            |couplingMean J F - couplingMean (coupling criticalCoupling) F| ≤ ε := by
  set n : ℝ := (D.powerset.card : ℝ) with hn
  have hn0 : 0 < n := by
    rw [hn]; exact_mod_cast Finset.card_pos.mpr ⟨∅, Finset.empty_mem_powerset D⟩
  choose T hT0 hTc hT using fun A : Finset Site => exists_prod_close hpos A (div_pos hε hn0)
  have hne : D.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset D⟩
  refine ⟨D.powerset.inf' hne T, (Finset.lt_inf'_iff hne).mpr fun A _ => hT0 A,
    (Finset.inf'_le T (Finset.empty_mem_powerset D)).trans (hTc ∅), fun t ht ht' J hJ x F hF hb => ?_⟩
  have htβ : t ≤ criticalCoupling :=
    ht'.trans ((Finset.inf'_le T (Finset.empty_mem_powerset D)).trans (hTc ∅))
  have hJ0 : IsCoupling 0 criticalCoupling J := hJ.mono (by linarith) le_rfl
  have hc := isCoupling_coupling (b := 0) (b' := criticalCoupling) hpos.le le_rfl
  have hlow := isCoupling_coupling (b := 0) (b' := criticalCoupling - t)
    (by linarith : (0 : ℝ) ≤ criticalCoupling - t) le_rfl
  have hJle : ∀ u v, J u v ≤ coupling criticalCoupling u v := fun u v => by
    by_cases h : Adjacent u v
    · rw [coupling, if_pos h]; exact (hJ.mem u v h).2
    · rw [hJ.zero u v h, coupling, if_neg h]
  have hleJ : ∀ u v, coupling (criticalCoupling - t) u v ≤ J u v := fun u v => by
    by_cases h : Adjacent u v
    · rw [coupling, if_pos h]; exact (hJ.mem u v h).1
    · rw [hJ.zero u v h, coupling, if_neg h]
  obtain ⟨c, hc1, hcF⟩ := exists_local_expansion_bounded hF hb
  have hF' : F = fun σ => ∑ A ∈ (D.image fun y => y + x).powerset, c A * ∏ y ∈ A, spin (σ y) := funext hcF
  have hterm : ∀ A ∈ (D.image fun y => y + x).powerset,
      |c A * (couplingMean J fun σ => ∏ y ∈ A, spin (σ y))
        - c A * couplingMean (coupling criticalCoupling) fun σ => ∏ y ∈ A, spin (σ y)| ≤ ε / n := by
    intro A hA
    have h1 := couplingMean_prod_finset_mono hJ0 hc hJle A
    have h2 := couplingMean_prod_finset_mono hlow hJ0 hleJ A
    set A₀ := A.image fun y => y + (-x) with hA₀
    have hAA₀ : A = A₀.image fun y => y + x := by
      rw [hA₀, Finset.image_image]
      ext y
      simp
    have hA₀D : A₀ ∈ D.powerset := by
      rw [Finset.mem_powerset]
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hA hz)
      simpa using hd
    have h3 := hT A₀ t ht (ht'.trans (Finset.inf'_le T hA₀D))
    rw [← couplingMean_coupling_translate hpos.le x A₀,
      ← couplingMean_coupling_translate (by linarith) x A₀, ← hAA₀] at h3
    rw [← mul_sub, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hc1 A)).trans ?_
    rw [abs_le]
    constructor <;> linarith [div_pos hε hn0]
  rw [hF', couplingMean_sum J _ (fun A σ => c A * ∏ y ∈ A, spin (σ y))
      fun A _ => (isLocal_prod_finset A).const_mul' _,
    couplingMean_sum (coupling criticalCoupling) _ (fun A σ => c A * ∏ y ∈ A, spin (σ y))
      fun A _ => (isLocal_prod_finset A).const_mul' _, ← Finset.sum_sub_distrib]
  simp only [couplingMean_const_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset,
    Finset.card_image_of_injective _ (add_left_injective x), ← Finset.card_powerset, ← hn]
  exact (mul_div_cancel₀ _ hn0.ne').le

theorem thermalPair_eq {β : ℝ} (hβ : 0 ≤ β) (x : Site) :
    thermalPair β x = couplingMean (coupling β) (bondSpin 0 x) := by
  rw [thermalPair, ← couplingMean_coupling_prod hβ]
  congr 1
  funext σ
  simp [Fin.prod_univ_two, bondSpin]

theorem criticalCorr_pair_eq (x : Site) :
    criticalCorr 2 ![0, x] = couplingMean (coupling criticalCoupling) (bondSpin 0 x) :=
  thermalPair_eq criticalCoupling_nonneg x

/-- Close to the critical coupling the pair function is stable through any given scale. -/
theorem exists_isStableThrough {Δ : ℝ} (hin : CriticalInputs Δ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t' : ℝ, 0 < t' ∧ t' ≤ criticalCoupling ∧ ∀ t, 0 ≤ t → t ≤ t' →
      IsStableThrough (criticalCoupling - t) δ n := by
  have hpos := criticalCoupling_pos hin
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨criticalCoupling, hpos, le_rfl, fun t _ _ x r hr hr' _ => by omega⟩
  obtain ⟨ε, K, hA⟩ := exists_avgBounds criticalCoupling_nonneg hin.pair hin.ratio
  have hK := hA.one_le
  have hAn : 0 < cubeAverage criticalCorr n := avg_pos criticalCoupling_nonneg hn
  obtain ⟨t', ht0, htc, h⟩ := exists_couplingMean_close hpos (cube n)
    (ε := δ * cubeAverage criticalCorr n / K) (by positivity)
  refine ⟨t', ht0, htc, fun t ht ht' x r hr hrn hx => ?_⟩
  have hβ : 0 ≤ criticalCoupling - t := by linarith
  have hxn : x ∈ cube n := mem_cube_iff_norm.mpr (by rw [hx]; exact_mod_cast hrn)
  have h1 := h t ht ht' (coupling (criticalCoupling - t))
    (isCoupling_coupling le_rfl (by linarith)) 0 (bondSpin 0 x)
    (dependsOn_mono_set (fun y hy => by
      have hy' : y = 0 ∨ y = x := by simpa using hy
      rcases hy' with rfl | rfl
      · simpa using zero_mem_cube n
      · simpa using hxn) (dependsOn_bondSpin 0 x)) fun σ => (abs_bondSpin 0 x σ).le
  rw [thermalPair_eq hβ, criticalCorr_pair_eq]
  have h2 : cubeAverage criticalCorr n ≤ K * cubeAverage criticalCorr r :=
    hA.avg_le criticalCoupling_nonneg hr hrn
  have h3 : δ * cubeAverage criticalCorr n / K ≤ δ * cubeAverage criticalCorr r := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith [(abs_le.mp h1).1]

theorem isStableThrough_critical (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    IsStableThrough criticalCoupling δ n := by
  intro x r hr _ _
  have : criticalCorr 2 ![0, x] - thermalPair criticalCoupling x = 0 := sub_self _
  rw [this]
  exact mul_nonneg hδ (avg_pos criticalCoupling_nonneg hr).le

theorem IsStableThrough.mono_time {t t' δ : ℝ} {n : ℕ} (h0 : 0 ≤ criticalCoupling - t')
    (h : t ≤ t') (hs : IsStableThrough (criticalCoupling - t') δ n) :
    IsStableThrough (criticalCoupling - t) δ n := by
  intro x r hr hrn hx
  refine le_trans (sub_le_sub_left ?_ _) (hs x r hr hrn hx)
  rw [thermalPair, thermalPair, ← couplingMean_coupling_prod h0, ← couplingMean_coupling_prod (by linarith)]
  refine couplingMean_prod_mono (isCoupling_coupling h0 le_rfl)
    (isCoupling_coupling (by linarith) le_rfl) (fun u v => ?_) _
  unfold coupling
  split_ifs <;> linarith

end IsingMag
