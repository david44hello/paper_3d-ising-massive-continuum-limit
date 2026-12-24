-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Thermal.CouplingBox

/-!
# The zero-field state with unequal couplings

For ferromagnetic couplings the means of local functions in free cubes converge.  Griffiths'
inequalities, the flip of all spins and translations pass to the limit, and every assignment of a finite
set has positive probability, uniformly in the couplings.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {b b' : ℝ} {J J' : Site → Site → ℝ}

theorem IsCoupling.nonneg (hJ : IsCoupling 0 b J) (u v : Site) : 0 ≤ J u v := by
  by_cases h : Adjacent u v
  · exact (hJ.mem u v h).1
  · rw [hJ.zero u v h]

theorem IsCoupling.mono {b₀ b₁ : ℝ} (hJ : IsCoupling b₀ b₁ J) (h₀ : b ≤ b₀) (h₁ : b₁ ≤ b') :
    IsCoupling b b' J :=
  ⟨hJ.symm, hJ.zero, fun u v h => ⟨h₀.trans (hJ.mem u v h).1, (hJ.mem u v h).2.trans h₁⟩⟩

theorem isCoupling_coupling {β : ℝ} (h₀ : b ≤ β) (h₁ : β ≤ b') : IsCoupling b b' (coupling β) :=
  ⟨coupling_comm β, fun u v h => by simp [coupling, h], fun u v h => by
    simp only [coupling, if_pos h]; exact ⟨h₀, h₁⟩⟩

/-! ### Convergence -/

theorem tendsto_freeMean_prod (hJ : IsCoupling 0 b J) {k : ℕ} (z : Fin k → Site) :
    ∃ L : ℝ, Tendsto (fun n => freeMean J (cube n) fun σ => ∏ i, spin (σ (z i))) atTop (𝓝 L) := by
  obtain ⟨N, hN⟩ := exists_cube z
  have hmono : Monotone fun n => freeMean J (cube (n + N)) fun σ => ∏ i, spin (σ (z i)) :=
    fun m n hmn => freeMean_prod_mono hJ.nonneg hJ.symm (fun _ _ => le_rfl)
      (cube_mono (by omega)) z (hN _ (by omega))
  have hbdd : BddAbove (Set.range fun n => freeMean J (cube (n + N)) fun σ => ∏ i, spin (σ (z i))) :=
    ⟨1, by
      rintro _ ⟨n, rfl⟩
      exact (abs_le.mp (abs_freeMean_le J _ fun σ => (abs_prod_spin z σ).le)).2⟩
  exact ⟨_, (tendsto_add_atTop_iff_nat (f := fun n => freeMean J (cube n) fun σ =>
    ∏ i, spin (σ (z i))) N).mp (tendsto_atTop_ciSup hmono hbdd)⟩

theorem exists_tendsto_freeMean (hJ : IsCoupling 0 b J) {F : (Site → Bool) → ℝ} (hF : IsLocal F) :
    ∃ L : ℝ, Tendsto (fun n => freeMean J (cube n) F) atTop (𝓝 L) := by
  obtain ⟨m, hm⟩ := hF
  obtain ⟨c, hc⟩ := exists_local_expansion hm
  have h : ∀ A : Finset Site, ∃ L : ℝ,
      Tendsto (fun n => freeMean J (cube n) fun σ => ∏ x ∈ A, spin (σ x)) atTop (𝓝 L) := fun A => by
    simp only [prod_finset_eq_prod_fin A]
    exact tendsto_freeMean_prod hJ fun i => (A.equivFin.symm i : Site)
  choose L hL using h
  refine ⟨∑ A ∈ (cube m).powerset, c A * L A, ?_⟩
  have hF' : F = fun σ => ∑ A ∈ (cube m).powerset, c A * ∏ x ∈ A, spin (σ x) := funext hc
  have heq : (fun n => freeMean J (cube n) F)
      = fun n => ∑ A ∈ (cube m).powerset, c A * freeMean J (cube n) fun σ => ∏ x ∈ A, spin (σ x) := by
    funext n
    rw [hF', freeMean_sum]
    exact Finset.sum_congr rfl fun A _ => freeMean_const_mul J _ (c A) _
  rw [heq]
  exact tendsto_finset_sum _ fun A _ => (hL A).const_mul (c A)

/-- A sequence of laws whose means of local functions converge has a limit. -/
theorem exists_tendsto_of_local {P : ℕ → ProbabilityMeasure (Site → Bool)}
    (h : ∀ F, IsLocal F → ∃ L : ℝ, Tendsto (fun n => ∫ σ, F σ ∂(P n : Measure (Site → Bool))) atTop
      (𝓝 L)) : ∃ μ, Tendsto P atTop (𝓝 μ) := by
  have key : ∀ ν, MapClusterPt ν atTop P → ∀ F, IsLocal F → ∀ L : ℝ,
      Tendsto (fun n => ∫ σ, F σ ∂(P n : Measure (Site → Bool))) atTop (𝓝 L) →
        ∫ σ, F σ ∂(ν : Measure (Site → Bool)) = L := by
    intro ν hν F hF L hL
    obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hν
    obtain ⟨M, hM⟩ := hF.exists_bound
    let Fb : BoundedContinuousFunction (Site → Bool) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup F hF.continuous M hM
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) Fb
    exact tendsto_nhds_unique h1 (hL.mono_left hU)
  obtain ⟨μ, hμ⟩ := exists_clusterPt_of_compactSpace (map P atTop)
  refine ⟨μ, tendsto_nhds_of_unique_mapClusterPt fun ν hν => law_ext_of_local fun F hF => ?_⟩
  obtain ⟨L, hL⟩ := h F hF
  rw [key ν hν F hF L hL, key μ hμ F hF L hL]

theorem tendsto_couplingState (hJ : IsCoupling 0 b J) :
    Tendsto (fun n => couplingLaw J (cube n) 0) atTop (𝓝 (couplingState J)) := by
  obtain ⟨μ, hμ⟩ := exists_tendsto_of_local (P := fun n => couplingLaw J (cube n) 0) fun F hF => by
    obtain ⟨L, hL⟩ := exists_tendsto_freeMean hJ hF
    exact ⟨L, hL.congr fun n => freeMean_eq_integral J (cube n) F⟩
  have h : couplingState J = μ := hμ.limUnder_eq
  rwa [h]

/-- The means of local functions in free cubes converge to the mean in infinite volume. -/
theorem tendsto_couplingLaw (hJ : IsCoupling 0 b J) {F : (Site → Bool) → ℝ} (hF : IsLocal F) :
    Tendsto (fun n => ∫ σ, F σ ∂(couplingLaw J (cube n) 0 : Measure (Site → Bool))) atTop
      (𝓝 (couplingMean J F)) := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  let Fb : BoundedContinuousFunction (Site → Bool) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup F hF.continuous M hM
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (tendsto_couplingState hJ)) Fb

theorem tendsto_freeMean (hJ : IsCoupling 0 b J) {F : (Site → Bool) → ℝ} (hF : IsLocal F) :
    Tendsto (fun n => freeMean J (cube n) F) atTop (𝓝 (couplingMean J F)) :=
  (tendsto_couplingLaw hJ hF).congr fun n => (freeMean_eq_integral J (cube n) F).symm

theorem isLocal_spin_prod {k : ℕ} (z : Fin k → Site) :
    IsLocal fun σ : Site → Bool => ∏ i, spin (σ (z i)) := by
  refine isLocal_of_dependsOn (A := Finset.univ.image z) fun σ τ h => ?_
  exact Finset.prod_congr rfl fun i _ => by
    rw [h (z i) (Finset.mem_coe.mpr (Finset.mem_image_of_mem z (Finset.mem_univ i)))]

/-! ### Griffiths' inequalities, flip and translations -/

theorem couplingMean_prod_nonneg (hJ : IsCoupling 0 b J) {k : ℕ} (z : Fin k → Site) :
    0 ≤ couplingMean J fun σ => ∏ i, spin (σ (z i)) := by
  obtain ⟨N, hN⟩ := exists_cube z
  exact ge_of_tendsto (tendsto_freeMean hJ (isLocal_spin_prod z))
    ((eventually_ge_atTop N).mono fun n hn => freeMean_prod_nonneg hJ.nonneg _ z (hN n hn))

theorem couplingMean_prod_mono (hJ : IsCoupling 0 b J) (hJ' : IsCoupling 0 b' J')
    (h : ∀ u v, J u v ≤ J' u v) {k : ℕ} (z : Fin k → Site) :
    (couplingMean J fun σ => ∏ i, spin (σ (z i))) ≤ couplingMean J' fun σ => ∏ i, spin (σ (z i)) := by
  obtain ⟨N, hN⟩ := exists_cube z
  exact le_of_tendsto_of_tendsto (tendsto_freeMean hJ (isLocal_spin_prod z))
    (tendsto_freeMean hJ' (isLocal_spin_prod z))
    ((eventually_ge_atTop N).mono fun n hn =>
      freeMean_prod_mono hJ.nonneg hJ.symm h subset_rfl z (hN n hn))

theorem couplingMean_flip (hJ : IsCoupling 0 b J) {F : (Site → Bool) → ℝ} (hF : IsLocal F) :
    (couplingMean J fun σ => F fun x => !σ x) = couplingMean J F := by
  obtain ⟨m, hm⟩ := id hF
  refine tendsto_nhds_unique (tendsto_freeMean hJ hF.flip)
    ((tendsto_freeMean hJ hF).congr' ((eventually_ge_atTop m).mono fun n hn => ?_))
  have h := gibbsMean_flip (fun u v : cube n => J u v) (fun _ => 0) fun σ => F (extend (cube n) σ)
  simp only [neg_zero] at h
  change freeMean J (cube n) F = freeMean J (cube n) fun σ => F fun x => !σ x
  unfold freeMean
  rw [h]
  congr 1
  funext σ
  refine hm fun x hx => ?_
  have hx' : x ∈ cube n := cube_mono hn (Finset.mem_coe.mp hx)
  rw [extend, dif_pos hx', extend, dif_pos hx']

theorem couplingMean_coupling_prod {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (z : Fin k → Site) :
    (couplingMean (coupling β) fun σ => ∏ i, spin (σ (z i))) = stateCorr β k z :=
  tendsto_nhds_unique
    (tendsto_freeMean (isCoupling_coupling hβ le_rfl) (isLocal_spin_prod z)) (tendsto_boxCorr hβ z)

theorem IsCoupling.translate {b₀ b₁ : ℝ} (hJ : IsCoupling b₀ b₁ J) (a : Site) :
    IsCoupling b₀ b₁ fun u v => J (u - a) (v - a) :=
  ⟨fun _ _ => hJ.symm _ _, fun u v h => hJ.zero _ _ fun h' => h ((adjacent_sub u v a).mp h'),
    fun u v h => hJ.mem _ _ ((adjacent_sub u v a).mpr h)⟩

theorem freeMean_translate (J : Site → Site → ℝ) (a : Site) {Λ Λ' : Finset Site}
    (h : ∀ y, y ∈ Λ' ↔ y - a ∈ Λ) {k : ℕ} (z : Fin k → Site) (hz : ∀ i, z i ∈ Λ) :
    (freeMean (fun u v => J (u - a) (v - a)) Λ' fun σ => ∏ i, spin (σ (z i + a)))
      = freeMean J Λ fun σ => ∏ i, spin (σ (z i)) := by
  have hz' : ∀ i, z i + a ∈ Λ' := fun i => (h _).mpr (by rw [add_sub_cancel_right]; exact hz i)
  let e : Λ' ≃ Λ :=
    { toFun := fun v => ⟨v.1 - a, (h _).mp v.2⟩
      invFun := fun w => ⟨w.1 + a, (h _).mpr (by rw [add_sub_cancel_right]; exact w.2)⟩
      left_inv := fun v => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun w => Subtype.ext (add_sub_cancel_right _ _) }
  rw [freeMean_prod_of_mem _ Λ' (fun i => z i + a) hz', freeMean_prod_of_mem J Λ z hz,
    ← gibbsMean_relabel e _ _ (fun _ => 0) _ (fun u v => rfl) (fun _ => rfl)]
  congr 1
  funext σ
  rw [← prod_spin_eq_spinProd, ← prod_spin_eq_spinProd]
  rfl

theorem couplingMean_prod_le_translate (hJ : IsCoupling 0 b J) (a : Site) {k : ℕ} (z : Fin k → Site) :
    (couplingMean J fun σ => ∏ i, spin (σ (z i)))
      ≤ couplingMean (fun u v => J (u - a) (v - a)) fun σ => ∏ i, spin (σ (z i + a)) := by
  obtain ⟨N, hN⟩ := exists_cube z
  refine le_of_tendsto (tendsto_freeMean hJ (isLocal_spin_prod z))
    ((eventually_ge_atTop N).mono fun n hn => ?_)
  rw [← freeMean_translate J a (Λ := cube n) (Λ' := (cube n).image fun y => y + a) (fun y => ?_) z
    (hN n hn)]
  · obtain ⟨M, hM⟩ := exists_cube fun i : Fin ((cube n).image fun y => y + a).card =>
      ((((cube n).image fun y => y + a).equivFin.symm i : Site))
    have hsub : ∀ m, M ≤ m → ((cube n).image fun y => y + a) ⊆ cube m := fun m hm y hy => by
      have := hM m hm (((cube n).image fun y => y + a).equivFin ⟨y, hy⟩)
      simpa using this
    refine ge_of_tendsto (tendsto_freeMean (hJ.translate a) (isLocal_spin_prod fun i => z i + a))
      ((eventually_ge_atTop M).mono fun m hm => ?_)
    exact freeMean_prod_mono (hJ.translate a).nonneg (hJ.translate a).symm (fun _ _ => le_rfl)
      (hsub m hm) (fun i => z i + a) fun i => Finset.mem_image_of_mem _ (hN n hn i)
  · constructor
    · intro hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      rwa [add_sub_cancel_right]
    · intro hy
      exact Finset.mem_image.mpr ⟨y - a, hy, sub_add_cancel _ _⟩

theorem couplingMean_prod_translate (hJ : IsCoupling 0 b J) (a : Site) {k : ℕ} (z : Fin k → Site) :
    (couplingMean (fun u v => J (u - a) (v - a)) fun σ => ∏ i, spin (σ (z i)))
      = couplingMean J fun σ => ∏ i, spin (σ (z i - a)) := by
  refine le_antisymm ?_ ?_
  · have h := couplingMean_prod_le_translate (hJ.translate a) (-a) z
    simp only [sub_neg_eq_add, add_sub_cancel_right, ← sub_eq_add_neg] at h
    exact h
  · have h := couplingMean_prod_le_translate hJ a fun i => z i - a
    simp only [sub_add_cancel] at h
    exact h

theorem couplingMean_sum {ι : Type*} (J : Site → Site → ℝ) (s : Finset ι)
    (F : ι → (Site → Bool) → ℝ) (hF : ∀ i ∈ s, IsLocal (F i)) :
    (couplingMean J fun σ => ∑ i ∈ s, F i σ) = ∑ i ∈ s, couplingMean J (F i) :=
  integral_finset_sum s fun i hi => (hF i hi).integrable _

theorem couplingMean_const_mul (J : Site → Site → ℝ) (c : ℝ) (F : (Site → Bool) → ℝ) :
    (couplingMean J fun σ => c * F σ) = c * couplingMean J F :=
  integral_const_mul c F

theorem isLocal_prod_finset (A : Finset Site) :
    IsLocal fun σ : Site → Bool => ∏ x ∈ A, spin (σ x) :=
  isLocal_of_dependsOn (A := A) fun σ τ h => Finset.prod_congr rfl fun x hx => by
    rw [h x (Finset.mem_coe.mpr hx)]

theorem IsLocal.const_mul' {F : (Site → Bool) → ℝ} (hF : IsLocal F) (c : ℝ) :
    IsLocal fun σ => c * F σ := by
  obtain ⟨m, hm⟩ := hF
  exact ⟨m, fun σ τ h => congrArg (c * ·) (hm h)⟩

theorem couplingMean_prod_finset_translate (hJ : IsCoupling 0 b J) (a : Site) (A : Finset Site) :
    (couplingMean (fun u v => J (u - a) (v - a)) fun σ => ∏ x ∈ A, spin (σ x))
      = couplingMean J fun σ => ∏ x ∈ A, spin (σ (x - a)) := by
  have h3 := couplingMean_prod_translate hJ a fun i => (A.equivFin.symm i : Site)
  have h4 : (fun σ : Site → Bool => ∏ x ∈ A, spin (σ x))
      = fun σ => ∏ i, spin (σ (A.equivFin.symm i : Site)) := funext (prod_finset_eq_prod_fin A)
  have h5 : (fun σ : Site → Bool => ∏ x ∈ A, spin (σ (x - a)))
      = fun σ => ∏ i, spin (σ ((A.equivFin.symm i : Site) - a)) :=
    funext fun σ => prod_finset_eq_prod_fin A fun x => σ (x - a)
  rw [h4, h5]
  exact h3

theorem couplingMean_translate (hJ : IsCoupling 0 b J) (a : Site) {F : (Site → Bool) → ℝ}
    (hF : IsLocal F) :
    couplingMean (fun u v => J (u - a) (v - a)) F = couplingMean J fun σ => F fun x => σ (x - a) := by
  obtain ⟨m, hm⟩ := hF
  obtain ⟨c, hc⟩ := exists_local_expansion hm
  have hloc : ∀ A : Finset Site, IsLocal fun σ : Site → Bool => ∏ x ∈ A, spin (σ (x - a)) := fun A => by
    refine isLocal_of_dependsOn (A := A.image fun x => x - a) fun σ τ h => ?_
    exact Finset.prod_congr rfl fun x hx => by
      rw [h (x - a) (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))]
  have h1 : F = fun σ => ∑ A ∈ (cube m).powerset, c A * ∏ x ∈ A, spin (σ x) := funext hc
  have h2 : (fun σ : Site → Bool => F fun x => σ (x - a))
      = fun σ => ∑ A ∈ (cube m).powerset, c A * ∏ x ∈ A, spin (σ (x - a)) := funext fun σ => hc _
  have h3 : couplingMean (fun u v => J (u - a) (v - a)) F
      = ∑ A ∈ (cube m).powerset, c A * couplingMean J fun σ => ∏ x ∈ A, spin (σ (x - a)) := by
    rw [h1, couplingMean_sum _ (cube m).powerset (fun A σ => c A * ∏ x ∈ A, spin (σ x))
      fun A _ => (isLocal_prod_finset A).const_mul' (c A)]
    exact Finset.sum_congr rfl fun A _ => by
      rw [couplingMean_const_mul, couplingMean_prod_finset_translate hJ a A]
  rw [h3, h2, couplingMean_sum _ (cube m).powerset (fun A σ => c A * ∏ x ∈ A, spin (σ (x - a)))
    fun A _ => (hloc A).const_mul' (c A)]
  exact Finset.sum_congr rfl fun A _ => (couplingMean_const_mul J (c A) _).symm

/-! ### Positive probabilities -/

/-- Every assignment of a finite set has positive probability, uniformly in the couplings. -/
theorem exists_pow_le_couplingMean_agreeOn : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧
    ∀ J, IsCoupling 0 criticalCoupling J → ∀ (S : Finset Site) (τ : Site → Bool),
      κ ^ S.card ≤ couplingMean J (agreeOn (S : Set Site) τ) := by
  set D : ℝ := 1 + Real.exp (2 * (27 * criticalCoupling)) with hD
  have hD1 : 1 ≤ D := by have := Real.exp_pos (2 * (27 * criticalCoupling)); linarith
  have hD0 : 0 < D := by linarith
  refine ⟨D⁻¹, inv_pos.mpr hD0, inv_le_one_of_one_le₀ hD1, fun J hJ S τ => ?_⟩
  have hbox : ∀ (n : ℕ) (T : Finset Site), T ⊆ cube n →
      D⁻¹ ^ T.card ≤ freeMean J (cube n) (agreeOn (T : Set Site) τ) := by
    intro n T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have h : agreeOn ((∅ : Finset Site) : Set Site) τ = fun _ => 1 := funext fun σ =>
        agreeOn_of_agree fun x hx => by simp at hx
      rw [h, Finset.card_empty, pow_zero, freeMean, gibbsMean]
      simp only [mul_one]
      exact (div_self (partitionFn_pos _ _).ne').ge
    | insert x T hx ih =>
      intro hT
      have h1 := ih ((Finset.subset_insert x T).trans hT)
      have h2 := le_mul_freeMean_agreeOn_insert criticalCoupling_nonneg hJ
        (hT (Finset.mem_insert_self x T)) T τ
      rw [Finset.card_insert_of_notMem hx, pow_succ, ← div_eq_mul_inv, div_le_iff₀ hD0, mul_comm]
      exact h1.trans h2
  obtain ⟨N, hN⟩ := exists_cube fun i : Fin S.card => (S.equivFin.symm i : Site)
  refine ge_of_tendsto (tendsto_freeMean hJ (isLocal_agreeOn S τ))
    ((eventually_ge_atTop N).mono fun n hn => hbox n S fun y hy => ?_)
  have := hN n hn (S.equivFin ⟨y, hy⟩)
  simpa using this

end IsingMag
