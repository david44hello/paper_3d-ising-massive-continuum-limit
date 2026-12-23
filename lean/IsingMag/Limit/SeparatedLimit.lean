-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.SeparatedBonds

/-!
# Convergence of the means of several separated bonds
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E b c C : ℝ} {φ : CTest} {D : ℝ → ℝ} {κ : Type} [DecidableEq κ]

/-- The mean of a polynomial at the scale `r` and the bonds `e j`, `j ∈ s`, in units of `D(r)`. -/
noncomputable def bondMean (D : ℝ → ℝ) (r : ℝ) (Q : TestPoly) (s : Finset κ) (e : κ → Site × Fin 3) : ℝ :=
  critMean (fun σ => polyAt r 0 Q σ * ∏ j ∈ s, labelBond (e j) σ) / D r ^ s.card

/-- The bonds converge to the points `y j` at the scale `r`. -/
def BondsTend (s : Finset κ) (y : κ → Space) (e : ℝ → κ → Site × Fin 3) : Prop :=
  ∀ j ∈ s, Tendsto (fun r : ℝ => scaled r (e r j).1) atTop (𝓝 (y j))

theorem BondsTend.eventually_close {s : Finset κ} {y : κ → Space} {e : ℝ → κ → Site × Fin 3} (h : BondsTend s y e)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ r in atTop, CloseTo r δ s y (e r) := by
  have h1 : ∀ᶠ r in atTop, ∀ j ∈ s, ‖scaled r (e r j).1 - y j‖ < δ :=
    (Finset.eventually_all s).mpr fun j hj => by
      filter_upwards [(Metric.tendsto_nhds.mp (h j hj)) δ hδ] with r hr
      rwa [dist_eq_norm] at hr
  exact h1

theorem exists_bondsTend (s : Finset κ) (y : κ → Space) : ∃ e, BondsTend s y e :=
  ⟨fun r j => (latticePoint r (y j), 0), fun j _ => tendsto_rounded (y j)⟩

/-- One step: the bond `t` is replaced by its polynomial. -/
theorem bond_step {r ρ κ₀ M NQ : ℝ} {P Q : TestPoly} {s : Finset κ} {t : κ} (ht : t ∉ s) {e : κ → Site × Fin 3}
    (hr : 0 < r) (hρ : 4 ≤ ρ) (hM : 0 ≤ M) (hb : ∀ e : Site × Fin 3, ∀ σ, |rimBond ρ e σ| ≤ M) (hκ : 0 ≤ κ₀) (hD : 0 ≤ D ρ)
    (hsep : SeparatedBonds ρ (insert t s) e) (hQ : DependsOn (polyAt r 0 Q) (offBalls ρ (insert t s) e))
    (hP : DependsOn (polyAt ρ (e t).1 P) (offBalls ρ s e))
    (hN : couplingNorm (coupling criticalCoupling) (polyAt r 0 Q) ≤ NQ)
    (hrule : ∀ F : (Site → Bool) → ℝ, IsLocal F → DependsOn F {y | ρ ≤ ‖scaled 1 (y - (e t).1)‖} →
      |critMean (fun σ => labelBond (e t) σ * F σ) - D ρ * critMean fun σ => polyAt ρ (e t).1 P σ * F σ|
        ≤ κ₀ * D ρ * couplingNorm (coupling criticalCoupling) F) :
    |critMean (fun σ => polyAt r 0 Q σ * ∏ j ∈ insert t s, labelBond (e j) σ)
      - D ρ * critMean fun σ => polyAt ρ (e t).1 P σ * polyAt r 0 Q σ * ∏ j ∈ s, labelBond (e j) σ|
      ≤ κ₀ * D ρ * (M ^ s.card * NQ) := by
  have hs : SeparatedBonds ρ s e := hsep.mono (Finset.subset_insert t s)
  have hsub : offBalls ρ (insert t s) e ⊆ offBalls ρ s e := offBalls_mono (Finset.subset_insert t s) e
  have hsub' : offBalls ρ (insert t s) e ⊆ {y | ρ ≤ ‖scaled 1 (y - (e t).1)‖} := fun y hy =>
    hy t (Finset.mem_insert_self t s)
  have hne : ∀ j ∈ s, j ≠ t := fun j hj h => ht (h ▸ hj)
  have hQl := isLocal_polyAt hr 0 Q
  have hPl := isLocal_polyAt (show 0 < ρ by linarith) (e t).1 P
  have hhl : IsLocal fun σ => ∏ j ∈ s, rimBond ρ (e j) σ := isLocal_prod_family s fun j => isLocal_rimBond ρ (e j)
  have hhd : DependsOn (fun σ => ∏ j ∈ s, rimBond ρ (e j) σ) {y | ρ ≤ ‖scaled 1 (y - (e t).1)‖} :=
    dependsOn_prod_family s fun j hj => dependsOn_rimBond_far
      (hsep j (Finset.mem_insert_of_mem hj) t (Finset.mem_insert_self t s) (hne j hj))
  have hbt : DependsOn (labelBond (e t)) (offBalls ρ s e) := fun σ τ hστ => by
    refine dependsOn_centred_bondSpin _ _ _ fun y hy => hστ y fun j hj => ?_
    have h1 := hsep t (Finset.mem_insert_self t s) j (Finset.mem_insert_of_mem hj) (hne j hj).symm
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · linarith
    · have h2 := norm_scaled_sub_le (e j).1 (e t).1 (bondEnd (e t))
      have h3 := norm_scaled_sub_of_adjacent (adjacent_bondEnd (e t))
      rw [norm_scaled_sub_comm] at h3
      linarith
  have hF := hrule (fun σ => polyAt r 0 Q σ * ∏ j ∈ s, rimBond ρ (e j) σ) (hQl.mul' hhl)
    (dependsOn_fun_mul (dependsOn_weaken hQ hsub') hhd)
  have e1 : critMean (fun σ => polyAt r 0 Q σ * ∏ j ∈ insert t s, labelBond (e j) σ)
      = critMean fun σ => labelBond (e t) σ * (polyAt r 0 Q σ * ∏ j ∈ s, rimBond ρ (e j) σ) := by
    have h1 := critMean_mul_bonds hρ s hs (G := fun σ => polyAt r 0 Q σ * labelBond (e t) σ)
      (hQl.mul' (isLocal_labelBond _)) (dependsOn_fun_mul (dependsOn_weaken hQ hsub) hbt)
    calc _ = critMean fun σ => polyAt r 0 Q σ * labelBond (e t) σ * ∏ j ∈ s, labelBond (e j) σ :=
          congrArg _ (funext fun σ => by rw [Finset.prod_insert ht]; ring)
      _ = _ := h1
      _ = _ := congrArg _ (funext fun σ => by ring)
  have e2 : (critMean fun σ => polyAt ρ (e t).1 P σ * polyAt r 0 Q σ * ∏ j ∈ s, labelBond (e j) σ)
      = critMean fun σ => polyAt ρ (e t).1 P σ * (polyAt r 0 Q σ * ∏ j ∈ s, rimBond ρ (e j) σ) := by
    refine (critMean_mul_bonds hρ s hs (hPl.mul' hQl) (dependsOn_fun_mul hP (dependsOn_weaken hQ hsub))).trans ?_
    exact congrArg _ (funext fun σ => by ring)
  rw [e1, e2]
  refine hF.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hκ hD))
  have h2 := couplingNorm_mul_le (J := coupling criticalCoupling) hhl hQl (pow_nonneg hM s.card) (prod_rimBond_le hM hb s e)
  have h3 : (fun σ => polyAt r 0 Q σ * ∏ j ∈ s, rimBond ρ (e j) σ)
      = fun σ => (∏ j ∈ s, rimBond ρ (e j) σ) * polyAt r 0 Q σ := funext fun σ => mul_comm _ _
  rw [h3]
  exact h2.trans (mul_le_mul_of_nonneg_left hN (pow_nonneg hM _))

/-- Polynomials that differ by a vanishing amount give the same limit. -/
theorem tendsto_bonds_of_vanishing {M : ℝ} (hM : 0 ≤ M) {a : ℝ} {s : Finset κ} {e : ℝ → κ → Site × Fin 3}
    (hD : ∀ᶠ r in atTop, 0 < D r ∧ ∀ e : Site × Fin 3, ∀ σ, |rimBond (a * r) e σ| ≤ M * D r)
    (ha : ∀ᶠ r : ℝ in atTop, 4 ≤ a * r) (hsep : ∀ᶠ r in atTop, SeparatedBonds (a * r) s (e r))
    {G : ℝ → (Site → Bool) → ℝ} (hG : Vanishing atTop (fun _ : ℝ => coupling criticalCoupling) G)
    (hGd : ∀ᶠ r in atTop, DependsOn (G r) (offBalls (a * r) s (e r))) :
    Tendsto (fun r => critMean (fun σ => G r σ * ∏ j ∈ s, labelBond (e r j) σ) / D r ^ s.card) atTop (𝓝 0) := by
  have h1 := (hG.lim 1 le_rfl).const_mul (M ^ s.card)
  rw [mul_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [hD, ha, hsep, hGd, hG.loc] with r h2 h3 h4 h5 h6
  have h7 := abs_critMean_bonds_le (mul_nonneg hM h2.1.le) h3 h2.2 s h4 h6 h5
  have h8 : 0 < D r ^ s.card := pow_pos h2.1 _
  rw [Real.norm_eq_abs, abs_div, abs_of_pos h8, div_le_iff₀ h8]
  refine h7.trans (le_of_eq ?_)
  simp only [pow_one]
  rw [mul_pow]
  ring

/-- **The means of separated bonds converge.**  The limit depends only on the points and the polynomial, and a
linear isometry of both does not change it. -/
theorem BondRule.exists_separated_limit (h : BondRule b φ D c C) (hin : ThermalInputs Δ E) (y : κ → Space)
    (s : Finset κ) : ∀ η : ℝ, 0 < η → (∀ i ∈ s, ∀ j ∈ s, i ≠ j → η < ‖y i - y j‖) →
      ∀ Q ∈ MvPolynomial.supported ℝ (awayTests y s η), ∃ L : ℝ, ∀ (g : Space ≃ₗᵢ[ℝ] Space)
        (e : ℝ → κ → Site × Fin 3), BondsTend s (fun j => g (y j)) e →
          Tendsto (fun r => bondMean D r (turnPoly g Q) s (e r)) atTop (𝓝 L) := by
  induction s using Finset.induction_on with
  | empty =>
    intro η _ _ Q _
    refine ⟨limitMean Q, fun g e _ => ?_⟩
    have h1 := (criticalLimit_critical hin.critical (tendsto_id (α := ℝ) (x := atTop))).tendsto_polyAt hin.critical
      (turnPoly g Q)
    rw [limitMean_turnPoly hin.critical] at h1
    refine h1.congr fun r => ?_
    simp [bondMean, critMean]
  | insert t s ht ih =>
    intro η hη hy Q hQ
    have hsub := Finset.subset_insert t s
    have hts := Finset.mem_insert_self t s
    have ha : 0 < η / 4 := by positivity
    obtain ⟨M, hM, hMb⟩ := h.exists_rim_bound hin ha
    obtain ⟨θ, -, -, hθ⟩ := h.exists_power hin
    set A : ℝ := (η / 4) ^ θ with hA
    have hA0 : 0 < A := Real.rpow_pos_of_pos ha _
    have hline : Tendsto (fun r : ℝ => D (η / 4 * r) / D r) atTop (𝓝 A) :=
      (hθ _ ha).comp (tendsto_const_nhds.prodMk tendsto_id : Tendsto (fun r : ℝ => (η / 4, r)) atTop (ratioFilter (η / 4)))
    have hta : Tendsto (fun r : ℝ => η / 4 * r) atTop atTop := tendsto_id.const_mul_atTop ha
    set NQ := |limitMean (Q * Q)| + 2 with hNQ
    have hNQ0 : 0 < NQ := by positivity
    haveI : Nonempty {p : (Space ≃ₗᵢ[ℝ] Space) × (ℝ → κ → Site × Fin 3) //
        BondsTend (insert t s) (fun j => p.1 (y j)) p.2} := by
      obtain ⟨e, he⟩ := exists_bondsTend (insert t s) fun j => (LinearIsometryEquiv.refl ℝ Space) (y j)
      exact ⟨⟨(LinearIsometryEquiv.refl ℝ Space, e), he⟩⟩
    obtain ⟨L, hL⟩ := exists_common_limit
      (Z := {p : (Space ≃ₗᵢ[ℝ] Space) × (ℝ → κ → Site × Fin 3) // BondsTend (insert t s) (fun j => p.1 (y j)) p.2})
      (l := (atTop : Filter ℝ)) (a := fun p r => bondMean D r (turnPoly p.1.1 Q) (insert t s) (p.1.2 r)) (fun ε hε => by
        obtain ⟨P, hP1, -, hP⟩ := h.rule (ε / 2 / ((A + 1) * M ^ s.card * NQ)) (by positivity)
        obtain ⟨L', hL'⟩ := ih (η / 2) (by positivity)
          (fun i hi j hj hij => by linarith [hy i (hsub hi) j (hsub hj) hij])
          (MvPolynomial.rename (moveTest Δ (η / 4) (y t)) P * Q)
          (Subalgebra.mul_mem _ (movePoly_away Δ ha (fun j hj => by
              linarith [hy t hts j (hsub hj) fun h0 => ht (h0 ▸ hj)]) hP1)
            (MvPolynomial.supported_mono (awayTests_anti hsub (by linarith)) hQ))
        refine ⟨A * L', ?_⟩
        rintro ⟨⟨g, e⟩, he⟩
        have he' : BondsTend s (fun j => g (y j)) e := fun j hj => he j (hsub hj)
        have hgy : ∀ i ∈ insert t s, ∀ j ∈ insert t s, i ≠ j → η < ‖g (y i) - g (y j)‖ := fun i hi j hj hij => by
          rw [← map_sub, g.norm_map]
          exact hy i hi j hj hij
        have hcrit := criticalLimit_critical hin.critical (tendsto_id (α := ℝ) (x := atTop))
        have hS := hcrit.toScaledFamily
        have hQg : turnPoly g Q ∈ MvPolynomial.supported ℝ (awayTests (fun j => g (y j)) (insert t s) (η / 2)) :=
          MvPolynomial.supported_mono (awayTests_anti (Finset.Subset.refl _) (by linarith)) (turnPoly_away g hQ)
        set Py := MvPolynomial.rename (moveTest Δ (η / 4) (y t)) P with hPy
        -- the polynomial of the bond at its place, seen at the scale `r`
        have hnear : IsNear atTop (fun _ : ℝ => coupling criticalCoupling)
            (fun r => polyAt (η / 4 * r) (e r t).1 (turnPoly g P)) fun r => polyAt r 0 (turnPoly g Py) := by
          rw [hPy, turnPoly_move Δ ha]
          refine hS.near_polyAt_move hin.critical ha (ρ := fun r => η / 4 * r) (x := fun r => (e r t).1) ?_ (he t hts) _
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop 0] with r hr
          change _ = η / 4 * r / r
          rw [mul_div_assoc, div_self hr.ne', mul_one]
        have hvan : Vanishing atTop (fun _ : ℝ => coupling criticalCoupling)
            fun r σ => (polyAt (η / 4 * r) (e r t).1 (turnPoly g P) σ - polyAt r 0 (turnPoly g Py) σ)
              * polyAt r 0 (turnPoly g Q) σ := Vanishing.mul_tame hnear (hS.tame_polyAt hin.critical (turnPoly g Q))
        have hclose := he.eventually_close (show 0 < η / 16 by positivity)
        have hgeo : ∀ᶠ r : ℝ in atTop, 0 < r ∧ 8 ≤ η / 4 * r ∧ SeparatedBonds (η / 4 * r) (insert t s) (e r) ∧
            DependsOn (polyAt r 0 (turnPoly g Q)) (offBalls (η / 4 * r) (insert t s) (e r)) ∧
            DependsOn (polyAt (η / 4 * r) (e r t).1 (turnPoly g P)) (offBalls (η / 4 * r) s (e r)) ∧
            DependsOn (polyAt r 0 (turnPoly g Py)) (offBalls (η / 4 * r) s (e r)) := by
          filter_upwards [hclose, eventually_gt_atTop 0, hta.eventually_ge_atTop 8] with r h1 h2 h3
          have hsep := h1.separated h2 (by linarith) hgy
          refine ⟨h2, h3, hsep, h1.dependsOn h2 hη hQg, ?_, ?_⟩
          · refine dependsOn_weaken (dependsOn_polyAt (b := 1) (by linarith) _ (turnPoly_ball g hP1)) fun w hw j hj => ?_
            have hw' : ‖scaled 1 (w - (e r t).1)‖ ≤ 1 * (η / 4 * r) := hw
            have h4 := hsep t hts j (hsub hj) fun h0 => ht (h0 ▸ hj)
            have h5 := norm_scaled_sub_le (e r j).1 (e r t).1 w
            rw [norm_scaled_sub_comm w (e r t).1] at h5
            linarith
          · have h6 : CloseTo r (η / 16) s (fun j => g (y j)) (e r) := fun j hj => h1 j (hsub hj)
            refine h6.dependsOn h2 hη (turnPoly_away g ?_)
            exact movePoly_away Δ ha (fun j hj => by
              linarith [hy t hts j (hsub hj) fun h0 => ht (h0 ▸ hj)]) hP1
        have hdiff := tendsto_bonds_of_vanishing (D := D) hM.le (a := η / 4) (s := s) (e := e) hMb
          (hta.eventually_ge_atTop 4) (hgeo.mono fun r hr => hr.2.2.1.mono hsub) hvan (hgeo.mono fun r hr => by
            refine dependsOn_fun_mul (fun σ τ hστ => ?_) (dependsOn_weaken hr.2.2.2.1 (offBalls_mono hsub _))
            exact congrArg₂ (· - ·) (hr.2.2.2.2.1 hστ) (hr.2.2.2.2.2 hστ))
        have hmain := hL' g e he'
        rw [turnPoly_mul] at hmain
        -- the mean with the polynomial of the bond at its place
        have hmid : Tendsto (fun r => critMean (fun σ => polyAt (η / 4 * r) (e r t).1 (turnPoly g P) σ
            * polyAt r 0 (turnPoly g Q) σ * ∏ j ∈ s, labelBond (e r j) σ) / D r ^ s.card) atTop (𝓝 L') := by
          have h1 := hdiff.add hmain
          rw [zero_add] at h1
          refine h1.congr' ?_
          filter_upwards [hgeo] with r hr
          have hBl : IsLocal fun σ => ∏ j ∈ s, labelBond (e r j) σ := isLocal_prod_family s fun j => isLocal_labelBond _
          have hl1 := isLocal_polyAt (show 0 < η / 4 * r by linarith [hr.2.1]) (e r t).1 (turnPoly g P)
          have hl2 := isLocal_polyAt hr.1 0 (turnPoly g Py)
          have hl3 := isLocal_polyAt hr.1 0 (turnPoly g Q)
          have h7 : (fun σ => (polyAt (η / 4 * r) (e r t).1 (turnPoly g P) σ - polyAt r 0 (turnPoly g Py) σ)
              * polyAt r 0 (turnPoly g Q) σ * ∏ j ∈ s, labelBond (e r j) σ)
              = fun σ => polyAt (η / 4 * r) (e r t).1 (turnPoly g P) σ * polyAt r 0 (turnPoly g Q) σ
                  * ∏ j ∈ s, labelBond (e r j) σ
                - polyAt r 0 (turnPoly g Py) σ * polyAt r 0 (turnPoly g Q) σ * ∏ j ∈ s, labelBond (e r j) σ :=
            funext fun σ => by ring
          rw [bondMean, polyAt_mul, h7, critMean, couplingMean_sub _ ((hl1.mul' hl3).mul' hBl) ((hl2.mul' hl3).mul' hBl),
            ← add_div, sub_add_cancel]
        have hlim := hline.mul hmid
        have hnorm := hcrit.eventually_norm_le hin.critical (turnPoly g Q)
        rw [← turnPoly_mul, limitMean_turnPoly hin.critical, ← hNQ] at hnorm
        have hrule := hP g.symm
        filter_upwards [hgeo, hMb, hta.eventually hrule, hta.eventually h.pos, hnorm,
          hline.eventually_lt_const (show A < A + 1 by linarith), (Metric.tendsto_nhds.mp hlim) (ε / 2) (by positivity)]
          with r h1 h2 h3 h4 h5 h6 h7
        obtain ⟨hr0, hr8, hsep, hQd, hPd, -⟩ := h1
        have h8 := bond_step (D := D) ht hr0 (show 4 ≤ η / 4 * r by linarith) (mul_nonneg hM.le h2.1.le) h2.2
          (show 0 ≤ ε / 2 / ((A + 1) * M ^ s.card * NQ) by positivity) h4.le hsep hQd hPd h5
          (h3 (e r t).1 (bondEnd (e r t)) (adjacent_bondEnd _))
        set T := critMean fun σ => polyAt r 0 (turnPoly g Q) σ * ∏ j ∈ insert t s, labelBond (e r j) σ with hT
        set T' := critMean fun σ => polyAt (η / 4 * r) (e r t).1 (turnPoly g P) σ * polyAt r 0 (turnPoly g Q) σ
          * ∏ j ∈ s, labelBond (e r j) σ with hT'
        have hd := h2.1
        have hds : 0 < D r ^ s.card := pow_pos hd _
        change |T / D r ^ (insert t s).card - A * L'| ≤ ε
        rw [Finset.card_insert_of_notMem ht]
        have h9 : |T / D r ^ (s.card + 1) - D (η / 4 * r) / D r * (T' / D r ^ s.card)| ≤ ε / 2 := by
          have e1 : T / D r ^ (s.card + 1) - D (η / 4 * r) / D r * (T' / D r ^ s.card)
              = (T - D (η / 4 * r) * T') / D r ^ (s.card + 1) := by
            rw [pow_succ, sub_div, div_mul_div_comm, mul_comm (D r) (D r ^ s.card)]
          rw [e1, abs_div, abs_of_pos (pow_pos hd _), div_le_iff₀ (pow_pos hd _)]
          refine h8.trans ?_
          have h10 : D (η / 4 * r) ≤ (A + 1) * D r := ((div_lt_iff₀ hd).mp h6).le
          calc _ ≤ ε / 2 / ((A + 1) * M ^ s.card * NQ) * ((A + 1) * D r) * ((M * D r) ^ s.card * NQ) := by gcongr
            _ = ε / 2 * D r ^ (s.card + 1) := by rw [mul_pow, pow_succ]; field_simp
        rw [Real.dist_eq] at h7
        calc |T / D r ^ (s.card + 1) - A * L'|
            = |(T / D r ^ (s.card + 1) - D (η / 4 * r) / D r * (T' / D r ^ s.card))
                + (D (η / 4 * r) / D r * (T' / D r ^ s.card) - A * L')| := by ring_nf
          _ ≤ ε / 2 + ε / 2 := (abs_add_le _ _).trans (add_le_add h9 h7.le)
          _ = ε := by ring)
    exact ⟨L, fun g e he => hL ⟨(g, e), he⟩⟩

end IsingMag
