-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.BondRatio
public import IsingMag.Star.Atoms

/-!
# Several critical bonds at separated places

The mean of a product of bonds at mutual distances of order `r` and a function of the spins far from them is
at most a constant times `D(r)` for every bond.  If the bonds converge, at the scale `r`, to distinct points
and the function is a polynomial in smears of tests that vanish near these points, the mean divided by the
power of `D(r)` converges.  The limit depends only on the points and the polynomial, and it is invariant
under linear isometries.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ E : ℝ}

/-- A labelled bond minus its critical mean. -/
noncomputable abbrev labelBond (e : Site × Fin 3) : (Site → Bool) → ℝ := critBond e.1 (bondEnd e)

theorem adjacent_bondEnd (e : Site × Fin 3) : Adjacent e.1 (bondEnd e) := by
  have h : ∀ i, |e.1 i - bondEnd e i| = if i = e.2 then 1 else 0 := fun i => by
    rw [bondEnd, Pi.add_apply, sub_add_cancel_left, abs_neg]
    by_cases hi : i = e.2
    · rw [hi, Pi.single_eq_same, if_pos rfl, abs_one]
    · rw [Pi.single_eq_of_ne hi, if_neg hi, abs_zero]
  rw [Adjacent]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem isLocal_labelBond (e : Site × Fin 3) : IsLocal (labelBond e) := isLocal_centred_bondSpin _ _ _

/-- The prediction of a labelled bond from the rim of radius `ρ`. -/
noncomputable def rimBond (ρ : ℝ) (e : Site × Fin 3) : (Site → Bool) → ℝ :=
  predict (coupling criticalCoupling) (eRim e.1 ρ) (labelBond e)

theorem isLocal_rimBond (ρ : ℝ) (e : Site × Fin 3) : IsLocal (rimBond ρ e) := isLocal_predict _ _ _

section Finite

variable {κ : Type} [DecidableEq κ]

/-- The balls of radius `ρ` about the bonds are disjoint, with some room. -/
def SeparatedBonds (ρ : ℝ) (s : Finset κ) (e : κ → Site × Fin 3) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * ρ + 1 ≤ ‖scaled 1 ((e i).1 - (e j).1)‖

/-- The sites off all the balls. -/
def offBalls (ρ : ℝ) (s : Finset κ) (e : κ → Site × Fin 3) : Set Site :=
  {y | ∀ j ∈ s, ρ ≤ ‖scaled 1 (y - (e j).1)‖}

theorem offBalls_mono {ρ : ℝ} {s t : Finset κ} (h : s ⊆ t) (e : κ → Site × Fin 3) :
    offBalls ρ t e ⊆ offBalls ρ s e := fun _ hy j hj => hy j (h hj)

theorem SeparatedBonds.mono {ρ : ℝ} {s t : Finset κ} {e : κ → Site × Fin 3} (h : SeparatedBonds ρ t e) (hs : s ⊆ t) :
    SeparatedBonds ρ s e := fun i hi j hj => h i (hs hi) j (hs hj)

theorem isLocal_prod_family {α : Type*} (s : Finset α) {F : α → (Site → Bool) → ℝ} (h : ∀ i, IsLocal (F i)) :
    IsLocal fun σ => ∏ i ∈ s, F i σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLocal_const 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a).mul' ih

theorem dependsOn_prod_family {α : Type*} (s : Finset α) {F : α → (Site → Bool) → ℝ} {U : Set Site}
    (h : ∀ i ∈ s, DependsOn (F i) U) : DependsOn (fun σ => ∏ i ∈ s, F i σ) U := fun _ _ hs =>
  Finset.prod_congr rfl fun i hi => h i hi hs

theorem dependsOn_fun_mul {F G : (Site → Bool) → ℝ} {U : Set Site} (hF : DependsOn F U) (hG : DependsOn G U) :
    DependsOn (fun σ => F σ * G σ) U := fun _ _ hs => congrArg₂ (· * ·) (hF hs) (hG hs)

theorem dependsOn_weaken {F : (Site → Bool) → ℝ} {U V : Set Site} (hF : DependsOn F U) (h : U ⊆ V) :
    DependsOn F V := fun _ _ hs => hF fun y hy => hs y (h hy)

/-- A bond at distance at least `2 ρ + 1` from `x` does not depend on the ball of radius `ρ` about `x`. -/
theorem dependsOn_labelBond_far {ρ : ℝ} {x : Site} {e : Site × Fin 3}
    (h : ρ + 1 ≤ ‖scaled 1 (e.1 - x)‖) : DependsOn (labelBond e) {y | ρ ≤ ‖scaled 1 (y - x)‖} := by
  refine dependsOn_weaken (dependsOn_centred_bondSpin _ _ _) fun y hy => ?_
  rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact (by linarith : ρ ≤ ‖scaled 1 (e.1 - x)‖)
  · have h1 := norm_scaled_sub_le x e.1 (bondEnd e)
    have h2 := norm_scaled_sub_of_adjacent (adjacent_bondEnd e)
    rw [norm_scaled_sub_comm] at h2
    exact (by linarith : ρ ≤ ‖scaled 1 (bondEnd e - x)‖)

theorem dependsOn_rimBond_far {ρ : ℝ} {x : Site} {e : Site × Fin 3} (h : 2 * ρ + 1 ≤ ‖scaled 1 (e.1 - x)‖) :
    DependsOn (rimBond ρ e) {y | ρ ≤ ‖scaled 1 (y - x)‖} := by
  refine dependsOn_weaken (dependsOn_predict _ _ _) fun y hy => ?_
  have h1 := (mem_eRim.mp (Finset.mem_coe.mp hy)).2
  have h2 := norm_scaled_sub_le x e.1 y
  rw [norm_scaled_sub_comm y e.1] at h2
  exact (by linarith : ρ ≤ ‖scaled 1 (y - x)‖)

/-- Every bond may be replaced by its prediction. -/
theorem critMean_mul_bonds {ρ : ℝ} (hρ : 4 ≤ ρ) (s : Finset κ) {e : κ → Site × Fin 3} (hsep : SeparatedBonds ρ s e)
    {G : (Site → Bool) → ℝ} (hG : IsLocal G) (hGd : DependsOn G (offBalls ρ s e)) :
    critMean (fun σ => G σ * ∏ j ∈ s, labelBond (e j) σ) = critMean fun σ => G σ * ∏ j ∈ s, rimBond ρ (e j) σ := by
  induction s using Finset.induction_on generalizing G with
  | empty => rfl
  | insert a s ha ih =>
    have hs : SeparatedBonds ρ s e := hsep.mono (Finset.subset_insert a s)
    have hne : ∀ j ∈ s, j ≠ a := fun j hj h => ha (h ▸ hj)
    have hoff : offBalls ρ (insert a s) e ⊆ ((eBall (e a).1 ρ : Finset Site) : Set Site)ᶜ := fun y hy hy' =>
      absurd (mem_eBall.mp (Finset.mem_coe.mp hy')) (not_lt.mpr (hy a (Finset.mem_insert_self a s)))
    have hbd : DependsOn (fun σ => ∏ j ∈ s, labelBond (e j) σ) ((eBall (e a).1 ρ : Finset Site) : Set Site)ᶜ := by
      refine dependsOn_prod_family s fun j hj => dependsOn_weaken (dependsOn_labelBond_far (ρ := ρ) (x := (e a).1) ?_) ?_
      · have h1 := hsep j (Finset.mem_insert_of_mem hj) a (Finset.mem_insert_self a s) (hne j hj)
        linarith
      · intro y hy hy'
        exact absurd (mem_eBall.mp (Finset.mem_coe.mp hy')) (not_lt.mpr hy)
    have hgl : IsLocal fun σ => G σ * ∏ j ∈ s, labelBond (e j) σ :=
      hG.mul' (isLocal_prod_family s fun j => isLocal_labelBond (e j))
    have h1 := couplingMean_mul_eq isCoupling_critical' (encloses_eRim (e a).1 (by linarith : 0 ≤ ρ))
      (bond_eBall (J := coupling criticalCoupling) (adjacent_bondEnd (e a)) hρ).dep hgl
      (dependsOn_fun_mul (dependsOn_weaken hGd hoff) hbd)
    have h2 := ih hs (G := fun σ => G σ * rimBond ρ (e a) σ) (hG.mul' (isLocal_rimBond ρ (e a)))
      (dependsOn_fun_mul (dependsOn_weaken hGd (offBalls_mono (Finset.subset_insert a s) e)) (by
        intro σ τ hστ
        refine dependsOn_predict _ _ _ fun y hy => hστ y fun j hj => ?_
        have h3 := (mem_eRim.mp (Finset.mem_coe.mp hy)).2
        have h4 := hsep a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) (hne j hj).symm
        have h5 := norm_scaled_sub_le (e j).1 (e a).1 y
        rw [norm_scaled_sub_comm y (e a).1] at h5
        linarith))
    calc critMean (fun σ => G σ * ∏ j ∈ insert a s, labelBond (e j) σ)
        = critMean fun σ => labelBond (e a) σ * (G σ * ∏ j ∈ s, labelBond (e j) σ) := by
          refine congrArg _ (funext fun σ => ?_)
          rw [Finset.prod_insert ha]
          ring
      _ = critMean fun σ => rimBond ρ (e a) σ * (G σ * ∏ j ∈ s, labelBond (e j) σ) := h1
      _ = critMean fun σ => G σ * rimBond ρ (e a) σ * ∏ j ∈ s, labelBond (e j) σ :=
          congrArg _ (funext fun σ => by ring)
      _ = _ := h2
      _ = _ := by
          refine congrArg _ (funext fun σ => ?_)
          rw [Finset.prod_insert ha]
          ring

end Finite

section Bounds

variable {b c C : ℝ} {φ : CTest} {D : ℝ → ℝ}

/-- The prediction of a bond from the distance `a r` is at most a constant times `D(r)`. -/
theorem BondRule.exists_rim_bound (h : BondRule b φ D c C) (hin : ThermalInputs Δ E) {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ r in atTop, 0 < D r ∧ ∀ e : Site × Fin 3, ∀ σ, |rimBond (a * r) e σ| ≤ M * D r := by
  obtain ⟨δ₀, t₁, R₁, C₁, hrb⟩ := exists_responseBounds hin
  obtain ⟨θ, -, -, hθ⟩ := h.exists_power hin
  have hc := h.low
  have hC₁ := hrb.one_le
  have hA : 0 < a ^ θ := Real.rpow_pos_of_pos ha _
  have hline : Tendsto (fun r : ℝ => D (a * r) / D r) atTop (𝓝 (a ^ θ)) :=
    (hθ a ha).comp (tendsto_const_nhds.prodMk tendsto_id : Tendsto (fun r : ℝ => (a, r)) atTop (ratioFilter a))
  have ht : Tendsto (fun r : ℝ => a * r) atTop atTop := tendsto_id.const_mul_atTop ha
  refine ⟨C₁ * (C₁ / c * (a ^ θ + 1)), by positivity, ?_⟩
  filter_upwards [h.pos, ht.eventually h.compare, ht.eventually_ge_atTop 8,
    hline.eventually_lt_const (show a ^ θ < a ^ θ + 1 by linarith)] with r h1 h2 h3 h4
  refine ⟨h1, fun e σ => ?_⟩
  obtain ⟨N, hN, hrN⟩ := hrb.exists_critical (a * r)
  have hJ := isCoupling_critical (t := 0) le_rfl
  have h5 := hrb.bond_exterior 0 N hN _ hJ e.1 (bondEnd e) (adjacent_bondEnd e) (a * r) h3 hrN
    (eRim e.1 (a * r)) (fun y hy => (mem_eRim.mp hy).1) σ
  have h6 : predNorm (coupling criticalCoupling) e.1 (bondEnd e) (a * r) ≤ C₁ * critNorm (a * r) := by
    rw [predNorm_critical_translate]
    exact hrb.compare 0 N hN _ hJ 0 _ (axisPoint 1) (adjacent_sub_zero (adjacent_bondEnd e)) adjacent_zero_axisPoint
      (a * r) (by linarith) hrN
  have h7 : critNorm (a * r) ≤ D (a * r) / c := by rw [le_div_iff₀ hc, mul_comm]; exact h2.1
  have h8 : D (a * r) ≤ (a ^ θ + 1) * D r := by
    rw [div_lt_iff₀ h1] at h4
    exact h4.le
  calc |rimBond (a * r) e σ| ≤ C₁ * predNorm (coupling criticalCoupling) e.1 (bondEnd e) (a * r) := h5
    _ ≤ C₁ * (C₁ * (D (a * r) / c)) := by gcongr; exact h6.trans (by gcongr)
    _ ≤ C₁ * (C₁ * ((a ^ θ + 1) * D r / c)) := by gcongr
    _ = _ := by ring

variable {κ : Type} [DecidableEq κ]

theorem prod_rimBond_le {M : ℝ} (hM : 0 ≤ M) {ρ : ℝ} (hb : ∀ e : Site × Fin 3, ∀ σ, |rimBond ρ e σ| ≤ M) (s : Finset κ)
    (e : κ → Site × Fin 3) (σ : Site → Bool) : |∏ j ∈ s, rimBond ρ (e j) σ| ≤ M ^ s.card := by
  rw [Finset.abs_prod]
  calc ∏ j ∈ s, |rimBond ρ (e j) σ| ≤ ∏ _j ∈ s, M := by
        gcongr with j _
        exact hb (e j) σ
    _ = M ^ s.card := Finset.prod_const M

/-- The mean of a product of separated bonds and a function of the spins off the balls about them. -/
theorem abs_critMean_bonds_le {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 4 ≤ ρ) (hb : ∀ e : Site × Fin 3, ∀ σ, |rimBond ρ e σ| ≤ M)
    (s : Finset κ) {e : κ → Site × Fin 3} (hsep : SeparatedBonds ρ s e) {G : (Site → Bool) → ℝ} (hG : IsLocal G)
    (hGd : DependsOn G (offBalls ρ s e)) :
    |critMean fun σ => G σ * ∏ j ∈ s, labelBond (e j) σ| ≤ M ^ s.card * critMean fun σ => |G σ| := by
  rw [critMean_mul_bonds hρ s hsep hG hGd]
  have h1 := abs_couplingMean_mul_le_sup (coupling criticalCoupling)
    (isLocal_prod_family s fun j => isLocal_rimBond ρ (e j)) hG (prod_rimBond_le hM hb s e)
  have h2 : (fun σ => G σ * ∏ j ∈ s, rimBond ρ (e j) σ) = fun σ => (∏ j ∈ s, rimBond ρ (e j) σ) * G σ :=
    funext fun σ => mul_comm _ _
  rw [h2]
  exact h1

end Bounds

/-! ### The supports of the polynomials -/

theorem norm_scaled_one_sub {r : ℝ} (hr : 0 < r) (x y : Site) :
    ‖scaled 1 (x - y)‖ = r * ‖scaled r x - scaled r y‖ := by
  rw [← scaled_sub, norm_scaled hr, mul_div_cancel₀ _ hr.ne']

theorem dependsOn_polyAt_region {r : ℝ} {P : TestPoly} {U : Set Space}
    (hP : P ∈ MvPolynomial.supported ℝ {f : CTest | ∀ x, x ∉ U → f.1 x = 0}) :
    DependsOn (polyAt r 0 P) {w | scaled r w ∈ U} := by
  intro σ τ h
  rw [polyAt, polyAt]
  refine MvPolynomial.eval₂Hom_congr' rfl (fun f hf _ => ?_) rfl
  have hf' := MvPolynomial.mem_supported.mp hP hf
  change smearAt r 0 f.1 σ = smearAt r 0 f.1 τ
  rw [smearAt, smearAt]
  congr 1
  refine tsum_congr fun w => ?_
  rw [sub_zero]
  by_cases hw : scaled r w ∈ U
  · rw [h w hw]
  · rw [hf' _ hw, zero_mul, zero_mul]

theorem supported_rename {U V : Set CTest} {m : CTest → CTest} (hm : ∀ f ∈ U, m f ∈ V) {P : TestPoly}
    (hP : P ∈ MvPolynomial.supported ℝ U) : MvPolynomial.rename m P ∈ MvPolynomial.supported ℝ V := by
  classical
  refine MvPolynomial.mem_supported.mpr fun f hf => ?_
  obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ (Finset.mem_coe.mp hf))
  exact hm f' (MvPolynomial.mem_supported.mp hP (Finset.mem_coe.mpr hf'))

/-- The tests that vanish within `η` of the points `y j`. -/
def awayTests {κ : Type} (y : κ → Space) (s : Finset κ) (η : ℝ) : Set CTest :=
  {f | ∀ j ∈ s, ∀ x, ‖x - y j‖ ≤ η → f.1 x = 0}

/-- Composition of all tests with a linear isometry. -/
noncomputable def turnPoly (g : Space ≃ₗᵢ[ℝ] Space) (P : TestPoly) : TestPoly :=
  MvPolynomial.rename (pullCTest g.symm.toAffineIsometryEquiv) P

theorem turnPoly_mul (g : Space ≃ₗᵢ[ℝ] Space) (P Q : TestPoly) : turnPoly g (P * Q) = turnPoly g P * turnPoly g Q :=
  map_mul _ _ _

theorem limitMean_turnPoly (hin : CriticalInputs Δ) (g : Space ≃ₗᵢ[ℝ] Space) (P : TestPoly) :
    limitMean (turnPoly g P) = limitMean P := limitMean_pull hin _ P

theorem turnPoly_move (Δ : ℝ) {a : ℝ} (ha : 0 < a) (y : Space) (g : Space ≃ₗᵢ[ℝ] Space) (P : TestPoly) :
    turnPoly g (MvPolynomial.rename (moveTest Δ a y) P) = MvPolynomial.rename (moveTest Δ a (g y)) (turnPoly g P) := by
  rw [turnPoly, turnPoly, MvPolynomial.rename_rename, MvPolynomial.rename_rename]
  congr 2
  funext f
  apply Subtype.ext
  ext x
  change (moveTest Δ a y f).1 (g.symm x) = (moveTest Δ a (g y) (pullCTest g.symm.toAffineIsometryEquiv f)).1 x
  rw [moveTest_apply Δ ha, moveTest_apply Δ ha]
  change _ = _ * f.1 (g.symm (a⁻¹ • (x - g y)))
  have h : g.symm (a⁻¹ • (x - g y)) = a⁻¹ • (g.symm x - y) := by
    rw [LinearIsometryEquiv.map_smul, map_sub, g.symm_apply_apply]
  rw [h]

theorem turnPoly_away {κ : Type} {y : κ → Space} {s : Finset κ} {η : ℝ} (g : Space ≃ₗᵢ[ℝ] Space) {Q : TestPoly}
    (hQ : Q ∈ MvPolynomial.supported ℝ (awayTests y s η)) :
    turnPoly g Q ∈ MvPolynomial.supported ℝ (awayTests (fun j => g (y j)) s η) := by
  refine supported_rename (V := awayTests (fun j => g (y j)) s η) (fun f hf => ?_) hQ
  intro j hj x hx
  change f.1 (g.symm x) = 0
  refine hf j hj _ ?_
  have h : g.symm x - y j = g.symm (x - g (y j)) := by rw [map_sub, g.symm_apply_apply]
  rw [h, g.symm.norm_map]
  exact hx

theorem turnPoly_ball {b : ℝ} (g : Space ≃ₗᵢ[ℝ] Space) {P : TestPoly} (hP : P ∈ MvPolynomial.supported ℝ (ballTests b)) :
    turnPoly g P ∈ MvPolynomial.supported ℝ (ballTests b) := by
  refine supported_rename (V := ballTests b) (fun f hf => ?_) hP
  intro x hx
  change f.1 (g.symm x) = 0
  exact hf _ (by rwa [g.symm.norm_map])

theorem movePoly_away {κ : Type} (Δ : ℝ) {y : κ → Space} {s : Finset κ} {a η : ℝ} (ha : 0 < a) {y₀ : Space}
    (hy : ∀ j ∈ s, a + η < ‖y₀ - y j‖) {P : TestPoly} (hP : P ∈ MvPolynomial.supported ℝ (ballTests 1)) :
    MvPolynomial.rename (moveTest Δ a y₀) P ∈ MvPolynomial.supported ℝ (awayTests y s η) := by
  refine supported_rename (V := awayTests y s η) (fun f hf => ?_) hP
  intro j hj x hx
  rw [moveTest_apply Δ ha, hf _ ?_, mul_zero]
  have h1 : a < ‖x - y₀‖ := by
    have h2 : ‖y₀ - y j‖ ≤ ‖x - y₀‖ + ‖x - y j‖ := by
      have h3 : y₀ - y j = -(x - y₀) + (x - y j) := by abel
      rw [h3]
      exact (norm_add_le _ _).trans (by rw [norm_neg])
    linarith [hy j hj]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, ← div_eq_inv_mul, one_lt_div ha]
  exact h1

/-! ### The geometry at a large scale -/

section Geometry

variable {κ : Type}

/-- At the scale `r` the sites of the bonds are within `δ` of the points `y`. -/
def CloseTo (r δ : ℝ) (s : Finset κ) (y : κ → Space) (e : κ → Site × Fin 3) : Prop :=
  ∀ j ∈ s, ‖scaled r (e j).1 - y j‖ < δ

theorem CloseTo.separated {r η : ℝ} (hr : 0 < r) (hrη : 1 ≤ η / 8 * r) {s : Finset κ} {y : κ → Space} {e : κ → Site × Fin 3}
    (hy : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → η < ‖y i - y j‖) (h : CloseTo r (η / 16) s y e) :
    SeparatedBonds (η / 4 * r) s e := by
  intro i hi j hj hij
  rw [norm_scaled_one_sub hr]
  have h1 : ‖y i - y j‖ ≤ ‖scaled r (e i).1 - scaled r (e j).1‖ + (‖scaled r (e i).1 - y i‖ + ‖scaled r (e j).1 - y j‖) := by
    have h3 : y i - y j = (scaled r (e i).1 - scaled r (e j).1) + (-(scaled r (e i).1 - y i) + (scaled r (e j).1 - y j)) := by abel
    rw [h3]
    exact (norm_add_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans (by rw [norm_neg])) _)
  have h2 : 7 / 8 * η ≤ ‖scaled r (e i).1 - scaled r (e j).1‖ := by
    linarith [hy i hi j hj hij, h i hi, h j hj]
  nlinarith

/-- A polynomial whose tests vanish near the points depends on the sites off the balls. -/
theorem CloseTo.dependsOn {r η : ℝ} (hr : 0 < r) (hη : 0 < η) {s : Finset κ} {y : κ → Space} {e : κ → Site × Fin 3}
    (h : CloseTo r (η / 16) s y e) {Q : TestPoly} (hQ : Q ∈ MvPolynomial.supported ℝ (awayTests y s (η / 2))) :
    DependsOn (polyAt r 0 Q) (offBalls (η / 4 * r) s e) := by
  have h1 := dependsOn_polyAt_region (r := r) (P := Q) (U := {x | ∀ j ∈ s, η / 2 < ‖x - y j‖})
    (MvPolynomial.supported_mono (s := awayTests y s (η / 2)) (by
      intro f hf x hx
      have hx' : ¬∀ j ∈ s, η / 2 < ‖x - y j‖ := hx
      push_neg at hx'
      obtain ⟨j, hj, hj'⟩ := hx'
      exact hf j hj x hj') hQ)
  refine dependsOn_weaken h1 fun w hw j hj => ?_
  rw [norm_scaled_one_sub hr]
  have h2 : η / 2 < ‖scaled r w - y j‖ := hw j hj
  have h3 : ‖scaled r w - y j‖ ≤ ‖scaled r w - scaled r (e j).1‖ + ‖scaled r (e j).1 - y j‖ := by
    have h4 : scaled r w - y j = (scaled r w - scaled r (e j).1) + (scaled r (e j).1 - y j) := by abel
    rw [h4]
    exact norm_add_le _ _
  have h5 : η / 4 ≤ ‖scaled r w - scaled r (e j).1‖ := by linarith [h j hj]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h5 hr.le

theorem awayTests_anti {y : κ → Space} {s t : Finset κ} (h : s ⊆ t) {η η' : ℝ} (hη : η' ≤ η) :
    awayTests y t η ⊆ awayTests y s η' := fun _ hf j hj x hx => hf j (h hj) x (hx.trans hη)

end Geometry

end IsingMag
