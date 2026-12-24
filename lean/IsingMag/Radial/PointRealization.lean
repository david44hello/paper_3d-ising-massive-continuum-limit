-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.Growth
public import IsingMag.Radial.MeanProduct
public import IsingMag.Radial.PointIntegrals

/-!
# Operators of a realization

Regions of polynomials and their maps, vectors of a realization depend only on the values of a
polynomial, maps of tests that keep all means act as isometries, and the operators of multiplication by
a polynomial of a shell after a scaling.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace

namespace IsingMag

section Regions

variable {ι : Type} {U V : Set Space} {p q : FieldPoly ι}



theorem InRegion.mul (hp : InRegion U p) (hq : InRegion U q) : InRegion U (p * q) :=
  Subalgebra.mul_mem _ hp hq

theorem InRegion.add (hp : InRegion U p) (hq : InRegion U q) : InRegion U (p + q) :=
  Subalgebra.add_mem _ hp hq

theorem InRegion.sub (hp : InRegion U p) (hq : InRegion U q) : InRegion U (p - q) :=
  Subalgebra.sub_mem _ hp hq

theorem InRegion.smul (c : ℝ) (hp : InRegion U p) : InRegion U (c • p) :=
  Subalgebra.smul_mem _ hp c

theorem InRegion.one : InRegion U (1 : FieldPoly ι) := Subalgebra.one_mem _

theorem InRegion.C (c : ℝ) : InRegion U (MvPolynomial.C c : FieldPoly ι) :=
  Subalgebra.algebraMap_mem _ c

theorem InRegion.X {i : ι} {f : OffTest} (h : tsupport (f.1 : Space → ℝ) ⊆ U) :
    InRegion U (MvPolynomial.X (i, f) : FieldPoly ι) :=
  MvPolynomial.X_mem_supported.mpr h

theorem InRegion.sum {κ : Type*} {s : Finset κ} {p : κ → FieldPoly ι} (h : ∀ i ∈ s, InRegion U (p i)) :
    InRegion U (∑ i ∈ s, p i) := Subalgebra.sum_mem _ h

theorem InRegion.prod {κ : Type*} {s : Finset κ} {p : κ → FieldPoly ι}
    (h : ∀ i ∈ s, InRegion U (p i)) : InRegion U (∏ i ∈ s, p i) := Subalgebra.prod_mem _ h

theorem InRegion.map {θ : OffTest → OffTest} (h : ∀ f : OffTest, tsupport (f.1 : Space → ℝ) ⊆ U →
    tsupport ((θ f).1 : Space → ℝ) ⊆ V) (hp : InRegion U p) : InRegion V (mapTests θ p) := by
  classical
  refine MvPolynomial.mem_supported.mpr fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hx)
  exact h _ (MvPolynomial.mem_supported.mp hp hy)

/-- A polynomial of one set of copies as a polynomial of another. -/
theorem InRegion.rename {κ : Type} (e : ι → κ) (hp : InRegion U p) :
    InRegion U (MvPolynomial.rename (fun x : ι × OffTest => (e x.1, x.2)) p) := by
  classical
  refine MvPolynomial.mem_supported.mpr fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hx)
  exact MvPolynomial.mem_supported.mp hp hy

end Regions

section Values

variable {ι : Type} (p q : FieldPoly ι) (ω : ι → TemperedField)

theorem point_fieldEval_add : fieldEval (p + q) ω = fieldEval p ω + fieldEval q ω := map_add _ p q
theorem point_fieldEval_sub : fieldEval (p - q) ω = fieldEval p ω - fieldEval q ω := map_sub _ p q
theorem point_fieldEval_mul : fieldEval (p * q) ω = fieldEval p ω * fieldEval q ω := map_mul _ p q
theorem point_fieldEval_one : fieldEval (1 : FieldPoly ι) ω = 1 := map_one _
theorem fieldEval_smul (c : ℝ) : fieldEval (c • p) ω = c * fieldEval p ω :=
  MvPolynomial.smul_eval _ _ _
theorem point_fieldEval_X (i : ι) (f : OffTest) :
    fieldEval (MvPolynomial.X (i, f)) ω = ω i f.1 := MvPolynomial.eval_X _
theorem point_fieldEval_C (c : ℝ) : fieldEval (MvPolynomial.C c : FieldPoly ι) ω = c :=
  MvPolynomial.eval_C _
theorem point_fieldEval_sum {κ : Type*} (s : Finset κ) (p : κ → FieldPoly ι) :
    fieldEval (∑ i ∈ s, p i) ω = ∑ i ∈ s, fieldEval (p i) ω := map_sum _ _ _
theorem point_fieldEval_prod {κ : Type*} (s : Finset κ) (p : κ → FieldPoly ι) :
    fieldEval (∏ i ∈ s, p i) ω = ∏ i ∈ s, fieldEval (p i) ω := map_prod _ _ _
theorem fieldEval_mapTests (θ : OffTest → OffTest) :
    fieldEval (mapTests θ p) ω = MvPolynomial.eval (fun x : ι × OffTest => ω x.1 (θ x.2).1) p := by
  rw [fieldEval, mapTests, MvPolynomial.eval_rename]
  rfl
theorem fieldEval_rename {κ : Type} (e : ι → κ) (ω : κ → TemperedField) :
    fieldEval (MvPolynomial.rename (fun x : ι × OffTest => (e x.1, x.2)) p) ω
      = fieldEval p fun i => ω (e i) := by
  rw [fieldEval, MvPolynomial.eval_rename]
  rfl

theorem mapTests_comp (θ θ' : OffTest → OffTest) :
    mapTests θ (mapTests θ' p) = mapTests (fun f => θ (θ' f)) p := by
  rw [mapTests, mapTests, MvPolynomial.rename_rename]
  rfl

theorem mapTests_id : mapTests (fun f => f) p = p := MvPolynomial.rename_id_apply p

theorem mapTests_X (θ : OffTest → OffTest) (i : ι) (f : OffTest) :
    mapTests θ (MvPolynomial.X (i, f)) = MvPolynomial.X (i, θ f) := MvPolynomial.rename_X _ _

end Values

/-! ### Regions of mapped polynomials -/

section Maps

variable {Δ : ℝ} (hm : TestMaps Δ) {ι : Type} {p : FieldPoly ι}
include hm

theorem InRegion.scale_ball (hp : InRegion unitBall p) {s : ℝ} (hs : 0 < s) :
    InRegion {x | ‖x‖ ≤ s} (mapTests (scaleTest Δ s) p) :=
  hp.map fun f hf x hx => by
    have h := hf (mem_tsupport_scaleTest hm hs hx)
    change ‖s⁻¹ • x‖ < 1 at h
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs).le, inv_mul_lt_iff₀ hs, mul_one] at h
    exact h.le

theorem InRegion.scale_unitBall (hp : InRegion unitBall p) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    InRegion unitBall (mapTests (scaleTest Δ s) p) :=
  hp.map fun f hf x hx => by
    have h := hf (mem_tsupport_scaleTest hm hs hx)
    change ‖s⁻¹ • x‖ < 1 at h
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs).le, inv_mul_lt_iff₀ hs, mul_one] at h
    exact h.trans_le hs1

theorem InRegion.scale_shell {a b : ℝ} (hp : InRegion (closedShell a b) p) {s : ℝ} (hs : 0 < s) :
    InRegion (closedShell (s * a) (s * b)) (mapTests (scaleTest Δ s) p) :=
  hp.map fun f hf x hx => by
    have h := hf (mem_tsupport_scaleTest hm hs hx)
    change a ≤ ‖s⁻¹ • x‖ ∧ ‖s⁻¹ • x‖ ≤ b at h
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs).le, inv_mul_le_iff₀ hs,
      le_inv_mul_iff₀ hs] at h
    exact h

theorem InRegion.inv_ball (hp : InRegion unitBall p) :
    InRegion {x | 1 ≤ ‖x‖} (mapTests (invTest Δ) p) :=
  hp.map fun f hf x hx => by
    obtain ⟨h0, h⟩ := mem_tsupport_invTest hm hx
    have h1 : ‖invPoint x‖ < 1 := hf h
    rw [norm_invPoint] at h1
    exact (one_lt_inv₀ (inv_pos.mpr (norm_pos_iff.mpr h0))).mpr h1 |>.le.trans (inv_inv _).le

theorem InRegion.rot {U V : Set Space} {g : Space ≃ₗᵢ[ℝ] Space} (h : ∀ x, g x ∈ U → x ∈ V)
    (hp : InRegion U p) : InRegion V (mapTests (rotTest g) p) :=
  hp.map fun _ hf x hx => h x (hf (mem_tsupport_rotTest hm hx))

end Maps

theorem closedShell_subset_unitBall {a b : ℝ} (hb : b < 1) : closedShell a b ⊆ unitBall :=
  fun _ hx => hx.2.trans_lt hb

section Realization

variable {Δ : ℝ} {n : ℕ} {𝓗 : Type} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
  {Ψ : FieldPoly (Fin n) →ₗ[ℝ] 𝓗}

theorem point_integrable_fieldEval (hi : PolyIntegrable) (p : FieldPoly (Fin n)) :
    Integrable (fieldEval p) (copiesLaw (Fin n)) :=
  memLp_one_iff_integrable.mp ((hi n p).2 1 ENNReal.one_ne_top)

theorem inner_realization (hm : TestMaps Δ) (hR : IsRealization Δ n Ψ) {U W : FieldPoly (Fin n)}
    (hU : InRegion unitBall U) (hW : InRegion unitBall W) :
    ⟪Ψ U, Ψ W⟫_ℝ = fieldMean (mapTests (invTest Δ) U * W) :=
  hR.inner_eq _ (isInversionMap_invTest hm) U W hU hW

/-- The vector of a polynomial depends only on its values. -/
theorem realization_congr (hm : TestMaps Δ) (hR : IsRealization Δ n Ψ) {p q : FieldPoly (Fin n)}
    (hp : InRegion unitBall p) (hq : InRegion unitBall q) (h : ∀ ω, fieldEval p ω = fieldEval q ω) :
    Ψ p = Ψ q := by
  rw [← sub_eq_zero, ← map_sub, ← inner_self_eq_zero (𝕜 := ℝ),
    inner_realization hm hR (hp.sub hq) (hp.sub hq), fieldMean]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun ω => ?_)
  change fieldEval _ ω = 0
  rw [point_fieldEval_mul, point_fieldEval_sub p q, h ω, sub_self, mul_zero]

theorem dense_realization (hR : IsRealization Δ n Ψ) :
    Dense (Ψ '' {U | InRegion unitBall U}) := by
  have h := hR.dense
  rw [dense_iff_closure_eq]
  have h' := congrArg (fun S : Submodule ℝ 𝓗 => (S : Set 𝓗)) h
  exact h'

theorem ext_realization (hR : IsRealization Δ n Ψ) {x y : 𝓗}
    (h : ∀ U, InRegion unitBall U → ⟪Ψ U, x⟫_ℝ = ⟪Ψ U, y⟫_ℝ) : x = y := by
  have h1 : (fun u : 𝓗 => ⟪u, x⟫_ℝ) = fun u => ⟪u, y⟫_ℝ :=
    Continuous.ext_on (dense_realization hR) (by fun_prop) (by fun_prop) (by
      rintro - ⟨U, hU, rfl⟩
      exact h U hU)
  exact ext_inner_left ℝ fun u => congrFun h1 u

/-- Two continuous maps agree if they agree on the vectors of polynomials. -/
theorem eq_of_eq_realization {Y : Type*} [TopologicalSpace Y] [T2Space Y] (hR : IsRealization Δ n Ψ)
    {F G : 𝓗 → Y} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ U, InRegion unitBall U → F (Ψ U) = G (Ψ U)) (x : 𝓗) : F x = G x :=
  congrFun (Continuous.ext_on (dense_realization hR) hF hG (by
    rintro - ⟨U, hU, rfl⟩
    exact h U hU)) x

/-- A map of tests that commutes with the inversion and keeps all means acts as an isometry. -/
theorem exists_isometry_of_testMap [CompleteSpace 𝓗] (hm : TestMaps Δ) (hR : IsRealization Δ n Ψ)
    {τ : OffTest → OffTest}
    (hball : ∀ p : FieldPoly (Fin n), InRegion unitBall p → InRegion unitBall (mapTests τ p))
    (hinv : ∀ f, invTest Δ (τ f) = τ (invTest Δ f))
    (hmean : ∀ p : FieldPoly (Fin n), fieldMean (mapTests τ p) = fieldMean p) :
    ∃ A : 𝓗 →L[ℝ] 𝓗, (∀ U, InRegion unitBall U → A (Ψ U) = Ψ (mapTests τ U)) ∧
      ∀ x y, ⟪A x, A y⟫_ℝ = ⟪x, y⟫_ℝ := by
  let 𝒱 := Subalgebra.toSubmodule (MvPolynomial.supported ℝ
    {x : Fin n × OffTest | tsupport (x.2.1 : Space → ℝ) ⊆ unitBall})
  have hinner : ∀ U W, InRegion unitBall U → InRegion unitBall W →
      ⟪Ψ (mapTests τ U), Ψ (mapTests τ W)⟫_ℝ = ⟪Ψ U, Ψ W⟫_ℝ := fun U W hU hW => by
    rw [inner_realization hm hR (hball U hU) (hball W hW), inner_realization hm hR hU hW,
      ← hmean (mapTests (invTest Δ) U * W), map_mul, mapTests_comp, mapTests_comp]
    simp only [hinv]
  let Φ : 𝒱 →ₗ[ℝ] 𝓗 := Ψ ∘ₗ 𝒱.subtype
  let T : 𝒱 →ₗ[ℝ] 𝒱 := (mapTests τ).toLinearMap.restrict fun U hU => hball U hU
  have hrange : (LinearMap.range Φ).topologicalClosure = ⊤ := by
    have h1 : LinearMap.range Φ = Submodule.map Ψ 𝒱 := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [h1]
    exact hR.dense
  obtain ⟨A, -, hA⟩ := exists_operator_of_bound Φ hrange T zero_le_one fun U => by
    have h1 : ‖Φ (T U)‖ ^ 2 = ‖Φ U‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact hinner U U U.2 U.2
    rw [one_mul]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1.le
  have hA' : ∀ U, InRegion unitBall U → A (Ψ U) = Ψ (mapTests τ U) := fun U hU => hA ⟨U, hU⟩
  refine ⟨A, hA', fun x y => ?_⟩
  refine eq_of_eq_realization hR (F := fun x => ⟪A x, A y⟫_ℝ) (G := fun x => ⟪x, y⟫_ℝ)
    (by fun_prop) (by fun_prop) (fun U hU => ?_) x
  refine eq_of_eq_realization hR (F := fun y => ⟪A (Ψ U), A y⟫_ℝ) (G := fun y => ⟪Ψ U, y⟫_ℝ)
    (by fun_prop) (by fun_prop) (fun W hW => ?_) y
  simp only [hA' U hU, hA' W hW]
  exact hinner U W hU hW

/-! ### Operators of a shell -/

open Classical in
/-- Multiplication by the polynomial `Z` of a shell after the scaling by `s`. -/
noncomputable def shellOp (Δ : ℝ) (Ψ : FieldPoly (Fin n) →ₗ[ℝ] 𝓗) (s : ℝ) (Z : FieldPoly (Fin n)) :
    𝓗 →L[ℝ] 𝓗 :=
  if h : ∃ T : 𝓗 →L[ℝ] 𝓗, ∀ U, InRegion unitBall U → T (Ψ U) = Ψ (Z * mapTests (scaleTest Δ s) U)
  then h.choose else 0

variable [CompleteSpace 𝓗]

theorem shellOp_apply (hsh : ShellOperators Δ) (hm : TestMaps Δ) (hR : IsRealization Δ n Ψ)
    {s a b : ℝ} (hs : 0 < s) (hsa : s < a) (hab : a ≤ b) (hb : b < 1) {Z : FieldPoly (Fin n)}
    (hZ : InRegion (closedShell a b) Z) {U : FieldPoly (Fin n)} (hU : InRegion unitBall U) :
    shellOp Δ Ψ s Z (Ψ U) = Ψ (Z * mapTests (scaleTest Δ s) U) := by
  have hex : ∃ T : 𝓗 →L[ℝ] 𝓗, ∀ U, InRegion unitBall U →
      T (Ψ U) = Ψ (Z * mapTests (scaleTest Δ s) U) := by
    obtain ⟨C, -, hC⟩ := hsh n s a b hs hsa hab hb
    obtain ⟨T, -, hT⟩ := hC 𝓗 Ψ hR (scaleTest Δ s) (isScalingMap_scaleTest hm hs) Z hZ
    exact ⟨T, hT⟩
  rw [shellOp, dif_pos hex]
  exact hex.choose_spec U hU

theorem eq_shellOp (hsh : ShellOperators Δ) (hm : TestMaps Δ) (hR : IsRealization Δ n Ψ)
    {s a b : ℝ} (hs : 0 < s) (hsa : s < a) (hab : a ≤ b) (hb : b < 1) {Z : FieldPoly (Fin n)}
    (hZ : InRegion (closedShell a b) Z) {T : 𝓗 →L[ℝ] 𝓗}
    (hT : ∀ U, InRegion unitBall U → T (Ψ U) = Ψ (Z * mapTests (scaleTest Δ s) U)) :
    T = shellOp Δ Ψ s Z := by
  ext x
  exact eq_of_eq_realization hR T.continuous (shellOp Δ Ψ s Z).continuous
    (fun U hU => (hT U hU).trans (shellOp_apply hsh hm hR hs hsa hab hb hZ hU).symm) x

theorem exists_norm_shellOp_le (hsh : ShellOperators Δ) (hm : TestMaps Δ) (hR : IsRealization Δ n Ψ)
    {s a b : ℝ} (hs : 0 < s) (hsa : s < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : FieldPoly (Fin n), InRegion (closedShell a b) Z →
      ‖shellOp Δ Ψ s Z‖ ≤ C * absMean Z := by
  obtain ⟨C, hC0, hC⟩ := hsh n s a b hs hsa hab hb
  refine ⟨C, hC0, fun Z hZ => ?_⟩
  obtain ⟨T, hTn, hT⟩ := hC 𝓗 Ψ hR (scaleTest Δ s) (isScalingMap_scaleTest hm hs) Z hZ
  rwa [← eq_shellOp hsh hm hR hs hsa hab hb hZ hT]

theorem shellOp_sub (hsh : ShellOperators Δ) (hm : TestMaps Δ) (hR : IsRealization Δ n Ψ)
    {s a b : ℝ} (hs : 0 < s) (hsa : s < a) (hab : a ≤ b) (hb : b < 1) {Z Z' : FieldPoly (Fin n)}
    (hZ : InRegion (closedShell a b) Z) (hZ' : InRegion (closedShell a b) Z') :
    shellOp Δ Ψ s (Z - Z') = shellOp Δ Ψ s Z - shellOp Δ Ψ s Z' :=
  (eq_shellOp hsh hm hR hs hsa hab hb (hZ.sub hZ') fun U hU => by
    rw [ContinuousLinearMap.sub_apply, shellOp_apply hsh hm hR hs hsa hab hb hZ hU,
      shellOp_apply hsh hm hR hs hsa hab hb hZ' hU, ← map_sub, sub_mul]).symm

theorem shellOp_add (hsh : ShellOperators Δ) (hm : TestMaps Δ) (hR : IsRealization Δ n Ψ)
    {s a b : ℝ} (hs : 0 < s) (hsa : s < a) (hab : a ≤ b) (hb : b < 1) {Z Z' : FieldPoly (Fin n)}
    (hZ : InRegion (closedShell a b) Z) (hZ' : InRegion (closedShell a b) Z') :
    shellOp Δ Ψ s (Z + Z') = shellOp Δ Ψ s Z + shellOp Δ Ψ s Z' :=
  (eq_shellOp hsh hm hR hs hsa hab hb (hZ.add hZ') fun U hU => by
    rw [ContinuousLinearMap.add_apply, shellOp_apply hsh hm hR hs hsa hab hb hZ hU,
      shellOp_apply hsh hm hR hs hsa hab hb hZ' hU, ← map_add, add_mul]).symm

theorem shellOp_smul (hsh : ShellOperators Δ) (hm : TestMaps Δ) (hR : IsRealization Δ n Ψ)
    {s a b : ℝ} (hs : 0 < s) (hsa : s < a) (hab : a ≤ b) (hb : b < 1) {Z : FieldPoly (Fin n)}
    (hZ : InRegion (closedShell a b) Z) (c : ℝ) :
    shellOp Δ Ψ s (c • Z) = c • shellOp Δ Ψ s Z :=
  (eq_shellOp hsh hm hR hs hsa hab hb (hZ.smul c) fun U hU => by
    rw [ContinuousLinearMap.smul_apply, shellOp_apply hsh hm hR hs hsa hab hb hZ hU, ← map_smul,
      smul_mul_assoc]).symm

/-- A polynomial with the same values gives the same operator. -/
theorem shellOp_congr (hsh : ShellOperators Δ) (hm : TestMaps Δ) (hR : IsRealization Δ n Ψ)
    {s a b : ℝ} (hs : 0 < s) (hsa : s < a) (hab : a ≤ b) (hb : b < 1) {Z Z' : FieldPoly (Fin n)}
    (hZ : InRegion (closedShell a b) Z) (hZ' : InRegion (closedShell a b) Z')
    (h : ∀ ω, fieldEval Z ω = fieldEval Z' ω) : shellOp Δ Ψ s Z = shellOp Δ Ψ s Z' :=
  eq_shellOp hsh hm hR hs hsa hab hb hZ' fun U hU => by
    have hs1 : s ≤ 1 := (hsa.trans_le (hab.trans hb.le)).le
    rw [shellOp_apply hsh hm hR hs hsa hab hb hZ hU]
    have hball := closedShell_subset_unitBall (a := a) hb
    refine realization_congr hm hR ((hZ.mono hball).mul (hU.scale_unitBall hm hs hs1))
      ((hZ'.mono hball).mul (hU.scale_unitBall hm hs hs1)) fun ω => ?_
    rw [point_fieldEval_mul, point_fieldEval_mul, h ω]

/-- The matrix elements of the operator of a polynomial. -/
theorem inner_shellOp (hsh : ShellOperators Δ) (hm : TestMaps Δ) (hR : IsRealization Δ n Ψ)
    {s a b : ℝ} (hs : 0 < s) (hsa : s < a) (hab : a ≤ b) (hb : b < 1) {Z U V : FieldPoly (Fin n)}
    (hZ : InRegion (closedShell a b) Z) (hU : InRegion unitBall U) (hV : InRegion unitBall V) :
    ⟪Ψ U, shellOp Δ Ψ s Z (Ψ V)⟫_ℝ
      = ∫ ω, fieldEval Z ω * fieldEval (mapTests (invTest Δ) U * mapTests (scaleTest Δ s) V) ω
          ∂copiesLaw (Fin n) := by
  have hs1 : s ≤ 1 := (hsa.trans_le (hab.trans hb.le)).le
  rw [shellOp_apply hsh hm hR hs hsa hab hb hZ hV, inner_realization hm hR hU
    ((hZ.mono (closedShell_subset_unitBall hb)).mul (hV.scale_unitBall hm hs hs1)), fieldMean]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change fieldEval _ ω = fieldEval _ ω * fieldEval _ ω
  rw [point_fieldEval_mul, point_fieldEval_mul, point_fieldEval_mul]
  ring

/-! ### Operators of limits of polynomials -/

theorem point_absMean_nonneg (p : FieldPoly (Fin n)) : 0 ≤ absMean p :=
  integral_nonneg fun _ => abs_nonneg _

theorem absMean_eq (p : FieldPoly (Fin n)) :
    absMean p = ∫ ω, |fieldEval p ω| ∂copiesLaw (Fin n) := rfl

theorem absMean_mul (p q : FieldPoly (Fin n)) :
    absMean (p * q) = ∫ ω, |fieldEval p ω * fieldEval q ω| ∂copiesLaw (Fin n) :=
  integral_congr_ae (Eventually.of_forall fun ω => by
    change |fieldEval (p * q) ω| = _
    rw [point_fieldEval_mul])

/-- A polynomial of a shell between a polynomial outside and a polynomial inside. -/
theorem exists_absMean_mul_le (hmix : FieldMixing) (hm : TestMaps Δ) {s a b : ℝ} (hs : 0 < s)
    (hsa : s < a) (hab : a ≤ b) (hb : b < 1) {U V : FieldPoly (Fin n)} (hU : InRegion unitBall U)
    (hV : InRegion unitBall V) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : FieldPoly (Fin n),
      InRegion (closedShell a b) Z →
        absMean (Z * (mapTests (invTest Δ) U * mapTests (scaleTest Δ s) V)) ≤ C * absMean Z := by
  have hb0 : 0 < b := hs.trans (hsa.trans_le hab)
  obtain ⟨C₁, h1, hC₁⟩ := hmix n (a / s) ((one_lt_div hs).mpr hsa)
  obtain ⟨C₂, h2, hC₂⟩ := hmix n (1 / b) ((one_lt_div hb0).mpr hb)
  set U' := mapTests (invTest Δ) U with hU'
  set V' := mapTests (scaleTest Δ s) V with hV'
  have hU0 := point_absMean_nonneg U'
  have hV0 := point_absMean_nonneg V'
  refine ⟨C₂ * (C₁ * absMean V') * absMean U', by positivity, fun Z hZ => ?_⟩
  have hin : InRegion {x | ‖x‖ ≤ b} (V' * Z) :=
    ((hV.scale_ball hm hs).mono fun x hx =>
      (show ‖x‖ ≤ s from hx).trans (hsa.le.trans hab)).mul (hZ.mono fun x hx => hx.2)
  have h3 := hC₂ b (V' * Z) U' hb0 hin ((hU.inv_ball hm).mono fun x hx => by
    change 1 / b * b ≤ ‖x‖
    rw [one_div, inv_mul_cancel₀ hb0.ne']
    exact hx)
  have h4 := hC₁ s V' Z hs (hV.scale_ball hm hs) (hZ.mono fun x hx => by
    change a / s * s ≤ ‖x‖
    rw [div_mul_cancel₀ _ hs.ne']
    exact hx.1)
  calc absMean (Z * (U' * V')) = absMean (V' * Z * U') := by
        congr 1
        ring
    _ ≤ C₂ * absMean (V' * Z) * absMean U' := h3
    _ ≤ C₂ * (C₁ * absMean V' * absMean Z) * absMean U' := by gcongr
    _ = C₂ * (C₁ * absMean V') * absMean U' * absMean Z := by ring

/-- `T` has the matrix elements of the multiplication by the function `q` after the scaling by `s`. -/
def IsMeanOperator (Δ : ℝ) (Ψ : FieldPoly (Fin n) →ₗ[ℝ] 𝓗) (s : ℝ)
    (q : (Fin n → TemperedField) → ℝ) (T : 𝓗 →L[ℝ] 𝓗) : Prop :=
  ∀ U V, InRegion unitBall U → InRegion unitBall V → ⟪Ψ U, T (Ψ V)⟫_ℝ
    = ∫ ω, q ω * fieldEval (mapTests (invTest Δ) U * mapTests (scaleTest Δ s) V) ω
        ∂copiesLaw (Fin n)

/-- Limits in mean of polynomials of a shell have operators, the limits of the operators of the
polynomials. -/
theorem exists_meanOperator (hi : PolyIntegrable) (hmix : FieldMixing) (hsh : ShellOperators Δ)
    (hm : TestMaps Δ) (hR : IsRealization Δ n Ψ) {s a b : ℝ} (hs : 0 < s) (hsa : s < a)
    (hab : a ≤ b) (hb : b < 1) {q : (Fin n → TemperedField) → ℝ}
    (hq : Integrable q (copiesLaw (Fin n))) {p : ℕ → FieldPoly (Fin n)}
    (hp : ∀ k, InRegion (closedShell a b) (p k))
    (hlim : Tendsto (fun k => ∫ ω, |q ω - fieldEval (p k) ω| ∂copiesLaw (Fin n)) atTop (𝓝 0)) :
    ∃ T : 𝓗 →L[ℝ] 𝓗, Tendsto (fun k => shellOp Δ Ψ s (p k)) atTop (𝓝 T) ∧
      IsMeanOperator Δ Ψ s q T := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_shellOp_le hsh hm hR hs hsa hab hb
  have hint : ∀ P : FieldPoly (Fin n), Integrable (fieldEval P) (copiesLaw (Fin n)) :=
    point_integrable_fieldEval hi
  have hcau : CauchySeq fun k => shellOp Δ Ψ s (p k) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h0 : Tendsto (fun m : ℕ × ℕ => C * (∫ ω, |q ω - fieldEval (p m.1) ω| ∂copiesLaw (Fin n))
        + C * ∫ ω, |q ω - fieldEval (p m.2) ω| ∂copiesLaw (Fin n)) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      have h1 := ((hlim.comp tendsto_fst).const_mul C).add ((hlim.comp tendsto_snd).const_mul C)
        (x := atTop ×ˢ atTop)
      simpa only [mul_zero, add_zero, Function.comp_def] using h1
    refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) h0
    rw [dist_eq_norm, ← shellOp_sub hsh hm hR hs hsa hab hb (hp _) (hp _), ← mul_add]
    refine (hC _ ((hp _).sub (hp _))).trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
    have hd : ∀ j, Integrable (fun ω => |q ω - fieldEval (p j) ω|) (copiesLaw (Fin n)) := fun j =>
      (hq.sub (hint _)).abs
    rw [absMean_eq, ← integral_add (hd _) (hd _)]
    refine integral_mono (hint _).abs ((hd _).add (hd _)) fun ω => ?_
    change |fieldEval (p m.1 - p m.2) ω| ≤ |q ω - _| + |q ω - _|
    rw [point_fieldEval_sub, show fieldEval (p m.1) ω - fieldEval (p m.2) ω
      = (q ω - fieldEval (p m.2) ω) - (q ω - fieldEval (p m.1) ω) by ring, add_comm]
    exact abs_sub _ _
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨T, hT, fun U V hU hV => ?_⟩
  set G := mapTests (invTest Δ) U * mapTests (scaleTest Δ s) V with hG
  have h1 : Tendsto (fun k => ⟪Ψ U, shellOp Δ Ψ s (p k) (Ψ V)⟫_ℝ) atTop (𝓝 ⟪Ψ U, T (Ψ V)⟫_ℝ) :=
    tendsto_const_nhds.inner (((ContinuousLinearMap.apply ℝ 𝓗 (Ψ V)).continuous.tendsto T).comp hT)
  refine tendsto_nhds_unique h1 ?_
  obtain ⟨C', hC'0, hC'⟩ := exists_absMean_mul_le hmix hm hs hsa hab hb hU hV
  have h2 : ∀ k l, ∫ ω, |(fieldEval (p l) ω - fieldEval (p k) ω) * fieldEval G ω|
      ∂copiesLaw (Fin n) ≤ C' * ∫ ω, |fieldEval (p l) ω - fieldEval (p k) ω| ∂copiesLaw (Fin n) :=
    fun k l => by
      have h := hC' (p l - p k) ((hp l).sub (hp k))
      rw [absMean_mul, absMean_eq] at h
      simpa only [point_fieldEval_sub] using h
  have h3 : ∀ k, Integrable (fun ω => (q ω - fieldEval (p k) ω) * fieldEval G ω)
      (copiesLaw (Fin n)) ∧ ∫ ω, |(q ω - fieldEval (p k) ω) * fieldEval G ω| ∂copiesLaw (Fin n)
        ≤ C' * ∫ ω, |q ω - fieldEval (p k) ω| ∂copiesLaw (Fin n) := fun k => by
    by_cases hG0 : ∫ ω, |fieldEval G ω| ∂copiesLaw (Fin n) = 0
    · have hz : ∀ᵐ ω ∂copiesLaw (Fin n), fieldEval G ω = 0 := by
        have h := (integral_eq_zero_iff_of_nonneg (fun ω => abs_nonneg _) (hint G).abs).mp hG0
        filter_upwards [h] with ω hω
        exact abs_eq_zero.mp hω
      have hz' : (fun ω => (q ω - fieldEval (p k) ω) * fieldEval G ω) =ᵐ[copiesLaw (Fin n)] 0 := by
        filter_upwards [hz] with ω hω
        rw [hω, mul_zero]
        rfl
      refine ⟨(integrable_zero _ _ _).congr hz'.symm, ?_⟩
      rw [integral_congr_ae (g := 0) (by
        filter_upwards [hz'] with ω hω
        rw [hω, Pi.zero_apply, abs_zero])]
      simp only [Pi.zero_apply, integral_zero]
      exact mul_nonneg hC'0 (integral_nonneg fun _ => abs_nonneg _)
    · have hpos : 0 < ∫ ω, |fieldEval G ω| ∂copiesLaw (Fin n) :=
        (integral_nonneg fun _ => abs_nonneg _).lt_of_ne' hG0
      have h := integral_abs_mul_le_of_tendsto (μ := copiesLaw (Fin n))
        (f := fun ω => q ω - fieldEval (p k) ω) (g := fieldEval G)
        (f' := fun l ω => fieldEval (p l) ω - fieldEval (p k) ω) (g' := fun _ => fieldEval G)
        (C := C' / ∫ ω, |fieldEval G ω| ∂copiesLaw (Fin n)) (by positivity)
        (fun l => (hint _).sub (hint _)) (fun _ => hint _) (hq.sub (hint _)) (hint _)
        (tendsto_mean_sub_const hlim _)
        (by simp only [sub_self, abs_zero, integral_zero, tendsto_const_nhds_iff])
        (fun l => (hint ((p l - p k) * G)).congr (Eventually.of_forall fun ω => by
          rw [point_fieldEval_mul, point_fieldEval_sub]))
        (fun l => (h2 k l).trans (le_of_eq (by field_simp)))
      refine ⟨h.1, h.2.trans (le_of_eq (by field_simp))⟩
  have h4 : ∀ k, ⟪Ψ U, shellOp Δ Ψ s (p k) (Ψ V)⟫_ℝ
      = ∫ ω, fieldEval (p k) ω * fieldEval G ω ∂copiesLaw (Fin n) := fun k =>
    inner_shellOp hsh hm hR hs hsa hab hb (hp k) hU hV
  simp only [h4]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h5 : Tendsto (fun k => C' * ∫ ω, |q ω - fieldEval (p k) ω| ∂copiesLaw (Fin n)) atTop
      (𝓝 0) := by simpa only [mul_zero] using hlim.const_mul C'
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h5
  have hpG : Integrable (fun ω => fieldEval (p k) ω * fieldEval G ω) (copiesLaw (Fin n)) :=
    (hint (p k * G)).congr (Eventually.of_forall fun ω => point_fieldEval_mul _ _ _)
  have hqG : Integrable (fun ω => q ω * fieldEval G ω) (copiesLaw (Fin n)) :=
    ((h3 k).1.add hpG).congr (Eventually.of_forall fun ω => by
      change (q ω - _) * _ + _ * _ = _
      ring)
  rw [← integral_sub hpG hqG]
  refine (norm_integral_le_of_norm_le (h3 k).1.abs (Eventually.of_forall fun ω => ?_)).trans (h3 k).2
  rw [Real.norm_eq_abs, ← abs_neg]
  exact le_of_eq (congrArg abs (by ring))

end Realization

end IsingMag
