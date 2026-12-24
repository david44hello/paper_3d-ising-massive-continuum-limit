-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.Algebra
public import IsingMag.Radial.TestMaps
public import IsingMag.Radial.Growth

/-!
# Multiplication by a polynomial of a shell is a bounded operator

The bounds of the operators of the radial space come from mixing across successive shells and from the
growth of the powers of `T' T`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace

namespace IsingMag

variable {Δ : ℝ}

/-- Conjugating inversion by the same scaling on both sides gives inversion again. -/
private theorem shell_scaling_inversion_scaling {s : ℝ} (hs : 0 < s)
    {θ τ : OffTest → OffTest} (hθ : IsInversionMap Δ θ)
    (hτ : IsScalingMap Δ s τ) (f : OffTest) :
    τ (θ (τ f)) = θ f := by
  have hc : IsInversionMap Δ (fun g => τ (θ (τ g))) := by
    intro g x hx
    have hy : s⁻¹ • x ≠ 0 :=
      smul_ne_zero (inv_ne_zero hs.ne') hx
    have hnorm : ‖s⁻¹ • x‖ = s⁻¹ * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    have harg :
        s⁻¹ • ((‖s⁻¹ • x‖ ^ 2)⁻¹ • (s⁻¹ • x)) =
          (‖x‖ ^ 2)⁻¹ • x := by
      rw [hnorm, smul_smul, smul_smul]
      congr 1
      field_simp [hs.ne', norm_ne_zero_iff.mpr hx] <;> ring
    have hweight :
        s ^ (Δ - 3) *
            ((s⁻¹ * ‖x‖) ^ (2 * Δ - 6) * s ^ (Δ - 3)) =
          ‖x‖ ^ (2 * Δ - 6) := by
      have he : 2 * Δ - 6 = (Δ - 3) + (Δ - 3) := by ring
      have hcancel : s ^ (Δ - 3) * (s⁻¹) ^ (Δ - 3) = 1 := by
        rw [← Real.mul_rpow hs.le (inv_nonneg.mpr hs.le)]
        simp [hs.ne']
      rw [Real.mul_rpow (inv_nonneg.mpr hs.le) (norm_nonneg x),
        he, Real.rpow_add (inv_pos.mpr hs)]
      calc
        _ = (s ^ (Δ - 3) * (s⁻¹) ^ (Δ - 3)) ^ 2 *
            ‖x‖ ^ ((Δ - 3) + (Δ - 3)) := by ring
        _ = _ := by rw [hcancel]; ring
    rw [hτ (θ (τ g)) x, hθ (τ g) (s⁻¹ • x) hy, hτ g, harg, hnorm]
    calc
      _ = (s ^ (Δ - 3) *
            ((s⁻¹ * ‖x‖) ^ (2 * Δ - 6) * s ^ (Δ - 3))) *
            g.1 ((‖x‖ ^ 2)⁻¹ • x) := by ring
      _ = _ := by rw [hweight]
  exact congrFun (inversionMap_unique hc hθ) f

/-- The corresponding identity for formal polynomials. -/
private theorem shell_mapTests_conjugation {n : ℕ} {s : ℝ} (hs : 0 < s)
    {θ τ : OffTest → OffTest} (hθ : IsInversionMap Δ θ)
    (hτ : IsScalingMap Δ s τ) (p : FieldPoly (Fin n)) :
    mapTests τ (mapTests θ (mapTests τ p)) = mapTests θ p := by
  classical
  have hmaps :
      (fun v : Fin n × OffTest => (v.1, τ (θ (τ v.2)))) =
        (fun v : Fin n × OffTest => (v.1, θ v.2)) := by
    funext v
    exact congrArg (fun g : OffTest => (v.1, g))
      (shell_scaling_inversion_scaling hs hθ hτ v.2)
  simpa only [mapTests, MvPolynomial.rename_rename, Function.comp_def] using
    congrArg
      (fun φ : (Fin n × OffTest) → (Fin n × OffTest) =>
        (MvPolynomial.rename φ :
          FieldPoly (Fin n) →ₐ[ℝ] FieldPoly (Fin n)) p)
      hmaps

/-- A positive scaling of size at most one preserves support in the open unit ball. -/
private theorem shell_tsupport_scaled_unitBall {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    {τ : OffTest → OffTest} (hτ : IsScalingMap Δ s τ) (f : OffTest)
    (hf : tsupport (f.1 : Space → ℝ) ⊆ unitBall) :
    tsupport ((τ f).1 : Space → ℝ) ⊆ unitBall := by
  obtain ⟨a, b, ha, hab, hb, hsupport⟩ := exists_closedShell f hf
  have hb0 : 0 < b := ha.trans_le hab
  have hsb : s * b ≤ b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) hb0.le]
  intro x hx
  have hxb : ‖x‖ ≤ s * b :=
    (tsupport_scaled_subset hs hτ f hsupport hx).2
  change ‖x‖ < 1
  exact lt_of_le_of_lt hxb (lt_of_le_of_lt hsb hb)

/-- Enlarging a region preserves polynomial support. -/
private theorem shell_InRegion_mono {ι : Type} {U V : Set Space}
    (hUV : U ⊆ V) {p : FieldPoly ι} (hp : InRegion U p) :
    InRegion V p := by
  rw [InRegion, MvPolynomial.mem_supported] at hp ⊢
  intro v hv
  intro x hx
  exact hUV ((hp hv) hx)

/-- Polynomial support in a fixed region is closed under multiplication. -/
private theorem shell_InRegion_mul {ι : Type} {U : Set Space}
    {p q : FieldPoly ι} (hp : InRegion U p) (hq : InRegion U q) :
    InRegion U (p * q) := by
  exact (MvPolynomial.supported ℝ
    {v : ι × OffTest | tsupport (v.2.1 : Space → ℝ) ⊆ U}).mul_mem hp hq

/-- Transport support of each variable to transport support of the polynomial. -/
private theorem shell_InRegion_mapTests {ι : Type} {U V : Set Space}
    (ρ : OffTest → OffTest)
    (hρ : ∀ f : OffTest, tsupport (f.1 : Space → ℝ) ⊆ U →
      tsupport ((ρ f).1 : Space → ℝ) ⊆ V)
    {p : FieldPoly ι} (hp : InRegion U p) :
    InRegion V (mapTests ρ p) := by
  classical
  rw [InRegion, MvPolynomial.mem_supported] at hp ⊢
  intro v hv
  have hv' :
      v ∈ (MvPolynomial.rename
        (fun w : ι × OffTest => (w.1, ρ w.2)) p).vars := hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp
    (MvPolynomial.vars_rename
      (fun w : ι × OffTest => (w.1, ρ w.2)) p hv')
  exact hρ w.2 (hp hw)

/-- Compact support lying strictly outside a radius has a strictly larger lower radius. -/
private theorem shell_exists_strict_lower {s : ℝ} (f : OffTest)
    (hf : tsupport (f.1 : Space → ℝ) ⊆ {x | s < ‖x‖}) :
    ∃ a : ℝ, s < a ∧
      tsupport (f.1 : Space → ℝ) ⊆ {x | a ≤ ‖x‖} := by
  have hcompact : IsCompact (tsupport (f.1 : Space → ℝ)) := f.property.1
  by_cases hne : (tsupport (f.1 : Space → ℝ)).Nonempty
  · obtain ⟨x, hx, hmin⟩ := hcompact.exists_isMinOn hne
      (continuous_norm.continuousOn :
        ContinuousOn (fun y : Space => ‖y‖) (tsupport (f.1 : Space → ℝ)))
    refine ⟨‖x‖, hf hx, ?_⟩
    intro y hy
    exact hmin hy
  · refine ⟨s + 1, by linarith, ?_⟩
    intro x hx
    exact (hne ⟨x, hx⟩).elim

/-- Inversion followed by scaling sends a test of the open shell into the unit ball. -/
private theorem shell_tsupport_scaled_inverted_unitBall {s : ℝ} (hs : 0 < s)
    {θ τ : OffTest → OffTest} (hθ : IsInversionMap Δ θ)
    (hτ : IsScalingMap Δ s τ) (f : OffTest)
    (hf : tsupport (f.1 : Space → ℝ) ⊆ {x | s < ‖x‖ ∧ ‖x‖ < 1}) :
    tsupport ((τ (θ f)).1 : Space → ℝ) ⊆ unitBall := by
  obtain ⟨a, hsa, hasupport⟩ :=
    shell_exists_strict_lower f (fun x hx => (hf hx).1)
  have ha : 0 < a := hs.trans hsa
  have hfshell : tsupport (f.1 : Space → ℝ) ⊆ closedShell a 1 := by
    intro x hx
    exact ⟨hasupport hx, (hf hx).2.le⟩
  have hinverted :
      tsupport ((θ f).1 : Space → ℝ) ⊆ closedShell (1 : ℝ)⁻¹ a⁻¹ :=
    tsupport_inverted_subset hθ ha f hfshell
  have hscaled := tsupport_scaled_subset hs hτ (θ f) hinverted
  have hbound : s * a⁻¹ < 1 := by
    calc
      s * a⁻¹ < a * a⁻¹ :=
        mul_lt_mul_of_pos_right hsa (inv_pos.mpr ha)
      _ = 1 := by simp [ha.ne']
  intro x hx
  change ‖x‖ < 1
  exact lt_of_le_of_lt (hscaled hx).2 hbound

/-- The support obligations needed to apply the realization pairing on both sides. -/
private theorem shell_adjoint_regions {n : ℕ} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    {θ τ : OffTest → OffTest} (hθ : IsInversionMap Δ θ)
    (hτ : IsScalingMap Δ s τ) (Z U W : FieldPoly (Fin n))
    (hZ : InRegion {x | s < ‖x‖ ∧ ‖x‖ < 1} Z)
    (hU : InRegion unitBall U) (hW : InRegion unitBall W) :
    InRegion unitBall (Z * mapTests τ U) ∧
      InRegion unitBall (mapTests τ (mapTests θ Z) * mapTests τ W) := by
  have hZball : InRegion unitBall Z :=
    shell_InRegion_mono
      (U := {x : Space | s < ‖x‖ ∧ ‖x‖ < 1})
      (fun _ hx => hx.2) hZ
  have hscaledU : InRegion unitBall (mapTests τ U) :=
    shell_InRegion_mapTests τ
      (fun f hf => shell_tsupport_scaled_unitBall hs hs1 hτ f hf) hU
  have hscaledW : InRegion unitBall (mapTests τ W) :=
    shell_InRegion_mapTests τ
      (fun f hf => shell_tsupport_scaled_unitBall hs hs1 hτ f hf) hW
  have hcompositeZ : InRegion unitBall (mapTests (fun f => τ (θ f)) Z) :=
    shell_InRegion_mapTests (fun f => τ (θ f))
      (fun f hf => shell_tsupport_scaled_inverted_unitBall hs hθ hτ f hf) hZ
  have hscaledInvertedZ : InRegion unitBall (mapTests τ (mapTests θ Z)) := by
    simpa only [mapTests, MvPolynomial.rename_rename, Function.comp_def] using hcompositeZ
  exact ⟨shell_InRegion_mul hZball hscaledU,
    shell_InRegion_mul hscaledInvertedZ hscaledW⟩

/-- The radial adjoint: the inverted polynomial, scaled back by `s`, times the scaled vector. -/
theorem inner_shell_adjoint (hint : PolyIntegrable) (hinv : PolyInvariance Δ) {n : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) {θ τ : OffTest → OffTest} (hθ : IsInversionMap Δ θ)
    (hτ : IsScalingMap Δ s τ) {𝓗 : Type} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    (Ψ : FieldPoly (Fin n) →ₗ[ℝ] 𝓗) (hΨ : IsRealization Δ n Ψ) (Z U W : FieldPoly (Fin n))
    (hZ : InRegion {x | s < ‖x‖ ∧ ‖x‖ < 1} Z) (hU : InRegion unitBall U)
    (hW : InRegion unitBall W) :
    ⟪Ψ (Z * mapTests τ U), Ψ W⟫_ℝ = ⟪Ψ U, Ψ (mapTests τ (mapTests θ Z) * mapTests τ W)⟫_ℝ := by
  obtain ⟨hleft, hright⟩ :=
    shell_adjoint_regions hs hs1 hθ hτ Z U W hZ hU hW
  calc
    ⟪Ψ (Z * mapTests τ U), Ψ W⟫_ℝ =
        fieldMean (mapTests θ (Z * mapTests τ U) * W) :=
      hΨ.inner_eq θ hθ _ _ hleft hW
    _ = fieldMean (mapTests τ (mapTests θ (Z * mapTests τ U) * W)) :=
      ((hinv n τ (Or.inr (Or.inl ⟨s, hs, hτ⟩))
        (mapTests θ (Z * mapTests τ U) * W)).1).symm
    _ = fieldMean
        (mapTests θ U * (mapTests τ (mapTests θ Z) * mapTests τ W)) := by
      simp only [map_mul, shell_mapTests_conjugation hs hθ hτ]
      congr 1
      ring
    _ = ⟪Ψ U, Ψ (mapTests τ (mapTests θ Z) * mapTests τ W)⟫_ℝ :=
      (hΨ.inner_eq θ hθ _ _ hU hright).symm

/-- The adjoint identity specialized to scaling alone. -/
private theorem shell_scaling_symmetric (hint : PolyIntegrable) (hinv : PolyInvariance Δ)
    {n : ℕ} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    {τ : OffTest → OffTest} (hτ : IsScalingMap Δ s τ)
    {𝓗 : Type} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    (Ψ : FieldPoly (Fin n) →ₗ[ℝ] 𝓗) (hΨ : IsRealization Δ n Ψ)
    (U W : FieldPoly (Fin n)) (hU : InRegion unitBall U) (hW : InRegion unitBall W) :
    ⟪Ψ (mapTests τ U), Ψ W⟫_ℝ = ⟪Ψ U, Ψ (mapTests τ W)⟫_ℝ := by
  obtain ⟨θ, hθ, _⟩ := exists_inversionMap Δ
  have hone : InRegion {x | s < ‖x‖ ∧ ‖x‖ < 1} (1 : FieldPoly (Fin n)) := by
    exact (MvPolynomial.supported ℝ
      {v : Fin n × OffTest |
        tsupport (v.2.1 : Space → ℝ) ⊆ {x | s < ‖x‖ ∧ ‖x‖ < 1}}).one_mem
  simpa only [map_one, one_mul] using
    inner_shell_adjoint hint hinv hs hs1 hθ hτ Ψ hΨ 1 U W hone hU hW

/-- Evaluation respects multiplication. -/
private theorem shell_fieldEval_mul {ι : Type} (p q : FieldPoly ι)
    (ω : ι → TemperedField) :
    fieldEval (p * q) ω = fieldEval p ω * fieldEval q ω := by
  exact map_mul
    (MvPolynomial.eval (fun v : ι × OffTest => ω v.1 v.2.1)) p q

/-- The first-moment consequence of polynomial integrability. -/
private theorem shell_poly_integrable (hint : PolyIntegrable) {n : ℕ}
    (p : FieldPoly (Fin n)) :
    Integrable (fieldEval p) (copiesLaw (Fin n)) := by
  exact memLp_one_iff_integrable.mp ((hint n p).2 1 (by simp))

/-- The elementary mean-square bound, without a square-root estimate. -/
private theorem shell_fieldMean_mul_le (hint : PolyIntegrable) {n : ℕ}
    (p q : FieldPoly (Fin n)) :
    fieldMean (p * q) ≤ (fieldMean (p * p) + fieldMean (q * q)) / 2 := by
  have hp := shell_poly_integrable hint (p * p)
  have hq := shell_poly_integrable hint (q * q)
  have hpq := shell_poly_integrable hint (p * q)
  calc
    fieldMean (p * q) ≤
        ∫ ω, (fieldEval (p * p) ω + fieldEval (q * q) ω) / 2
          ∂copiesLaw (Fin n) := by
      apply integral_mono hpq ((hp.add hq).div_const 2)
      intro ω
      change fieldEval (p * q) ω ≤
        (fieldEval (p * p) ω + fieldEval (q * q) ω) / 2
      simp only [shell_fieldEval_mul]
      nlinarith [sq_nonneg (fieldEval p ω - fieldEval q ω)]
    _ = (fieldMean (p * p) + fieldMean (q * q)) / 2 := by
      rw [integral_div, integral_add hp hq]
      rfl

/-- Symmetry on a dense linear image passes to a continuous extension. -/
private theorem shell_symmetric_extension
    {𝒱 𝓗 : Type*} [AddCommGroup 𝒱] [Module ℝ 𝒱]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    (ψ : 𝒱 →ₗ[ℝ] 𝓗)
    (hdense : (LinearMap.range ψ).topologicalClosure = ⊤)
    (S : 𝒱 →ₗ[ℝ] 𝒱)
    (hsym : ∀ u w, ⟪ψ (S u), ψ w⟫_ℝ = ⟪ψ u, ψ (S w)⟫_ℝ)
    (T : 𝓗 →L[ℝ] 𝓗) (hT : ∀ u, T (ψ u) = ψ (S u)) :
    ∀ v w, ⟪T v, w⟫_ℝ = ⟪v, T w⟫_ℝ := by
  have hdr : DenseRange ψ := by
    intro x
    change x ∈ (LinearMap.range ψ).topologicalClosure
    rw [hdense]
    exact Submodule.mem_top
  intro v w
  refine hdr.induction_on (p := fun v => ⟪T v, w⟫_ℝ = ⟪v, T w⟫_ℝ) v ?_ ?_
  · exact isClosed_eq (T.continuous.inner continuous_const)
      (continuous_id.inner continuous_const)
  · intro u
    refine hdr.induction_on
      (p := fun w => ⟪T (ψ u), w⟫_ℝ = ⟪ψ u, T w⟫_ℝ) w ?_ ?_
    · exact isClosed_eq (continuous_const.inner continuous_id)
        (continuous_const.inner T.continuous)
    · intro z
      rw [hT u, hT z]
      exact hsym u z

theorem scaling_contraction (hint : PolyIntegrable) (hinv : PolyInvariance Δ) :
    ScalingContraction Δ := by
  classical
  intro n s hs hs1 𝓗 _ _ _ Ψ hΨ τ hτ
  obtain ⟨θ, hθ, _⟩ := exists_inversionMap Δ
  let V : Submodule ℝ (FieldPoly (Fin n)) :=
    (MvPolynomial.supported ℝ
      {v : Fin n × OffTest |
        tsupport (v.2.1 : Space → ℝ) ⊆ unitBall}).toSubmodule
  let ψ : V →ₗ[ℝ] 𝓗 := Ψ.domRestrict V
  have hpreserve (u : V) : InRegion unitBall (mapTests τ u.1) :=
    shell_InRegion_mapTests τ
      (fun f hf => shell_tsupport_scaled_unitBall hs hs1 hτ f hf) u.2
  let S : V →ₗ[ℝ] V :=
    { toFun := fun u => ⟨mapTests τ u.1, hpreserve u⟩
      map_add' := by
        intro u v
        apply Subtype.ext
        change mapTests τ (u.1 + v.1) = mapTests τ u.1 + mapTests τ v.1
        exact map_add (mapTests τ) u.1 v.1
      map_smul' := by
        intro c u
        apply Subtype.ext
        change mapTests τ (c • u.1) = c • mapTests τ u.1
        simp only [map_smul] }
  have hdense : (LinearMap.range ψ).topologicalClosure = ⊤ := by
    change (LinearMap.range (Ψ.domRestrict V)).topologicalClosure = ⊤
    rw [LinearMap.range_domRestrict]
    exact hΨ.dense
  have hadj : ∀ u w : V,
      ⟪ψ (S u), ψ w⟫_ℝ = ⟪ψ u, ψ (S w)⟫_ℝ := by
    intro u w
    exact shell_scaling_symmetric hint hinv hs hs1 hτ Ψ hΨ
      u.1 w.1 u.2 w.2
  have hstep (u : V) :
      fieldMean ((S u).1 * (S u).1) = fieldMean (u.1 * u.1) := by
    change fieldMean (mapTests τ u.1 * mapTests τ u.1) =
      fieldMean (u.1 * u.1)
    simpa only [map_mul] using
      (hinv n τ (Or.inr (Or.inl ⟨s, hs, hτ⟩)) (u.1 * u.1)).1
  have hiterate : ∀ (m : ℕ) (u : V),
      fieldMean ((((S ∘ₗ S) ^ m) u).1 * (((S ∘ₗ S) ^ m) u).1) =
        fieldMean (u.1 * u.1) := by
    intro m
    induction m with
    | zero =>
        intro u
        rfl
    | succ m ih =>
        intro u
        rw [pow_succ]
        change
          fieldMean
              ((((S ∘ₗ S) ^ m) (S (S u))).1 *
                (((S ∘ₗ S) ^ m) (S (S u))).1) =
            fieldMean (u.1 * u.1)
        exact (ih (S (S u))).trans ((hstep (S u)).trans (hstep u))
  have hgrowth (u : V) :
      ∃ C : ℝ, ∀ m : ℕ,
        ⟪ψ u, ψ (((S ∘ₗ S) ^ m) u)⟫_ℝ ≤ C * (1 : ℝ) ^ m := by
    refine ⟨fieldMean (u.1 * u.1), ?_⟩
    intro m
    let v : V := ((S ∘ₗ S) ^ m) u
    change ⟪Ψ u.1, Ψ v.1⟫_ℝ ≤ fieldMean (u.1 * u.1) * (1 : ℝ) ^ m
    rw [hΨ.inner_eq θ hθ u.1 v.1 u.2 v.2]
    have hcs := shell_fieldMean_mul_le hint (mapTests θ u.1) v.1
    have hθmean :
        fieldMean (mapTests θ u.1 * mapTests θ u.1) =
          fieldMean (u.1 * u.1) := by
      simpa only [map_mul] using
        (hinv n θ (Or.inl hθ) (u.1 * u.1)).1
    have hvmean : fieldMean (v.1 * v.1) = fieldMean (u.1 * u.1) :=
      hiterate m u
    rw [hθmean, hvmean] at hcs
    simp only [one_pow, mul_one]
    linarith
  have hbound (u : V) : ‖ψ (S u)‖ ≤ (1 : ℝ) * ‖ψ u‖ := by
    have hsq := norm_sq_le_of_growth ψ S S hadj (K := (1 : ℝ))
      (by norm_num) u (hgrowth u)
    have hsq' : ‖ψ (S u)‖ ^ 2 ≤ ‖ψ u‖ ^ 2 := by
      simpa only [one_mul] using hsq
    have hnorm : ‖ψ (S u)‖ ≤ ‖ψ u‖ :=
      (sq_le_sq₀ (norm_nonneg (ψ (S u))) (norm_nonneg (ψ u))).mp hsq'
    simpa only [one_mul] using hnorm
  obtain ⟨T, hT, hTψ⟩ :=
    exists_operator_of_bound ψ hdense S (K := (1 : ℝ)) (by norm_num) hbound
  refine ⟨T, hT, shell_symmetric_extension ψ hdense S hadj T hTψ, ?_⟩
  intro U hU
  exact hTψ ⟨U, hU⟩

/-- The absolute mean is nonnegative. -/
private theorem shell_absMean_nonneg {n : ℕ} (p : FieldPoly (Fin n)) :
    0 ≤ absMean p := by
  exact integral_nonneg (fun ω => abs_nonneg (fieldEval p ω))

/-- A mean is bounded above by the corresponding absolute mean. -/
private theorem shell_fieldMean_le_absMean (hint : PolyIntegrable) {n : ℕ}
    (p : FieldPoly (Fin n)) :
    fieldMean p ≤ absMean p := by
  have hp := shell_poly_integrable hint p
  exact integral_mono hp hp.abs (fun ω => le_abs_self (fieldEval p ω))

/-- Inversion sends a test of the unit ball outside the closed unit ball. -/
private theorem shell_tsupport_inverted_exterior
    {θ : OffTest → OffTest} (hθ : IsInversionMap Δ θ) (f : OffTest)
    (hf : tsupport (f.1 : Space → ℝ) ⊆ unitBall) :
    tsupport ((θ f).1 : Space → ℝ) ⊆ {x | (1 : ℝ) ≤ ‖x‖} := by
  obtain ⟨a, b, ha, hab, hb, hsupport⟩ := exists_closedShell f hf
  have hb0 : 0 < b := ha.trans_le hab
  have hone : (1 : ℝ) ≤ b⁻¹ := by
    have h : (1 : ℝ) < 1 / b := by
      apply (lt_div_iff₀ hb0).2
      nlinarith
    simpa only [one_div] using h.le
  intro x hx
  exact hone.trans (tsupport_inverted_subset hθ ha f hsupport hx).1

/-- The polynomial action before passing to a realization. -/
private noncomputable def shell_polynomial_operator {n : ℕ}
    (τ : OffTest → OffTest) (Z : FieldPoly (Fin n)) :
    FieldPoly (Fin n) →ₗ[ℝ] FieldPoly (Fin n) where
  toFun U := Z * mapTests τ U
  map_add' U W := by
    change Z * mapTests τ (U + W) =
      Z * mapTests τ U + Z * mapTests τ W
    rw [map_add, mul_add]
  map_smul' c U := by
    change Z * mapTests τ (c • U) = c • (Z * mapTests τ U)
    rw [map_smul]
    simp only [Algebra.smul_def]
    ring

/-- Restrict an invariant linear map to a submodule. -/
private def shell_restrict_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (P : E →ₗ[ℝ] E)
    (hP : ∀ u, u ∈ V → P u ∈ V) : V →ₗ[ℝ] V where
  toFun u := ⟨P u.1, hP u.1 u.2⟩
  map_add' u v := by
    apply Subtype.ext
    exact map_add P u.1 v.1
  map_smul' c u := by
    apply Subtype.ext
    exact map_smul P c u.1

/--
The remaining separated-shell estimate, stated entirely for polynomials.

For a positive power there are `2 * m` shell factors between `G` and the final
scaled copy of `U`. The two inequalities involving `κ` separate the outermost
factor from `G` and the innermost factor from that copy of `U`.
-/
private theorem shell_alternating_absMean_bound (hinv : PolyInvariance Δ)
    {n : ℕ} {s a b κ C : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (ha : s < a) (hab : a ≤ b)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hκ : 1 < κ) (houter : κ * b ≤ 1) (hinner : κ * s ≤ a)
    (hC : 0 < C)
    (hmix : ∀ (r : ℝ) (F G : FieldPoly (Fin n)), 0 < r →
      InRegion {x | ‖x‖ ≤ r} F → InRegion {x | κ * r ≤ ‖x‖} G →
        absMean (F * G) ≤ C * absMean F * absMean G)
    {τ : OffTest → OffTest} (hτ : IsScalingMap Δ s τ)
    (Z Z' U G : FieldPoly (Fin n))
    (hZ : InRegion (closedShell a b) Z)
    (hZ' : InRegion (closedShell a b) Z')
    (hU : InRegion unitBall U)
    (hG : InRegion {x | (1 : ℝ) ≤ ‖x‖} G)
    (habs : absMean Z' = absMean Z)
    (m : ℕ) (hm : 0 < m) :
    absMean
        (G * (((shell_polynomial_operator τ Z' ∘ₗ
          shell_polynomial_operator τ Z) ^ m) U)) ≤
      (C * absMean G * absMean U) * ((C * absMean Z) ^ 2) ^ m := by
  classical
  have hZ0 : 0 ≤ absMean Z := shell_absMean_nonneg Z
  have hsb : s ≤ b := ha.le.trans hab
  have hball : ∀ W : FieldPoly (Fin n), InRegion unitBall W →
      InRegion {x | ‖x‖ ≤ s} (mapTests τ W) := by
    intro W hW
    refine shell_InRegion_mapTests τ (fun f hf => ?_) hW
    obtain ⟨a', b', _, _, hb', hsup⟩ := exists_closedShell f hf
    intro x hx
    have h := (tsupport_scaled_subset hs hτ f hsup hx).2
    change ‖x‖ ≤ s
    nlinarith
  have step : ∀ Y W : FieldPoly (Fin n), InRegion (closedShell a b) Y → InRegion unitBall W →
      InRegion {x | ‖x‖ ≤ b} (Y * mapTests τ W) ∧
        absMean (Y * mapTests τ W) ≤ C * absMean Y * absMean W := by
    intro Y W hY hW
    refine ⟨shell_InRegion_mul (shell_InRegion_mono (fun x hx => hx.2) hY)
      (shell_InRegion_mono (fun x hx => le_trans hx hsb) (hball W hW)), ?_⟩
    have h := hmix s (mapTests τ W) Y hs (hball W hW)
      (shell_InRegion_mono (fun x hx => hinner.trans hx.1) hY)
    rw [(hinv n τ (Or.inr (Or.inl ⟨s, hs, hτ⟩)) W).2] at h
    rw [mul_comm Y]
    linarith [mul_right_comm C (absMean W) (absMean Y)]
  have hbu : {x : Space | ‖x‖ ≤ b} ⊆ unitBall := fun x hx => lt_of_le_of_lt hx hb1
  set A := shell_polynomial_operator τ Z' ∘ₗ shell_polynomial_operator τ Z with hA
  have two : ∀ W : FieldPoly (Fin n), InRegion unitBall W →
      InRegion {x | ‖x‖ ≤ b} (A W) ∧ absMean (A W) ≤ (C * absMean Z) ^ 2 * absMean W := by
    intro W hW
    obtain ⟨h1, h2⟩ := step Z W hZ hW
    obtain ⟨h3, h4⟩ := step Z' _ hZ' (shell_InRegion_mono hbu h1)
    refine ⟨h3, h4.trans ?_⟩
    rw [habs]
    calc C * absMean Z * absMean (Z * mapTests τ W)
        ≤ C * absMean Z * (C * absMean Z * absMean W) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hC.le hZ0)
      _ = (C * absMean Z) ^ 2 * absMean W := by ring
  have iter : ∀ j : ℕ, InRegion unitBall ((A ^ j) U) ∧
      absMean ((A ^ j) U) ≤ ((C * absMean Z) ^ 2) ^ j * absMean U := by
    intro j
    induction j with
    | zero => exact ⟨hU, by simp⟩
    | succ j ih =>
      rw [pow_succ' A j, Module.End.mul_apply]
      obtain ⟨h1, h2⟩ := two _ ih.1
      refine ⟨shell_InRegion_mono hbu h1, h2.trans ?_⟩
      calc (C * absMean Z) ^ 2 * absMean ((A ^ j) U)
          ≤ (C * absMean Z) ^ 2 * (((C * absMean Z) ^ 2) ^ j * absMean U) :=
            mul_le_mul_of_nonneg_left ih.2 (sq_nonneg _)
        _ = ((C * absMean Z) ^ 2) ^ (j + 1) * absMean U := by ring
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hreg : InRegion {x | ‖x‖ ≤ b} ((A ^ (m' + 1)) U) := by
    rw [pow_succ' A m', Module.End.mul_apply]
    exact (two _ (iter m').1).1
  have h := hmix b _ G hb0 hreg (shell_InRegion_mono (fun x hx => houter.trans hx) hG)
  rw [mul_comm G]
  calc absMean ((A ^ (m' + 1)) U * G)
      ≤ C * absMean ((A ^ (m' + 1)) U) * absMean G := h
    _ ≤ C * (((C * absMean Z) ^ 2) ^ (m' + 1) * absMean U) * absMean G :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (iter _).2 hC.le)
          (shell_absMean_nonneg G)
    _ = C * absMean G * absMean U * ((C * absMean Z) ^ 2) ^ (m' + 1) := by ring

theorem shell_operators (hint : PolyIntegrable) (hinv : PolyInvariance Δ) (hmix : FieldMixing) :
    ShellOperators Δ := by
  classical
  intro n s a b hs hsa hab hb
  have ha : 0 < a := hs.trans hsa
  have hb0 : 0 < b := ha.trans_le hab
  have hs1 : s ≤ 1 :=
    (lt_trans (lt_of_lt_of_le hsa hab) hb).le
  let lo : ℝ := min a (s / b)
  let hi : ℝ := max b (s / a)
  have hlo : s < lo := by
    change s < min a (s / b)
    refine lt_min hsa ?_
    apply (lt_div_iff₀ hb0).2
    nlinarith [mul_pos hs (sub_pos.mpr hb)]
  have hhi0 : 0 < hi := by
    exact hb0.trans_le (le_max_left b (s / a))
  have hhi1 : hi < 1 := by
    change max b (s / a) < 1
    refine max_lt hb ?_
    apply (div_lt_iff₀ ha).2
    nlinarith
  have hlo_left : lo ≤ a := min_le_left _ _
  have hlo_right : lo ≤ s * b⁻¹ := by
    change min a (s / b) ≤ s * b⁻¹
    calc
      min a (s / b) ≤ s / b := min_le_right _ _
      _ = s * b⁻¹ := div_eq_mul_inv _ _
  have hhi_left : b ≤ hi := le_max_left _ _
  have hhi_right : s * a⁻¹ ≤ hi := by
    change s * a⁻¹ ≤ max b (s / a)
    calc
      s * a⁻¹ = s / a := (div_eq_mul_inv _ _).symm
      _ ≤ max b (s / a) := le_max_right _ _
  let κ : ℝ := min (1 / hi) (lo / s)
  have hκ : 1 < κ := by
    change (1 : ℝ) < min (1 / hi) (lo / s)
    refine lt_min ?_ ?_
    · apply (lt_div_iff₀ hhi0).2
      nlinarith
    · apply (lt_div_iff₀ hs).2
      nlinarith
  have houter : κ * hi ≤ 1 := by
    apply (le_div_iff₀ hhi0).mp
    exact min_le_left _ _
  have hinner : κ * s ≤ lo := by
    apply (le_div_iff₀ hs).mp
    exact min_le_right _ _
  obtain ⟨C, hC, hmixC⟩ := hmix n κ hκ
  refine ⟨C, hC, ?_⟩
  intro 𝓗 _ _ _ Ψ hΨ τ hτ Z hZ
  obtain ⟨θ, hθ, _⟩ := exists_inversionMap Δ
  let Z' : FieldPoly (Fin n) := mapTests τ (mapTests θ Z)
  have hZlohi : InRegion (closedShell lo hi) Z := by
    exact shell_InRegion_mono
      (U := closedShell a b) (V := closedShell lo hi)
      (fun _ hx => ⟨hlo_left.trans hx.1, hx.2.trans hhi_left⟩) hZ
  have hZinv : InRegion (closedShell b⁻¹ a⁻¹) (mapTests θ Z) := by
    exact shell_InRegion_mapTests
      (U := closedShell a b) (V := closedShell b⁻¹ a⁻¹) θ
      (fun f hf => tsupport_inverted_subset hθ ha f hf) hZ
  have hZ'shell : InRegion (closedShell (s * b⁻¹) (s * a⁻¹)) Z' := by
    exact shell_InRegion_mapTests
      (U := closedShell b⁻¹ a⁻¹)
      (V := closedShell (s * b⁻¹) (s * a⁻¹)) τ
      (fun f hf => tsupport_scaled_subset hs hτ f hf) hZinv
  have hZ'lohi : InRegion (closedShell lo hi) Z' := by
    exact shell_InRegion_mono
      (U := closedShell (s * b⁻¹) (s * a⁻¹)) (V := closedShell lo hi)
      (fun _ hx => ⟨hlo_right.trans hx.1, hx.2.trans hhi_right⟩) hZ'shell
  have hZball : InRegion unitBall Z := by
    exact shell_InRegion_mono
      (U := closedShell lo hi) (V := unitBall)
      (fun _ hx => lt_of_le_of_lt hx.2 hhi1) hZlohi
  have hZ'ball : InRegion unitBall Z' := by
    exact shell_InRegion_mono
      (U := closedShell lo hi) (V := unitBall)
      (fun _ hx => lt_of_le_of_lt hx.2 hhi1) hZ'lohi
  have hZopen : InRegion {x | s < ‖x‖ ∧ ‖x‖ < 1} Z := by
    exact shell_InRegion_mono
      (U := closedShell a b)
      (V := {x : Space | s < ‖x‖ ∧ ‖x‖ < 1})
      (fun _ hx => ⟨lt_of_lt_of_le hsa hx.1, lt_of_le_of_lt hx.2 hb⟩) hZ
  have habs : absMean Z' = absMean Z := by
    calc
      absMean Z' = absMean (mapTests θ Z) :=
        (hinv n τ (Or.inr (Or.inl ⟨s, hs, hτ⟩)) (mapTests θ Z)).2
      _ = absMean Z := (hinv n θ (Or.inl hθ) Z).2
  let V : Submodule ℝ (FieldPoly (Fin n)) :=
    (MvPolynomial.supported ℝ
      {v : Fin n × OffTest |
        tsupport (v.2.1 : Space → ℝ) ⊆ unitBall}).toSubmodule
  let ψ : V →ₗ[ℝ] 𝓗 := Ψ.domRestrict V
  let P : FieldPoly (Fin n) →ₗ[ℝ] FieldPoly (Fin n) :=
    shell_polynomial_operator τ Z
  let Q : FieldPoly (Fin n) →ₗ[ℝ] FieldPoly (Fin n) :=
    shell_polynomial_operator τ Z'
  have hP (u : FieldPoly (Fin n)) (hu : u ∈ V) : P u ∈ V := by
    change InRegion unitBall (Z * mapTests τ u)
    exact shell_InRegion_mul hZball
      (shell_InRegion_mapTests τ
        (fun f hf => shell_tsupport_scaled_unitBall hs hs1 hτ f hf) hu)
  have hQ (u : FieldPoly (Fin n)) (hu : u ∈ V) : Q u ∈ V := by
    change InRegion unitBall (Z' * mapTests τ u)
    exact shell_InRegion_mul hZ'ball
      (shell_InRegion_mapTests τ
        (fun f hf => shell_tsupport_scaled_unitBall hs hs1 hτ f hf) hu)
  let S : V →ₗ[ℝ] V := shell_restrict_linear V P hP
  let S' : V →ₗ[ℝ] V := shell_restrict_linear V Q hQ
  have hdense : (LinearMap.range ψ).topologicalClosure = ⊤ := by
    change (LinearMap.range (Ψ.domRestrict V)).topologicalClosure = ⊤
    rw [LinearMap.range_domRestrict]
    exact hΨ.dense
  have hadj : ∀ u w : V,
      ⟪ψ (S u), ψ w⟫_ℝ = ⟪ψ u, ψ (S' w)⟫_ℝ := by
    intro u w
    exact inner_shell_adjoint hint hinv hs hs1 hθ hτ Ψ hΨ
      Z u.1 w.1 hZopen u.2 w.2
  have hiterate : ∀ (m : ℕ) (u : V),
      (((S' ∘ₗ S) ^ m) u).1 = ((Q ∘ₗ P) ^ m) u.1 := by
    intro m
    induction m with
    | zero =>
        intro u
        rfl
    | succ m ih =>
        intro u
        rw [pow_succ, pow_succ]
        change
          (((S' ∘ₗ S) ^ m) (S' (S u))).1 =
            ((Q ∘ₗ P) ^ m) (Q (P u.1))
        exact ih (S' (S u))
  have hgrowth (u : V) :
      ∃ D : ℝ, ∀ m : ℕ,
        ⟪ψ u, ψ (((S' ∘ₗ S) ^ m) u)⟫_ℝ ≤
          D * ((C * absMean Z) ^ 2) ^ m := by
    have hG : InRegion {x | (1 : ℝ) ≤ ‖x‖} (mapTests θ u.1) := by
      exact shell_InRegion_mapTests
        (U := unitBall) (V := {x : Space | (1 : ℝ) ≤ ‖x‖}) θ
        (fun f hf => shell_tsupport_inverted_exterior hθ f hf) u.2
    let D : ℝ :=
      max (fieldMean (mapTests θ u.1 * u.1))
        (C * absMean (mapTests θ u.1) * absMean u.1)
    refine ⟨D, ?_⟩
    intro m
    change
      ⟪Ψ u.1, Ψ ((((S' ∘ₗ S) ^ m) u).1)⟫_ℝ ≤
        D * ((C * absMean Z) ^ 2) ^ m
    rw [hΨ.inner_eq θ hθ _ _ u.2 (((S' ∘ₗ S) ^ m) u).2,
      hiterate m u]
    cases m with
    | zero =>
        change fieldMean (mapTests θ u.1 * u.1) ≤ D * 1
        rw [mul_one]
        change fieldMean (mapTests θ u.1 * u.1) ≤
          max (fieldMean (mapTests θ u.1 * u.1))
            (C * absMean (mapTests θ u.1) * absMean u.1)
        exact le_max_left _ _
    | succ m =>
        have hproduct :=
          shell_alternating_absMean_bound hinv hs hs1 hlo
            (hlo_left.trans (hab.trans hhi_left)) hhi0 hhi1
            hκ houter hinner hC hmixC hτ
            Z Z' u.1 (mapTests θ u.1)
            hZlohi hZ'lohi u.2 hG habs (m + 1) (by omega)
        calc
          fieldMean (mapTests θ u.1 * (((Q ∘ₗ P) ^ (m + 1)) u.1)) ≤
              absMean (mapTests θ u.1 * (((Q ∘ₗ P) ^ (m + 1)) u.1)) :=
            shell_fieldMean_le_absMean hint _
          _ ≤ (C * absMean (mapTests θ u.1) * absMean u.1) *
                ((C * absMean Z) ^ 2) ^ (m + 1) := hproduct
          _ ≤ D * ((C * absMean Z) ^ 2) ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (pow_nonneg (sq_nonneg (C * absMean Z)) _)
  have hK : 0 ≤ C * absMean Z :=
    mul_nonneg hC.le (shell_absMean_nonneg Z)
  have hbound (u : V) :
      ‖ψ (S u)‖ ≤ (C * absMean Z) * ‖ψ u‖ := by
    have hsq :=
      norm_sq_le_of_growth ψ S S' hadj
        (K := (C * absMean Z) ^ 2) (sq_nonneg _) u (hgrowth u)
    have hsq' :
        ‖ψ (S u)‖ ^ 2 ≤ ((C * absMean Z) * ‖ψ u‖) ^ 2 := by
      simpa only [mul_pow] using hsq
    exact
      (sq_le_sq₀ (norm_nonneg (ψ (S u)))
        (mul_nonneg hK (norm_nonneg (ψ u)))).mp hsq'
  obtain ⟨T, hT, hTψ⟩ :=
    exists_operator_of_bound ψ hdense S
      (K := C * absMean Z) hK hbound
  refine ⟨T, hT, ?_⟩
  intro U hU
  exact hTψ ⟨U, hU⟩

end IsingMag
