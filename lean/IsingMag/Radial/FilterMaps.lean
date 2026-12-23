-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.FilterLaw
public import IsingMag.Radial.Growth
public import IsingMag.Radial.TestMaps

/-!
# Chosen test maps, regions and symmetries of the realization

The inversion, the scalings and the rotations of tests as functions, the regions of the transported
polynomials, and the isometries of a realization that belong to symmetries of the copies.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace

namespace IsingMag

namespace OverlapFilter

variable {Δ : ℝ} {ι : Type}

/-! ### The maps -/

theorem offTest_zero (f : OffTest) : f.1 (0 : Space) = 0 :=
  image_eq_zero_of_notMem_tsupport f.2.2

theorem offTest_ext {f g : OffTest} (h : ∀ x : Space, x ≠ 0 → f.1 x = g.1 x) : f = g := by
  refine Subtype.ext (SchwartzMap.ext fun x => ?_)
  by_cases hx : x = 0
  · rw [hx, offTest_zero, offTest_zero]
  · exact h x hx

/-- The inversion of tests. -/
noncomputable def invMap (Δ : ℝ) : OffTest → OffTest := Classical.choose (exists_inversionMap Δ)

theorem invMap_spec (Δ : ℝ) : IsInversionMap Δ (invMap Δ) :=
  (Classical.choose_spec (exists_inversionMap Δ)).1

theorem invMap_invMap (f : OffTest) : invMap Δ (invMap Δ f) = f :=
  (Classical.choose_spec (exists_inversionMap Δ)).2 f

open Classical in
/-- The scaling of tests by `s`, the identity for `s ≤ 0`. -/
noncomputable def scaleMap (Δ s : ℝ) : OffTest → OffTest :=
  if hs : 0 < s then Classical.choose (exists_scalingMap Δ hs) else id

theorem scaleMap_spec (Δ : ℝ) {s : ℝ} (hs : 0 < s) : IsScalingMap Δ s (scaleMap Δ s) := by
  unfold scaleMap
  rw [dif_pos hs]
  exact Classical.choose_spec (exists_scalingMap Δ hs)

/-- The rotation of tests. -/
noncomputable def rotMap (g : Space ≃ₗᵢ[ℝ] Space) : OffTest → OffTest :=
  Classical.choose (exists_rotationMap g)

theorem rotMap_spec (g : Space ≃ₗᵢ[ℝ] Space) : IsRotationMap g (rotMap g) :=
  Classical.choose_spec (exists_rotationMap g)

theorem eq_scaleMap {s : ℝ} (hs : 0 < s) {θ : OffTest → OffTest} (h : IsScalingMap Δ s θ) :
    θ = scaleMap Δ s := by
  funext f
  exact offTest_ext fun x _ => (h f x).trans (scaleMap_spec Δ hs f x).symm

theorem invMap_neg (f : OffTest) : invMap Δ (negTest f) = negTest (invMap Δ f) :=
  offTest_ext fun x hx => by
    rw [invMap_spec Δ (negTest f) x hx, negTest_apply, negTest_apply, SchwartzMap.neg_apply,
      SchwartzMap.neg_apply, invMap_spec Δ f x hx, mul_neg]

theorem scaleMap_neg {s : ℝ} (hs : 0 < s) (f : OffTest) :
    scaleMap Δ s (negTest f) = negTest (scaleMap Δ s f) :=
  offTest_ext fun x _ => by
    rw [scaleMap_spec Δ hs (negTest f) x, negTest_apply, negTest_apply, SchwartzMap.neg_apply,
      SchwartzMap.neg_apply, scaleMap_spec Δ hs f x, mul_neg]

theorem invMap_rot (g : Space ≃ₗᵢ[ℝ] Space) (f : OffTest) :
    invMap Δ (rotMap g f) = rotMap g (invMap Δ f) :=
  offTest_ext fun x hx => by
    have hgx : g x ≠ 0 := fun h => hx (by simpa using h)
    rw [invMap_spec Δ (rotMap g f) x hx, rotMap_spec g f, rotMap_spec g (invMap Δ f) x,
      invMap_spec Δ f (g x) hgx, g.norm_map, map_smul]

theorem scaleMap_rot {s : ℝ} (hs : 0 < s) (g : Space ≃ₗᵢ[ℝ] Space) (f : OffTest) :
    scaleMap Δ s (rotMap g f) = rotMap g (scaleMap Δ s f) :=
  offTest_ext fun x _ => by
    rw [scaleMap_spec Δ hs (rotMap g f) x, rotMap_spec g f, rotMap_spec g (scaleMap Δ s f) x,
      scaleMap_spec Δ hs f (g x), map_smul]

theorem scaleMap_mul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (f : OffTest) :
    scaleMap Δ s (scaleMap Δ t f) = scaleMap Δ (s * t) f :=
  offTest_ext fun x _ => by
    rw [scaleMap_spec Δ hs _ x, scaleMap_spec Δ ht f, scaleMap_spec Δ (mul_pos hs ht) f x,
      Real.mul_rpow hs.le ht.le, smul_smul, mul_inv, mul_comm t⁻¹ s⁻¹]
    ring

/-- Conjugating the inversion by the same scaling on both sides gives the inversion again. -/
theorem scale_inv_scale {s : ℝ} (hs : 0 < s) (f : OffTest) :
    scaleMap Δ s (invMap Δ (scaleMap Δ s f)) = invMap Δ f :=
  offTest_ext fun x hx => by
    have hy : s⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero hs.ne') hx
    have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hnorm : ‖s⁻¹ • x‖ = s⁻¹ * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    have harg : s⁻¹ • ((‖s⁻¹ • x‖ ^ 2)⁻¹ • (s⁻¹ • x)) = (‖x‖ ^ 2)⁻¹ • x := by
      rw [hnorm, smul_smul, smul_smul]
      congr 1
      field_simp
    have hweight : s ^ (Δ - 3) * ((s⁻¹ * ‖x‖) ^ (2 * Δ - 6) * s ^ (Δ - 3)) = ‖x‖ ^ (2 * Δ - 6) := by
      rw [Real.mul_rpow (inv_pos.mpr hs).le hx'.le, Real.inv_rpow hs.le,
        show 2 * Δ - 6 = (Δ - 3) + (Δ - 3) by ring, Real.rpow_add hs, Real.rpow_add hx']
      have h1 : s ^ (Δ - 3) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
      field_simp
    rw [scaleMap_spec Δ hs _ x, invMap_spec Δ _ _ hy, scaleMap_spec Δ hs f, harg, hnorm,
      invMap_spec Δ f x hx, ← hweight]
    ring

theorem rotMap_trans (g h : Space ≃ₗᵢ[ℝ] Space) (f : OffTest) :
    rotMap g (rotMap h f) = rotMap (g.trans h) f :=
  offTest_ext fun x _ => by
    rw [rotMap_spec g _ x, rotMap_spec h f, rotMap_spec (g.trans h) f x]
    rfl

theorem rotMap_refl (f : OffTest) : rotMap (LinearIsometryEquiv.refl ℝ Space) f = f :=
  offTest_ext fun x _ => by rw [rotMap_spec _ f x]; rfl

theorem invMap_nonneg {f : OffTest} (hf : ∀ x, 0 ≤ f.1 x) (x : Space) : 0 ≤ (invMap Δ f).1 x := by
  by_cases hx : x = 0
  · rw [hx, offTest_zero]
  · rw [invMap_spec Δ f x hx]
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (hf _)

theorem scaleMap_nonneg {s : ℝ} (hs : 0 < s) {f : OffTest} (hf : ∀ x, 0 ≤ f.1 x) (x : Space) :
    0 ≤ (scaleMap Δ s f).1 x := by
  rw [scaleMap_spec Δ hs f x]
  exact mul_nonneg (Real.rpow_nonneg hs.le _) (hf _)

/-! ### Regions -/

theorem region_mono {U V : Set Space} (hUV : U ⊆ V) {p : FieldPoly ι} (hp : InRegion U p) :
    InRegion V p := by
  rw [InRegion, MvPolynomial.mem_supported] at hp ⊢
  exact fun v hv => (hp hv).trans hUV

theorem region_mul {U : Set Space} {p q : FieldPoly ι} (hp : InRegion U p) (hq : InRegion U q) :
    InRegion U (p * q) := Subalgebra.mul_mem _ hp hq

theorem region_sub {U : Set Space} {p q : FieldPoly ι} (hp : InRegion U p) (hq : InRegion U q) :
    InRegion U (p - q) := Subalgebra.sub_mem _ hp hq

theorem region_C {U : Set Space} (c : ℝ) : InRegion U (MvPolynomial.C c : FieldPoly ι) :=
  Subalgebra.algebraMap_mem _ c

theorem region_one {U : Set Space} : InRegion U (1 : FieldPoly ι) := Subalgebra.one_mem _

theorem region_prod {U : Set Space} {κ : Type*} {s : Finset κ} {p : κ → FieldPoly ι}
    (h : ∀ i ∈ s, InRegion U (p i)) : InRegion U (∏ i ∈ s, p i) := Subalgebra.prod_mem _ h

theorem region_sum {U : Set Space} {κ : Type*} {s : Finset κ} {p : κ → FieldPoly ι}
    (h : ∀ i ∈ s, InRegion U (p i)) : InRegion U (∑ i ∈ s, p i) := Subalgebra.sum_mem _ h

theorem region_X {U : Set Space} {x : ι × OffTest} (h : tsupport (x.2.1 : Space → ℝ) ⊆ U) :
    InRegion U (MvPolynomial.X x : FieldPoly ι) := by
  classical
  rw [InRegion, MvPolynomial.mem_supported, MvPolynomial.vars_X]
  intro y hy
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hy
  rw [hy]
  exact h

theorem region_rename {κ : Type} {U V : Set Space} (ρ : ι × OffTest → κ × OffTest)
    (hρ : ∀ x : ι × OffTest, tsupport (x.2.1 : Space → ℝ) ⊆ U →
      tsupport ((ρ x).2.1 : Space → ℝ) ⊆ V)
    {p : FieldPoly ι} (hp : InRegion U p) : InRegion V (MvPolynomial.rename ρ p : FieldPoly κ) := by
  classical
  rw [InRegion, MvPolynomial.mem_supported] at hp ⊢
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename ρ p hv)
  exact hρ w (hp hw)

theorem region_twist {U V : Set Space} (σ : ι → ι) (θ : ι → OffTest → OffTest)
    (hθ : ∀ i f, tsupport (f.1 : Space → ℝ) ⊆ U → tsupport ((θ i f).1 : Space → ℝ) ⊆ V)
    {p : FieldPoly ι} (hp : InRegion U p) : InRegion V (twist σ θ p) :=
  region_rename _ (fun x hx => hθ x.1 x.2 hx) hp

theorem region_mapTests {U V : Set Space} (θ : OffTest → OffTest)
    (hθ : ∀ f : OffTest, tsupport (f.1 : Space → ℝ) ⊆ U → tsupport ((θ f).1 : Space → ℝ) ⊆ V)
    {p : FieldPoly ι} (hp : InRegion U p) : InRegion V (mapTests θ p) :=
  region_rename _ (fun x hx => hθ x.2 hx) hp

/-- The closed ball of radius `b` about the origin. -/
def innerRegion (b : ℝ) : Set Space := {x | ‖x‖ ≤ b}

/-- The points of norm at least `b`. -/
def outerRegion (b : ℝ) : Set Space := {x | b ≤ ‖x‖}

theorem offTest_lower (f : OffTest) :
    ∃ a : ℝ, 0 < a ∧ tsupport (f.1 : Space → ℝ) ⊆ outerRegion a := by
  by_cases hne : (tsupport (f.1 : Space → ℝ)).Nonempty
  · obtain ⟨x, hx, hmin⟩ := IsCompact.exists_isMinOn (show IsCompact (tsupport (f.1 : Space → ℝ))
      from f.2.1) hne continuous_norm.continuousOn
    exact ⟨‖x‖, norm_pos_iff.mpr fun h => f.2.2 (h ▸ hx), fun y hy => hmin hy⟩
  · exact ⟨1, one_pos, fun x hx => (hne ⟨x, hx⟩).elim⟩

theorem offTest_upper (f : OffTest) (hf : tsupport (f.1 : Space → ℝ) ⊆ unitBall) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ tsupport (f.1 : Space → ℝ) ⊆ innerRegion b := by
  obtain ⟨a, b, ha, hab, hb, h⟩ := exists_closedShell f hf
  exact ⟨b, ha.trans_le hab, hb, fun x hx => (h hx).2⟩

theorem inv_region {b : ℝ} {p : FieldPoly ι} (hp : InRegion (innerRegion b) p) :
    InRegion (outerRegion b⁻¹) (mapTests (invMap Δ) p) := by
  refine region_mapTests _ (fun f hf => ?_) hp
  obtain ⟨a, ha, hfa⟩ := offTest_lower f
  exact fun x hx => (tsupport_inverted_subset (invMap_spec Δ) ha f
    (fun y hy => ⟨hfa hy, hf hy⟩) hx).1

theorem scale_region {s b : ℝ} (hs : 0 < s) {p : FieldPoly ι} (hp : InRegion (innerRegion b) p) :
    InRegion (innerRegion (s * b)) (mapTests (scaleMap Δ s) p) :=
  region_mapTests _ (fun f hf x hx => (tsupport_scaled_subset hs (scaleMap_spec Δ hs) (a := 0) f
    (fun _ hy => ⟨norm_nonneg _, hf hy⟩) hx).2) hp

theorem scale_shell {s a b : ℝ} (hs : 0 < s) {p : FieldPoly ι} (hp : InRegion (closedShell a b) p) :
    InRegion (closedShell (s * a) (s * b)) (mapTests (scaleMap Δ s) p) :=
  region_mapTests _ (fun f hf => tsupport_scaled_subset hs (scaleMap_spec Δ hs) f hf) hp

theorem ball_radius {p : FieldPoly ι} (hp : InRegion unitBall p) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ InRegion (innerRegion b) p := by
  classical
  have h1 : ∀ s : Finset (ι × OffTest), (∀ x ∈ s, tsupport (x.2.1 : Space → ℝ) ⊆ unitBall) →
      ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ x ∈ s, tsupport (x.2.1 : Space → ℝ) ⊆ innerRegion b := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨1 / 2, by norm_num, by norm_num, by simp⟩
    | insert x s hx ih =>
      intro h
      obtain ⟨b, hb, hb1, hs⟩ := ih fun y hy => h y (Finset.mem_insert_of_mem hy)
      obtain ⟨c, hc, hc1, hxc⟩ := offTest_upper x.2 (h x (Finset.mem_insert_self x s))
      refine ⟨max b c, lt_max_of_lt_left hb, max_lt hb1 hc1, fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact fun z hz => (hxc hz).trans (le_max_right b c)
      · exact fun z hz => (hs y hy hz).trans (le_max_left b c)
  rw [InRegion, MvPolynomial.mem_supported] at hp
  obtain ⟨b, hb, hb1, h⟩ := h1 p.vars fun x hx => hp hx
  exact ⟨b, hb, hb1, by rw [InRegion, MvPolynomial.mem_supported]; exact fun x hx => h x hx⟩

theorem innerRegion_subset {b : ℝ} (hb : b < 1) : innerRegion b ⊆ unitBall :=
  fun _ hx => lt_of_le_of_lt hx hb

theorem shell_subset_ball {a b : ℝ} (hb : b < 1) : closedShell a b ⊆ unitBall :=
  fun _ hx => lt_of_le_of_lt hx.2 hb

theorem scale_ball {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {p : FieldPoly ι} (hp : InRegion unitBall p) :
    InRegion unitBall (mapTests (scaleMap Δ s) p) := by
  obtain ⟨b, hb, hb1, h⟩ := ball_radius hp
  refine region_mono (innerRegion_subset ?_) (scale_region hs h)
  nlinarith

/-! ### Symmetries of the realization -/

variable {n : ℕ}

/-- An endomorphism of the polynomials that keeps means and the unit ball, and commutes with the
inversion and with the scalings. -/
structure IsSymm (Δ : ℝ) (τ : FieldPoly (Fin n) →ₐ[ℝ] FieldPoly (Fin n)) : Prop where
  mean : ∀ p, fieldMean (τ p) = fieldMean p
  inv : ∀ p, mapTests (invMap Δ) (τ p) = τ (mapTests (invMap Δ) p)
  scale : ∀ s p, 0 < s → mapTests (scaleMap Δ s) (τ p) = τ (mapTests (scaleMap Δ s) p)
  ball : ∀ p, InRegion unitBall p → InRegion unitBall (τ p)

theorem twist_mapTests (σ : Fin n → Fin n) {θ : Fin n → OffTest → OffTest} {ρ : OffTest → OffTest}
    (h : ∀ i f, ρ (θ i f) = θ i (ρ f)) (p : FieldPoly (Fin n)) :
    mapTests ρ (twist σ θ p) = twist σ θ (mapTests ρ p) := by
  unfold mapTests twist
  rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
  congr 1
  congr 1
  funext x
  exact congrArg (Prod.mk (σ x.1)) (h x.1 x.2)

theorem mean_twist (hin : CriticalInputs Δ) (σ : Equiv.Perm (Fin n))
    {θ : Fin n → OffTest → OffTest} (hθ : ∀ i, KeepsMoments (θ i)) (p : FieldPoly (Fin n)) :
    fieldMean (twist σ θ p) = fieldMean p := by
  unfold fieldMean
  simp only [eval_twist]
  exact integral_twist hin σ hθ (measurable_configEval p)

theorem isSymm_twist (hin : CriticalInputs Δ) (σ : Equiv.Perm (Fin n))
    {θ : Fin n → OffTest → OffTest} (hθ : ∀ i, KeepsMoments (θ i))
    (hinv : ∀ i f, invMap Δ (θ i f) = θ i (invMap Δ f))
    (hscale : ∀ s i f, 0 < s → scaleMap Δ s (θ i f) = θ i (scaleMap Δ s f))
    (hball : ∀ i f, tsupport (f.1 : Space → ℝ) ⊆ unitBall →
      tsupport ((θ i f).1 : Space → ℝ) ⊆ unitBall) : IsSymm Δ (twist σ θ) where
  mean := mean_twist hin σ hθ
  inv := twist_mapTests σ hinv
  scale s p hs := twist_mapTests σ (fun i f => hscale s i f hs) p
  ball _ hp := region_twist _ _ hball hp

theorem tsupport_rotMap (g : Space ≃ₗᵢ[ℝ] Space) (f : OffTest) :
    tsupport ((rotMap g f).1 : Space → ℝ) = g ⁻¹' tsupport (f.1 : Space → ℝ) := by
  have h : ((rotMap g f).1 : Space → ℝ) = (f.1 : Space → ℝ) ∘ g.toHomeomorph := by
    funext x
    exact rotMap_spec g f x
  rw [h, tsupport_comp_eq_preimage]
  rfl

theorem isSymm_rot (hin : CriticalInputs Δ) (g : Space ≃ₗᵢ[ℝ] Space) :
    IsSymm Δ (mapTests (rotMap g) : FieldPoly (Fin n) →ₐ[ℝ] FieldPoly (Fin n)) := by
  refine isSymm_twist hin (Equiv.refl _) (θ := fun _ => rotMap g)
    (fun _ => keepsMoments_rotation hin (rotMap_spec g)) (fun _ f => invMap_rot g f)
    (fun s _ f hs => scaleMap_rot hs g f) fun _ f hf => ?_
  rw [tsupport_rotMap]
  intro x hx
  have h := hf hx
  change ‖g x‖ < 1 at h
  rwa [g.norm_map] at h

open Classical in
/-- The sign change of the tests of the copies in `A`. -/
noncomputable def flipTest (A : Set (Fin n)) (i : Fin n) : OffTest → OffTest :=
  if i ∈ A then negTest else id

theorem flipTest_mem {A : Set (Fin n)} {i : Fin n} (h : i ∈ A) : flipTest A i = negTest := if_pos h

theorem flipTest_notMem {A : Set (Fin n)} {i : Fin n} (h : i ∉ A) : flipTest A i = id := if_neg h

/-- The sign change of the field in the copies of `A`. -/
noncomputable def flipMap (A : Set (Fin n)) : FieldPoly (Fin n) →ₐ[ℝ] FieldPoly (Fin n) :=
  twist id (flipTest A)

theorem keepsMoments_flip (hin : CriticalInputs Δ) (A : Set (Fin n)) (i : Fin n) :
    KeepsMoments (flipTest A i) := by
  by_cases h : i ∈ A
  · rw [flipTest_mem h]; exact keepsMoments_neg hin
  · rw [flipTest_notMem h]; exact keepsMoments_id

theorem isSymm_flip (hin : CriticalInputs Δ) (A : Set (Fin n)) : IsSymm Δ (flipMap A) := by
  refine isSymm_twist hin (Equiv.refl _) (θ := flipTest A)
    (keepsMoments_flip hin A) (fun i f => ?_) (fun s i f hs => ?_) fun i f hf => ?_
  · by_cases h : i ∈ A
    · rw [flipTest_mem h]; exact invMap_neg f
    · rw [flipTest_notMem h]; rfl
  · by_cases h : i ∈ A
    · rw [flipTest_mem h]; exact scaleMap_neg hs f
    · rw [flipTest_notMem h]; rfl
  · by_cases h : i ∈ A
    · rw [flipTest_mem h, tsupport_negTest]; exact hf
    · rw [flipTest_notMem h]; exact hf

/-- The exchange of the two copies. -/
noncomputable def swapMap : FieldPoly (Fin 2) →ₐ[ℝ] FieldPoly (Fin 2) :=
  twist (Equiv.swap (0 : Fin 2) 1) fun _ => id

theorem isSymm_swap (hin : CriticalInputs Δ) : IsSymm Δ swapMap :=
  isSymm_twist hin (Equiv.swap (0 : Fin 2) 1) (θ := fun _ => id) (fun _ => keepsMoments_id)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ hf => hf

variable {𝓗 : Type} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
  {Ψ : FieldPoly (Fin n) →ₗ[ℝ] 𝓗}

/-- The polynomials with tests in the unit ball. -/
noncomputable def ballPolys (n : ℕ) : Submodule ℝ (FieldPoly (Fin n)) :=
  Subalgebra.toSubmodule (MvPolynomial.supported ℝ
    {x : Fin n × OffTest | tsupport (x.2.1 : Space → ℝ) ⊆ unitBall})

theorem dense_ball (hΨ : IsRealization Δ n Ψ) :
    Dense {v : 𝓗 | ∃ U, InRegion unitBall U ∧ Ψ U = v} := by
  have h := hΨ.dense
  rw [← Submodule.dense_iff_topologicalClosure_eq_top] at h
  exact h

/-- Bounded operators that agree on the vectors of polynomials in the unit ball are equal. -/
theorem operator_ext (hΨ : IsRealization Δ n Ψ) {𝓖 : Type*} [NormedAddCommGroup 𝓖]
    [NormedSpace ℝ 𝓖] {S T : 𝓗 →L[ℝ] 𝓖} (h : ∀ U, InRegion unitBall U → S (Ψ U) = T (Ψ U)) :
    S = T := by
  have h2 := Continuous.ext_on (dense_ball hΨ) S.continuous T.continuous
    (by rintro _ ⟨U, hU, rfl⟩; exact h U hU)
  exact ContinuousLinearMap.ext fun x => congrFun h2 x

theorem vector_ext (hΨ : IsRealization Δ n Ψ) {x y : 𝓗}
    (h : ∀ W, InRegion unitBall W → ⟪Ψ W, x⟫_ℝ = ⟪Ψ W, y⟫_ℝ) : x = y := by
  refine ext_inner_left ℝ fun v => ?_
  exact congrFun (Continuous.ext_on (dense_ball hΨ) (continuous_id.inner continuous_const)
    (continuous_id.inner continuous_const) (by rintro _ ⟨U, hU, rfl⟩; exact h U hU)) v

theorem range_dense (hΨ : IsRealization Δ n Ψ) :
    (LinearMap.range (Ψ.domRestrict (ballPolys n))).topologicalClosure = ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top]
  refine (dense_ball hΨ).mono ?_
  rintro _ ⟨U, hU, rfl⟩
  exact ⟨⟨U, hU⟩, rfl⟩

/-- A symmetry acts by an isometry of the realization. -/
theorem exists_symm_operator [CompleteSpace 𝓗] (hΨ : IsRealization Δ n Ψ)
    {τ : FieldPoly (Fin n) →ₐ[ℝ] FieldPoly (Fin n)} (hτ : IsSymm Δ τ) :
    ∃ R : 𝓗 →L[ℝ] 𝓗, (∀ U, InRegion unitBall U → R (Ψ U) = Ψ (τ U)) ∧
      ∀ x y, ⟪R x, R y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hinner (U W : FieldPoly (Fin n)) (hU : InRegion unitBall U) (hW : InRegion unitBall W) :
      ⟪Ψ (τ U), Ψ (τ W)⟫_ℝ = ⟪Ψ U, Ψ W⟫_ℝ := by
    rw [hΨ.inner_eq _ (invMap_spec Δ) _ _ (hτ.ball U hU) (hτ.ball W hW),
      hΨ.inner_eq _ (invMap_spec Δ) _ _ hU hW, hτ.inv, ← map_mul, hτ.mean]
  let T : ballPolys n →ₗ[ℝ] ballPolys n :=
    (τ.toLinearMap.domRestrict (ballPolys n)).codRestrict (ballPolys n) fun U => hτ.ball U.1 U.2
  obtain ⟨R, -, hR⟩ := exists_operator_of_bound (Ψ.domRestrict (ballPolys n)) (range_dense hΨ) T
    zero_le_one fun U => by
      rw [one_mul]
      refine le_of_eq ?_
      have h := hinner U.1 U.1 U.2 U.2
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  refine ⟨R, fun U hU => hR ⟨U, hU⟩, ?_⟩
  have h1 (U : FieldPoly (Fin n)) (hU : InRegion unitBall U) : R (Ψ U) = Ψ (τ U) := hR ⟨U, hU⟩
  have h2 (U : FieldPoly (Fin n)) (hU : InRegion unitBall U) (y : 𝓗) :
      ⟪R (Ψ U), R y⟫_ℝ = ⟪Ψ U, y⟫_ℝ := by
    refine congrFun (Continuous.ext_on (dense_ball hΨ)
      (f := fun y => ⟪R (Ψ U), R y⟫_ℝ) (g := fun y => ⟪Ψ U, y⟫_ℝ)
      (continuous_const.inner R.continuous) (continuous_const.inner continuous_id) ?_) y
    rintro _ ⟨W, hW, rfl⟩
    change ⟪R (Ψ U), R (Ψ W)⟫_ℝ = ⟪Ψ U, Ψ W⟫_ℝ
    rw [h1 U hU, h1 W hW, hinner U W hU hW]
  intro x y
  refine congrFun (Continuous.ext_on (dense_ball hΨ)
    (f := fun x => ⟪R x, R y⟫_ℝ) (g := fun x => ⟪x, y⟫_ℝ)
    (R.continuous.inner continuous_const) (continuous_id.inner continuous_const) ?_) x
  rintro _ ⟨U, hU, rfl⟩
  exact h2 U hU y

end OverlapFilter

end IsingMag
