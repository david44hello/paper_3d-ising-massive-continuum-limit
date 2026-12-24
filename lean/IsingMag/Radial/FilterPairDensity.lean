-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.FilterInversion
public import IsingMag.Radial.FilterKernel
public import IsingMag.Radial.FilterVec

/-!
# The density of the pairing with two spins

The pairing of a vector of the radial space with two smeared spins with disjoint supports is the integral
of the two tests against a function that is continuous at distinct points of the unit ball without its
centre.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap InnerProductSpace TensorProduct

namespace IsingMag

namespace OverlapFilter

/-- Pairs of distinct points of the unit ball without its centre. -/
def pairDomain : Set (Space × Space) :=
  {p | p.1 ∈ puncturedBall ∧ p.2 ∈ puncturedBall ∧ p.1 ≠ p.2}

theorem isOpen_pairDomain : IsOpen pairDomain :=
  (isOpen_puncturedBall.preimage continuous_fst).inter
    ((isOpen_puncturedBall.preimage continuous_snd).inter
      (isOpen_ne_fun continuous_fst continuous_snd))

/-- Four points from two pairs. -/
def fourPoints (z : (Space × Space) × (Space × Space)) : Fin (2 + 2) → Space :=
  ![z.1.1, z.1.2, z.2.1, z.2.2]

theorem continuous_fourPoints : Continuous fourPoints := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst.comp continuous_fst
  · exact continuous_snd.comp continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

theorem fourPoints_injective {z : (Space × Space) × (Space × Space)} (h1 : z.1.1 ≠ z.1.2)
    (h2 : z.1.1 ≠ z.2.1) (h3 : z.1.1 ≠ z.2.2) (h4 : z.1.2 ≠ z.2.1) (h5 : z.1.2 ≠ z.2.2)
    (h6 : z.2.1 ≠ z.2.2) : Function.Injective (fourPoints z) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd h h1 | exact absurd h h1.symm | exact absurd h h2 | exact absurd h h2.symm
    | exact absurd h h3 | exact absurd h h3.symm | exact absurd h h4 | exact absurd h h4.symm
    | exact absurd h h5 | exact absurd h h5.symm | exact absurd h h6 | exact absurd h h6.symm

theorem measurePreserving_fourPoints :
    MeasurePreserving fourPoints (volume : Measure ((Space × Space) × (Space × Space)))
      (volume : Measure (Fin (2 + 2) → Space)) := by
  refine ⟨continuous_fourPoints.measurable, ?_⟩
  rw [volume_pi]
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply continuous_fourPoints.measurable (MeasurableSet.univ_pi hs)]
  have h : fourPoints ⁻¹' (univ.pi s) = (s 0 ×ˢ s 1) ×ˢ (s 2 ×ˢ s 3) := by
    ext z
    constructor
    · exact fun hz => ⟨⟨hz 0 trivial, hz 1 trivial⟩, ⟨hz 2 trivial, hz 3 trivial⟩⟩
    · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ i -
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Measure.prod_prod]
  have h4 : ∏ i : Fin (2 + 2), (volume : Measure Space) (s i)
      = volume (s 0) * volume (s 1) * volume (s 2) * volume (s 3) := Fin.prod_univ_four _
  rw [h4]
  ring

theorem prod_fourPoints (f g h k : 𝓢(Space, ℝ)) (z : (Space × Space) × (Space × Space)) :
    ∏ l : Fin (2 + 2), (Fin.append ![f, g] ![h, k] l : 𝓢(Space, ℝ)) (fourPoints z l)
      = f z.1.1 * g z.1.2 * h z.2.1 * k z.2.2 := Fin.prod_univ_four _

attribute [local irreducible] fourPoints

variable {Δ E : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {vec : (k : ℕ) → (Fin k → 𝓢(Space, ℝ)) → H} {Ψ : FieldPoly (Fin 1) →ₗ[ℝ] H}
  {Ψ₂ : FieldPoly (Fin 2) →ₗ[ℝ] UniformSpace.Completion (H ⊗[ℝ] H)}
  {Q : OffTest → (Fin 2 → TemperedField) → ℝ}

/-- Two tests in the unit ball with disjoint supports. -/
def TestPair : Type := {f : 𝓢(Space, ℝ) × 𝓢(Space, ℝ) //
  BallTest f.1 ∧ BallTest f.2 ∧ Disjoint (tsupport (f.1 : Space → ℝ)) (tsupport (f.2 : Space → ℝ))}

/-- The product of the two tests. -/
def TestPair.fn (i : TestPair) (p : Space × Space) : ℝ := i.1.1 p.1 * i.1.2 p.2

theorem TestPair.continuous (i : TestPair) : Continuous i.fn :=
  (i.1.1.continuous.comp continuous_fst).mul (i.1.2.continuous.comp continuous_snd)

theorem tsupport_mul_prod (f g : Space → ℝ) :
    tsupport (fun p : Space × Space => f p.1 * g p.2) ⊆ tsupport f ×ˢ tsupport g := by
  refine closure_minimal (fun p hp => ?_) ((isClosed_tsupport f).prod (isClosed_tsupport g))
  have h1 : f p.1 * g p.2 ≠ 0 := hp
  exact ⟨subset_closure (left_ne_zero_of_mul h1), subset_closure (right_ne_zero_of_mul h1)⟩

theorem TestPair.compact (i : TestPair) : HasCompactSupport i.fn :=
  ((show IsCompact (tsupport (i.1.1 : Space → ℝ)) from i.2.1.1).prod
    (show IsCompact (tsupport (i.1.2 : Space → ℝ)) from i.2.2.1.1)).of_isClosed_subset
      isClosed_closure (tsupport_mul_prod _ _)

theorem TestPair.support (i : TestPair) : tsupport i.fn ⊆ pairDomain := fun p hp => by
  have h := tsupport_mul_prod _ _ hp
  exact ⟨i.2.1.2 h.1, i.2.2.1.2 h.2, fun h1 =>
    Set.disjoint_left.mp i.2.2.2 h.1 (by rw [h1]; exact h.2)⟩

/-- The kernel of the pairings of two pairs of spins. -/
noncomputable def pairKernel (Δ : ℝ) (S : (Fin (2 + 2) → Space) → ℝ) (p q : Space × Space) : ℝ :=
  ‖p.1‖ ^ (-(2 * Δ)) * ‖p.2‖ ^ (-(2 * Δ)) * S (fourPoints ((invPoint p.1, invPoint p.2), q))

theorem inv_ne_of_ball {x y : Space} (hx : x ∈ puncturedBall) (hy : y ∈ puncturedBall) :
    invPoint x ≠ y := fun h => by
  have h1 : 1 < ‖invPoint x‖ := by
    rw [norm_invPoint]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hx.1)).mpr hx.2
  rw [h] at h1
  exact absurd hy.2 (not_lt.mpr h1.le)

theorem continuousOn_pairKernel {S : (Fin (2 + 2) → Space) → ℝ}
    (hS : AnalyticOnNhd ℝ S {x | Function.Injective x}) :
    ContinuousOn (Function.uncurry (pairKernel Δ S)) (pairDomain ×ˢ pairDomain) := by
  rintro ⟨p, q⟩ ⟨hp, hq⟩
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : Function.Injective (fourPoints ((invPoint p.1, invPoint p.2), q)) :=
    fourPoints_injective (fun h => hp.2.2 (by
        rw [← invPoint_invPoint p.1, ← invPoint_invPoint p.2]; exact congrArg invPoint h))
      (inv_ne_of_ball hp.1 hq.1) (inv_ne_of_ball hp.1 hq.2.1) (inv_ne_of_ball hp.2.1 hq.1)
      (inv_ne_of_ball hp.2.1 hq.2.1) hq.2.2
  have hf1 : ContinuousAt (fun z : (Space × Space) × (Space × Space) => z.1.1) (p, q) :=
    (continuous_fst.comp continuous_fst).continuousAt
  have hf2 : ContinuousAt (fun z : (Space × Space) × (Space × Space) => z.1.2) (p, q) :=
    (continuous_snd.comp continuous_fst).continuousAt
  have h2 : ContinuousAt (fun z : (Space × Space) × (Space × Space) =>
      fourPoints ((invPoint z.1.1, invPoint z.1.2), z.2)) (p, q) :=
    continuous_fourPoints.continuousAt.comp
      (((ContinuousAt.comp (f := fun z : (Space × Space) × (Space × Space) => z.1.1)
        (x := (p, q)) (continuousAt_invPoint hp.1.1) hf1).prodMk
          (ContinuousAt.comp (f := fun z : (Space × Space) × (Space × Space) => z.1.2)
            (x := (p, q)) (continuousAt_invPoint hp.2.1.1) hf2)).prodMk continuousAt_snd)
  have h3 : ContinuousAt S (fourPoints ((invPoint p.1, invPoint p.2), q)) := (hS _ h1).continuousAt
  exact ((hf1.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hp.1.1))).mul
    (hf2.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hp.2.1.1)))).mul
      (ContinuousAt.comp (f := fun z : (Space × Space) × (Space × Space) =>
        fourPoints ((invPoint z.1.1, invPoint z.1.2), z.2)) (x := (p, q)) h3 h2)

/-- The weight of the inverted test under the change of variables. -/
theorem weight_invMap (f : OffTest) (x : Space) :
    (‖x‖⁻¹) ^ 6 * (invMap Δ f).1 (invPoint x) = ‖x‖ ^ (-(2 * Δ)) * f.1 x := by
  by_cases hx : x = 0
  · rw [hx, invPoint_zero, offTest_zero, offTest_zero, mul_zero, mul_zero]
  · have h1 : (invMap Δ f).1 (invPoint x)
        = ‖invPoint x‖ ^ (2 * Δ - 6) * f.1 (invPoint (invPoint x)) :=
      invMap_spec Δ f (invPoint x) (invPoint_ne_zero hx)
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [h1, invPoint_invPoint, norm_invPoint, ← mul_assoc]
    congr 1
    rw [Real.inv_rpow hn.le, ← Real.rpow_neg hn.le, inv_pow, ← Real.rpow_natCast ‖x‖ 6,
      ← Real.rpow_neg hn.le, ← Real.rpow_add hn]
    congr 1
    push_cast
    ring

/-- The support of an inverted test. -/
theorem inverted_support (h : OffTest) (hh : BallTest h.1) {x : Space}
    (hx : x ∈ tsupport ((invMap Δ h).1 : Space → ℝ)) :
    invPoint x ∈ tsupport (h.1 : Space → ℝ) ∧ 1 < ‖x‖ := by
  obtain ⟨a, b, ha, hab, hb, hsub⟩ := exists_closedShell h ((ballTest_iff h).mp hh)
  have hb0 : 0 < b := ha.trans_le hab
  have h4 := (tsupport_inverted_subset (invMap_spec Δ) ha h hsub hx).1
  have h5 : 1 < ‖x‖ := ((one_lt_inv₀ hb0).mpr hb).trans_le h4
  refine ⟨?_, h5⟩
  have hx0 : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at h5; linarith
  by_contra h6
  have h7 : ∀ᶠ y in 𝓝 x, (invMap Δ h).1 y = 0 := by
    have h8 : ∀ᶠ y in 𝓝 x, invPoint y ∉ tsupport (h.1 : Space → ℝ) :=
      (continuousAt_invPoint hx0).eventually
        ((isClosed_tsupport (h.1 : Space → ℝ)).isOpen_compl.mem_nhds h6)
    filter_upwards [h8, isOpen_ne.mem_nhds hx0] with y hy hy0
    rw [invMap_spec Δ h y hy0]
    have h9 : h.1 (invPoint y) = 0 := image_eq_zero_of_notMem_tsupport hy
    change _ * h.1 (invPoint y) = 0
    rw [h9, mul_zero]
  exact (notMem_tsupport_iff_eventuallyEq.mpr h7) hx

/-- The pairs of points outside the unit ball. -/
def outerPairs : Set (Space × Space) := {p | 1 < ‖p.1‖ ∧ 1 < ‖p.2‖ ∧ p.1 ≠ p.2}

theorem isOpen_outerPairs : IsOpen outerPairs :=
  (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
    ((isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).inter
      (isOpen_ne_fun continuous_fst continuous_snd))

theorem continuousOn_outer {S : (Fin (2 + 2) → Space) → ℝ}
    (hSa : AnalyticOnNhd ℝ S {x | Function.Injective x}) {q : Space × Space} (hq : q ∈ pairDomain) :
    ContinuousOn (fun p => S (fourPoints (p, q))) outerPairs := fun p hp => by
  have h4 (x y : Space) (hx : 1 < ‖x‖) (hy : y ∈ puncturedBall) : x ≠ y := fun h => by
    rw [h] at hx; exact absurd hy.2 (not_lt.mpr hx.le)
  have h6 : Function.Injective (fourPoints (p, q)) :=
    fourPoints_injective (z := (p, q)) hp.2.2 (h4 _ _ hp.1 hq.1) (h4 _ _ hp.1 hq.2.1)
      (h4 _ _ hp.2.1 hq.1) (h4 _ _ hp.2.1 hq.2.1) hq.2.2
  have h5 : ContinuousAt S (fourPoints (p, q)) := (hSa _ h6).continuousAt
  have h7 : Continuous fun p => fourPoints (p, q) :=
    continuous_fourPoints.comp (continuous_id.prodMk continuous_const)
  have h8 : ContinuousAt (fun p => S (fourPoints (p, q))) p :=
    ContinuousAt.comp (g := S) (f := fun p => fourPoints (p, q)) (x := p) h5 h7.continuousAt
  exact h8.continuousWithinAt

/-- The inversion of both variables of an integral over pairs of points. -/
theorem integral_inv_pair {Φ Φ' : Space × Space → ℝ} (h : Integrable Φ) (h' : Integrable Φ')
    (heq : ∀ x y, (‖x‖⁻¹) ^ 6 * ((‖y‖⁻¹) ^ 6 * Φ (invPoint x, invPoint y)) = Φ' (x, y)) :
    ∫ p, Φ p = ∫ p, Φ' p := by
  rw [Measure.volume_eq_prod, integral_prod _ h, integral_prod _ h',
    integral_invPoint fun x => ∫ y, Φ (x, y)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (‖x‖⁻¹) ^ 6 * ∫ y, Φ (invPoint x, y) = ∫ y, Φ' (x, y)
  rw [integral_invPoint fun y => Φ (invPoint x, y), ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => heq x y)

/-- The change of variables in the inverted pair. -/
theorem integral_outer_aux {f g : OffTest} (hf : BallTest f.1) (hg : BallTest g.1)
    (hd : Disjoint (tsupport (f.1 : Space → ℝ)) (tsupport (g.1 : Space → ℝ)))
    {σ τ : Space × Space → ℝ} (hσ : ContinuousOn σ outerPairs) (hτ : ContinuousOn τ pairDomain)
    (hστ : ∀ x y, τ (x, y)
      = ‖x‖ ^ (-(2 * Δ)) * ‖y‖ ^ (-(2 * Δ)) * σ (invPoint x, invPoint y)) :
    ∫ p : Space × Space, (invMap Δ f).1 p.1 * (invMap Δ g).1 p.2 * σ p
      = ∫ p : Space × Space, f.1 p.1 * g.1 p.2 * τ p := by
  let i : TestPair := ⟨(f.1, g.1), hf, hg, hd⟩
  have hsub : tsupport (fun p : Space × Space => (invMap Δ f).1 p.1 * (invMap Δ g).1 p.2)
      ⊆ outerPairs := fun p hp => by
    have h4 := tsupport_mul_prod _ _ hp
    have h5 := inverted_support f hf h4.1
    have h6 := inverted_support g hg h4.2
    refine ⟨h5.2, h6.2, fun h7 => ?_⟩
    have h8 := h5.1
    rw [h7] at h8
    exact Set.disjoint_left.mp hd h8 h6.1
  have hcomp : HasCompactSupport fun p : Space × Space => (invMap Δ f).1 p.1 * (invMap Δ g).1 p.2 :=
    ((show IsCompact (tsupport ((invMap Δ f).1 : Space → ℝ)) from (invMap Δ f).2.1).prod
      (show IsCompact (tsupport ((invMap Δ g).1 : Space → ℝ)) from (invMap Δ g).2.1)
      ).of_isClosed_subset isClosed_closure (tsupport_mul_prod _ _)
  have hcont : Continuous fun p : Space × Space => (invMap Δ f).1 p.1 * (invMap Δ g).1 p.2 :=
    ((invMap Δ f).1.continuous.comp continuous_fst).mul
      ((invMap Δ g).1.continuous.comp continuous_snd)
  refine integral_inv_pair (integrable_mul_on isOpen_outerPairs hcont hcomp hsub hσ)
    (integrable_mul_on isOpen_pairDomain i.continuous i.compact i.support hτ) fun x y => ?_
  have h4 := weight_invMap (Δ := Δ) f x
  have h5 := weight_invMap (Δ := Δ) g y
  change (‖x‖⁻¹) ^ 6 * ((‖y‖⁻¹) ^ 6 * ((invMap Δ f).1 (invPoint x) * (invMap Δ g).1 (invPoint y)
    * σ (invPoint x, invPoint y))) = f.1 x * g.1 y * τ (x, y)
  rw [hστ]
  linear_combination (‖y‖⁻¹ ^ 6 * (invMap Δ g).1 (invPoint y)) * σ (invPoint x, invPoint y) * h4
    + ‖x‖ ^ (-(2 * Δ)) * f.1 x * σ (invPoint x, invPoint y) * h5

theorem integral_outer {S : (Fin (2 + 2) → Space) → ℝ}
    (hSa : AnalyticOnNhd ℝ S {x | Function.Injective x}) (i : TestPair) {q : Space × Space}
    (hq : q ∈ pairDomain) :
    ∫ p : Space × Space, (invMap Δ (offTest i.1.1 i.2.1)).1 p.1
        * (invMap Δ (offTest i.1.2 i.2.2.1)).1 p.2 * S (fourPoints (p, q))
      = ∫ p, i.fn p * pairKernel Δ S p q := by
  have hτ : ContinuousOn (fun p => pairKernel Δ S p q) pairDomain := by
    have h1 : ContinuousOn (fun p : Space × Space => (p, q)) pairDomain :=
      (continuous_id.prodMk continuous_const).continuousOn
    exact ContinuousOn.comp (g := Function.uncurry (pairKernel Δ S)) (f := fun p => (p, q))
      (continuousOn_pairKernel hSa) h1 fun p hp => ⟨hp, hq⟩
  have hrel (x y : Space) : pairKernel Δ S (x, y) q
      = ‖x‖ ^ (-(2 * Δ)) * ‖y‖ ^ (-(2 * Δ)) * S (fourPoints ((invPoint x, invPoint y), q)) := by
    rw [pairKernel]
  have h := integral_outer_aux (Δ := Δ) (f := offTest i.1.1 i.2.1) (g := offTest i.1.2 i.2.2.1)
    i.2.1 i.2.2.1 i.2.2.2 (σ := fun p => S (fourPoints (p, q)))
    (τ := fun p => pairKernel Δ S p q) (continuousOn_outer hSa hq) hτ hrel
  exact h

/-- The scalar product as an integral over two pairs of points. -/
theorem inner_pairs_eq (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) (i j : TestPair) :
    ⟪vec 2 ![i.1.1, i.1.2], vec 2 ![j.1.1, j.1.2]⟫_ℝ
      = criticalMoment (Fin.append ![(invMap Δ (offTest i.1.1 i.2.1)).1,
          (invMap Δ (offTest i.1.2 i.2.2.1)).1] ![j.1.1, j.1.2]) := by
  refine hS.space.inner_vec 2 2 _ _ _ ?_ ?_ ?_
  · exact Fin.forall_fin_two.mpr ⟨i.2.1, i.2.2.1⟩
  · exact Fin.forall_fin_two.mpr ⟨invMap_spec Δ (offTest i.1.1 i.2.1),
      invMap_spec Δ (offTest i.1.2 i.2.2.1)⟩
  · exact Fin.forall_fin_two.mpr ⟨j.2.1, j.2.2.1⟩

theorem moment_two_pairs {S : (Fin (2 + 2) → Space) → ℝ}
    (hSi : ∀ f : Fin (2 + 2) → 𝓢(Space, ℝ), (∀ i, HasCompactSupport (f i)) →
      Integrable (fun x => (∏ i, f i (x i)) * S x) ∧
        criticalMoment f = ∫ x : Fin (2 + 2) → Space, (∏ i, f i (x i)) * S x)
    (f g h k : 𝓢(Space, ℝ)) (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hh : HasCompactSupport h) (hk : HasCompactSupport k) :
    criticalMoment (Fin.append ![f, g] ![h, k])
      = ∫ q : Space × Space, h q.1 * k q.2 * ∫ p : Space × Space,
          f p.1 * g p.2 * S (fourPoints (p, q)) := by
  let G : Fin (2 + 2) → 𝓢(Space, ℝ) := Fin.append ![f, g] ![h, k]
  have hGc (l : Fin (2 + 2)) : HasCompactSupport (G l) := by
    fin_cases l
    · exact hf
    · exact hg
    · exact hh
    · exact hk
  obtain ⟨hGi, hGm⟩ := hSi G hGc
  let Φ : (Space × Space) × (Space × Space) → ℝ := fun z =>
    h z.2.1 * k z.2.2 * (f z.1.1 * g z.1.2 * S (fourPoints z))
  have hΦ (z) : (∏ l, G l (fourPoints z l)) * S (fourPoints z) = Φ z := by
    have h2 : ∏ l, G l (fourPoints z l)
        = f z.1.1 * g z.1.2 * h z.2.1 * k z.2.2 := prod_fourPoints f g h k z
    rw [h2]
    change _ = h z.2.1 * k z.2.2 * (f z.1.1 * g z.1.2 * S (fourPoints z))
    ring
  have hΦi : Integrable Φ := by
    have h2 := measurePreserving_fourPoints.integrable_comp_of_integrable hGi
    exact h2.congr (Eventually.of_forall hΦ)
  have h2 : criticalMoment G = ∫ z, Φ z := by
    rw [hGm, ← measurePreserving_fourPoints.map_eq,
      integral_map continuous_fourPoints.measurable.aemeasurable (by
        rw [measurePreserving_fourPoints.map_eq]; exact hGi.aestronglyMeasurable)]
    exact integral_congr_ae (Eventually.of_forall hΦ)
  change criticalMoment G = _
  rw [h2, Measure.volume_eq_prod, integral_prod_symm _ hΦi]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  exact integral_const_mul (h q.1 * k q.2) fun p : Space × Space =>
    f p.1 * g p.2 * S (fourPoints (p, q))

/-- The scalar product of the vectors of two pairs of spins. -/
theorem inner_pairs (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) {S : (Fin (2 + 2) → Space) → ℝ}
    (hSa : AnalyticOnNhd ℝ S {x | Function.Injective x})
    (hSi : ∀ f : Fin (2 + 2) → 𝓢(Space, ℝ), (∀ i, HasCompactSupport (f i)) →
      Integrable (fun x => (∏ i, f i (x i)) * S x) ∧
        criticalMoment f = ∫ x : Fin (2 + 2) → Space, (∏ i, f i (x i)) * S x) (i j : TestPair) :
    ⟪vec 2 ![i.1.1, i.1.2], vec 2 ![j.1.1, j.1.2]⟫_ℝ
      = ∫ q, j.fn q * ∫ p, i.fn p * pairKernel Δ S p q := by
  rw [inner_pairs_eq hS, moment_two_pairs hSi _ _ _ _ (invMap Δ _).2.1 (invMap Δ _).2.1
    j.2.1.1 j.2.2.1.1]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  change j.fn q * _ = j.fn q * _
  by_cases hq : j.fn q = 0
  · rw [hq, zero_mul, zero_mul]
  · rw [integral_outer hSa i (j.support (subset_closure hq))]

/-- Normalized pairs of tests near a pair of points. -/
theorem exists_near_pair {U₁ U₂ : Set Space} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {p : Space × Space} (hp : p ∈ pairDomain) (hpU₁ : p.1 ∈ U₁) (hpU₂ : p.2 ∈ U₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ i : TestPair, (∀ x, 0 ≤ i.fn x) ∧ ∫ x, i.fn x = 1 ∧ (∀ x, i.fn x ≠ 0 → dist x p < ε) ∧
      tsupport (i.1.1 : Space → ℝ) ⊆ U₁ ∧ tsupport (i.1.2 : Space → ℝ) ⊆ U₂ := by
  obtain ⟨r₁, hr₁, h₁⟩ := Metric.isOpen_iff.mp isOpen_puncturedBall p.1 hp.1
  obtain ⟨r₂, hr₂, h₂⟩ := Metric.isOpen_iff.mp isOpen_puncturedBall p.2 hp.2.1
  obtain ⟨r₃, hr₃, h₃⟩ := Metric.isOpen_iff.mp hU₁ p.1 hpU₁
  obtain ⟨r₄, hr₄, h₄⟩ := Metric.isOpen_iff.mp hU₂ p.2 hpU₂
  have hd : 0 < dist p.1 p.2 := dist_pos.mpr hp.2.2
  obtain ⟨r, hr, hr1, hr2, hr3, hr6, hr4, hr5⟩ : ∃ r : ℝ, 0 < r ∧ r < r₁ ∧ r < r₂ ∧ r < r₃ ∧
      r < r₄ ∧ r < ε ∧
      r < dist p.1 p.2 / 2 := by
    refine ⟨min (min (min r₁ r₂) (min (min r₃ r₄) ε)) (dist p.1 p.2 / 2) / 2, by positivity,
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · have h0 : 0 < min (min (min r₁ r₂) (min (min r₃ r₄) ε)) (dist p.1 p.2 / 2) := by positivity
      refine (half_lt_self h0).trans_le ?_
      simp
  let η (c : Space) : ContDiffBump c := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f (c : Space) : 𝓢(Space, ℝ) := ((η c).hasCompactSupport_normed (μ := volume)).toSchwartzMap
    ((η c).contDiff_normed (n := (⊤ : ℕ∞)))
  have hf (c x : Space) : f c x = (η c).normed volume x := rfl
  have hfs (c : Space) : tsupport (f c : Space → ℝ) = Metric.closedBall c r :=
    (η c).tsupport_normed_eq
  have hball {c : Space} {R : ℝ} (hR : r < R) (hcR : Metric.ball c R ⊆ puncturedBall) :
      BallTest (f c) :=
    ⟨(η c).hasCompactSupport_normed, by
      rw [hfs]; exact (Metric.closedBall_subset_ball hR).trans hcR⟩
  have hdisj : Disjoint (tsupport (f p.1 : Space → ℝ)) (tsupport (f p.2 : Space → ℝ)) := by
    rw [hfs, hfs]
    exact Metric.closedBall_disjoint_closedBall (by linarith)
  let i : TestPair := ⟨(f p.1, f p.2), hball hr1 h₁, hball hr2 h₂, hdisj⟩
  have hsub : tsupport i.fn ⊆ Metric.closedBall p r := fun x hx => by
    have h4 := tsupport_mul_prod _ _ hx
    change x ∈ tsupport (f p.1 : Space → ℝ) ×ˢ tsupport (f p.2 : Space → ℝ) at h4
    rw [hfs, hfs] at h4
    rw [Metric.mem_closedBall, Prod.dist_eq]
    exact max_le h4.1 h4.2
  refine ⟨i, fun x => mul_nonneg ((η _).nonneg_normed _) ((η _).nonneg_normed _), ?_,
    fun x hx => ?_, ?_, ?_⟩
  · change ∫ x : Space × Space, f p.1 x.1 * f p.2 x.2 = 1
    rw [Measure.volume_eq_prod, integral_prod_mul]
    simp only [hf]
    rw [(η p.1).integral_normed, (η p.2).integral_normed, one_mul]
  · exact (Metric.mem_closedBall.mp (hsub (subset_closure hx))).trans_lt hr4
  · change tsupport (f p.1 : Space → ℝ) ⊆ U₁
    rw [hfs]
    exact (Metric.closedBall_subset_ball hr3).trans h₃
  · change tsupport (f p.2 : Space → ℝ) ⊆ U₂
    rw [hfs]
    exact (Metric.closedBall_subset_ball hr6).trans h₄

/-- The density of the pairing of a vector with two spins. -/
theorem exists_pair_density [CompleteSpace H] (hS : RadialSetup Δ E vec Ψ Ψ₂ Q) (v : H) :
    ∃ K : Space × Space → ℝ, ContinuousOn K pairDomain ∧
      ∀ i : TestPair, ⟪v, vec 2 ![i.1.1, i.1.2]⟫_ℝ = ∫ p, i.fn p * K p := by
  obtain ⟨S, hSa, hSi⟩ := hS.correlations.density (2 + 2)
  exact exists_density isOpen_pairDomain (continuousOn_pairKernel (Δ := Δ) hSa)
    (V := fun i : TestPair => vec 2 ![i.1.1, i.1.2]) TestPair.continuous TestPair.compact
    TestPair.support (inner_pairs hS hSa hSi) (fun p hp ε hε => by
      obtain ⟨i, h1, h2, h3, -⟩ :=
        exists_near_pair isOpen_univ isOpen_univ hp (mem_univ _) (mem_univ _) hε
      exact ⟨i, h1, h2, h3⟩) v

/-- Two functions that are continuous near a pair of points and have the same integrals against pairs of
tests there agree at the pair of points. -/
theorem eq_of_integrals {U₁ U₂ : Set Space} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {φ ψ : Space × Space → ℝ} (hφ : ContinuousOn φ ((U₁ ×ˢ U₂) ∩ pairDomain))
    (hψ : ContinuousOn ψ ((U₁ ×ˢ U₂) ∩ pairDomain))
    (h : ∀ i : TestPair, tsupport (i.1.1 : Space → ℝ) ⊆ U₁ → tsupport (i.1.2 : Space → ℝ) ⊆ U₂ →
      ∫ p, i.fn p * φ p = ∫ p, i.fn p * ψ p)
    {p : Space × Space} (hp : p ∈ pairDomain) (hp₁ : p.1 ∈ U₁) (hp₂ : p.2 ∈ U₂) : φ p = ψ p := by
  have hU : IsOpen ((U₁ ×ˢ U₂) ∩ pairDomain) := (hU₁.prod hU₂).inter isOpen_pairDomain
  have hpU : p ∈ (U₁ ×ˢ U₂) ∩ pairDomain := ⟨⟨hp₁, hp₂⟩, hp⟩
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.mp (hφ.continuousAt (hU.mem_nhds hpU))
    (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.mp (hψ.continuousAt (hU.mem_nhds hpU))
    (ε / 2) (half_pos hε)
  obtain ⟨i, hi0, hi1, hid, hi₁, hi₂⟩ := exists_near_pair hU₁ hU₂ hp hp₁ hp₂ (lt_min hδ₁ hδ₂)
  have hiU : tsupport i.fn ⊆ (U₁ ×ˢ U₂) ∩ pairDomain := fun x hx =>
    ⟨⟨hi₁ (tsupport_mul_prod _ _ hx).1, hi₂ (tsupport_mul_prod _ _ hx).2⟩, i.support hx⟩
  have hi : Integrable i.fn := i.continuous.integrable_of_hasCompactSupport i.compact
  have h3 := abs_average_sub_le hi0 hi1 hi (integrable_mul_on hU i.continuous i.compact hiU hφ)
    fun x hx => (h₁ ((hid x hx).trans_le (min_le_left _ _))).le
  have h4 := abs_average_sub_le hi0 hi1 hi (integrable_mul_on hU i.continuous i.compact hiU hψ)
    fun x hx => (h₂ ((hid x hx).trans_le (min_le_right _ _))).le
  rw [h i hi₁ hi₂] at h3
  rw [Real.dist_eq]
  have h5 := abs_sub_le (φ p) (∫ x, i.fn x * ψ x) (ψ p)
  rw [abs_sub_comm (φ p) (∫ x, i.fn x * ψ x)] at h5
  linarith

end OverlapFilter

end IsingMag
