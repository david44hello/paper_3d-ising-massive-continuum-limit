-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Product bounds for independent copies

If the mean of `f(X) g(Y)` is at most `K` times the product of the means of `f(X)` and `g(Y)` for all
nonnegative `f` and `g`, then the same holds with `K ^ n` for functions of `n` independent copies of the
pair `(X, Y)`: one copy is integrated after the other.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace IsingMag

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Integration over `n + 1` copies: first over the first copy, then over the other ones. -/
theorem lintegral_copies_succ (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    {H : (Fin (n + 1) → Ω) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω, H ω ∂Measure.pi (fun _ : Fin (n + 1) => P)
      = ∫⁻ ω, ∫⁻ a, H (Fin.cons a ω) ∂P ∂Measure.pi (fun _ : Fin n => P) := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => P) 0).symm
  have hsymm : ∀ p : Ω × (Fin n → Ω),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0).symm p = Fin.cons p.1 p.2 :=
    fun p => Fin.insertNth_zero' p.1 p.2
  have h1 := hmp.lintegral_comp hH
  simp only [hsymm] at h1
  rw [← h1]
  refine lintegral_prod_symm' (fun p : Ω × (Fin n → Ω) => H (Fin.cons p.1 p.2)) ?_
  have h2 := hH.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0).symm.measurable
  simpa only [Function.comp_def, hsymm] using h2

theorem measurable_copies {𝒵 : Type*} [MeasurableSpace 𝒵] {Z : Ω → 𝒵} (hZ : Measurable Z) (n : ℕ) :
    Measurable fun (ω : Fin n → Ω) (i : Fin n) => Z (ω i) :=
  Measurable.of_eval fun i => hZ.comp (measurable_pi_apply i)

theorem copies_cons {Ω' 𝒵 : Type*} (Z : Ω' → 𝒵) {n : ℕ} (a : Ω') (ω : Fin n → Ω') :
    (fun i : Fin (n + 1) => Z ((Fin.cons a ω : Fin (n + 1) → Ω') i))
      = (Fin.cons (Z a) (fun i => Z (ω i)) : Fin (n + 1) → 𝒵) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem measurable_fin_cons (𝒵 : Type*) [MeasurableSpace 𝒵] (n : ℕ) :
    Measurable fun p : 𝒵 × (Fin n → 𝒵) => (Fin.cons p.1 p.2 : Fin (n + 1) → 𝒵) := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

/-- **Product bound for `n` independent copies.** -/
theorem lintegral_copies_mul_le {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} {Y : Ω → 𝒴} (hX : Measurable X)
    (hY : Measurable Y) {K : ℝ≥0∞}
    (h : ∀ (f : 𝒳 → ℝ≥0∞) (g : 𝒴 → ℝ≥0∞), Measurable f → Measurable g →
      ∫⁻ ω, f (X ω) * g (Y ω) ∂P ≤ K * ((∫⁻ ω, f (X ω) ∂P) * ∫⁻ ω, g (Y ω) ∂P)) (n : ℕ) :
    ∀ (F : (Fin n → 𝒳) → ℝ≥0∞) (G : (Fin n → 𝒴) → ℝ≥0∞), Measurable F → Measurable G →
      ∫⁻ ω, F (fun i => X (ω i)) * G (fun i => Y (ω i)) ∂Measure.pi (fun _ : Fin n => P)
        ≤ K ^ n * ((∫⁻ ω, F (fun i => X (ω i)) ∂Measure.pi (fun _ : Fin n => P))
          * ∫⁻ ω, G (fun i => Y (ω i)) ∂Measure.pi (fun _ : Fin n => P)) := by
  induction n with
  | zero =>
    intro F G _ _
    simp only [lintegral_unique, measure_univ, mul_one, pow_zero, one_mul]
    exact le_rfl
  | succ n ih =>
    intro F G hF hG
    have hmX := measurable_copies hX (n + 1)
    have hmY := measurable_copies hY (n + 1)
    -- the functions that remain after the first copy is integrated out
    let F' : (Fin n → 𝒳) → ℝ≥0∞ := fun x => ∫⁻ a, F (Fin.cons (X a) x) ∂P
    let G' : (Fin n → 𝒴) → ℝ≥0∞ := fun y => ∫⁻ a, G (Fin.cons (Y a) y) ∂P
    have hF' : Measurable F' := by
      refine Measurable.lintegral_prod_left' (f := fun p : Ω × (Fin n → 𝒳) =>
        F (Fin.cons (X p.1) p.2)) ?_
      exact hF.comp ((measurable_fin_cons 𝒳 n).comp ((hX.comp measurable_fst).prodMk measurable_snd))
    have hG' : Measurable G' := by
      refine Measurable.lintegral_prod_left' (f := fun p : Ω × (Fin n → 𝒴) =>
        G (Fin.cons (Y p.1) p.2)) ?_
      exact hG.comp ((measurable_fin_cons 𝒴 n).comp ((hY.comp measurable_fst).prodMk measurable_snd))
    have eF : ∫⁻ ω, F (fun i => X (ω i)) ∂Measure.pi (fun _ : Fin (n + 1) => P)
        = ∫⁻ ω, F' (fun i => X (ω i)) ∂Measure.pi (fun _ : Fin n => P) := by
      refine (lintegral_copies_succ P n (H := fun ω => F fun i => X (ω i)) (hF.comp hmX)).trans ?_
      simp only [copies_cons, F']
    have eG : ∫⁻ ω, G (fun i => Y (ω i)) ∂Measure.pi (fun _ : Fin (n + 1) => P)
        = ∫⁻ ω, G' (fun i => Y (ω i)) ∂Measure.pi (fun _ : Fin n => P) := by
      refine (lintegral_copies_succ P n (H := fun ω => G fun i => Y (ω i)) (hG.comp hmY)).trans ?_
      simp only [copies_cons, G']
    have eFG : ∫⁻ ω, F (fun i => X (ω i)) * G (fun i => Y (ω i))
          ∂Measure.pi (fun _ : Fin (n + 1) => P)
        = ∫⁻ ω, ∫⁻ a, F (Fin.cons (X a) fun i => X (ω i)) * G (Fin.cons (Y a) fun i => Y (ω i)) ∂P
          ∂Measure.pi (fun _ : Fin n => P) := by
      refine (lintegral_copies_succ P n (H := fun ω => F (fun i => X (ω i)) * G fun i => Y (ω i))
        ((hF.comp hmX).mul (hG.comp hmY))).trans ?_
      simp only [copies_cons]
    rw [eF, eG, eFG]
    calc _ ≤ ∫⁻ ω, K * (F' (fun i => X (ω i)) * G' (fun i => Y (ω i)))
            ∂Measure.pi (fun _ : Fin n => P) := by
          refine lintegral_mono fun ω => ?_
          exact h (fun x => F (Fin.cons x fun i => X (ω i))) (fun y => G (Fin.cons y fun i => Y (ω i)))
            (hF.comp ((measurable_fin_cons 𝒳 n).comp measurable_prodMk_right))
            (hG.comp ((measurable_fin_cons 𝒴 n).comp measurable_prodMk_right))
      _ = K * ∫⁻ ω, F' (fun i => X (ω i)) * G' (fun i => Y (ω i))
            ∂Measure.pi (fun _ : Fin n => P) := by
          refine lintegral_const_mul _ (Measurable.mul (hF'.comp ?_) (hG'.comp ?_))
          · exact measurable_copies hX n
          · exact measurable_copies hY n
      _ ≤ K * (K ^ n * ((∫⁻ ω, F' (fun i => X (ω i)) ∂Measure.pi (fun _ : Fin n => P))
            * ∫⁻ ω, G' (fun i => Y (ω i)) ∂Measure.pi (fun _ : Fin n => P))) := by
          gcongr
          exact ih F' G' hF' hG'
      _ = _ := by rw [pow_succ]; ring

end IsingMag
