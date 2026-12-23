-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Response

/-!
# Reversal of all spins

The infinite-volume state at the field `-g` is the state at `g` with all spins reversed.  So the
pair covariance, the lattice mass and the decay rate of the critical model are even functions of the
field.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

/-- The configuration with all spins reversed. -/
def flipSpins (σ : Site → Bool) : Site → Bool := fun x => !σ x

theorem measurable_flipSpins : Measurable flipSpins :=
  measurable_pi_iff.mpr fun x => (measurable_of_countable not).comp (measurable_pi_apply x)

theorem spin_flipSpins (σ : Site → Bool) (x : Site) : spin (flipSpins σ x) = -spin (σ x) :=
  spin_not (σ x)

/-- Reversing the field of a finite model reverses the spins. -/
theorem gibbsMean_flip {V : Type*} [Fintype V] [DecidableEq V] (J : V → V → ℝ) (g : V → ℝ)
    (F : (V → Bool) → ℝ) :
    gibbsMean J (fun v => -g v) F = gibbsMean J g fun σ => F fun v => !σ v := by
  have hflip : Function.Involutive (fun (σ : V → Bool) v => !σ v) := fun σ => by
    funext v; simp
  have hnum : ∑ σ : V → Bool, weight J (fun v => -g v) σ * F σ
      = ∑ σ : V → Bool, weight J g σ * F fun v => !σ v := by
    rw [← Equiv.sum_comp hflip.toPerm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change weight J (fun v => -g v) (fun v => !σ v) * F (fun v => !σ v) = _
    rw [weight_flip]
  have hden : partitionFn J (fun v => -g v) = partitionFn J g := by
    unfold partitionFn
    rw [← Equiv.sum_comp hflip.toPerm]
    exact Finset.sum_congr rfl fun σ _ => weight_flip J g σ
  unfold gibbsMean
  rw [hnum, hden]

/-- In a box that contains all spins on which `F` depends, reversing the field reverses the
spins. -/
theorem boxExpect_flip (β : ℝ) {Λ : Finset Site} (g : Site → ℝ) {F : (Site → Bool) → ℝ}
    (hF : DependsOn F (Λ : Set Site)) :
    boxExpect β Λ (fun x => -g x) F = boxExpect β Λ g fun σ => F (flipSpins σ) := by
  unfold boxExpect
  rw [gibbsMean_flip (fun u v : Λ => coupling β u v) (fun u : Λ => g u)]
  refine congrArg _ (funext fun σ => hF fun x hx => ?_)
  have hx' : x ∈ Λ := hx
  simp only [extend, flipSpins, hx', dite_true]

theorem IsLocal.flip {F : (Site → Bool) → ℝ} (hF : IsLocal F) :
    IsLocal fun σ => F (flipSpins σ) := by
  obtain ⟨m, hm⟩ := hF
  exact ⟨m, fun σ τ h => hm fun x hx => congrArg not (h x hx)⟩

section State

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- The state at the field `-g` is the image of the state at `g` under the reversal of all
spins. -/
theorem fieldState_flip (g : Site → ℝ) :
    (fieldState β g).map flipSpins = fieldState β fun x => -g x := by
  refine law_ext_of_local fun F hF => ?_
  rw [ProbabilityMeasure.toMeasure_map, integral_map measurable_flipSpins.aemeasurable
    hF.continuous.aestronglyMeasurable]
  obtain ⟨m, hm⟩ := id hF
  refine tendsto_nhds_unique (tendsto_boxExpect_cube hβ hplus g hF.flip.continuous)
    ((tendsto_boxExpect_cube hβ hplus (fun x => -g x) hF.continuous).congr' ?_)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact boxExpect_flip β g fun σ τ h => hm fun x hx => h x (cube_mono hn hx)

/-- Expectations at the reversed field. -/
theorem stateExpect_flip (g : Site → ℝ) {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    stateExpect β (fun x => -g x) F = stateExpect β g fun σ => F (flipSpins σ) := by
  rw [stateExpect, ← fieldState_flip hβ hplus, ProbabilityMeasure.toMeasure_map,
    integral_map measurable_flipSpins.aemeasurable hF.aestronglyMeasurable]
  rfl

end State

section Critical

variable (hplus : Tendsto (plusMean criticalCoupling) atTop (𝓝 0))

include hplus

end Critical

end IsingMag
