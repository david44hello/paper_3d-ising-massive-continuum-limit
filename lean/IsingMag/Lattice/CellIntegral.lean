-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PointSteps
public import IsingMag.Lattice.FieldMaps

/-!
# Integrals of functions of the sites `⌊R x⌋`

The points `x` with `⌊R x⌋ = z` form a cube of side `1 / R`.  So the integral of a summable function of
the sites `⌊R y i⌋` is its sum over the lattice, divided by `R ^ (3 k)`.  In the same way the smeared
sums of a spin configuration are integrals of step functions.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

/-- If all fibres of a map to a countable set have the same measure `v`, then integrals of functions of
the image are sums. -/
theorem integral_comp_of_fibers {X Z : Type*} [MeasurableSpace X] {ν : Measure X} [Countable Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {F : X → Z} (hF : Measurable F) {v : ℝ}
    (hv : 0 ≤ v) (hfib : ∀ z, ν (F ⁻¹' {z}) = ENNReal.ofReal v) {G : Z → ℝ} (hG : Summable G) :
    ∫ x, G (F x) ∂ν = v * ∑' z, G z := by
  have hmap : ν.map F = ENNReal.ofReal v • Measure.count := by
    refine Measure.ext_of_singleton fun z => ?_
    rw [Measure.map_apply hF (measurableSet_singleton z), hfib, Measure.smul_apply,
      Measure.count_singleton, smul_eq_mul, mul_one]
  have hint : Integrable G (Measure.count : Measure Z) :=
    integrable_count_iff.mpr hG.norm
  rw [← integral_map (φ := F) (f := G) hF.aemeasurable
    (Measurable.of_discrete (f := G)).aestronglyMeasurable, hmap, integral_smul_measure,
    integral_countable hint, ENNReal.toReal_ofReal hv, smul_eq_mul]
  congr 1
  refine tsum_congr fun z => ?_
  rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]

theorem measurable_latticePoint (R : ℝ) : Measurable (latticePoint R) := by
  refine measurable_pi_iff.mpr fun c => ?_
  change Measurable fun x : Space => ⌊R * x c⌋
  refine Int.measurable_floor.comp (measurable_const.mul ?_)
  fun_prop

/-- The points with `⌊R x⌋ = z` have volume `1 / R³`. -/
theorem volume_latticePoint {R : ℝ} (hR : 0 < R) (z : Site) :
    volume (latticePoint R ⁻¹' {z}) = ENNReal.ofReal (R ^ 3)⁻¹ := by
  have hbox : latticePoint R ⁻¹' {z} = (WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹'
      (univ.pi fun i => Ico ((z i : ℝ) / R) ((z i + 1) / R)) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_univ_pi, mem_Ico, funext_iff, latticePoint,
      Int.floor_eq_iff, div_le_iff₀ hR, lt_div_iff₀ hR, mul_comm R]
  have hcube : MeasurableSet (univ.pi fun i => Ico ((z i : ℝ) / R) ((z i + 1) / R)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [hbox, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hcube.nullMeasurableSet,
    Real.volume_pi_Ico]
  have hside : ∀ i, ((z i : ℝ) + 1) / R - (z i : ℝ) / R = R⁻¹ := fun i => by field_simp; ring
  simp only [hside, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity), inv_pow]

/-- **The integral of a summable function of the sites `⌊R y i⌋`.** -/
theorem cell_integral : CellIntegral := by
  intro k R hR G hG
  have hR0 : 0 < R := by linarith
  have hfib : ∀ z : Fin k → Site, volume ((latticeTuple R : (Fin k → Space) → Fin k → Site) ⁻¹' {z})
      = ENNReal.ofReal (R ^ (3 * k))⁻¹ := by
    intro z
    have hset : (latticeTuple R : (Fin k → Space) → Fin k → Site) ⁻¹' {z}
        = univ.pi fun i => latticePoint R ⁻¹' {z i} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_univ_pi, funext_iff (f := latticeTuple R x),
        latticeTuple]
    rw [hset, volume_pi_pi]
    simp only [volume_latticePoint hR0, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity), inv_pow, ← pow_mul]
  have hmeas : Measurable (latticeTuple R : (Fin k → Space) → Fin k → Site) :=
    measurable_pi_iff.mpr fun i => (measurable_latticePoint R).comp (measurable_pi_apply i)
  rw [integral_comp_of_fibers hmeas (by positivity) hfib hG]
  rw [div_eq_inv_mul]

theorem rounded_eq (R : ℝ) (x : Space) : rounded R x = scaled R (latticePoint R x) := rfl

end IsingMag
