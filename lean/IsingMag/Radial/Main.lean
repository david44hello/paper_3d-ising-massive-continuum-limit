-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Radial.Assembly
public import IsingMag.Radial.CommonEigenvector
public import IsingMag.Radial.Mixing
public import IsingMag.Radial.NoSecondVector
public import IsingMag.Radial.OverlapExists
public import IsingMag.Radial.ShellOperators
public import IsingMag.Radial.Spaces

/-!
# Theorem 2.1

The first positive even energy of the radial space of the critical field is simple.
-/

@[expose] public section

namespace IsingMag

/-- **Theorem 2.1.** -/
theorem first_energy_is_simple : SimpleFirstEnergy :=
  simple_first_energy_of (fun Δ => test_maps Δ) (fun _ hin => poly_integrable hin)
    (fun _ hin _ f => criticalMoment_eq hin f) (fun _ hin hcorr => poly_invariance hin hcorr)
    (fun _ hin => field_mixing hin) (fun _ hint hinv hmix => shell_operators hint hinv hmix)
    (fun _ hint hinv => scaling_contraction hint hinv)
    (fun _ hmaps hint hmom _ _ _ _ hvec => exists_realization_one hmaps hint hmom hvec)
    (fun _ hint _ _ _ Ψ hΨ => exists_realization_two hint Ψ hΨ)
    (fun _ hin hcorr => overlap_field_exists hin hcorr (separated_mixing hin))
    common_eigenvector first_energy_primary no_second_vector

end IsingMag
