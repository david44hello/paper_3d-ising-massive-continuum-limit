-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Limit.ResponseState

/-!
# The nonlinear response of the massive scaling limit

`exists_nonlinearResponse`: Theorem 1.2, for a limit law with the properties `ThermalFamily`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

/-- **Theorem 1.2** for a limit law `𝒳` with the properties `ThermalFamily`. -/
theorem exists_nonlinearResponse {𝒳 : ProbabilityMeasure StrongField} {Δ : ℝ} (h : ThermalFamily 𝒳)
    (hin : CriticalInputs Δ) : ∃ 𝓜 : ℝ → ℝ, HasNonlinearResponse 𝒳 𝓜 := by
  obtain ⟨c₀, C₀, hc₀, -, hpoint⟩ := h.exists_point hin
  obtain ⟨𝓜, hmono, hlip, hzero, hmag, hpress⟩ := h.exists_equation_of_state hin
  refine ⟨𝓜, ?_, ?_, hmono.monotoneOn _, hlip.lipschitzOnWith, hzero, ?_, hmag, hpress, ?_,
    fun j hj => h.exists_response hin hj, h.fourth_neg hin⟩
  · filter_upwards [hpoint] with β hβ u
    exact tendsto_boxLaw hβ.nonneg hβ.plus (fun _ => u) eventually_cube_subset
      fun _ => Eventually.of_forall fun _ _ _ => rfl
  · filter_upwards [hpoint] with β hβ u
    obtain ⟨P, hP⟩ := exists_pressure hβ.nonneg hβ.plus
    exact tendsto_nhds_limUnder ⟨P u, hP u⟩
  · filter_upwards [hpoint] with β hβ using resp_hasDerivAt_pressure hβ.nonneg hβ.plus
  · filter_upwards [hpoint] with β hβ n
    obtain ⟨A, hA, hle⟩ := hβ.exists_pair_le
    refine (resp_contDiff_pressure hβ.nonneg hβ.plus (div_pos hc₀ hβ.length_pos) hA (fun x => ?_)
      n).contDiffAt
    refine (hle x).trans (le_of_eq ?_)
    congr 2
    ring

end IsingMag
