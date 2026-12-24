-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Objects

/-!
# Unequal couplings, and the printed results on the critical bond

* `IsCoupling b₀ b₁ J`: symmetric nearest-neighbour couplings with values in `[b₀, b₁]`.
* `couplingLaw J Λ g`, `couplingState J`: the Gibbs law of a free box and the zero-field state.
* `BondLower`, `WeakOdds`, `SimpleTransport`: the printed results that the proofs use for these laws.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

theorem couplingLaw_coupling (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) :
    couplingLaw (coupling β) Λ g = boxLaw β Λ g := rfl

theorem couplingState_coupling (β : ℝ) : couplingState (coupling β) = fieldState β 0 := rfl

end IsingMag
