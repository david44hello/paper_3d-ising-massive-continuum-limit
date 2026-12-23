# Kernel axiom audit

Lean reported dependencies for 12 distinct declarations in 12 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 4.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `IsingMag.boxExpect_overlap_nonneg` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.dingSongSunComparison` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.exists_bond_vector` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.exists_star_bounds` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.exists_thermalMoments` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.exists_unitBounds` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.length_scales` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.local_temperature` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.massive_limit` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.massive_scaling_limit` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.nonlinear_response` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.simple_first_energy` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
