# Audit notes

- `CLAIM_MAP.tsv` lists every numbered result of version 2 of the paper. The four theorems and Proposition 5.2 have a Lean declaration that is compared with its statement. For some steps of the proof the map names the library's own version and says how it differs. Steps without a declaration have the entry `NOT MAPPED`. The column `scope_class` names the hypotheses.
- `ThermalInputs`, `ResponseBounds`, `BondRule` and `RadialSetup` in this column are no further assumptions of these five. The first collects four of the printed results, and the library derives the other three.
- `AUDIT.md` is Lean's own report on the axioms of these declarations. `scripts/check.sh` makes the report again and compares.
- `RegistryChallenge.lean` repeats the definitions of `IsingMag/Definitions.lean` and adds the five theorems without proofs.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
