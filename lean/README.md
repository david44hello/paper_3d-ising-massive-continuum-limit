<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000196](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000196&version=1).**

The formalized main theorems are proved, given cited theorems from the literature (cited inputs and scope exceptions listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_3d-ising-massive-continuum-limit/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: 3D Ising field theory above the Curie point

The paper's link is on the [front page of this repository](../README.md).

- **Comparison.** `RegistryChallenge.lean` states the four theorems and Proposition 5.2 with all their definitions, using only Mathlib. The proofs of the five are left open for the comparison. `RegistrySolution.lean` gives access to the proofs in the library, and `comparator.json` names the theorems.
- **Library.** `IsingMag/` proves them. The hypotheses are printed results of three other papers on the same model: T. C. Huang ([Hexagon 2612.02399v2](https://hexagonmath.org/2612.02399v2)), an earlier paper of the same author ([Hexagon 2612.03280v1](https://hexagonmath.org/2612.03280v1)), and H. Duminil-Copin and V. Tassion ([arXiv:1502.03050v2](https://arxiv.org/abs/1502.03050v2)). No step of the paper itself is a hypothesis. The proofs use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

[WHAT_TO_READ.md](WHAT_TO_READ.md) lists the inputs and says where the statements and definitions are, and where the Lean proof takes another route than the text.

## How to verify

Install [elan](https://github.com/leanprover/elan), which selects the Lean version of `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected last line:

```text
PASS Build, source scan and mapped declaration audit.
```

To compare the five theorems with their statements:

```bash
lake comparator --config=comparator.json
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
