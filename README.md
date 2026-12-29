# The 3D Ising Model Has One Scaling Limit Just Above the Curie Point, with a Mass Gap

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/TCMOX.STEPC  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25767368  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25438017  
**Hexagon Math:** https://hexagonmath.org/2612.07009

## Abstract

In units of its correlation length, the three-dimensional Ising model is expected to converge to one random field as the temperature approaches its critical value from above. Critical exponents were proved to exist there, but the convergence remained open. We prove that the nearest-neighbor model on the cubic lattice has exactly one scaling limit as the temperature decreases to its critical value at zero magnetic field. The limit is not Gaussian, it has a positive and finite mass gap, and at short distances it looks like the critical Ising field. In a weak magnetic field the rescaled magnetization converges to one curve, and at zero field all dimensionless nonlinear susceptibilities converge. The key step is that at the critical point the even local field of lowest positive dimension is unique up to a constant factor. We deduce that a local change of the temperature at criticality acts, to every order, through the one corresponding scalar field.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_3d-ising-massive-continuum-limit/tree/main/lean (the main theorems are checked with lake comparator using nanoda 0.4.32). Theorems 1.1, 1.2, 2.1 and 7.1 and Proposition 5.2, the last sentence of the abstract, are proved, with no step of this paper assumed, from seventeen printed results of three other papers, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Nine are from T. C. Huang, "Construction of the three-dimensional Ising conformal field theory" (Hexagon 2612.02399v2): two parts of Theorem 1.1, one of them with (35.1), then (1.4), (3.9), (14.18), Corollary 14.10, Lemma 35.3, Theorem 35.5, and (35.11) with (35.12). Seven are from an earlier paper of the author (Hexagon 2612.03280v1): parts of Theorem 1.1 and of Lemmas 2.3, 2.6 and 3.2, Proposition 3.1, (6.2) and (6.4). One is Theorem 2.1(2) of Duminil-Copin and Tassion (arXiv:1502.03050v2). Proposition 5.2 differs in two points: the vector v is normalized by E[V^2] = 1 for its variable V (in print it is a unit vector), and the scalar correlation is fixed up to null sets (the paper has it at all distinct points). The other propositions and lemmas are steps of the proofs. Lean proves its own versions of the steps that it uses, and several proofs, among them the one of Theorem 7.1, take another route. Lemma 7.2 and Propositions 7.3 and 7.4 are not used and not formalized. Versions 1 and 2 had the title '3D Ising Field Theory Proven Unique with a Mass Gap Above the Curie Point'. The two short bounds in the Discussion of version 3 are not formalized, and Theorem 2.1 of Duminil-Copin and Tassion, which version 3 cites from arXiv version 3, reads the same there.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000196&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_3d-ising-massive-continuum-limit/

## Contents

- `paper/3d_ising_massive_continuum_limit_v3.pdf`: the paper (v3, 50 pages).
- `paper/3d_ising_massive_continuum_limit_v3.tex`: its LaTeX source.
- `paper/fig_pair.pdf, paper/fig_plane.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-ising-massive-continuum-limit/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 04:10:47 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980876** (`2026-12-20 04:35:24 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-ising-massive-continuum-limit/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-ising-massive-continuum-limit/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 05:06:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981399** (`2026-12-24 05:59:36 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-ising-massive-continuum-limit/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-ising-massive-continuum-limit/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 20:07:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982210** (`2026-12-29 20:41:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
