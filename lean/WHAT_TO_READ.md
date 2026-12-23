# What to read in this Lean 4 formalization

The four theorems and Proposition 5.2 of *3D Ising Field Theory Proven Unique with a Mass Gap Above the Curie Point* are proved here for the nearest-neighbour Ising model on ℤ³ itself: finite Gibbs weights on ±1 spins, their infinite-volume limits and the laws of the rescaled spin field. The hypotheses are printed results of three other papers, listed below. No step of this paper is a hypothesis. Every proof uses only the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. The numbers of sections, lemmas and propositions are those of version 2 of the paper.

## The main results

| Paper | Lean | Statement |
|---|---|---|
| Theorem 1.1 | `IsingMag.massive_limit` | `IsMassiveLimit` |
| Theorem 1.2 | `IsingMag.nonlinear_response` | `HasNonlinearResponse` |
| Theorem 2.1 | `IsingMag.simple_first_energy` | `SimpleFirstEnergy` |
| Theorem 7.1 | `IsingMag.length_scales` | `LengthScales` |
| Proposition 5.2 | `IsingMag.local_temperature` | `LocalTemperature` |

These five results stand in `IsingMag/Paper/MainTheorems.lean`. To check what is claimed, read them and `IsingMag/Definitions.lean`, which contains every definition they use, the hypotheses and the five statements. Its only import is Mathlib. `RegistryChallenge.lean` has the same definitions and the five theorems in one file.

Theorem 1.2 is proved for every limit law with the properties of Theorem 1.1. `massive_scaling_limit` puts both together for one law.

Proposition 5.2 is the last sentence of the abstract of version 2: at the critical coupling a local change of the temperature acts to every order through one scalar field. The correlation `c` of spins and scalars is fixed up to null sets. The paper has it at all distinct points, by Theorem 36.1 of Huang.

## The inputs

`PrintedResults Δ` lists all hypotheses of Theorems 1.1, 1.2 and 7.1 and of Proposition 5.2. In Lean each of these four statements assumes the whole list. The proof of Proposition 5.2 uses only the first twelve rows, the proof of Theorem 7.1 all but `ThermalOscillation`. Theorem 2.1 assumes only the first six rows and the first four clauses of `radial`, and they stand in its statement. The table gives the numbers of version 2 of Huang's paper. Where they differ, the number of version 1 follows in brackets.

| Lean | Printed in | Content |
|---|---|---|
| `ZeroFieldLimit` | Huang, Theorem 1.1 | At the critical coupling all joint moments of the rescaled spin converge, `1/2 < Δ < 3/4`, the two-point function of the limit is a constant times abs(x − y)^(−2Δ), the limit is Euclidean invariant, and its fourth cumulant is strictly negative on nonzero nonnegative tests with compact support. |
| `PlusBoundaryBound` | Huang, Theorem 14.8, (14.18) [Theorem 14.4] | The mean of a central spin with plus boundary at distance `r ≥ 1` is at most a constant times the square root of `A_r`. |
| `PairAverageBound` | Huang, (3.9) [(4.20)] | The critical pair function at maximum distance `r ≥ 1` is comparable to the average `A_r`. |
| `AverageRatioBound` | Huang, (1.4) from (5.13) [(7.12)] | Power bounds for the ratios `A_r / A_L`. |
| `WeakOdds` | Huang, Corollary 14.10 | Bounds for the joint law of two separated sets of spins in finite free boxes with arbitrary fields and couplings between 0 and the critical one. |
| `CriticalCorrelations` | Huang, Theorem 1.1 and (35.1) | The critical moments have locally integrable densities, real analytic at distinct points, they are covariant under inversion, and radial reflection is positive. |
| `DiscreteEnergies` | Huang, Theorem 35.5 [Theorem 35.4] | The radial Hamiltonian has pure point spectrum in `[0, ∞)` with finite multiplicities and no finite accumulation point. |
| `FirstStates` | Huang, Lemma 35.3 [Lemma 35.2] | The even energies above the vacuum are at least `2Δ`. The least odd energy is `Δ`, with one state. |
| `ConformalGenerators` | Huang, (35.11) and (35.12) | Translations, special conformal generators and rotations act on the energy vectors with the usual commutator. |
| `ScalarAtFirstEnergy` | Goel, Proposition 3.1 | At the first positive even energy some invariant vector couples to a pair of spins. |
| `BondLower` | Goel, Theorem 1.1 | A lower bound for the covariance of two critical bonds, and `1 < E < 2.71`. |
| `SimpleTransport` | Goel, Lemma 3.2 | One step of the transport of even functions between two rings, for multiplicity one, with a lower bound for a variance from its proof. |
| `ThermalOscillation` | Goel, Lemma 2.3, (2.2) | An oscillation bound for increasing functions below the critical coupling. |
| `FiniteReadings` | Goel, Lemma 2.6, (2.8) | The state factorizes through finitely many readings of the field in a collar, up to a small error. |
| `StableTail` | Goel, Proposition 6.1, (6.2) | Exponential decay of the pair function beyond a stable radius. |
| `PlusPinBound` | Goel, (6.4), a displayed estimate with its proof | The effect of plus spins in a cube on a far spin. |
| `FiniteSusceptibility` | Duminil-Copin and Tassion, Theorem 2.1 (2) | The pair function is summable for 0 ≤ β < β_c. |

- Huang: T. C. Huang, *Construction of the three-dimensional Ising conformal field theory*, [Hexagon 2612.02399v2](https://hexagonmath.org/2612.02399v2).
- Goel: D. Goel, *Thermal critical exponents and hyperscaling proved for 3D Ising magnets*, [Hexagon 2612.03280v1](https://hexagonmath.org/2612.03280v1). This is an earlier paper of the same author.
- Duminil-Copin and Tassion: *A new proof of the sharpness of the phase transition for Bernoulli percolation and the Ising model*, [arXiv:1502.03050v2](https://arxiv.org/abs/1502.03050v2).

`Δ` is a parameter. `ZeroFieldLimit` fixes it, because it states the two-point function. Several inputs say less than their source: `SimpleTransport` is only the case of a simple energy, which Theorem 2.1 supplies, `ScalarAtFirstEnergy` leaves out the word primary, and the last four rows before `FiniteSusceptibility` are for one coupling on all bonds. The comments in `Definitions.lean` name these restrictions.

The library proves the correlation inequalities that it uses: Griffiths, Griffiths–Hurst–Sherman, Aizenman's tree bound in a form with blocks (`Units/TreeBound.lean`), the comparison theorem of Ding, Song and Sun for finite fields (`Lattice/DingSongSun.lean`), and the finite Lee–Yang theorem (`Proofs/LeeYang.lean`).

## How the objects are defined

- **Coupling and time.** The paper writes `t = β_c − β`. Lean writes limits along `𝓝[<] criticalCoupling`, that is `β ↑ β_c`. `criticalCoupling` is the infimum of the couplings `β ≥ 0` at which the mean of the central spin with plus boundary stays away from zero as the box grows.
- **States.** `fieldState β g` is the limit of the Gibbs laws of free cubes with the field `g`. For `β` below and close to `β_c` the theorems state that the limit exists for constant fields. At `β_c` Proposition 5.2 states it for the field 0.
- **Lengths.** `thermalChi`, `thermalLength` and `thermalMass` are `χ`, `ξ` and `1 / ξ_exp`. Theorem 7.1 says that the sums converge and that the limit exists, for `β < β_c` close to `β_c`.
- **The first loss.** `firstLoss β δ` is `N`, the first integer through which the pair function is not stable at the tolerance `δ`, and 0 if there is none, and `cubeSum r` is `U_r = r³ A_r`.
- **The field.** `thermalLaw β` is the law of `𝒳_t` on real tempered distributions with the strong dual topology (`StrongField`). `strongField s R σ` is the distribution `f ↦ s⁻¹ ∑ f(z / R) σ_z` for `R ≥ 1`. It exists by `exists_smear`, and `strongField_apply` gives its values. `magneticLimit 0` is the critical field, on the space with the pointwise topology (`TemperedField`). Both spaces have the same elements and the same Borel sets (`strongMeasurableEquiv`).
- **The gap.** `HasMassGap μ m` says that there is a Hilbert space with the scalar product of reflection positivity and a semigroup that translates in the first coordinate, such that the only invariant vectors are the multiples of the vacuum, and on the orthogonal complement of the vacuum the norm at time `u` is exactly `exp (−m u)`. The generator itself is not constructed.
- **The connected functions.** `IsReducedCumulant μ k U` says that the integrable function `U` of `k` differences is the connected `(k + 1)`-point function of `μ`, tested against products of Schwartz functions.
- **The radial space.** `IsRadialSpace Δ vec` describes the Hilbert space of radial reflection positivity by the vectors `vec k f` of products of smeared spins in the unit ball. Energies, spin parity, rotations and the word primary are stated through the pairings with these vectors. That the space is complete is a separate hypothesis. This is the real part of Huang's radial space, with functions of the field in the ball in place of germs on a sphere (Lemma 35.2 there). A vector is called primary if its pairings do not change when the product is moved inside the ball, which says that the special conformal generators annihilate it.
- **The scalar field.** `bondNorm r` is `d_r`, the norm of the prediction of a centred critical bond (the bond minus its mean) from the spins at Euclidean distance `> r`, written as the largest covariance with a local function of them of second moment at most one. The vector `v` of Theorem 2.1 enters through its variable `V` on the unit sphere (`IsSphereVariable`): a bounded function of the critical field outside the unit ball whose means with products of smears are the pairings of `v`. The local scalar field at `y` on the scale `ε` is `ε^(−E) V` of the field about `y` on this scale (`zoomField`), and `IsScalarCorrelation` says that `c` is the connected correlation of the product of the spins with `k` such fields, for every `ε` that keeps them apart. The conditions `E[V²] = 1` and `C > 0` for the coupling to two spins fix `V`. The paper takes `v` as a unit vector. This is the same normalization by the Markov property, but Lean states only `E[V²] = 1`.
- **Units of the critical field.** The unit is `s_R` (`criticalScale`), not the normalization (2.1) of the paper. So the critical field and the constant `C` of the coupling in Theorem 2.1 differ from those of the paper by positive factors.

Limits are written with Lean's `limUnder`, which has an arbitrary value if a limit does not exist. A sum or an integral that does not converge has the value 0. For `β` below and close to `β_c` the theorems exclude these cases: `state`, `critical_field`, `length_atTop` and the integrability of the moments are clauses of Theorem 1.1, `state_exists`, `pressure_exists` and `is_derivative` are clauses of Theorem 1.2, and the sums and the limit of the lengths converge by Theorem 7.1.

## Differences from the text of the paper

The statements are those of the paper. Several proofs take another route.

- **Theorem 2.1.** The overlap field of two copies is used only through bounded functions of its mollified smears (`Radial/FilterFamily.lean`). They are bounded operators of the radial space by a repeated Cauchy–Schwarz inequality and uniform mixing (`Radial/ShellOperators.lean`), so no local fields, sphere germs or operator products are needed. A lemma on cones gives the common eigenvector (`Radial/Cone.lean`, for Lemma 2.4). The last step replaces the pairing with single points by an identity of Wronskian type (`Radial/PointWronskian.lean`, `Radial/NoSecondVector.lean`).
- **Section 3.** The prediction of a bond is taken from the spins on the rim of a Euclidean ball (`Thermal/Coupling.lean`).
- **Section 4.** The induction runs in a finite cube under the law of the infinite-volume state, over shifted dyadic grids, with an average over the shifts and square-free series in finitely many variables (`Star/CellSetup.lean`, `Star/RandomShift.lean`).
- **Sections 5 and 6.** The tests are smooth, and the ball of bonds has a smooth weight. The unit of the temperature is `r³` times the covariance of a bond with the square of a smeared spin (`Limit/BondRule.lean`). For Theorem 1.1 it is enough that the exponent of this unit lies within 1/100 of `3 − E`. The proof of Proposition 5.2 shows that it is `3 − E` (`BondRule.exponent_eq` in `Scalar/SphereVector.lean`). The moments are continued from the critical coupling by the bounds on all derivatives (`Limit/TaylorLimit.lean`).
- **Proposition 5.2.** The rim of a ball around one bond predicts it by one polynomial in smears, up to a small error in square mean (`Scalar/RimPoly.lean`). The limit is the variable `V`. The correlation is found as the weak limit of the lattice cumulants away from coinciding points (`Scalar/WeakLimit.lean`), and the bounds of Section 4 on close positions give its integrability against the tests, with the scalars in the ball. The tests and the sharp ball are those of the paper (`Scalar/RoughLimit.lean`). Point fields and operator products are not used.
- **Theorem 7.1.** The proof is different. The paper adapts the current estimates of *Thermal critical exponents and hyperscaling proved for 3D Ising magnets* (Lemma 7.2, Propositions 7.3 and 7.4 here). In Lean the susceptibility enters through the linear functional that sums the covariances with all far pairs of spins (`Units/ResponseNorm.lean`). A tree bound with blocks bounds it from below at large scales (`Units/ResponseLower.lean`). If a single bond did not see a fixed share of it, a limit at the critical point would give a vector that is orthogonal to the vector of Theorem 2.1 for all overlaps, and there is none (`Units/ReturnProof.lean`). A differential inequality for the susceptibility ends the proof (`Units/ChiBounds.lean`).
- **The gap.** The recursion over the distance of Section 8.2 is carried out for a general family of couplings and scales (`Limit/GapFamily.lean`, `Limit/GapRecursion.lean`).
- **Theorem 1.2.** The connected functions of the limit law are found from smeared fields and one integrable majorant (`Limit/ResponseDensity.lean`).

## Where the steps of the proof are

| Paper | Lean files | What stands there |
|---|---|---|
| Section 2 | folder `Radial` | the radial space, the overlap field, the common eigenvector, the end of the proof |
| Section 3 | folder `Thermal` | the prediction of a bond, its power bounds, the unit of the temperature at the first loss |
| Section 4 | folder `Star` | the sums of cumulants over all positions, close positions |
| Sections 5 and 6 | `Limit/BondPolynomialMain.lean`, `Limit/SeparatedLimit.lean`, `Limit/FarSum.lean`, `Limit/BallLimit.lean`, `Limit/ThermalLimit.lean` | one bond as a polynomial, the derivatives at the critical coupling, the convergence of all moments |
| Proposition 5.2 | folder `Scalar`, at the end `Scalar/LocalTemperature.lean` | the variable of a bond, separated bonds, the correlation of spins and scalars, the derivatives in a ball |
| Section 7 | folder `Units` | the susceptibility and both lengths at the scale of the first loss |
| Section 8 | `Limit/MassiveTheorem.lean`, `Limit/StrongMoments.lean`, `Limit/GapLimit.lean` | the limit law in the strong topology, its symmetries, short distances, the gap |
| Section 9 | `Limit/ResponseState.lean`, `Limit/ResponseDensity.lean`, `Limit/ResponseFourth.lean` | the equation of state, the nonlinear responses, the fourth order |
| Tools | folders `Lattice` and `Proofs` | states in a field, correlation inequalities, reflection positivity, the Hilbert space of the time evolution |

Most files of the folders `Lattice` and `Proofs` come from the [Lean library](https://github.com/david44hello/paper_3d-ising-magnetic-mass-gap/tree/v3.01/lean) of the paper *Any Magnetic Field Opens a 3D Ising Mass Gap and Pins Down Critical Exponents*. In the comments of these two folders the numbers of theorems and formulas are those of that paper.

## How to check

`./scripts/check.sh` builds the library from the sources, scans them, and prints the axioms of the mapped declarations.

Written with the help of AI.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
