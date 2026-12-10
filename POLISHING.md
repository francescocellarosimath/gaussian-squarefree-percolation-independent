# Polishing the independent proof

This revision starts from the completed independent FreshGaussian proof. The
supplied paper remains the mathematical specification. The earlier
DeepSeek-assisted Gaussian formalization, its repository and its archives were
not consulted or used. See [PROVENANCE.md](PROVENANCE.md).

The cleanup preserves all three closed theorem statements in
`FreshGaussian/Main.lean` and the stated paper results. It retains the existing
proof route: the recursive deviation envelope supplies interpolation energy,
`ParameterChoice` selects a scale from the actual `smallPrimeBudget`, and
`Main` combines the unconditional tube bound with the finite block-covering
argument. The paper-to-module correspondence remains in
[PROGRESS.md](PROGRESS.md).

## Removed declarations

Project-wide reference searches preceded deletion of the following 11 unused
generic helper declarations. Their alternative chains were not used by the
retained paper proofs.

| Module | Removed declarations |
| --- | --- |
| `FiniteEnergy` | `weighted_finite_cauchy_schwarz`, `finite_geometric_decay_bound`, `weighted_depth_sum_le_four`, `finite_schur_bound`, `finite_schur_bound_four`, `interpolation_energy_from_coefficients` |
| `FiniteCover` | `card_biUnion_le_card_mul_of_pointwise`, `smallCoverBudget`, `smallCoverBudget_ratio_le`, `exists_dyadic_scale_for_budget`, `exists_dyadic_scale_of_error_bound` |

The redundant `TubeClosure` interface consisting of `TubeCell.error`,
`TubeCell.error_nonneg`, and `TubeCell.beta_nonneg` was also removed after
checking references. The used `TubeCell.beta` and flatness/energy estimates
remain. Thus 14 declarations were removed in these three groups.

The pass also removes unused local facts, uses anonymous binders for irrelevant
case data, and makes selected uses of existing bounds explicit in proofs.
Unused imports of `Mathlib.Algebra.Ring.GeomSum` in `FiniteEnergy` and
`Mathlib.Tactic.FieldSimp` in `FiniteCover` were removed.

## Inventory

These are physical line counts, including comments and blank lines. The scope
is `FreshGaussian.lean` and the 47 files in `FreshGaussian/`; it excludes
Mathlib, documentation, configuration and verification records.

| Source | Independent baseline | Polished source | Reduction |
| --- | ---: | ---: | ---: |
| 47 proof modules | 10,416 | 10,224 | 192 |
| Root module | 51 | 7 | 44 |
| Total | 10,467 | 10,231 | 236 |

The polished total contains 9,223 nonblank lines and 1,008 blank lines. The
baseline contains 9,445 nonblank lines and 1,022 blank lines.

Exactly 18 of the 47 proof modules changed, plus the root module: 19 Lean source
files in total.

| Changed module | Baseline lines | Polished lines |
| --- | ---: | ---: |
| `BlockGeometry` | 312 | 312 |
| `BoundaryCycles` | 227 | 227 |
| `Curve` | 193 | 193 |
| `FiniteCover` | 265 | 196 |
| `FiniteEnergy` | 572 | 475 |
| `GaussianSieveDenominator` | 292 | 292 |
| `GaussianSieveRectangles` | 96 | 97 |
| `GlobalEnergy` | 479 | 478 |
| `IntegerGrids` | 317 | 318 |
| `LatticeRegions` | 220 | 220 |
| `MainAssembly` | 100 | 99 |
| `PrimeCountSieve` | 272 | 271 |
| `PrimeCounts` | 488 | 489 |
| `ReciprocalBudget` | 266 | 263 |
| `SieveAlgebra` | 696 | 696 |
| `TubeBands` | 356 | 352 |
| `TubeClosure` | 382 | 365 |
| `TubeLocalPrimes` | 377 | 375 |

The root now directly imports `Main`, `AngularRegions`, and `Specification`.
Their transitive import closure includes every local proof module: 47 modules,
or 48 compiled modules including the root. This keeps the angular paper result
and specification checks in the default build alongside the final theorem.

## Validation

The committed Lake configuration now enables
`linter.unusedVariables.analyzeTactics = true` and `warningAsError = true` by
default. The lint option is a bare dotted TOML key under `[leanOptions]`.
The pinned toolchain, Mathlib revision and dependency lockfile remain the
reproduction inputs.

The full strict build passed with no warning lines. The transitive axiom audit passed for 1,601 project declarations with only `propext`, `Classical.choice`, and `Quot.sound`. All three final statements were checked. Official kernel replay of the main module and all 48 project modules passed, as did the `lean4lean` and paranoid checks of a freshly generated three-theorem export.

The new records in `verification/` identify the checked source and tool hashes.
All nine dependency revisions and source URLs match the committed lockfile;
the dependency checkouts were clean. The copied baseline verification records
have been replaced by the observed results for this revision.

The line counts describe this scoped cleanup. It preserves the qualitative
finite-D theorem without calculating a numerical D or claiming unit-step
percolation.
