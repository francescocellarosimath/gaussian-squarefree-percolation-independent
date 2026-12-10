# Complete independent formalization

**The qualitative percolation theorem is proved.**

The closed, unconditional result is `FreshGaussian.exists_infinite_component`
in `FreshGaussian/Main.lean`. Its standard Mathlib connected-component and
unbounded finite-reachability formulations are proved there as well.

## Correspondence with the paper

| Part | Modules | Checked result |
| --- | --- | --- |
| Gaussian arithmetic | Arithmetic, Representatives, ReciprocalBudget | Standard squarefreeness, canonical associates, prime-square witness/cutoff, lattice separation, exact finite reciprocal budget ≤3/4 |
| Finite counting | PrimeCounts, SquareLatticeCount | Actual finite prime/divisor populations, crude linear counts, harmonic bound, and square-lattice count with exact leading coefficient 1 |
| Lattice geometry | LatticeRegionsCells, LatticeRegions, LatticeRegionsMultiples, LatticeRegionsStrips | Gaussian fundamental cells, exact volume/count relation, uniform rotated-rectangle discrepancy for every Gaussian divisor |
| Angular sieve | SieveAlgebra, SieveWeights, GaussianSieve, GaussianSieveDenominator, GaussianSieveUpper, GaussianSieveScale, GaussianSieveRectangles, AngularRegions | Actual Selberg weights bounded by 1, logarithmic denominator, unconditional rectangle/strip prime counts and the paper's wrapped circular angular estimate |
| Prime bands and head cover | PrimeCountSieve, SquareLatticeCount, ParameterChoice | Unconditional P(X) ≪ X/logX, actual small-prime cover ratio, one sufficiently large dyadic block scale |
| Integer-grid interpolation | IntegerGrids, FiniteEnergy, TreeSubset, Curve, GlobalEnergy | Full two-grid capture and actual interpolation energy for arbitrary finite shifted-grid families, with real-time deviation control |
| Tube incidences | SquareDirections, TubeQuotientShells, TubeIncidence, TubeLocalPrimes, TubeActiveCells, TubeBands, TubeEnergy, TubeSummation, TubeClosure | Actual ordered tube witnesses, gap assignment/packing, local angular counts, finite band sums, global energy and unconditional uniform linear repeat-incidence bound |
| Finite boundaries | BoundaryCharge, BoundaryCycles, BlockGeometry, BlockBoundary, BlockWalkBounds, BlockCoordinates, BlockCurve, BlockTubeGeometry, BlockCertificate | Actual bad-block boundary, balanced canceled edges, nonzero-crossing closed trail, geometric tube/radius bounds, and the block-to-squarefree-graph lift |
| Final proof | FiniteCover, MainAssembly, Main, Graph, Specification | Actual finite covering contradiction and unconditional infinite component at 1; equivalent finite-path statement |

The root has three direct entry imports, `Main`, `AngularRegions`, and
`Specification`, whose transitive closure includes all 47 local proof modules.
The polished-source verification record gives the checked source hashes and
audit count in `verification/FINAL_VERIFICATION.json`. Detailed local execution
records are preserved in `verification/full_execution_records.zip`.

## Faithful changes of presentation

- Angular annuli are enclosed by thin rotated rectangles, whose discrepancy has an exact area main term. The resulting actual circular angular bound has absolute constants C0=16384 and T0=65536. These are intermediate constants, not a numerical percolation bound.
- The sieve denominator is bounded using square-times-squarefree factorization and the already-proved reciprocal budget. This yields G(R) ≥ log(R)/7 and avoids repeated infinite geometric-factor bookkeeping.
- A finite recursive deviation envelope gives interpolation energy ≤3N on the auxiliary tree, hence the paper's 4N bound. A proved embedding handles arbitrary finite families and negative grid endpoints.
- The tube's quadratic angular restriction is converted to two rectangles by a unit square-root rotation. This avoids argument-unwrapping bookkeeping in that step.
- The band bound and sector bound are kept as separate interfaces. The low bands use only the band bound, avoiding the previously discussed loss of information in a displayed minimum with an external error term.
- A coarser absolute flatness budget 280N suffices. No optimized numerical D is sought.
- The small cover uses an inclusive norm cutoff q≤Q. The possible overlap with q≥Q in the large-prime family is harmless in the finite union bound.

## Polishing revision

This revision preserves the three closed theorem statements in `Main.lean` and
the stated paper results. It removes unreferenced generic helper chains in
`FiniteEnergy` and `FiniteCover`, a redundant error interface in `TubeClosure`,
and unused local facts and binders. The retained interpolation proof uses the
recursive deviation envelope. The final scale still comes from the actual
`smallPrimeBudget` through `ParameterChoice`, and `Main` discharges
`LargePrimeTubeBound` using `exists_tube_incidence_bound`.

Tactic-aware unused-variable linting and warnings as errors are now enabled in
the committed Lake configuration. [POLISHING.md](POLISHING.md) records the exact
cleanup inventory and source-line comparison.

## Remaining mathematical obligations

None for the stated qualitative theorem. No numerical value of D or unit-step
percolation claim is made. Verification applies to the finite-D existence
statement exactly as defined and reviewed. The full strict rebuild of the
polished source passed with no warning lines. Its transitive axiom audit
passed for 1,601 project declarations using only the three standard axioms.
The final-statement check, whole-project kernel replay, and both exported-proof
checks passed. Fresh source hashes and execution records are in `verification/`.
