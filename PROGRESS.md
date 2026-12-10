# Proof organization

The main result is `FreshGaussian.exists_infinite_component` in
[Main.lean](FreshGaussian/Main.lean). Its connected-component and unbounded
finite-reachability formulations are proved in the same file.

## Module map

| Part | Modules | Main output |
| --- | --- | --- |
| Gaussian arithmetic | Arithmetic, Representatives, ReciprocalBudget | Standard squarefreeness, canonical associates, prime-square witnesses, lattice separation, and a finite reciprocal budget of at most $3/4$ |
| Finite counting | PrimeCounts, SquareLatticeCount | Prime and divisor populations, harmonic estimates, and square-lattice counts |
| Lattice geometry | LatticeRegionsCells, LatticeRegions, LatticeRegionsMultiples, LatticeRegionsStrips | Fundamental cells, exact area/count relations, and rotated-rectangle discrepancy |
| Angular sieve | SieveAlgebra, SieveWeights, GaussianSieve, GaussianSieveDenominator, GaussianSieveUpper, GaussianSieveScale, GaussianSieveRectangles, AngularRegions | Finite Selberg weights, a logarithmic denominator, and uniform angular prime counts |
| Choice of scale | PrimeCountSieve, ParameterChoice | Prime-count bounds, a small-prime cover estimate, and one sufficiently large dyadic block size |
| Integer-grid interpolation | IntegerGrids, FiniteEnergy, TreeSubset, Curve, GlobalEnergy | Two-grid capture and interpolation energy for finite shifted-grid families |
| Tube incidences | SquareDirections, TubeQuotientShells, TubeIncidence, TubeLocalPrimes, TubeActiveCells, TubeBands, TubeEnergy, TubeSummation, TubeClosure | Ordered witnesses, gap packing, local prime bounds, and a uniform linear repeat-incidence estimate |
| Finite boundaries | BoundaryCharge, BoundaryCycles, BlockGeometry, BlockBoundary, BlockWalkBounds, BlockCoordinates, BlockCurve, BlockTubeGeometry, BlockCertificate | A closed boundary trail, signed crossing charge, geometric bounds, and the lift from blocks to the squarefree graph |
| Completion | FiniteCover, MainAssembly, Main, Graph, Specification | The finite covering contradiction and the infinite component containing $1$ |

The root imports `Main`, `AngularRegions`, and `Specification`; their transitive
closure includes all 47 proof modules.

## Main argument

Partition the Gaussian lattice into square blocks of side $H$. A block is good
when it contains a squarefree site. If the root good-block component were
finite, its boundary would provide $b$ bad blocks containing $bH^2$
nonsquarefree sites beside a closed trail of length $L\le4Hb$.

Small prime squares cover at most $(3/4+o(1))bH^2$ sites. The tube-incidence
estimate controls the contribution of the remaining prime squares by $O(L)$.
A sufficiently large fixed $H$ makes these two covers too small to contain
all $bH^2$ sites. Thus the good-block component is infinite. Its squarefree
sites lie in one distance-$3H$ component containing $1$.

Every estimate needed in this argument is proved in the local modules. The
formal result is qualitative and does not supply a numerical value of $D$.
The exact checked source and execution outcomes are identified in the
[verification directory](verification/README.md).
