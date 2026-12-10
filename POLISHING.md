# Source cleanup

The independent development includes a cleanup pass that removed unused local
facts and three unreferenced helper groups. The interpolation proof retains
its recursive midpoint-defect envelope, and the final theorem still follows
from the uniform tube estimate and finite block-covering contradiction.

The removed source declarations were six unused interpolation helpers in
`FiniteEnergy`, five unused cover/scale helpers in `FiniteCover`, and the
redundant `TubeCell.error`, `TubeCell.error_nonneg`, and `TubeCell.beta_nonneg`
interface in `TubeClosure`. The used flatness and energy estimates remain.

The root uses three entry imports whose transitive closure includes all 47
proof modules. The committed configuration treats warnings as errors and
includes the stronger tactic-aware unused-variable check.

The current documentation and comments describe the theorem and local
mathematical constructions directly. The three final theorem statements and
the mathematical proof tokens are preserved through this presentation cleanup.
The retained AXLE record and GitHub workflow identify and check the exact
current source. No claim of minimal proof size or measured speedup is made.
