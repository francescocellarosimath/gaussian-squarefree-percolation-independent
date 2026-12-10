# Mathematical statement review

The exact printed Lean statements and definitions are in
`statement_check.stdout.txt`; the commands used are in
`statement_check.input.txt`.

- The ambient ring is Mathlib's `GaussianInt`.
- A site is a nonzero Gaussian integer satisfying the standard `Squarefree`
  predicate. The root site has underlying value `1`.
- For a natural number `D`, distinct sites are adjacent when the complex
  Euclidean norm of their difference is at most `D`.
- `rootComponent D` is the set of sites reachable from `1` by finite graph
  paths.
- The main result supplies one natural `D` with `1 ≤ D` for which that set is
  infinite. The second result uses Mathlib's connected-component support. The
  third supplies reachable sites outside every natural radius, for one fixed
  `D`.

The source review compares `Main.lean`, `Graph.lean`, `Specification.lean`,
`Arithmetic.lean`, and `AngularRegions.lean` byte for byte with the completed
independent baseline. It also compares the statement prefixes of every
retained declaration. See `source_review.json`. No mathematical hypothesis
was added during polishing.

The full-project axiom audit checks transitive axiom dependencies for every
project declaration and permits only `propext`, `Classical.choice`, and
`Quot.sound`. The final three theorems' individual axiom lists are printed in
the statement record. Numerical bounds for `D` and unit-step percolation are
outside the formalized claim.
