# Meaning of the formal theorem

- The ambient ring is Mathlib's `GaussianInt`.
- A site is a nonzero Gaussian integer satisfying Mathlib's standard
  `Squarefree` predicate. The distinguished root is the site with value `1`.
- For a natural number `D`, two distinct sites are adjacent exactly when the
  complex Euclidean norm of their difference is at most `D`.
- `rootComponent D` consists of all vertices reachable from `1` by finite
  paths in that graph.
- The main theorem proves that this set is infinite for some `D ≥ 1`.
- Equivalent forms use Mathlib's connected-component support and reachable
  vertices beyond every natural radius, for one fixed `D`.

The definitions are in `FreshGaussian/Arithmetic.lean` and
`FreshGaussian/Graph.lean`; the three closed results are in
`FreshGaussian/Main.lean`. Their printed types are in
`statement_check.stdout.txt`, and the commands for printing them are in
`statement_check.input.txt`.

The external verification compares the complete proof against a separate
formal statement that includes these definitions. The standard-axiom audit
and kernel replay are also run by the GitHub workflow. No numerical bound
for `D`, and no assertion that `D = 1` works, is part of the formal claim.
