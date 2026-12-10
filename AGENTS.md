# Formalization maintenance rules

- Mathematical specification: the theorem in `README.md`, the exact graph and
  vertex definitions in `FreshGaussian/Arithmetic.lean` and
  `FreshGaussian/Graph.lean`, and the three closed results in
  `FreshGaussian/Main.lean`.
- Preserve the actual standard `GaussianInt` and `Squarefree` objects and the
  Euclidean distance adjacency. Do not weaken the theorem or add hypotheses
  when repairing a build.
- Standard Lean, Mathlib, their documentation, and general-purpose proof tools
  may be used. The recorded independent implementation did not use the earlier
  Gaussian percolation proof as a dependency.
- Accepted proof source must contain no `sorry`, `admit`, custom axioms, unsafe
  proofs, or native-evaluation axioms. The only allowed transitive axioms are
  `propext`, `Classical.choice`, and `Quot.sound`.
- `verification/axle/statement.lean` contains target placeholders for the AXLE
  interface only. It is not accepted proof source or part of the default
  library target. Never use its placeholders as proved lemmas.
- Keep the pinned toolchain and dependency lockfile when reproducing recorded
  checks. Compile completed modules and the root with warnings as errors and
  `linter.unusedVariables.analyzeTactics` enabled; audit transitive axioms.
- Remove genuine unused local facts. Make implicit automation uses explicit when
  practical; do not silence diagnostics through blanket underscore renaming or
  disabled linters. Anonymous binders are appropriate for irrelevant case data.
- Delete a helper chain only after checking that retained results do not use it.
- Source edits, including comment edits, change source hashes. Regenerate the
  standalone AXLE candidate and its source manifest, obtain a new verification
  where needed, and update the integrity records. Do not alter a raw server
  response to make it appear to certify different source.
- Report actual commands and observed outcomes. A target proposition or a
  conditional interface is not an unconditional proof until all inputs are
  discharged by proved results.
