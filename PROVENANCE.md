# Provenance and independence

The mathematical input is `paper/gaussian_squarefree_qualitative.tex` and the
accompanying PDF, dated 7 December 2026. Their exact hashes are retained in
`paper/SOURCE.json`. The input paper has not been altered.

This separate Lean development began at the user's request on 10 December 2026.
The earlier DeepSeek-assisted Gaussian percolation Lean source, its GitHub
repository and its publication archives were not consulted, copied, imported
or used as dependencies. Implementation agents were instructed to work only
from the paper, standard Lean/Mathlib and modules newly proved in this
development.

The official Lean/Mathlib pins supply general library facts and infrastructure.
No proof from the prohibited earlier project is imported. All local proof files
use the `FreshGaussian` namespace. The proof was generated with Codex assistance.

The first saved checkpoint was incomplete. This completed package supersedes
it for proving the qualitative theorem; the earlier checkpoint remains a
separate historical artifact. No earlier AXLE receipt is used as evidence for
this independent proof.

This polishing copy uses the completed independent FreshGaussian development
as its authorized baseline. It is a cleanup of that proved source, preserving
all three closed declarations in `FreshGaussian/Main.lean` and the stated paper
results. It does not use the prohibited earlier DeepSeek-assisted proof.
The changes and exact source-line comparison are recorded in `POLISHING.md`.

The full strict build passed with no warning lines. The transitive axiom audit passed for 1,601 project declarations with only `propext`, `Classical.choice`, and `Quot.sound`. All three final statements were checked. Official kernel replay of the main module and all 48 project modules passed, as did the `lean4lean` and paranoid checks of a freshly generated three-theorem export.

Regenerated records in `verification/` identify the exact source hashes and
observed outcomes for this revision. The baseline verification records are not
used as evidence for the changed source. No GitHub upload or GitHub Actions run
of this independent project is asserted.
