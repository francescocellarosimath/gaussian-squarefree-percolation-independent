# Provenance and independence

This repository contains a second implementation of the theorem stated in
[README.md](README.md): some bounded Euclidean step gives an infinite component
containing $1$ among the nonzero squarefree Gaussian integers.

The independent development began on 10 December 2026. The earlier
DeepSeek-assisted Gaussian percolation Lean source, its repository and its
publication archives were not consulted, copied, imported, or used as proof
dependencies during that development. Standard Lean and Mathlib supplied
general library facts and infrastructure. The new local modules use the
`FreshGaussian` namespace.

The implementation was generated with **Codex assistance**. Its mathematical
meaning is specified by the definitions in `Arithmetic.lean` and `Graph.lean`
and the three closed theorem declarations in `Main.lean`.

The public repository focuses on those formal statements, their complete
proofs, and reproducible verification. Source comments describe the mathematical
objects directly. Documentation cleanup preserves the non-comment mathematical
tokens; verification records must nevertheless identify the current exact
source bytes.

The current AXLE record is stored under `verification/axle/`, with a manifest
relating its standalone candidate to the modular files. The GitHub workflow
independently builds, audits, and replays the proof. A verification result from
a different source revision must not be presented as a new result for changed
source.
