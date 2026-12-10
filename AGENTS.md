# Independent formalization rules

- Mathematical specification: only `paper/gaussian_squarefree_qualitative.tex` and the accompanying PDF.
- Standard Lean and Mathlib sources, documentation, and standard general-purpose proof tools may be used.
- Do not inspect, download, copy, import, or consult the earlier Gaussian percolation formalization, its GitHub repository, or its publication archives.
- Earlier conversation may identify the paper, but supplies no accepted proof code.
- No `sorry`, `admit`, custom axioms, unsafe proofs, or native-evaluation axioms in accepted source.
- Only completed modules enter the root import and accepted build. Record outstanding mathematical obligations in `PROGRESS.md`; do not substitute them with axioms.
- Compile each completed module and the root with warnings treated as errors. Audit transitive axioms.
- The main percolation theorem remains unproved until its actual unconditional Lean proof is present and checked. A definition naming the target is not a proof.

# Polishing scope

This is a separate polishing copy of the completed independent FreshGaussian project. That completed independent source is the authorized baseline. The prohibited earlier formalization means the DeepSeek-assisted Gaussian proof, not this independent baseline.

- Preserve all three closed Main theorem statements and the stated paper results.
- Enable `linter.unusedVariables.analyzeTactics` and keep warnings as errors.
- Remove genuinely unused local facts. If a fact is used implicitly by automation, make that use explicit when practical. Do not silence unused-variable diagnostics by blindly prefixing names with underscores.
- Anonymous case binders are appropriate when an induction or decomposition introduces mathematically irrelevant data; remove the name or use `_` there.
- Delete alternative helper chains only after proving no retained result uses them.
- Each editing agent owns its assigned files only. Report exact changes and strict compile outcomes.
