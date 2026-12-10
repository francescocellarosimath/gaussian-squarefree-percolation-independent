# AXLE verification record

**Result: PASSED.** AXLE's `verify_proof` accepted the complete standalone
formalization on 10 December 2026 using Lean 4.37.0-rc1.

The verified theorem states that some natural D ≥ 1 gives an infinite
component containing 1 in the Euclidean distance graph on nonzero squarefree
Gaussian integers. Definitions of the graph and vertices are included in the
separate formal statement supplied to the checker.

The three main results are:

- `FreshGaussian.exists_infinite_component`
- `FreshGaussian.exists_infinite_connected_component`
- `FreshGaussian.exists_unbounded_reachable`

| Observed check | Result |
| --- | --- |
| `okay` | `true` |
| Failed declarations | None |
| Lean errors / warnings | 0 / 0 |
| Verification errors / warnings | 0 / 0 |
| Permitted unfinished lemmas | None |
| Additional axioms allowed | No |
| Cached service result | No |

The only allowed axioms are Lean's standard `propext`, `Classical.choice`,
and `Quot.sound`.

## Exact source and response

- Request ID: `1bad9f2a-8213-457e-8891-bd379e3845b1`
- Completed, UTC: `2026-12-10T13:45:05.747852+00:00`
- Candidate SHA-256: `ca2acb8e4e5767261f0294a8dbd4dfd86fa9f9535346dd7f084b2377e91279ae`
- Formal-statement SHA-256: `caf5a3e89d2b4f0e96224a707d8ad22bebd3493e0bf53ad48edad58e1751d4d4`
- Raw-response SHA-256: `b543a2ecdb6a70f8dc44a341ffb666f01423ef3c7f32940684307438597b208f`

[request.json](request.json) is the exact payload and
[response.json](response.json) is the unmodified server response.
[candidate.lean](candidate.lean) contains the complete submitted proof.
The checker returned the same code with one extra final newline, retained as
`processed_candidate.lean`.

The candidate contains all 47 proof modules plus the root module. The
[merge manifest](merge_manifest.json) records every modular source hash and
its corresponding lines. Each source body is preserved except for imports,
file-local section wrappers, and trailing whitespace.

`statement.lean` deliberately uses placeholders only to specify the three
verification targets. **The proof candidate contains no placeholders.**
No unfinished helper or additional axiom was permitted.

The pinned toolchain and dependency-file hashes are in
[source_configuration.json](source_configuration.json). The remote Mathlib
commit is not exposed by the service; its executor hashes remain in the raw
response. Reproduction commands are in [../REPRODUCE.md](../REPRODUCE.md).

This human-readable report summarizes the retained service response; the raw
record is the evidence of the observed verification.
