# Gaussian squarefree percolation — AXLE verification record

**Result: PASSED.** AXLE's `verify_proof` accepted the independently formalized
qualitative percolation theorem on 10 December 2026, using **Lean 4.37.0-rc1**.

The mathematical statement is that some natural D ≥ 1 gives an infinite
component containing 1 in the graph of nonzero squarefree Gaussian integers,
where distinct vertices are joined when their Euclidean distance is at most D.

| Check | Observed result |
| --- | --- |
| AXLE `okay` | `true` |
| Failed declarations | None |
| Lean compiler errors / warnings | 0 / 0 |
| AXLE verification errors / warnings | 0 / 0 |
| Permitted unfinished lemmas | None |
| Additional statement axioms allowed | No |
| Native bit-vector axioms allowed | No |
| Cached verification response | No |

Three main declarations were checked against independently stated graph
definitions and their exact theorem statements:

- `FreshGaussian.exists_infinite_component`
- `FreshGaussian.exists_infinite_connected_component`
- `FreshGaussian.exists_unbounded_reachable`

The candidate contains **all 47 proof modules**, plus the root module, combined
into one file. Each original module body is enclosed in a section to preserve
its local scope. Imports are replaced by AXLE's cached `import Mathlib`.
The merge manifest records every original file hash and its corresponding
lines in the submitted file. The mathematical proof bodies were retained;
trailing whitespace was removed. AXLE returned the same code with one extra
final newline.

## Compiler and formatting

The original modular package passed an ordinary warnings-as-errors Lake build
with the official `leanprover/lean4:v4.37.0-rc1` toolchain. It also passed the
standard-axiom audit and the kernel/export replay checks described in its own
verification directory. This toolchain is an official release candidate.

The AXLE candidate explicitly enables `warningAsError` and the stronger
tactic-aware unused-variable linter. Its compilation produced no warnings.
Basic source formatting is consistent: UTF-8, LF line endings, no tabs, and
final newlines. The modular source has one harmless trailing-space line and
14 lines longer than 100 characters. This is not a claim that every optional
Mathlib contribution-style, header, documentation, or naming check has run.
Those stylistic conventions are separate from compiler acceptance.

## Exact verification record

- AXLE request ID: `0b6dae25-ade7-4b57-862f-5a26f9a03aa1`
- Environment: `lean-4.37.0-rc1`
- Completed, UTC: `2026-12-10T12:26:30.905514+00:00`
- Submitted candidate SHA-256: `b750703249652502d68e218d14642e6a082d80aff74c4f8b72717a9442b88fb9`
- Formal statement SHA-256: `caf5a3e89d2b4f0e96224a707d8ad22bebd3493e0bf53ad48edad58e1751d4d4`
- Raw AXLE response SHA-256: `bfdcb949117ad6cf0c664e373a48bc8c7615676c16ebaa970c34c9af1e532200`
- Original modular archive SHA-256: `e38239a80008c69212c6d44be15d9c0974f23b2c1187b64bc2c0e7948afa14a3`

The accompanying ZIP contains the complete raw response, exact request,
submitted and processed Lean files, merge manifest and generator, summary,
and the original modular project ZIP. `statement.lean` deliberately uses
`sorry` only to identify the three verification targets, as required by the
AXLE interface. **The proof candidate contains no such placeholders.**

The remote Mathlib commit is not exposed by AXLE's environment listing; the
response retains the service's executor image and artifact hashes. The
original modular package retains its exact Mathlib commit and dependency
lockfile. Use that modular package for the standard local or GitHub build.

This report was prepared by Codex from the retained AXLE API response. The
request identifier and raw server response are the verification record.

## Reproduction

Regenerate the standalone files from the extracted modular project:

```sh
python3 generator.py --source /path/to/extracted/GaussianSquarefree_Polished --destination ./regenerated
```

This command was tested; it reproduces the exact submitted candidate and
formal statement byte for byte. Submit `request.json` as JSON to:

```sh
curl --fail --show-error \
  -H "Content-Type: application/json" \
  --data-binary @request.json \
  https://axle.axiommath.ai/api/v1/verify_proof
```

The returned response must have `okay: true`, empty `failed_declarations`,
and no errors in either message group. The exact observed run also had no
warnings. The source archive itself contains portable local build commands.
