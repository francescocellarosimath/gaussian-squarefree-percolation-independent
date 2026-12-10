# Gaussian squarefree percolation: an independent Lean proof

[![Lean verification](https://github.com/francescocellarosimath/gaussian-squarefree-percolation-independent/actions/workflows/lean.yml/badge.svg)](https://github.com/francescocellarosimath/gaussian-squarefree-percolation-independent/actions/workflows/lean.yml)

This project formalizes the following theorem:

> There exists a natural number D ≥ 1 such that the connected component of 1
> is infinite in the graph on nonzero squarefree Gaussian integers, with an
> edge between distinct vertices whose Euclidean distance is at most D.

This is a separate implementation from the
[earlier formalization](https://github.com/francescocellarosimath/gaussian-squarefree-percolation).
It was developed independently from the accompanying mathematical paper,
using standard Lean and Mathlib. Both implementations establish the same
qualitative theorem. This version does not compute a numerical D or prove D=1.
See [provenance](PROVENANCE.md) for the development's sources and AI assistance.

## Main theorem and proof

The three closed results are proved in [Main.lean](FreshGaussian/Main.lean):

- `FreshGaussian.exists_infinite_component`
- `FreshGaussian.exists_infinite_connected_component`
- `FreshGaussian.exists_unbounded_reachable`

The source consists of 47 proof modules and the root `FreshGaussian.lean`.
The final theorem uses proved arithmetic, sieve, interpolation, tube-incidence,
and boundary results. The [proof map](PROGRESS.md) gives their correspondence
with the [paper](paper/gaussian_squarefree_qualitative.pdf)
([TeX](paper/gaussian_squarefree_qualitative.tex)).

## Recorded verification

| Check | Result |
| --- | --- |
| Official Lean build, warnings as errors | Passed |
| Stronger tactic-aware unused-variable linter | Passed |
| Transitive standard-axiom audit | 1,601 project declarations; zero violations |
| Official kernel replay | All 48 compiled project modules passed |
| Exported proof checks | lean4lean and paranoid checker passed |
| AXLE `verify_proof`, 10 December 2026 | Passed for all three main theorems; no errors or warnings |

The only allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`.
The actual proof contains no `sorry`, custom axioms, or permitted unfinished
lemmas. The fresh AXLE request ID is
`0b6dae25-ade7-4b57-862f-5a26f9a03aa1`.

Read the [AXLE report](verification/axle/README.md),
[raw response](verification/axle/response.json), and
[verification overview](verification/README.md).
AXLE checked a generated standalone representation of all proof modules;
the [merge manifest](verification/axle/merge_manifest.json) relates it to the
modular source byte hashes. The file `verification/axle/statement.lean` uses
placeholders solely to specify AXLE's target statements; it is not the proof.
The complete candidate is `verification/axle/candidate.lean`.

These are recorded execution results. The GitHub Actions badge reports the
separate build run on GitHub after this repository is uploaded.

## Build locally

Install the official Elan toolchain manager, open a terminal in this directory,
and run:

```sh
lake exe cache get
lake --wfail build FreshGaussian
bash scripts/audit.sh
lake env leanchecker --verbose FreshGaussian
python3 scripts/check_verification.py
```

Lean is pinned to `leanprover/lean4:v4.37.0-rc1`, an official release candidate.
Mathlib is pinned to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, and all nine
dependency revisions are pinned in `lake-manifest.json`. Retain these files
when reproducing the recorded version. The Lake configuration enables
`warningAsError` and `linter.unusedVariables.analyzeTactics`.

The verification-integrity script uses only Python's standard library. It
checks correspondence with the retained AXLE record; it does not contact AXLE
or issue a new external verification.

The optional `bash scripts/bootstrap.sh` installs the checked official Linux
x86_64 toolchain. On macOS, use Elan. More details are in
[verification/REPRODUCE.md](verification/REPRODUCE.md).

## GitHub Actions

The workflow **Lean verification** runs on pushes, pull requests, and manual
runs. It checks source/record correspondence, builds the modular proof,
audits its axioms, and replays the Lean kernel. It uses pinned action revisions.
It does not require an AXLE API key.

If uploading through the website, follow [UPLOAD_TO_GITHUB.md](UPLOAD_TO_GITHUB.md),
including the step that uploads `.github/workflows/lean.yml`.

## License

[Apache License 2.0](LICENSE), matching the earlier repository.
