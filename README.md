# Gaussian squarefree percolation: Lean verification

[![Lean verification](https://github.com/francescocellarosimath/gaussian-squarefree-percolation-independent/actions/workflows/lean.yml/badge.svg)](https://github.com/francescocellarosimath/gaussian-squarefree-percolation-independent/actions/workflows/lean.yml)

## The theorem

A Gaussian integer is a complex number $a+bi$ with $a,b\in\mathbb Z$.
It is **squarefree** if it is not divisible by the square of any Gaussian
prime. For a natural number $D\ge1$, form a graph whose vertices are the
nonzero squarefree Gaussian integers. Join two distinct vertices when their
usual Euclidean distance in the complex plane is at most $D$.

> **Theorem.** For some finite $D$, the connected component containing $1$
> is infinite.

Equivalently, one fixed step bound $D$ allows finite paths of squarefree
Gaussian integers from $1$ to points arbitrarily far from the origin.
The theorem is qualitative: this formalization does not give a numerical
value of $D$ or prove that $D=1$ works.

This repository shares the theorem's Lean formalization and its verification
records. It is a separate implementation from the
[earlier formalization](https://github.com/francescocellarosimath/gaussian-squarefree-percolation).
Both prove the same theorem. See [PROVENANCE.md](PROVENANCE.md) for the
implementation's independence and AI assistance.

## Formal statements

The three closed results are proved in [Main.lean](FreshGaussian/Main.lean):

- `FreshGaussian.exists_infinite_component`: the root's reachable set is
  infinite for some natural $D\ge1$.
- `FreshGaussian.exists_infinite_connected_component`: the same conclusion
  using Mathlib's standard connected component.
- `FreshGaussian.exists_unbounded_reachable`: for one fixed $D$, finite paths
  from $1$ reach beyond every natural radius.

The graph and its vertices are defined in [Graph.lean](FreshGaussian/Graph.lean)
and [Arithmetic.lean](FreshGaussian/Arithmetic.lean). Squarefreeness uses
Mathlib's standard predicate on `GaussianInt`; adjacency uses the complex
Euclidean norm. The development has 47 proof modules plus the root
`FreshGaussian.lean`. A [module map](PROGRESS.md) describes the proof structure.

## Verification

The **Lean verification** GitHub Actions workflow builds the proof with
warnings as errors, audits its transitive axioms, replays the Lean kernel,
and checks correspondence between the modular source and the retained AXLE
record. The badge above links to the actual workflow status.

The complete proof permits only the standard Lean axioms `propext`,
`Classical.choice`, and `Quot.sound`. It contains no `sorry`, custom axioms,
or permitted unfinished lemmas.

AXLE accepted this exact source on 10 December 2026 with no errors, warnings,
or failed declarations. Request ID: `1bad9f2a-8213-457e-8891-bd379e3845b1`.

The [AXLE report](verification/axle/README.md),
[raw server response](verification/axle/response.json), and
[verification overview](verification/README.md) identify the exact checked
source and observed outcome. AXLE checks a standalone representation of all
proof modules; the [merge manifest](verification/axle/merge_manifest.json)
records the source hashes and generated line map.

`verification/axle/statement.lean` uses placeholders only to specify AXLE's
verification targets. It is not the proof. The complete submitted proof is
`verification/axle/candidate.lean`. The target file is outside the default
Lean library build.

## Build locally

Install the official Elan toolchain manager and run these commands from the
repository root:

```sh
lake exe cache get
lake --wfail build FreshGaussian
bash scripts/audit.sh
lake env leanchecker --verbose FreshGaussian
python3 scripts/check_verification.py
```

Lean is pinned to `leanprover/lean4:v4.37.0-rc1`, an official release candidate.
Mathlib is pinned to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`; all nine
dependency revisions are fixed in `lake-manifest.json`. Retain these pins to
reproduce this version. The configuration enables `warningAsError` and
`linter.unusedVariables.analyzeTactics`.

The verification-integrity script uses Python's standard library and checks
the stored AXLE record; it does not issue a new external verification.
Additional commands are in [verification/REPRODUCE.md](verification/REPRODUCE.md).
The optional `bash scripts/bootstrap.sh` installs the checked official Linux
x86_64 toolchain; on macOS, use Elan.

## Repository use

The workflow runs on pushes, pull requests, and manual runs, and needs no AXLE
API key. [UPLOAD_TO_GITHUB.md](UPLOAD_TO_GITHUB.md) explains how to preserve the
folder layout and hidden `.github` workflow when uploading through the website.

## License

[Apache License 2.0](LICENSE), matching the earlier repository.
