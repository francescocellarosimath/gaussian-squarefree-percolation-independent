# Verification of the formal theorem

The theorem is stated in the repository README and proved in
[Main.lean](../FreshGaussian/Main.lean). The complete modular proof has
47 files in `FreshGaussian/`, plus the root `FreshGaussian.lean`.
A [verification overview](FINAL_VERIFICATION.json) lists the targets, pinned
build environment, and current external verification record.

## AXLE

The current AXLE verification record is in [axle/](axle/):

- [Readable report](axle/README.md)
- [Exact request](axle/request.json)
- [Raw response](axle/response.json)
- [Verification summary](axle/verification_summary.json)
- [Source map and hashes](axle/merge_manifest.json)

The candidate combines all proof modules into one standalone Lean file.
It contains no unfinished lemmas. The separate `statement.lean` file uses
placeholders only to identify the verification targets required by AXLE.
No such placeholder is permitted in the actual proof.

`python3 scripts/check_verification.py` checks that the modular source,
pinned build configuration, standalone candidate, and retained AXLE response
correspond. It checks the stored record and does not request a new service run.

## GitHub and local checks

The **Lean verification** workflow builds the proof with warnings treated as
errors, audits all project declarations against the three standard Lean
axioms, and replays the Lean kernel. The actual runs and logs are available
under the repository's Actions tab.

The [printed definitions and theorem types](statement_check.stdout.txt)
make the graph model explicit. Their [input commands](statement_check.input.txt)
can be run again with the pinned Lean toolchain.

A [definition review](DEFINITION_REVIEW.md) explains the statement in words.
The [retained standard-axiom audit](axiom_audit.stdout.json) records the same
allowed axioms; the workflow reruns that audit on the current source.

See [REPRODUCE.md](REPRODUCE.md) for reproduction commands.
