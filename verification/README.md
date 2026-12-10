# Verification records

The current proof's 48 modular Lean source files are unchanged from the
polished source accepted by the recorded local checks and represented in the
successful AXLE submission. Publication changes concern documentation,
workflow configuration, packaging, and shell-script invocation only.

## AXLE

The complete retained AXLE bundle is in [axle/](axle/). Its original bytes,
including request, response, candidate, statement, merge manifest, and source
archive, are preserved. See its [report](axle/README.md),
[raw response](axle/response.json), and [summary](axle/verification_summary.json).

`python3 scripts/check_verification.py`, run from the repository root, checks
that the current modular sources still match the recorded source hashes and
that the retained request/response and candidate correspond. This checks the
stored record, not a new AXLE service run.

The three `sorry` placeholders in `axle/statement.lean` specify target statements
for the AXLE interface. They are not part of the proof candidate or the default
Lean library target. No unfinished lemma was permitted in the submitted proof.

## Local compiler, axiom audit, and kernel replay

- [Final local-check summary](FINAL_VERIFICATION.json)
- [Axiom audit](axiom_audit.stdout.json)
- [Printed mathematical definitions and theorem statements](statement_check.stdout.txt)
- [Commands used to print those statements](statement_check.input.txt)
- [Definition review](DEFINITION_REVIEW.md)
- [Complete raw execution records](full_execution_records.zip)

All 38 raw local-check files are retained in the execution-record archive,
with their original paths and bytes. Extract that archive into a separate
folder to inspect the original layout. The visible summary copies are supplied
for convenient reading; relative paths inside historical JSON records refer
to that original layout, and absolute paths identify the observed workspace.

The large proof export is reproducible and its hash is recorded, but its
approximately 355 MB of data is omitted. The full original modular-source ZIP
is preserved at `axle/GaussianSquarefree_Polished.zip`.

The records are execution evidence; no signed certificate is asserted.
