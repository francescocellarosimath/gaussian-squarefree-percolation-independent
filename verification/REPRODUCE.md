# Reproduce the verification

From the repository root with the pinned Lean toolchain installed:

```sh
lake exe cache get
lake --wfail build FreshGaussian
bash scripts/audit.sh
lake env leanchecker --verbose FreshGaussian
python3 scripts/check_verification.py
```

Regenerate the standalone AXLE candidate and formal statement:

```sh
python3 verification/axle/generator.py --source . --destination /tmp/gaussian-axle-regenerated
```

These files should match the corresponding `candidate.lean` and `statement.lean`
in `verification/axle/` byte for byte.

To repeat the external check using the retained exact payload:

```sh
curl --fail --show-error \
  -H "Content-Type: application/json" \
  --data-binary @verification/axle/request.json \
  https://axle.axiommath.ai/api/v1/verify_proof
```

The response must have `okay: true`, empty `failed_declarations`, and no
compiler or verification errors. The recorded run also had no warnings.
A request contains a fixed source snapshot; update it if the proof changes.

The `statement.lean` placeholders specify the target statements for the
service; they are not part of the proof candidate or the built Lean library.
