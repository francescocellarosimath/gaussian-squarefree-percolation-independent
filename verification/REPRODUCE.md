# Reproduce the proof checks

From the repository root, with the pinned Lean toolchain installed:

```sh
lake exe cache get
lake --wfail build FreshGaussian
bash scripts/audit.sh
lake env leanchecker --verbose FreshGaussian.Main
lake env leanchecker --verbose FreshGaussian
python3 scripts/check_verification.py
```

To regenerate the exact AXLE candidate and formal statement:

```sh
python3 verification/axle/generator.py --source . --destination /tmp/gaussian-axle-regenerated
```

The resulting `candidate.lean` and `statement.lean` must match the files in
`verification/axle/` byte for byte. The generator's default directory assumes
its original standalone layout, so specify `--source .` in this repository.

To request a new AXLE run using the exact retained payload:

```sh
curl --fail --show-error \
  -H "Content-Type: application/json" \
  --data-binary @verification/axle/request.json \
  https://axle.axiommath.ai/api/v1/verify_proof
```

That payload contains the recorded source. If the proof changes, regenerate
and replace the payload before asking AXLE to check the new source.

Optional additional exported-proof rechecks:

```sh
lake env leanexport FreshGaussian.Main -- \
  FreshGaussian.exists_infinite_component \
  FreshGaussian.exists_infinite_connected_component \
  FreshGaussian.exists_unbounded_reachable > main.export
lake env lean4lean --import main.export
lake env leanchecker-paranoid --from-export main.export
```

These commands use the official tools supplied with the pinned distribution.
The export is approximately 355 MB. Detailed observed logs, tool/source hashes,
commands, and exit statuses are preserved in `full_execution_records.zip`.
