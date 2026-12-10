# Upload the Lean verification to GitHub

Repository name:

```text
gaussian-squarefree-percolation-independent
```

Suggested description:

> Independent Lean verification of Gaussian squarefree percolation, with AXLE records and automated Lean checks.

## Preserve the layout

Unzip the package and open the extracted repository folder. Upload its
**contents**, not the ZIP or enclosing folder. The repository root must contain
`lean-toolchain`, `lakefile.toml`, `FreshGaussian.lean`, and the `FreshGaussian`
folder directly. Include the `scripts` and `verification` folders.

On macOS, **Command–Shift–Period** shows hidden files. Include `.github`,
`.gitignore`, and `.gitattributes`. The automatic workflow is stored at
`.github/workflows/lean.yml`.

## First upload

If creating a new repository, use **Public** to make the proof accessible.
Leave the initial README, .gitignore, and license options off because the
package supplies those files. SHA-1 matches the existing repository format.

Choose **uploading an existing file**, or **Add file → Upload files** in an
existing repository. Drag in the extracted folder's contents, preserving
subfolders, then commit them to the default branch. Keep each browser upload
within GitHub's 100-file batch limit.

For an update, commit the changed files and remove files that are no longer
part of the package. Uploading a replacement folder does not automatically
delete obsolete repository files.

## Check the workflow

Open **Actions → Lean verification**. The workflow checks source/AXLE record
correspondence, compiles the proof, audits its axioms, and replays the Lean
kernel. A successful run is shown by a green check.

If the workflow is missing, choose **Add file → Create new file** and enter:

```text
.github/workflows/lean.yml
```

Paste this workflow and commit it:

```yaml
name: Lean verification

on:
  push:
  pull_request:
  workflow_dispatch:

permissions:
  contents: read

jobs:
  build:
    name: Build and audit proof
    runs-on: ubuntu-latest
    timeout-minutes: 45
    env:
      LEAN_NUM_THREADS: '1'
    steps:
      - name: Check out source
        uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4
        with:
          persist-credentials: 'false'
      - name: Check source and recorded AXLE verification
        run: python3 scripts/check_verification.py
      - name: Build, audit axioms, and replay the Lean kernel
        uses: leanprover/lean-action@ba3fdfe5c4476c925da13bf11a005ddb47e47aee # v1
        with:
          auto-config: 'false'
          build: 'true'
          build-args: '--wfail'
          test: 'false'
          lint: 'false'
          use-mathlib-cache: 'true'
          use-github-cache: 'false'
          axiom-audit: 'true'
          axiom-audit-root: FreshGaussian
          axiom-audit-allow: propext,Classical.choice,Quot.sound
          leanchecker: 'true'
          leanchecker-args: '--verbose FreshGaussian'
```

The README links to the earlier implementation of the same theorem. The two
repositories keep their own source, pinned environment, and verification
records.

GitHub's upload instructions:
https://docs.github.com/en/repositories/working-with-files/managing-files/adding-a-file-to-a-repository
