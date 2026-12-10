# Upload this independent proof to GitHub

Recommended repository name:

```text
gaussian-squarefree-percolation-independent
```

Suggested description:

> Independent Lean formalization of Gaussian squarefree percolation, with AXLE verification and automated Lean checks.

## 1. Create a new repository

On GitHub, choose **New repository** under your account. Use the name above and
choose **Public** if you want the proof and checks to be publicly accessible.
Create it empty: leave the initial README, .gitignore, and license options
unselected because this package already provides those files.

## 2. Unzip the downloaded package

Open the extracted `gaussian-squarefree-percolation-independent` folder.
Upload its **contents**, not the ZIP and not the enclosing folder.
The repository root must contain `lean-toolchain`, `lakefile.toml`,
`FreshGaussian.lean`, and the `FreshGaussian` folder directly.

On macOS, press **Command–Shift–Period** in Finder to show hidden files.
Include `.github`, `.gitignore`, and `.gitattributes` when uploading. The
workflow in `.github` is what makes the automatic Lean check appear.

## 3. Upload and commit the files

On the empty repository page, choose **uploading an existing file**.
For an existing file list, use **Add file → Upload files**.
Drag in all contents of the extracted folder, preserving the subfolders.
The package is kept below GitHub's 100-file limit for one browser upload;
the full local logs remain available inside their archive.

Use this commit message:

```text
Add independent Lean proof and AXLE verification
```

Commit the files to the repository's default branch.

## 4. Check the automatic workflow

At the repository root, verify that `.github/workflows/lean.yml` exists.
Open **Actions**. The workflow is called **Lean verification**. Its run should
start after the files are committed. A green check means its build, axiom
audit, kernel replay, and source/record correspondence checks passed.
The initial upload package itself is not a completed GitHub Actions run.

If **Lean verification** is absent, the hidden workflow folder was probably
omitted. Choose **Add file → Create new file**, enter this complete path:

```text
.github/workflows/lean.yml
```

Paste the workflow below, then commit it. This also starts a run.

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

## 5. Link the two implementations

The new README already links to the earlier repository. You can add this line
to the earlier repository's README to link back:

```markdown
An [independent formalization of the same theorem](https://github.com/francescocellarosimath/gaussian-squarefree-percolation-independent) is also available, with its own Lean build and AXLE verification record.
```

Both repositories then remain separately reproducible and citeable.

GitHub's official upload instructions:
https://docs.github.com/en/repositories/working-with-files/managing-files/adding-a-file-to-a-repository
