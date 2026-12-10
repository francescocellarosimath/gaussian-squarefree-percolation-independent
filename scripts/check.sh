#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/lean-env.sh
lake --wfail build
# This checks every project's declaration in the compiled kernel environment,
# including transitive dependencies, against the three standard Lean axioms.
bash scripts/audit.sh
