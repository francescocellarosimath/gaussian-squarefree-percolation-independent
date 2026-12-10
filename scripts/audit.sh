#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/lean-env.sh
project_toolchain="$(tr -d '\r\n' < lean-toolchain)"
if [[ -n "${FRESH_AXIOM_AUDIT:-}" ]]; then
  audit_exe="$FRESH_AXIOM_AUDIT"
else
  audit_rev=46024e005996495c65ef609368e11ab39c4222e3
  audit_dir="${FRESH_TOOL_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/gaussian_squarefree_fresh}/axiom-audit"
  if [[ ! -d "$audit_dir/.git" ]]; then
    mkdir -p "$(dirname "$audit_dir")"
    git clone --filter=blob:none --no-checkout \
      https://github.com/leanprover-community/axiom-audit.git "$audit_dir"
  fi
  git -C "$audit_dir" checkout --detach "$audit_rev"
  [[ "$(git -C "$audit_dir" rev-parse HEAD)" == "$audit_rev" ]]
  (cd "$audit_dir" && ELAN_TOOLCHAIN="$project_toolchain" lake build)
  audit_exe="$audit_dir/.lake/build/bin/axiom-audit"
fi
lake env "$audit_exe" --root FreshGaussian --allow propext,Classical.choice,Quot.sound --json
