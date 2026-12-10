#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=1
if [[ -n "${FRESH_LEAN_BIN:-}" ]]; then
  export PATH="$FRESH_LEAN_BIN:$PATH"
elif [[ -x /workspace/shared/lean_fresh_tools/lean-4.37.0-rc1-linux/bin/lean ]]; then
  export PATH="/workspace/shared/lean_fresh_tools/lean-4.37.0-rc1-linux/bin:$PATH"
else
  fresh_tools_dir="${FRESH_TOOL_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/gaussian_squarefree_fresh}"
  if [[ -x "$fresh_tools_dir/lean-4.37.0-rc1-linux/bin/lean" ]]; then
    export PATH="$fresh_tools_dir/lean-4.37.0-rc1-linux/bin:$PATH"
  fi
fi
if [[ "${BASH_SOURCE[0]}" == "$0" && $# -gt 0 ]]; then
  exec "$@"
fi
