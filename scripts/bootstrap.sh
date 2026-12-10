#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1
lean_version=4.37.0-rc1
lean_sha256=2e1bbb832870bb81b7131cb70b13aec2cc7ed9f22e2bdbb236b86076ae20382d
tools_dir="${FRESH_TOOL_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/gaussian_squarefree_fresh}"
lean_dir="$tools_dir/lean-$lean_version-linux"
if [[ "$(uname -s)-$(uname -m)" != Linux-x86_64 ]]; then
  echo 'This bootstrap installs the official Linux x86_64 release; install the pinned toolchain with elan on other platforms.' >&2
  exit 2
fi
mkdir -p "$tools_dir"
if [[ ! -x "$lean_dir/bin/lean" ]]; then
  archive="$tools_dir/lean-$lean_version-linux.tar.zst"
  curl --fail --location --retry 3 --output "$archive" \
    "https://github.com/leanprover/lean4/releases/download/v$lean_version/lean-$lean_version-linux.tar.zst"
  printf '%s  %s\n' "$lean_sha256" "$archive" | sha256sum --check --status
  tar --zstd -xf "$archive" -C "$tools_dir"
fi
export PATH="$lean_dir/bin:$PATH"
lean --version
# The committed lockfile pins every transitive dependency. A missing checkout is
# materialized from the lockfile without choosing new dependency revisions.
lake env true
lake exe cache get
printf 'Lean/Lake directory: %s\n' "$lean_dir/bin"
