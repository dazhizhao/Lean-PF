#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if ! command -v lake >/dev/null; then source "$HOME/.elan/env"; fi
# Only download the imported modules and their transitive dependencies.
modules=$(find LeanPF Test -name '*.lean' -exec awk '$1 == "public" {sub(/^public /, "")} $1 == "import" && $2 ~ /^Mathlib(\.|$)/ {print $2}' {} + | sort -u)
lake exe cache get $modules
