#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
mkdir -p output/logs
mode=${1:?missing mode}
(
  case "$mode" in
    check) python3 scripts/verify.py check_axioms ;;
    check_all)
      uv sync --locked
      python3 scripts/verify.py check
      uv run --locked python -m pytest -q --junitxml=output/tests.xml symbolic/tests
      uv run --locked python symbolic/export.py
      python3 scripts/test_guards.py
      uv run --locked python -m experiments.plane_stress --check
      uv run --locked python -m experiments.release_atlas.data --check
      uv run --locked python -m pytest -q experiments/release_atlas/tests
      ;;
    *) exit 2 ;;
  esac
) 2>&1 | tee "output/logs/$mode-$(date +%Y%m%d-%H%M%S)-$$.log"
