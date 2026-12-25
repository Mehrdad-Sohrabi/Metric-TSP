#!/usr/bin/env bash
# Run from a checkout with the pinned toolchain and dependency cache available.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
ulimit -s 65536 2>/dev/null || true
python3 ../../scripts/check_release.py
python3 verification/check_constants.py
bash check.sh
python3 verification/inspect_inputs.py
for check in ProofPath Inventory AllSafe; do
  lake env lean --run "verification/${check}.lean"
done
