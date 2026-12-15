#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
# Increase the stack for kernel replay on systems that permit it.
ulimit -s 65536 2>/dev/null || true
if grep -En '(^|[^[:alnum:]_])(sorry|sorryAx|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(private |public )?axiom[[:space:]]' RecursiveTSP/*.lean RecursiveTSP.lean Solution.lean; then
  echo "Unexpected proof placeholder or axiom." >&2
  exit 1
fi
lake build RecursiveTSP
lake env lean Check.lean
lake env lean CheckStandard.lean
lake env lean Audit.lean
lake env lean --run Replay.lean
lake env lean --run Fresh.lean

# Derive the statement in matrices and permutations and check the extended closure.
lake build Solution
lake env lean --run verification/ExpandedReplay.lean
