#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum --check --quiet SourceHashes.txt
lake build +CloudPolynomialFinal:olean
lake env lean CheckFinal.lean
export LEAN_AUDIT_MODULES="$PWD/AuditModules.txt"
export LEAN_AUDIT_OUTPUT="$PWD/Audit.jsonl"
lake env lean CheckAdditions.lean
lake env lean --run Inspect.lean
lake env lean --run Replay.lean
