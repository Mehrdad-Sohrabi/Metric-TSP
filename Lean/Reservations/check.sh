#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
ulimit -s 65536 2>/dev/null || true

usage() { echo "Usage: bash check.sh [all|ratio|algorithm]" >&2; exit 2; }
if (( $# > 1 )); then usage; fi
case "${1-all}" in
  all) projects=(Ratio Algorithm) ;;
  ratio) projects=(Ratio) ;;
  algorithm) projects=(Algorithm) ;;
  *) usage ;;
esac

for project in "${projects[@]}"; do
  (
    cd "$project"
    printf '\nVerifying %s\n' "$project"
    if [[ "$project" == Algorithm ]]; then
      sha256sum --check --quiet THIRD_PARTY/SHA256SUMS
    fi
    sh check.sh
  )
done
