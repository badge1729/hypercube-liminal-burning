#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
report=$(lake env lean Audit.lean)
printf '%s\n' "$report"
expected="'LiminalBurning.linear_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]"
if [[ "${report//$'\r'/}" != "$expected" ]]; then
  echo "Unexpected Lean audit output. Review the theorem dependencies." >&2
  exit 1
fi
