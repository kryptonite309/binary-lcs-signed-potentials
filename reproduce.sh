#!/usr/bin/env bash
# Use a clean checkout with the release asset at evidence/c81675.i32.
set -euo pipefail
cd "$(dirname "$0")"
mode="$1"
case "$mode" in
  integer|r8|j8|controls) ;;
  *) echo "Usage: bash reproduce.sh {integer|r8|j8|controls}" >&2; exit 2 ;;
esac
python3 -IB verify.py
scratch=$(mktemp -d "${TMPDIR:-/tmp}/signed-lcs.XXXXXXXX")
scratch=$(realpath "$scratch")
echo "Scratch directory: $scratch"
export TMPDIR="$scratch"
if [[ "$mode" == integer ]]; then
  bash audit/carry-exact/run.sh c81675 c8194
  bash audit/carry-exact/auto.sh c81675 --keys .build --witness auto-c81675.json > "$scratch/refined.json"
  cmp "$scratch/refined.json" audit/carry-exact/auto-c81675.json
  echo "PASS all integer inequalities at the refined parameters"
  exit 0
fi

case "$mode" in
  r8) export STEM=r81675; label=R8 ;;
  j8) export STEM=c81675; label=J8 ;;
  controls) export STEM=c8194; label=C5 ;;
esac
# The toolchain and Mathlib may also be supplied as a prebuilt environment.
if [[ -z "${LEAN_PATH:-}" ]]; then
  leanEnv=$(cd formal && lake env python3 -IB -c 'import os
print(":".join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(":") if p))')
  export LEAN_PATH="$leanEnv"
  toolchain=$(cd formal && lake env lean --print-prefix)
  export PATH="$toolchain/bin:$PATH"
fi
lean --version | grep -F "version 4.36.0,"
export JOBS="${JOBS:-2}"
export PYTHON=python3
bash src/carry_replay.sh "$scratch"
if [[ "$label" != C5 ]]; then
  for item in inputs.json "${label}Final.lean" "${label}Final.log" "${label}Rect.log"; do
    cmp "results/lean/$label/$item" "records/lean/$label/$item"
  done
  echo "PASS $label regenerated target, input manifest and dependency reports"
fi
