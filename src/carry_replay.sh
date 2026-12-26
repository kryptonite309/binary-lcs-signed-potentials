#!/bin/bash
# Lean 4.36.0 with the locked mathlib already on LEAN_PATH.
# All outputs can be kept away from the evidence by running in a copy.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# -ne 1 || -z "$1" ]];then echo "usage: bash src/carry_replay.sh SCRATCH" >&2;exit 2;fi
scratch="$(realpath -m "$1")"
mkdir -p "$scratch" results/lean
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MALLOC_ARENA_MAX=2
ulimit -c 0
py="${PYTHON:-python3}"
jobs="${JOBS:-4}"
stem="${STEM:-c81675}"
opt=()
case "$stem" in
  c8168) w=8;label=C8 ;;
  c8194) w=5;label=C5 ;;
  c81675) w=8;label=J8 ;;
  i8168) w=8;label=I8;stem=c8168;opt=(audit/carry-exact/intersection.json) ;;
  r81675) w=8;label=R8;stem=c81675;opt=(audit/carry-exact/auto-c81675.json) ;;
  *) echo 'unknown STEM' >&2; exit 2 ;;
esac
echo "rebuilding keys for $label"
g++ -O3 -std=c++20 src/table.cpp -o "$scratch/generate"
"$scratch/generate" "$w" "$scratch" "$w"
keys="$scratch/g$w.keys"
book="$scratch/lean"
"$py" -IB src/carry_pages.py "evidence/$stem" "$keys" "$book" "$label" 1048576 "${opt[@]}"
"$py" -IB src/carry_native.py "$book" "$label" "$jobs" >"results/lean/$label-run.log"
"$py" -IB src/carry_conclude.py "$book" "$label"
if [[ "$w" = 8 ]];then
  bash src/carry_rectangle.sh "$book" "$label"
fi
if [[ "$stem" = c8194 ]];then
  cp formal/CarryControls.lean "$book"
  (cd "$book"; LEAN_PATH="$PWD:${LEAN_PATH:-}" lean -j1 --plugin="$PWD/libCarryCore.so" -DwarningAsError=true -o CarryControls.olean CarryControls.lean) >results/lean/CarryControls.log
fi
"$py" -IB src/carry_closure.py "evidence/$stem" "$keys" | tee "results/$stem-closure-replay.json"
echo "PASS $label"
