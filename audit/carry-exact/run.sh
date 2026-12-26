#!/usr/bin/env bash
# Build the four-column checker and compare the deterministic receipts.
set -euo pipefail
cd -- "$(dirname -- "$0")"
mkdir -p .build
export TMPDIR="$PWD/.build" OMP_NUM_THREADS=3 OMP_THREAD_LIMIT=3
flags=(-std=c++20 -O3 -Wall -Wextra -Werror -fopenmp)
g++ "${flags[@]}" keys.cpp -o .build/keys
g++ "${flags[@]}" -I.build/usr/include/x86_64-linux-gnu exact.cpp -l:libgmp.so.10 -o .build/exact
if [[ "$#" -eq 0 ]]; then
  set -- c8194
fi
for p in "$@"; do
  [[ "$p" =~ ^[[:alnum:]]+$ ]]
  w=$(python3 -IB -c 'import sys,json;print(json.load(open(sys.argv[1]))["w"])' "../../evidence/$p.json")
  .build/keys "$w" > ".build/g$w.keys"
  python3 -IB replay.py "$p" --keys .build --threads 3 > ".build/result-$p.json"
  if [[ -f "result-$p.json" ]]; then
    cmp ".build/result-$p.json" "result-$p.json"
  fi
  echo "PASS $p"
done
if [[ -e ../../evidence/c8194.i32 ]]; then
  .build/keys 5 > .build/g5.keys
  python3 -B controls.py --keys .build > .build/controls.json
  cmp .build/controls.json controls.json
  if [[ -e result-c8194.json ]]; then
    python3 -IB reference.py --keys .build > .build/reference.json
    cmp .build/reference.json reference.json
  fi
fi
python3 -IB prefix_test.py > .build/prefix.json
cmp .build/prefix.json prefix.json
echo 'PASS: prefix responses and available controls.'
