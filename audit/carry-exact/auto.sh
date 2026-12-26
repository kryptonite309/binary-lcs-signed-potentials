#!/usr/bin/env bash
# Reuse an existing passing full-table receipt. Discover or recheck the active pair.
set -euo pipefail
cd -- "$(dirname -- "$0")"
mkdir -p .build/auto
export TMPDIR="$PWD/.build/auto" OMP_NUM_THREADS=2 OMP_THREAD_LIMIT=2
flags=(-std=c++20 -O3 -Wall -Wextra -Werror -fopenmp -I.build/auto -I.build/usr/include/x86_64-linux-gnu)
python3 -IB - <<'PY'
from pathlib import Path
source=Path("exact.cpp").read_text()
for marker,name in (("struct Minimum","table"), ("int main(","engine")):
    if source.count(marker)!=1:
        raise ValueError("needs review after exact.cpp change")
    Path(".build/auto/"+name+".hpp").write_text(source.split(marker)[0])
PY
g++ "${flags[@]}" profile.cpp -l:libgmp.so.10 -o .build/auto/profile
g++ "${flags[@]}" intersection.cpp -l:libgmp.so.10 -o .build/auto/intersection
python3 -B auto.py "$@"
