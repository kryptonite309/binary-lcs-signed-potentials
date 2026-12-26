#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
proofs="$(realpath "$1")"
label="${2:-C8}"
[[ "$label" = C8 || "$label" = I8 || "$label" = J8 || "$label" = R8 || "$label" = K8 ]] || exit 2
d="$root/results/lean/$label"
mkdir -p "$d"
cd "$proofs"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for m in Rectangles "${label}Rect"; do
    cp "$root/formal/$m.lean" "$m.lean"
    lean -j2 -DwarningAsError=true -o "$m.olean" "$m.lean" >"$d/$m.log"
done
python3 -IB - "$label" "$d" <<'PY'
from pathlib import Path
import sys
prefix=sys.argv[1];base=Path(sys.argv[2])
def deps(name):
    s=(base/(prefix+name+'.log')).read_text()
    if 'sorry' in s:raise ValueError('admission')
    return set(s.split('axioms: [',1)[1].split(']')[0].replace(' ','').replace('\n','').split(','))
if deps('Rect')!=deps('Final'):raise ValueError('dependencies')
print('PASS',prefix,'every_rectangle')
PY
