"""Independent exhaustive rational check on the width-five response table.

Uses tuples of (letter,increment), normalized first letters, a Python dictionary,
ordinary fractions and *all* ordered rows. Never uses C++ to produce a transition.
"""
import argparse
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import struct

HERE = Path(__file__).resolve().parent
EVIDENCE = HERE.parent.parent/"evidence"
parser = argparse.ArgumentParser()
parser.add_argument("--keys", type=Path, default=Path.home()/".cache/ai-research/20261226/lcs")
args = parser.parse_args()
raw = (EVIDENCE/"c8194.i32").read_bytes()
meta = (EVIDENCE/"c8194.json").read_bytes()
maps = (args.keys/"g5.keys").read_bytes()
data = json.loads(meta)
w = data["w"]
if w != 5 or data["h"] != 5 or data["columns"] != 4:
    raise ValueError("width-five response data required")
D = data["den"]
x, y = Fraction(data["x"], D), Fraction(data["y"], D)
p, q = data["numerator"], data["denominator"]
if not 0 < x < 1 < y or not x**(2*q)*y**p > 1:
    raise ValueError("scalars")
prices = [Fraction(z, D) for z in data["z"]]
if not all(max(x*z, x/z) <= Fraction(99, 100) for z in prices):
    raise ValueError("prices")


@cache
def decode(a):
    return tuple(((a >> (2*k+1)) & 1, (a >> (2*k)) & 1) for k in range(w))


@cache
def flip(arm):
    return tuple((1-v, b) for v, b in arm)


def normalize(A, B):
    return (flip(A), flip(B)) if A[0][0] else (A, B)


@cache
def row(B, u, c):
    result = ()
    for letter, slope in reversed(B):
        delta = int(not slope and (c or letter == u))
        saved = int(not c and (slope or letter == u))
        result = ((letter, saved),) + result
        c = delta
    return result, c


@cache
def weights(A, u, delta):
    h = sum(v << k for k, (v, _) in enumerate(A[1:]))
    return x * (prices[h] if u == 0 else 1/prices[h]) * y**delta / 2


def project(A, m, u):
    a, b = A[-1]
    old = 0 if b else m | (1 << a)
    return old if u == 0 else (0, 2, 1, 3)[old]


def q_values(A, B):
    # Both function arguments have been normalized by the caller.
    answer = {}
    for u, c in product(range(2), repeat=2):
        updated, delta = row(B, u, c)
        new = ((u, delta),) + A[:-1]
        j = index[normalize(new, updated)]
        weight = weights(A, u, delta)
        answer[u, c] = [weight*values[j][project(A, m, u)] for m in range(4)]
    beta = B[0][0]
    return [[answer[0, (n >> beta) & 1][m] + answer[1, (n >> (1-beta)) & 1][m]
             for n in range(4)] for m in range(4)]


keys = [key for key, in struct.iter_unpack("<Q", maps)]
values = list(struct.iter_unpack("<iiii", raw))
arms = [(decode(key//4**w), decode(key % 4**w)) for key in keys]
index = {pair: i for i, pair in enumerate(arms)}
pad = ((0, 1),)*w
if not (keys == sorted(set(keys)) and len(keys) == len(values) == len(index) == data["states"]
        and (pad, pad) in index and all(A[0][0] == 0 for A,B in arms)):
    raise ValueError("keys")
minimum = rho = p_min = None
checks = 0
for i, (A, B) in enumerate(arms):
    C, E = normalize(B, A)
    j = index[C, E]
    f = q_values(A, B)
    g = q_values(C, E)
    for m, n in product(range(4), repeat=2):
        total = values[i][m] + values[j][n]
        gap = total - f[m][n] - g[n][m]
        if total < 1 or gap < 0:
            raise ValueError(("local violation", i, j, m, n))
        if minimum is None or gap < minimum:
            minimum = gap
            where = (i, j, m, n)
        if rho is None or gap < rho * total:
            rho = gap / total
        if p_min is None or total < p_min:
            p_min = total
        checks += 1

result = {
    "sha256": {name: sha256(blob).hexdigest() for name, blob in
               [("g5.keys", maps), ("c8194.i32", raw), ("c8194.json", meta),
                ("reference.py", Path(__file__).read_bytes())]},
    "ordered_rows": len(arms), "response_pairs": checks,
    "minimum_combined_potential": p_min, "minimum_slack": str(minimum),
    "minimum_relative_slack": str(rho), "attained_at_i_j_m_n": where,
}
# Compare only after the independent pass has completed.
reported = json.loads((HERE/"result-c8194.json").read_text())
if (reported["integer_checks"]["minimum_combined_potential"] != p_min or
    reported["python_fraction_witness"]["slack"] != str(minimum) or
    reported["python_relative_witness"]["relative_slack"] != str(rho)):
    raise ValueError("disagreement with C++ result")
result["status"] = "pass"
print(json.dumps(result, indent=2))
