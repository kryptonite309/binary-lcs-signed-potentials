"""Evaluate selected local constraints as exact affine lower bounds on 1/x."""
from bisect import bisect_left
from fractions import Fraction as F
from pathlib import Path
from contextlib import contextmanager
import mmap
import json

HERE = Path(__file__).resolve().parent
EVIDENCE = HERE.parent.parent/"evidence"


@contextmanager
def table(folder, profile="c8168"):
    data = json.loads((EVIDENCE/(profile+".json")).read_text())
    w = data["w"]
    with (folder/f"g{w}.keys").open("rb") as k, (EVIDENCE/(profile+".i32")).open("rb") as p:
        with mmap.mmap(k.fileno(), 0, access=mmap.ACCESS_READ) as km, \
             mmap.mmap(p.fileno(), 0, access=mmap.ACCESS_READ) as pm:
            with memoryview(km).cast("Q") as keys, memoryview(pm).cast("i") as values:
                yield data, keys, values


def read_line(data, keys, values, i, m, n):
    w, D = data["w"], data["den"]
    M = 4**w
    if not (0 <= i < len(keys) and m in range(4) and n in range(4)):
        raise ValueError("invalid mask pair")

    def decode(arm):
        return [(arm >> (2*j+1) & 1, arm >> (2*j) & 1) for j in range(w)]

    def locate(A, B):
        def encode(arm):
            return sum((2*(u ^ A[0][0])+v)*4**k for k, (u, v) in enumerate(arm))
        key = M*encode(A)+encode(B)
        j = bisect_left(keys, key)
        if j >= len(keys) or keys[j] != key:
            raise ValueError("unknown key")
        return j

    A, B = map(decode, divmod(keys[i], M))
    j = locate(B, A)
    mass = values[4*i+m]+values[4*j+n]
    if mass < 1 or locate(A,B) != i:
        raise ValueError("bad combined potential")
    coeff = [F(0), F(0)]
    for active, passive, own, other in ((A,B,m,n), (B,A,n,m)):
        alpha, beta = active[0][0], passive[0][0]
        hist = sum((letter ^ alpha) << k for k, (letter, _) in enumerate(active[1:data["h"]]))
        z = F(data["z"][hist], D)
        a,b = active[-1]
        for u in (0,1):
            c = other >> (u ^ beta) & 1
            out = []
            for v, s in reversed(passive):
                h = max(s,c,int(v==u))
                out.insert(0, (v, h-c))
                c = h-s
            idx = locate([(u,c)]+active[:-1], out)
            label = sum((max(b, (own >> (v^alpha)) & 1, int(v==a))-b) << (v^u) for v in (0,1))
            coeff[c] += (z if u == alpha else 1/z) * values[4*idx+label] / (2*mass)
    return tuple(coeff)


def log_bounds(z, terms=24):
    """Exact rationals enclosing log z, z>1, by the positive atanh series."""
    if z <= 1:
        raise ValueError("log bounds require z > 1")
    t = (z-1)/(z+1)
    v = 2*t
    low = F(0)
    for k in range(terms):
        low += v/(2*k+1)
        v *= t*t
    return low, low + v/((2*terms+1)*(1-t*t))


def exponent_bounds(reciprocal_x, y):
    lo, hi = log_bounds(reciprocal_x)
    p, q = log_bounds(y)
    return 2*lo/q, 2*hi/p
