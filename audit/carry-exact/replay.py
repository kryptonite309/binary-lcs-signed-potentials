"""Bind the table and key bytes, run exact.cpp, reconstruct its minimum in Python."""
from __future__ import annotations

import argparse
from bisect import bisect_left
from fractions import Fraction
from hashlib import sha256
import json
import mmap
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
DEFAULT_KEYS = Path.home() / ".cache/ai-research/20261226/lcs"
def require(ok, text):
    if not ok:
        raise ValueError(text)


def digest(path):
    h = sha256()
    with path.open("rb") as f:
        while block := f.read(8 * 1024 * 1024):
            h.update(block)
    return h.hexdigest()


def unique(items):
    obj = dict(items)
    require(len(items) == len(obj), "repeated JSON key")
    return obj


def parameters(data):
    w, h = data["w"], data["h"]
    require(2 <= w <= 8 and 1 <= h <= w, "widths")
    require(data["columns"] == 4 and data["meaning"] ==
            ["none", "same only", "other only", "both"], "four response columns")
    require(len(data["z"]) == 2 ** (h-1), "price length")
    fields = [data[k] for k in
              ("w", "h", "states", "x", "y", "den", "numerator", "denominator")] + data["z"]
    require(all(type(t) is int and 0 < t < 2**64 for t in fields), "unsigned integers")
    require(data["numerator"] <= 100000 and data["denominator"] <= 100000, "exponent range")
    return " ".join(map(str, fields)) + "\n"


def replay_witness(m, data, keys, table, relative=False):
    """Direct rational DP on unnormalized lists of (letter, increment) tuples."""
    w, n, D = data["w"], data["states"], data["den"]
    x, y = Fraction(data["x"], D), Fraction(data["y"], D)

    def digits(code):
        return [((code >> (2*k+1)) & 1, (code >> (2*k)) & 1) for k in range(w)]

    def get(A, B, mask):
        flip = A[0][0]

        def encode(arm):
            result = 0
            for u, s in reversed(arm[:w]):
                result = 4*result + 2*(u ^ flip) + s
            return result
        key = 4**w * encode(A) + encode(B)
        idx = bisect_left(keys, key)
        require(idx < n and keys[idx] == key, "missing witness successor")
        return idx, table[4*idx+mask]

    def side(A, B, first, other):
        # Normalize letters so the newest first-arm letter is 0.
        alpha = A[0][0]
        A = [(v ^ alpha, b) for v, b in A]
        B = [(v ^ alpha, b) for v, b in B]
        hist = sum(v << k for k, (v, _) in enumerate(A[1:data["h"]]))
        same_price = Fraction(data["z"][hist], D)
        terms = []
        result = Fraction(0)
        for u in range(2):
            c = (other >> (u ^ B[0][0])) & 1
            incoming = c
            new = []
            for v, b in reversed(B):
                delta = int(not b and (incoming or u == v))
                updated = int(not incoming and (b or u == v))
                new.insert(0, (v, updated))
                incoming = delta
            old_letter, slope = A[-1]
            response = 0 if slope else first | (1 << old_letter)
            if u:
                response = [0, 2, 1, 3][response]
            idx, val = get([(u, incoming)] + A[:-1], new, response)
            z = same_price if u == 0 else 1/same_price
            result += x * z * y**incoming * val / 2
            terms.append({"relative_u": u, "c": c, "delta": incoming, "row": idx,
                          "column": response, "value": val})
        return result, terms

    require(keys[m["i"]] == m["key"] and keys[m["j"]] == m["swapped_key"],
            "wrong key reported")
    A = digits(m["key"] // 4**w)
    B = digits(m["key"] % 4**w)
    left, right = m["m"], m["n"]
    i, v = get(A, B, left)
    j, t = get(B, A, right)
    require((i, j) == (m["i"], m["j"]), "wrong swap reported")
    qa, terms_a = side(A, B, left, right)
    qb, terms_b = side(B, A, right, left)
    slack = v + t - qa - qb
    require(slack >= 0 and v+t >= 1, "witness inequality")
    observed = slack / (v+t) if relative else slack
    require(observed == Fraction(int(m["raw_numerator"]), int(m["raw_denominator"])),
            "witness arithmetic")
    return {"P": [v, t], "Q": [str(qa), str(qb)], "slack": str(slack),
            "relative_slack": str(slack/(v+t)), "steps": [terms_a, terms_b]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", help="evidence filename stem")
    parser.add_argument("--keys", type=Path, default=DEFAULT_KEYS)
    parser.add_argument("--evidence", type=Path, default=HERE.parent.parent/"evidence")
    parser.add_argument("--checker", type=Path, default=HERE/".build/exact")
    parser.add_argument("--threads", type=int, default=5)
    args = parser.parse_args()
    require(1 <= args.threads <= 6 and sys.byteorder == "little", "threads or byte order")
    require(args.profile.isalnum(), "filename stem")
    path = args.evidence / (args.profile + ".json")
    table = path.with_suffix(".i32")
    raw = path.read_bytes()
    data = json.loads(raw, object_pairs_hook=unique)
    wire = parameters(data)
    w, p, q = data["w"], data["numerator"], data["denominator"]
    keys = args.keys / f"g{w}.keys"
    files = [path, table, keys, HERE/"exact.cpp", HERE/"replay.py", HERE/"keys.cpp"]
    before = {f.name: digest(f) for f in files}
    require(sha256(raw).hexdigest() == before[path.name], "metadata changed during load")
    X, Y, D = data["x"], data["y"], data["den"]
    require(0 < X < D < Y and all(100*X*Z <= 99*D**2 and 100*X <= 99*Z for Z in data["z"]),
            "prices")
    lhs, rhs = X**(2*q) * Y**p, D**(2*q+p)
    require(lhs > rhs, "strict power comparison")
    process = subprocess.run([args.checker.resolve(), keys, table],
                             env={**os.environ, "OMP_NUM_THREADS": str(args.threads)},
                             text=True, input=wire, stdout=subprocess.PIPE, check=True)
    report = json.loads(process.stdout, object_pairs_hook=unique)
    require(report["base_rows"] == data["states"] == 2*report["swap_orbits"]-report["swap_fixed"]
            and report["mask_pairs_tested"] == 16*report["swap_orbits"]
            and report["successor_keys_checked"] == 8*report["swap_orbits"]
            and report["weighted_terms_used"] == 64*report["swap_orbits"]
            and report["successor_values_checked"] == 32*report["swap_orbits"]
            and report["minimum_combined_potential"] >= 1, "coverage")
    with keys.open("rb") as k, table.open("rb") as t:
        with mmap.mmap(k.fileno(), 0, access=mmap.ACCESS_READ) as kmap, \
             mmap.mmap(t.fileno(), 0, access=mmap.ACCESS_READ) as tmap:
            with memoryview(kmap).cast("Q") as kv, memoryview(tmap).cast("i") as tv:
                witness = replay_witness(report["minimum_slack"], data, kv, tv)
                relative = replay_witness(report["minimum_relative_slack"], data, kv, tv, True)
    require(before == {f.name: digest(f) for f in files}, "input or source changed during replay")
    receipt = {
        "profile": args.profile, "sha256": before,
        "target": f"{p}/{q}", "base_width": w, "price_width": data["h"], "columns": 4,
        "strict_power_comparison": lhs > rhs,
        "power_ratio_excess_times_10_to_15_floor": (lhs-rhs)*10**15//rhs,
        "price_bound": "99/100",
        "integer_checks": report, "python_fraction_witness": witness,
        "python_relative_witness": relative,
        "status": "pass"
    }
    print(json.dumps(receipt, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
