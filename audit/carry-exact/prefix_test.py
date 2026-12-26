"""Check response transitions against actual padded-prefix LCS, with wrong-rule controls."""
from functools import cache
from itertools import product
import json


@cache
def lcs(x, y):
    if not x or not y:
        return 0
    if x[-1] == y[-1]:
        return 1+lcs(x[:-1], y[:-1])
    return max(lcs(x[:-1], y), lcs(x, y[:-1]))


def state(x, y, w):
    # Compute true slopes and responses from scratch, without using masks as inputs.
    arm = [(int(x[k-1]), lcs(x[:k], y) - lcs(x[:k-1], y))
           for k in range(len(x), len(x)-w, -1)]
    base = lcs(x[:-w], y)
    r = [lcs(x[:-w], y+str(h ^ int(x[-1]))) - base for h in (0, 1)]
    if not set(r).issubset({0, 1}):
        raise ValueError("not a bit")
    return arm, r[0]+2*r[1]


def check(w, length):
    words = sorted({"0"*w + "".join(v*r for v in t)
                    for n in range(length+1) for t in product("01", repeat=n)
                    for r in (1, (w+1)//2)}, key=lambda x: (len(x), x))
    if state(words[0], words[0], w) != ([(0, 1)]*w, 0):
        raise ValueError("seed")
    seen = set()
    transitions = 0
    errors = {}

    def negative(rule, incorrect, true):
        if incorrect != true and rule not in errors:
            errors[rule] = dict(x=x[w:], y=y[w:], u=u, wrong=incorrect, correct=true)

    for x, y in product(words, repeat=2):
        A, m = state(x, y, w)
        B, n = state(y, x, w)
        alpha, beta = A[0][0], B[0][0]
        a, b = A[-1]
        seen.add((m, n))
        for u in (0, 1):
            xx = x+str(u)
            expected_a, expected_m = state(xx, y, w)
            expected_b, _ = state(y, xx, w)
            c = (n >> (u ^ beta)) & 1
            actual = lcs(xx, y[:-w])-lcs(x, y[:-w])
            base = 0 if b else m | (1 << (a ^ alpha))
            updated = [0, 2, 1, 3][base] if u != alpha else base
            negative("enter_without_beta", (n >> u) & 1, actual)
            negative("drop_old_mask", 0 if b else 1 << (a ^ u), expected_m)
            negative("skip_renumbering", base, expected_m)
            if c != actual or updated != expected_m:
                raise ValueError(("response", w, x, y, u))
            out = []
            for v, slope in reversed(B):
                r = max(c, slope, int(v == u))
                out.append((v, r-c))
                c = r-slope
            if out[::-1] != expected_b or [(u, c)] + A[:-1] != expected_a:
                raise ValueError(("core", w, x, y, u))
            transitions += 1
    if len(errors) != 3 or len(seen) != 16:
        raise ValueError("ineffective negative control")
    lcs.cache_clear()
    return {"width": w, "all_bitstrings_through": length, "optional_bit_repeats": (w+1)//2,
            "ordered_prefix_pairs": len(words)**2,
            "first_arm_extensions": transitions, "observed_response_pairs": sorted(seen),
            "wrong_rule_counterexamples": errors}


if __name__ == "__main__":
    print(json.dumps({"status": "pass", "examples": [check(w, 6) for w in (2, 5, 8)]}, indent=2))
