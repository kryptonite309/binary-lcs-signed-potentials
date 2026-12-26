"""Audit a v1.0 release of the width-eight signed-potential certificate.

The quick pass checks byte identity and scalar arithmetic. For all local
inequalities, run reproduce.sh integer. Native Lean evaluation is separate.
"""
import hashlib
import json
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parent
AUDIT = ROOT / "audit" / "carry-exact"


def need(ok, message):
    if not ok:
        raise ValueError(message)


def digest(file):
    with file.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def read(file):
    return json.loads(file.read_bytes())


def check_manifest():
    hashes = {}
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf8").splitlines():
        h, name = line.split("  ", 1)
        file = (ROOT / name).resolve()
        need(name not in hashes and file.is_relative_to(ROOT), "ambiguous path")
        if not file.is_file():
            raise FileNotFoundError(name + " missing. Fetch c81675.i32 from the release assets if needed.")
        need(digest(file) == h, "checksum mismatch in " + name)
        hashes[name] = h
    return hashes


def check_endpoint(x, y, p, q, chain, lower):
    need([chain["p"], chain["q"]] == [p, q], "endpoint")
    scale = int(chain["scale"])
    need(scale > 0, "scale")
    k = m = 0
    left = right = scale
    for index, bit, delta, lo, hi in chain["steps"]:
        need(bit in (0, 1) and delta in (0, 1, 2), "power step")
        k, m = 2*k + bit, 2*m + delta
        need(k == index and m == k*p//q, "power exponents")
        factor = x**(2*bit) * y**delta / scale
        lo, hi = int(lo), int(hi)
        need(0 < lo <= left*left*factor <= right*right*factor <= hi, "interval")
        left, right = lo, hi
    need(k == q and m == p and len(chain["steps"]) == chain["step_count"], "length")
    need(right < scale if lower else left > scale, "direction")


def main():
    hashes = check_manifest()
    base = read(AUDIT / "result-c81675.json")
    refined = read(AUDIT / "auto-c81675.json")
    closure = read(ROOT / "records/closed-c81675.json")
    n = 66394558
    need((ROOT / "evidence/c81675.i32").stat().st_size == 16*n, "dimensions")
    need(refined["status"] == base["status"] == "pass", "receipts")
    for filename, h in refined["sha256"].items():
        if filename == "g8.keys":
            need(closure["witness"] == h, "key digest")
            continue
        local = ("evidence/" if filename.startswith("c81675.") else "audit/carry-exact/") + filename
        need(hashes[local] == h, "binding to " + filename)
    for name, h in base["sha256"].items():
        need(h == refined["sha256"][name], "profiles differ")
    x, y = F(refined["x"]), F(refined["y"])
    need(0 < x < 1 < y, "parameter range")
    (a, b), (c, d) = [tuple(map(F, line)) for line in refined["support"]["lines"]]
    need(a + b*y == c + d*y == 1/x, "intersection")
    lo, hi, q = refined["exponent_open_interval"]
    need(hi-lo == 1 and F(hi, q) == F(81674708517119, 10**14), "upper endpoint")
    need(b <= F(lo, 2*q)/(x*y) < F(hi, 2*q)/(x*y) <= d, "slopes")
    small, large = refined["power_chains"]
    check_endpoint(x, y, lo, q, small, True)
    check_endpoint(x, y, hi, q, large, False)
    checks = refined["full_exact_replay"]
    need(2*checks["orbits"]-checks["fixed"] == n, "orbit count")
    need(checks["combinations"] == 16*checks["orbits"], "local count")
    for profile, value in [("J8", F(3267, 4000)), ("R8", F(hi, q))]:
        prefix = ROOT / "records/lean"
        spec = read(prefix / profile / "inputs.json")
        need(spec["data"] == hashes["evidence/c81675.i32"] and
             spec["parameters"] == hashes["evidence/c81675.json"] and
             spec["keys"] == closure["witness"], "Lean inputs")
        need(spec["n"] == n and F(spec["p"], spec["q"]) == value, "Lean target")
        cursor = 0
        for first, count in spec["pieces"]:
            need(first == cursor and count > 0, "range partition")
            cursor += count
        need(cursor == n and len(spec["pieces"]) == 64, "coverage")
        for folder in (profile, "cold" + profile):
            path = prefix / folder
            result = read(path / "conclusion.json")
            need(read(path / "inputs.json") == spec, "isolated inputs")
            need(result["theorem"] == "C31." + profile + ".equal_binary_upper" and
                 F(result["p"], result["q"]) == value and result["status"] == "passed"
                 and result["native_decisions"] == 65, "recorded theorem")
            for module, record in result["modules"].items():
                source = prefix / profile if module == profile+"Final" else ROOT / "formal"
                need(digest(source / (module+".lean")) == record["input"], module)
    print("PASS", len(hashes), "files, two support lines, both endpoint comparisons and recorded partitions.")
    print("No full-table computation is performed by this quick check.")


if __name__ == "__main__":
    main()
