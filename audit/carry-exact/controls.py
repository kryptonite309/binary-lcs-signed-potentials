"""Small-table boundary perturbation and malformed-input tests in disposable copies."""
import argparse
from fractions import Fraction
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile
from replay import HERE, DEFAULT_KEYS, parameters, require


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--keys", type=Path, default=DEFAULT_KEYS)
    opt = p.parse_args()
    evidence = HERE.parent.parent / "evidence"
    data = json.loads((evidence/"c8194.json").read_text())
    wire = parameters(data)
    raw = (evidence/"c8194.i32").read_bytes()
    keybytes = (opt.keys/"g5.keys").read_bytes()
    checks = {}
    with tempfile.TemporaryDirectory(dir=HERE/".build") as work:
        k = Path(work)/"g5.keys"
        f = Path(work)/"test.i32"
        k.write_bytes(keybytes)
        f.write_bytes(raw)

        def check(name, error="", msg=wire):
            result = subprocess.run([HERE/".build/exact", k, f], input=msg, text=True,
                                    capture_output=True, env={**os.environ, "OMP_NUM_THREADS": "1"})
            if error:
                require(result.returncode == 2 and "FAIL "+error in result.stderr,
                        (name, result.stderr))
                checks[name] = "rejected: "+error
            else:
                require(result.returncode == 0, (name, result.stderr))
                m = json.loads(result.stdout)["minimum_slack"]
                r = Fraction(int(m["raw_numerator"]), int(m["raw_denominator"]))
                checks[name] = "accepted"
                return r
        base = check("original")
        require(144 < base < 145, "unexpected control slack")
        for amount in [144, 145]:
            a = bytearray(raw)
            # Minimum is at zero-based row 4159, mask 3.
            pos = 4159 * 16 + 3 * 4
            old = struct.unpack_from("<i", a, pos)[0]
            struct.pack_into("<i", a, pos, old - amount)
            f.write_bytes(a)
            if amount == 144:
                require(check("subtract_144") == base-144, "boundary sensitivity")
            else:
                check("subtract_145", "negative exact slack (4159)")
        a = bytearray(raw)
        for i in range(0, len(a), 16):
            a[i+4:i+8], a[i+8:i+12] = a[i+8:i+12], a[i+4:i+8]
        f.write_bytes(a)
        check("interchange_singletons", "negative exact slack")
        f.write_bytes(raw[:-1])
        check("truncated", "input size/read")
        f.write_bytes(bytes(len(raw)))
        check("zero", "combined potential below one")
        f.write_bytes(raw)
        k.write_bytes(keybytes[:8]+keybytes[:-8])
        check("duplicate_key", "unsorted or repeated key")
        k.write_bytes(keybytes)
        bad = wire.split()
        bad[8] = "1"
        check("bad_price", "reciprocal price", " ".join(bad))
        bad = wire.split()
        bad[6] = "1"
        check("bad_exponent", "power test", " ".join(bad))
    print(json.dumps({"status": "pass", "controls": checks}, indent=2))


if __name__ == "__main__":
    main()
