"""Produce a continuous two-line optimality proof for a fixed four-column profile."""
import argparse
from fractions import Fraction as F
import json
import os
from pathlib import Path
import subprocess
from lines import EVIDENCE, HERE, read_line, table, exponent_bounds
from replay import DEFAULT_KEYS, parameters, require, digest, unique
from power_chain import proof

BIN=HERE/".build/auto"


def envelope(lines):
    top={}
    for a,b in sorted(lines):
        if b not in top or top[b]<a:
            top[b]=a
    hull=[]
    for b in sorted(top):
        a=top[b]
        while hull:
            c,d,t=hull[-1]
            y=(c-a)/(b-d)
            if t is None or y>t:
                break
            hull.pop()
        hull.append((a,b,y if hull else None))
    return hull


def support(lines, digits):
    hull=envelope(lines)
    for (a,b,_),(c,d,y) in zip(hull,hull[1:]):
        f=a+b*y
        if y<=1 or f<=1:
            continue
        lo,hi=exponent_bounds(f,y)
        if not (0<lo<hi<1 and b<=lo*f/(2*y) and hi*f/(2*y)<=d):
            continue
        q=10**digits
        p=int(lo*q)
        # Round the log bracket outwards and check the bracket by integer chains.
        if not (0<p and p+1<q and hi*q<p+1 and b<=F(p,2*q)*f/y<=F(p+1,2*q)*f/y<=d):
            continue
        require(c+d*y==f and b<d, "inconsistent intersection")
        return [lines[(a,b)],lines[(c,d)]],f,y,p,q
    raise ValueError("no certified pair at this precision. No optimality claim.")


def run(program, files, stdin, threads):
    process=subprocess.run([BIN/program,*files], input=stdin, text=True, stdout=subprocess.PIPE,
                           env={**os.environ, "OMP_NUM_THREADS":str(threads),
                                "OMP_THREAD_LIMIT":str(threads)},check=True)
    return process.stdout


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("profile",help="stem of the evidence and of a passing result-*.json")
    p.add_argument("--keys",type=Path,default=DEFAULT_KEYS)
    p.add_argument("--threads",type=int,choices=(1,2),default=2)
    p.add_argument("--digits",type=int,choices=range(8,19),default=15)
    p.add_argument("--witness",type=Path,help="read just two row IDs from an earlier receipt")
    args=p.parse_args()
    name=args.profile
    require(name.startswith("c") and name[1:].isdecimal() and name.isascii(),"invalid stem")
    metadata=EVIDENCE/(name+".json")
    values=metadata.with_suffix(".i32")
    source=HERE/("result-"+name+".json")
    raw=metadata.read_bytes()
    d=json.loads(raw,object_pairs_hook=unique)
    wire=parameters(d)
    keys=args.keys/f"g{d['w']}.keys"
    r=json.loads(source.read_bytes(),object_pairs_hook=unique)
    require(r["status"]=="pass" and r["profile"]==name,"full exact replay required")
    files=[metadata,values,keys, HERE/"exact.cpp",HERE/"replay.py",HERE/"keys.cpp"]
    sources=files+[source]+[HERE/x for x in ("profile.cpp","intersection.cpp","lines.py",
                                   "auto.sh","auto.py","power_chain.py")]

    def fingerprints():
        return {x.name:digest(x) for x in sources}

    before=fingerprints()
    require(raw==metadata.read_bytes() and all(before[x.name]==r["sha256"][x.name] for x in files),
            "changed inputs or sources since full replay")
    if args.witness:
        rows={tuple(t) for t in json.loads(args.witness.read_bytes())["support"]["rows"]}
        require(len(rows)==2, "two witnesses required")
    else:
        raw=run("profile",(keys,values),wire,args.threads)
        rows={tuple(map(int,s.split())) for s in raw.splitlines()}
    with table(args.keys,name) as t:
        lines={read_line(*t,*row):row for row in sorted(rows)}
    pair,f,y,p,q=support(lines,args.digits)
    # Re-read just the two constraints from table bytes, with no search arithmetic.
    with table(args.keys,name) as t:
        (a,b),(c,e)=[read_line(*t,*row) for row in pair]
    x=1/f
    require(a+b*y==c+e*y==f and b<e and 0<x<1<y, "intersection")
    require(b*y<=F(p,2*q)*f<F(p+1,2*q)*f<=e*y,"support slopes")
    costs=[F(z,d["den"]) for z in d["z"]]
    require(all(max(x*z,x/z)<=F(99,100) for z in costs),"price bound")
    low,high=[proof(x,y,n,q,scale=10**(args.digits+20)) for n in (p,p+1)]
    require(low["outcome"]=="less_than_one" and high["outcome"]=="greater_than_one",
            "power directions")
    params=[d[k] for k in ("w","h","states","den")]
    params+=[x.numerator,x.denominator,y.numerator,y.denominator]+d["z"]
    data=run("intersection",(keys,values)," ".join(map(str,params)),args.threads)
    full=json.loads(data,object_pairs_hook=unique)
    checks=r["integer_checks"]
    require(full["orbits"]==checks["swap_orbits"] and full["fixed"]==checks["swap_fixed"]
            and full["combinations"]==checks["mask_pairs_tested"]==16*full["orbits"]
            and full["minimum_mass"]==checks["minimum_combined_potential"]>=1
            and full["minimum_slack"]==0 and full["zero_slacks"]>=2,"full exact coverage")
    require(before==fingerprints(),"input or source changed during replay")
    out={"profile":name,"status":"pass","sha256":before,
         "scope":"unique scalar optimum only at these fixed prices and full table",
         "x":str(x),"y":str(y),"support":{"rows":pair,
         "lines":[[str(a),str(b)],[str(c),str(e)]]},
         "exponent_open_interval":[p,p+1,q],"full_exact_replay":full,
         "power_chains":[low,high]}
    print(json.dumps(out,indent=2))


if __name__=="__main__":
    main()
