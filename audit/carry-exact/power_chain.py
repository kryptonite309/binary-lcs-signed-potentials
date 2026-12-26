"""Short, division-checkable proofs of rational exponent comparisons."""
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parent


def trace(x, y, p, q, scale):
    k=0
    left=right=scale
    for bit in map(int,bin(q)[2:]):
        new=2*k+bit
        delta=new*p//q-2*(k*p//q)
        numerator=x.numerator**(2*bit)*y.numerator**delta
        denominator=scale * x.denominator**(2*bit) * y.denominator**delta
        left=left**2*numerator//denominator
        right=(right**2*numerator+denominator-1)//denominator
        k=new
        yield (k,bit,delta,left,right)


def verify(x,y,p,q,scale,steps):
    if not (0 < p < q and 0 < x < 1 < y and scale > 0):
        raise ValueError("invalid parameters")
    k=m=0
    lower=upper=scale
    for new,bit,delta,L,U in steps:
        r=2*m+delta
        if not (bit in (0,1) and delta in (0,1,2) and new==2*k+bit and
                r*q <= new*p < (r+1)*q and 0 <= L <= U):
            raise ValueError("invalid step")
        den=scale*x.denominator**(2*bit)*y.denominator**delta
        num=x.numerator**(2*bit)*y.numerator**delta
        if not (L*den <= lower**2*num < (L+1)*den and
                (U-1)*den < upper**2*num <= U*den):
            raise ValueError("invalid integer rounding")
        lower,upper,k,m=L,U,new,r
    if k!=q or m!=p:
        raise ValueError("terminal exponents")
    if lower>scale:
        return "greater_than_one"
    if upper<scale:
        return "less_than_one"
    raise ValueError("inconclusive scale")


def proof(x,y,p,q,scale=10**32):
    steps=list(trace(x,y,p,q,scale))
    outcome=verify(x,y,p,q,scale,steps)
    return {"p":p,"q":q,"scale":str(scale),"step_count":len(steps),
            "outcome":outcome,"last_lower":str(steps[-1][-2]),"last_upper":str(steps[-1][-1]),
            "steps":[[k,b,d,str(L),str(U)] for k,b,d,L,U in steps]}


def main():
    path=ROOT/"intersection.json"
    scalar=ROOT/"scalars.json"
    raw=json.loads(path.read_text())
    small=json.loads(scalar.read_text())["new_scalars"]
    groups=[]
    for name,x,y,lo in [
        ("integer_grid",F(small["X"],10**12),F(small["Y"],10**12),816797425478465),
        ("unrestricted",F(raw["x"]),F(raw["y"]),816797425478134)
    ]:
        low=proof(x,y,lo,10**15)
        high=proof(x,y,lo+1,10**15)
        if low["outcome"]!="less_than_one" or high["outcome"]!="greater_than_one":
            raise ValueError("unexpected direction")
        groups.append({"name":name,"x":str(x),"y":str(y),"lower":low,"upper":high})
    print(json.dumps({"status":"pass","sha256":{p.name:sha256(p.read_bytes()).hexdigest()
           for p in (path,scalar,Path(__file__))},"groups":groups},indent=2))


if __name__=="__main__":
    main()
