"""Untrusted witness keys -> a closed test. Python 3.11+, NumPy. No search graph or DP rows.
Unlike audit.py this never assumes that rows of the table arose from squares.
Only the existence of a finite set containing the seed and closed under all steps is needed.
"""
import numpy as np
import json, sys, hashlib, time
from pathlib import Path

def check(test, msg):
    if not test:
        raise ValueError(msg)

def hashfile(path):
    with open(path,"rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()

def tables(w,h):
    M=4**w
    out=np.empty((2,2,M),dtype=np.int64)
    hist=np.empty(M,dtype=np.int32)
    reverse=lambda v: sum(((v>>j)&1)*4**(w-1-j) for j in range(w))
    pack=np.array([reverse(i) for i in range(2**w)]).tolist()
    for arm in range(M):
        digits=[(arm//(4**j))%4 for j in reversed(range(w))]
        sl=sum((d%2)<<j for j,d in enumerate(digits))
        mask=sum((d//2)<<j for j,d in enumerate(digits))
        actor=digits[-1]//2
        hist[arm]=sum(((digits[-j-2]//2)^actor)<<j for j in range(h-1))
        for u in (0,1):
            hits=mask if u else mask^(2**w-1)
            v=sl | hits
            for c in (0,1):
                # Bit-parallel LCS update with a possibly raised left boundary.
                fresh=v & ~(v-((sl<<1)+(1-c)))
                change=c+fresh.bit_count()-sl.bit_count()
                # Cross-check the local rule against the one-cell truth table over every arm.
                carried=c
                for j,d in enumerate(digits):
                    oc=carried
                    carried=(1-(d%2)) & (carried | int((d//2)==u))
                    check((fresh>>j)&1 == (d%2)+carried-oc,'slope')
                check(carried==change,'corner')
                out[u,c,arm]=2*(2*pack[mask]+pack[fresh])+change
    return out,hist

def run(stem,keypath,chunk=262144):
    src=Path(stem+'.json')
    blob=Path(stem+'.i32')
    meta=json.loads(src.read_bytes())
    w,h,n,D,X,Y,a,b=(meta[j] for j in ['w','h','states','den','x','y','numerator','denominator'])
    z=meta['z']
    check(all(type(t) is int for t in [w,h,n,D,X,Y,a,b,*z]),'integers')
    check(1<=h<=w<=8 and 0<n<2**31 and 0<X<D<Y and 0<a<b<=1000000 and len(z)==2**(h-1),'shape')
    check(X**(2*b)*Y**a>D**(2*b+a),'target')
    check(all(X<k and X*k<D*D for k in z),'axis')
    unit=2**30
    coeff=np.empty((2,2,2,len(z)),np.int64)
    for l,k in enumerate(z):
        for pay,(v,t) in enumerate([(k,D),(D,k)]):
            for inc,add in enumerate([D,Y]):
                num,den=unit*X*v*add,2*D*D*t
                check(num>0 and num<=den*2**31,'coefficient size')
                coeff[pay,inc,0,l]=num//den
                coeff[pay,inc,1,l]=(num+den-1)//den
    # The maximum magnitude of a term is 2^60, of the complete residual < 2^63.
    check(blob.stat().st_size==4*n and Path(keypath).stat().st_size==8*n,'bytes')
    tab=np.fromfile(blob,dtype='<i4')
    check(tab.min()>-2**29 and tab.max()<2**29,'potential size')
    keys=np.memmap(keypath,mode='r',dtype='<u8')
    M=4**w
    flip=2*((M-1)//3)
    def index(A,B):
        nz=(A//2)&1
        A=A^(nz*flip)
        B=B^(nz*flip)
        return (A//4*2+A%2)*M+B
    pos=np.zeros(M*M//2,dtype=np.int32)
    def fetch(A,B):
        idx=pos[index(A,B)]
        check(np.all(idx>0),'missing state')
        return tab[idx-1].astype(np.int64)
    last=-1
    for start in range(0,n,chunk):
        s=keys[start:start+chunk].astype(np.int64)
        check(last<int(s[0]) and s[-1]<M*M and np.all(s[1:]>s[:-1]),'strict sorted keys')
        last=int(s[-1])
        A,B=s//M,s%M
        check(np.all((A&2)==0),'first letter')
        pos[index(A,B)]=np.arange(start+1,start+1+len(s),dtype=np.int32)
    fetch((M-1)//3,(M-1)//3)
    out,pat=tables(w,h)
    def side(A,B):
        t=pat[A]
        myletter=(A//2)&1
        acc=np.zeros(len(A),dtype=np.int64)
        for u in (0,1):
            vals=[]
            for c in (0,1):
                m=out[u,c,B]
                gain=m%2
                q=fetch((4*A+2*u+gain)%M,m//2)
                vals.append(q*coeff[u^myletter,gain,(q>0).astype(np.int8),t])
            acc+=np.maximum(*vals)
        return acc
    H=gap=2**62
    for start in range(0,n,chunk):
        k=keys[start:start+chunk].astype(np.int64)
        A,B=k//M,k%M
        left=fetch(A,B)+fetch(B,A)
        rem=unit*left-side(A,B)-side(B,A)
        check(left.min()>0 and rem.min()>0,'mass or drift')
        H=min(H,int(left.min()))
        gap=min(gap,int(rem.min()))
    return dict(status='passed',numerator=a,denominator=b,states=n,
                minH=H,min_residual=gap,scale=unit,
                data=hashfile(blob),parameters=hashfile(src),witness=hashfile(keypath),
                source=hashfile(__file__),numpy=np.__version__)

if __name__=='__main__':
    print(json.dumps(run(*sys.argv[1:]),indent=2))
