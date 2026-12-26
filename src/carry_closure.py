"""Untrusted witness keys -> a closed test. Python 3.11+, NumPy. No search graph or DP rows.
Unlike the sorted-square checker this never assumes that rows of the table arose from squares.
Only the existence of a finite set containing the seed and closed under all steps is needed.
"""
import numpy as np
import json, sys, hashlib, time
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parent))
from closure import check,hashfile,tables

def run(stem,keypath,chunk=262144):
    src=Path(stem+'.json')
    blob=Path(stem+'.i32')
    meta=json.loads(src.read_bytes())
    w,h,n,D,X,Y,a,b=(meta[j] for j in ['w','h','states','den','x','y','numerator','denominator'])
    z=meta['z']
    check(meta['columns']==4,'mask count')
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
    check(blob.stat().st_size==16*n and Path(keypath).stat().st_size==8*n,'bytes')
    tab=np.fromfile(blob,dtype='<i4').reshape(n,4)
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
    def fetch(A,B,col=slice(None)):
        idx=pos[index(A,B)]
        check(np.all(idx>0),'missing state')
        return tab[idx-1,col].astype(np.int64)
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
    swap=np.array([0,2,1,3],dtype=np.int8)
    def side(A,B):
        # m and n in this routine always refer to absolute letters.
        # Convert to relative column numbering only at a table lookup.
        t=pat[A]
        alpha=(A//2)&1
        old=A//(M//4)
        ind=np.arange(A.size)
        first=fetch(A,B)
        h=np.empty((4,A.size),np.int64)
        cost=np.empty((2,2,4,A.size),np.int64)
        for m in range(4):
            h[m]=first[ind,np.where(alpha,swap[m],m)]
        for u in (0,1):
            for c in (0,1):
                step=out[u,c,B]
                gain=step%2
                more=fetch((4*A+2*u+gain)%M,step//2)
                for m in range(4):
                    moved=np.where(old%2,0,m|(1<<(old//2)))
                    col=swap[moved] if u else moved
                    q=more[ind,col]
                    cost[u,c,m]=q*coeff[u^alpha,gain,(q>0).astype(np.int8),t]
        return h,cost
    H=gap=2**62
    for start in range(0,n,chunk):
        k=keys[start:start+chunk].astype(np.int64)
        A,B=k//M,k%M
        ha,ma=side(A,B)
        hb,mb=side(B,A)
        low=int((ha.min(axis=0)+hb.min(axis=0)).min())
        check(low>0,'mass')
        H=min(H,low)
        for i in range(4):
            for j in range(4):
                rem=unit*(ha[i]+hb[j])-(ma[0,j%2,i]+ma[1,j//2,i]+mb[0,i%2,j]+mb[1,i//2,j])
                low=int(rem.min())
                check(low>0,'drift')
                gap=min(gap,low)
    return dict(status='passed',numerator=a,denominator=b,states=n,
                minH=H,min_residual=gap,scale=unit,
                data=hashfile(blob),parameters=hashfile(src),witness=hashfile(keypath),
                source=hashfile(__file__),rows=hashfile(Path(__file__).with_name("closure.py")),numpy=np.__version__)

if __name__=='__main__':
    print(json.dumps(run(*sys.argv[1:]),indent=2))
