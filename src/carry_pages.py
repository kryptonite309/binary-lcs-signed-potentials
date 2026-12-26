"""Make Lean inputs. All untrusted hints and the table become literal Lean terms.
The operation that uses a hint checks the decoded state for equality, including every bit.
"""
import hashlib, sys, json
from pathlib import Path
import numpy as np
def sha(f):
    with open(f,'rb') as s:return hashlib.file_digest(s,'sha256').hexdigest()
def write(base,keys,out,prefix,span,refine=None):
    meta=Path(base+'.json');data=Path(base+'.i32')
    d=json.loads(meta.read_text())
    w,h,n,D,x,y,z,a,b=[d[v] for v in ('w','h','states','den','x','y','z','numerator','denominator')]
    assert prefix.isascii() and prefix.isalnum() and prefix[0].isalpha()
    assert 1<=h<=w<=8 and len(z)==1<<(h-1)
    out=Path(out);out.mkdir(exist_ok=True,parents=True)
    digests={}
    def save(name,msg):
        f=out/(prefix+name+'.lean')
        raw=msg.encode('utf-8')
        if f.exists():
            assert f.read_bytes()==raw,str(f)
        else:f.write_bytes(raw)
        digests[f.name]=hashlib.sha256(raw).hexdigest()
    k=np.memmap(keys,dtype='<u8',mode='r')
    v=np.memmap(data,dtype='<i4',mode='r')
    assert len(k)==n and len(v)==4*n and d["columns"]==4 and v.min()>-(1<<29) and v.max()<1<<29
    assert k[-1]<1<<(4*w) and (k[1:]>k[:-1]).all()
    def six(buf,column,u,L):
        for j in range(L):
            buf[:,column+j]=48+((u>>(6*(L-1-j)))&63)
    def encode(buf):
        z=[]
        for start in range(0,len(buf),8192):
            ss=buf[start:start+8192].tobytes().decode('ascii')
            z.append('r#"'+ss+'"#')
        return '#['+',\n'.join(z)+']'
    head='module\npublic import CarryCore\n'
    scope='@[expose] public section\nnamespace C31.'+prefix+'\n'
    end='end C31.'+prefix+'\n'
    imports='';pack=[]
    section=128*8192
    for i,start in enumerate(range(0,n,section)):
        stop=min(start+section,n)
        buf=np.empty((stop-start,26),dtype=np.uint8)
        six(buf,0,k[start:stop],6)
        for j in range(4):six(buf,6+j*5,v[4*start+j:4*stop:4]+(1<<29),5)
        name='Rows'+str(i)
        save(name,head+scope+f'def r{i} : Pack.Data := '+encode(buf)+'\n'+end)
        imports+='public import '+prefix+name+'\n'
        pack.append('r'+str(i))
    loc=np.searchsorted(k,np.arange((int(k[-1])>>9)+2,dtype=np.uint64)<<9)
    hints=[]
    for i,start in enumerate(range(0,len(loc),section)):
        u=loc[start:start+section]
        buf=np.empty((len(u),6),dtype=np.uint8)
        six(buf,0,u,6)
        name='Dir'+str(i)
        save(name,head+scope+f'def h{i} : Pack.Data := '+encode(buf)+'\n'+end)
        imports+='public import '+prefix+name+'\n'
        hints.append('h'+str(i))
    def join(entries):
        if len(entries)==1:return entries[0]
        m=len(entries)//2
        return '('+join(entries[:m])+' ++ '+join(entries[m:])+')'
    # Optional sharper table. Keep the original price function and all P entries.
    change=''
    if refine:
        from fractions import Fraction
        stats=json.loads(Path(refine).read_bytes())
        assert stats['status']=='pass'
        u,v=Fraction(stats['x']),Fraction(stats['y'])
        denom=u.denominator*v.denominator
        xn,yn=u.numerator*v.denominator,v.numerator*u.denominator
        if prefix=='I8': a,b=816797425478135,10**15
        elif prefix=='R8': a,b=81674708517119,10**14
        else:raise ValueError('unknown target')
        change=f'\ndef t : Carry := {{ baseTable with X:={xn},Y:={yn},D:={denom} }}\n'
    name0='baseTable' if refine else 't'
    save('Table',head+imports+scope+'def records := '+join(pack)+'\ndef hints := '+join(hints)+
         f'\ndef {name0} := CarryPack.make {w} {h} {n} {x} {y} {D} #['+','.join(map(str,z))+'] records hints\n'+change+end)
    title='import '+prefix+'Table\nnamespace C31.'+prefix+'\nset_option maxHeartbeats 8000000\nset_option pp.fullNames true\nset_option pp.privateNames true\n'
    if refine:
        power=(Path(__file__).resolve().parents[1]/'formal'/'PowerSteps.lean').read_text()
        power=power[:power.index('def grid : Ratio')]+'end C31.PowerSteps\n'
        aux=title.replace('namespace C31.'+prefix+'\n',power+'\nnamespace C31.'+prefix+'\n')
        aux+=f'''open C31.PowerSteps
set_option maxRecDepth 12000
theorem startVerified (s : Carry) (p q : Nat)
    (init : (s.seen (seed s.w) && decide (0 < s.w ∧ 0 < s.X ∧ 0 < s.D ∧ s.D < s.Y ∧ 0 < q)) = true)
    (cmp : PowerSteps.check ⟨s.X,s.D,s.Y,s.D⟩ scale p q (plan p q) = true) :
    s.start p q = true := by
  simp only [Carry.start, Bool.and_eq_true, decide_eq_true_eq] at init ⊢
  obtain ⟨seeded,hw,hx,hd,hy,hq⟩ := init
  exact ⟨seeded,hw,hx,hd,hy,hq,raw scale s.X s.D s.Y s.D p q _ cmp⟩
theorem initial : t.start {a} {b} := by
  apply startVerified
  · native_decide
  · decide +kernel
#print axioms initial
'''
        save('Start',aux+end)
    else:
        save('Start',title+f'theorem initial : t.start {a} {b} := by native_decide\n#print axioms initial\n'+end)
    pieces=[]
    for i,start in enumerate(range(0,n,span)):
        length=min(n-start,span)
        save('Part'+str(i),title+f'theorem ready{i} : t.sectionOK {start} {length} := by native_decide\n#print axioms ready{i}\n'+end)
        pieces.append([start,length])
    info=dict(prefix=prefix,keys=sha(keys),parameters=sha(meta),data=sha(data),width=w,n=n,p=a,q=b,pieces=pieces,files=digests)
    (out/(prefix+'.json')).write_text(json.dumps(info,indent=2)+'\n')
if __name__=='__main__':write(*sys.argv[1:5],int(sys.argv[5]),*sys.argv[6:])
