"""Compile the uniform-word bridge and discharge the coverage of a concrete table."""
from pathlib import Path
import os,sys,hashlib,shutil,json,subprocess,time,re
root=Path(__file__).resolve().parents[1]
def need(ok,msg):
    if not ok:raise RuntimeError(msg)
def sha(f):
    with open(f,'rb') as s:return hashlib.file_digest(s,'sha256').hexdigest()
def merge(expr):
    if len(expr)==1:return expr[0]
    k=len(expr)//2
    return '(Carry.join t '+merge(expr[:k])+' '+merge(expr[k:])+')'
def conclude(folder,prefix):
    d=Path(folder).resolve()
    r=root/'results'/'lean'/prefix
    info=json.loads((d/(prefix+'-done.json')).read_text())
    need(info['status']=='native checks passed','unfinished checks')
    for part,rec in info['modules'].items():
        need(rec['output']=={k:sha(d/k) for k in rec['output']},'changed build '+part)
    need(info['inputs']['grid']==sha(root/'formal'/'GridCore.lean')==sha(d/'GridCore.lean'),'changed core')
    need(info['inputs']['carry']==sha(root/'formal'/'CarryCore.lean')==sha(d/'CarryCore.lean'),'changed carry core')
    need(info['inputs']['spec']==sha(d/(prefix+'.json')),'changed index')
    need(info['inputs']['lean']==sha(shutil.which('lean')),'changed executable')
    spec=json.loads((d/(prefix+'.json')).read_text())
    need(spec['files']=={s:sha(d/s) for s in spec['files']},'changed source')
    env=os.environ.copy()
    env['LEAN_PATH']=str(d)+':'+env.get('LEAN_PATH','')
    env['MALLOC_ARENA_MAX']='2'
    modules={}
    def module(name):
        s=d/(name+'.lean')
        o=d/(name+'.olean')
        log=r/(name+'.log')
        t=time.monotonic()
        with open(log,'wb') as f:
            rc=subprocess.run(['lean','-j2','-DwarningAsError=true','-o',o.name,s.name],
                cwd=d,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
        msg=log.read_text()
        need(rc==0 and 'error:' not in msg and 'sorry' not in msg,name+' failed '+msg[:900])
        modules[name]=dict(input=sha(s),output=sha(o),log=sha(log),seconds=round(time.monotonic()-t,3))
        return msg
    for m in ['Draws','Subsequence','Saturation','Wings','Layers','Transfer','Checks','Response','CarryChecks']:
        shutil.copyfile(root/'formal'/(m+'.lean'),d/(m+'.lean'))
        txt=module(m)
        if m in ['Checks','CarryChecks']:need('[propext, Classical.choice, Quot.sound]' in txt and 'native' not in txt,'generic proof axioms')
    n=spec['n'];p=spec['p'];q=spec['q']
    ids=range(len(spec['pieces']))
    coverage=merge(['(Carry.sound t ready'+str(i)+')' for i in ids])
    src='import CarryChecks\nimport '+prefix+'Start\n'+''.join('import '+prefix+'Part'+str(i)+'\n' for i in ids)
    src+='namespace C31.'+prefix+'''
open Filter Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option pp.fullNames true
set_option pp.privateNames true
theorem allRows : t.Span 0 '''+str(n)+' :=\n  '+coverage+'''
theorem equal_binary_upper :
    ∃ g : ℝ, Tendsto (fun n : ℕ => Saturation.expected 2 n n / n) atTop (𝓝 g) ∧
      g < ('''+str(p)+':ℝ)/'+str(q)+''' :=
  t.final initial allRows
#print axioms equal_binary_upper
end C31.'''+prefix+'\n'
    name=prefix+'Final'
    (d/(name+'.lean')).write_text(src)
    (r/(name+'.lean')).write_text(src)
    txt=module(name)
    labels={'C31.'+prefix+'.'+t+'._native.native_decide.ax_1_1' for t in ['initial']+['ready'+str(i) for i in ids]}
    need(labels==set(re.findall(r'C31\.\w+\.\w+\._native\.native_decide\.ax_\d+_\d+',txt)),'unexpected native dependencies '+txt[:450])
    need(set(re.split(r'[,\s]+',txt.split('axioms: [',1)[1].split(']')[0].strip()))==
         labels|{'propext','Classical.choice','Quot.sound'},'unexpected axioms')
    summary=dict(status='passed',theorem='C31.'+prefix+'.equal_binary_upper',p=p,q=q,
        native_decisions=len(labels),binding=sha(d/(prefix+'-done.json')),modules=modules)
    (r/'conclusion.json').write_text(json.dumps(summary,indent=2)+'\n')
    print('PASS',summary['theorem'],p,q,summary['native_decisions'])
if __name__=='__main__':conclude(*sys.argv[1:3])
