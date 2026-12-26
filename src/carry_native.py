"""Literal-table compilation and resumable Lean native evaluation, from generated pages.
The .so here is built only from the Lean-generated C for GridCore and CarryCore.
"""
from pathlib import Path
import os,sys,hashlib,shutil,json,subprocess,time,threading,concurrent.futures
root=Path(__file__).resolve().parents[1]
def need(ok,msg):
    if not ok: raise RuntimeError(msg)
def sha(f):
    with open(f,'rb') as s:return hashlib.file_digest(s,'sha256').hexdigest()
def write(p,b):
    part=p.with_suffix(p.suffix+'.incoming')
    part.write_text(json.dumps(b,indent=2)+'\n')
    part.replace(p)
def run(work,name,jobs):
    d=Path(work).resolve()
    spec=json.loads((d/(name+'.json')).read_text())
    need(name==spec['prefix'] and 1<=jobs<=12,'args')
    stamp=root/'results'/'lean'/name
    stamp.mkdir(exist_ok=True,parents=True)
    env=os.environ.copy()
    env.update(LEAN_PATH=str(d),LEAN_NUM_THREADS='1',MALLOC_ARENA_MAX='2')
    src=root/'formal'/'GridCore.lean'
    carry=root/"formal"/"CarryCore.lean"
    inputs=dict(carry=sha(carry),grid=sha(src),lean=sha(shutil.which('lean')),leanc=sha(shutil.which('leanc')),
                spec=sha(d/(name+'.json')),version=subprocess.check_output(['lean','--version'],text=True).strip())
    need('version 4.36.0,' in inputs['version'],'Lean version')
    receipt=d/(name+'-done.json')
    if receipt.exists():
        status=json.loads(receipt.read_text())
        need(status['inputs']==inputs,'use a fresh directory after input changes')
    else:
        status=dict(inputs=inputs,modules={},status='in progress')
    status['status']='in progress'
    shutil.copyfile(src,d/'GridCore.lean')
    shutil.copyfile(carry,d/'CarryCore.lean')
    shutil.copyfile(d/(name+'.json'),stamp/'inputs.json')
    lock=threading.Lock()
    def save():
        write(receipt,status)
        write(stamp/'native.json',status)
    save()
    def action(tag,cmd,out,strict=False):
        old=status['modules'].get(tag)
        log=d/(tag+'.log')
        if old:
            need(old['command']==cmd and old['output']=={k:sha(d/k) for k in out}
                 and old['log']==sha(log),'changed output '+tag)
            return
        start=time.monotonic()
        with open(log,'wb') as f:
            rc=subprocess.run(cmd,cwd=d,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
        msg=log.read_text(errors='replace')
        need(rc==0 and 'error:' not in msg and 'sorry' not in msg,tag+' failed '+msg[:600])
        if strict:need(msg.count('native_decide.ax_')==1,tag+' native dependency')
        with lock:
            status['modules'][tag]=dict(command=cmd,seconds=round(time.monotonic()-start,3),
                output={k:sha(d/k) for k in out},log=sha(log))
            if strict: shutil.copyfile(log,stamp/(tag+'.log'))
            save()
            print(tag,len(status['modules']),status['modules'][tag]['seconds'],flush=True)
    def mod(tag,compile=False,plugin=False):
        if tag not in ('GridCore','CarryCore'):
            need(spec['files'][tag+'.lean']==sha(d/(tag+'.lean')),'changed source')
        cmd=['lean','-j1','-DwarningAsError=true','-o',tag+'.olean']
        out=[tag+'.olean']
        if compile:cmd+=['-c',tag+'.c'];out+=[tag+'.c']
        if plugin:cmd+=['--plugin='+str(d/'libCarryCore.so')]
        action(tag,cmd+[tag+'.lean'],out,plugin)
    mod('GridCore',True)
    mod('CarryCore',True)
    action('coreC',['leanc','-O3','-fPIC','-shared','-DLEAN_EXPORTING','GridCore.c','CarryCore.c','-o','libCarryCore.so'],['libCarryCore.so'])
    def many(group,native=False):
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as exe:
            results=[exe.submit(mod,t,False,native) for t in group]
            for x in results:x.result()
    many([f[:-5] for f in spec['files'] if f.startswith((name+'Rows',name+'Dir'))])
    mod(name+'Table')
    mod(name+'Start',plugin=True)
    many([name+'Part'+str(i) for i in range(len(spec['pieces']))],True)
    status['status']='native checks passed'
    save()
if __name__=='__main__':run(sys.argv[1],sys.argv[2],int(sys.argv[3]))
