from pathlib import Path
import tempfile, os, re, json, hashlib, subprocess
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
repo=Path(__file__).resolve().parents[3]
prefix='problems.steinerberger_sphere_sequence.lean.'
src=repo/'problems/steinerberger_sphere_sequence/lean'
out=Path(tempfile.mkdtemp(prefix='sphere-sequence-public-clean-'))
tf=out/'problems/steinerberger_sphere_sequence/lean';tf.mkdir(parents=True)
# Copy the complete source closure, including the support modules.
files=sorted(src.rglob('*.lean'))
module_paths={'.'.join(p.relative_to(src).with_suffix('').parts):p for p in files}
dep={}
sha={}
for m,p in module_paths.items():
 data=p.read_bytes()
 target=tf/p.relative_to(src);target.parent.mkdir(parents=True,exist_ok=True)
 target.write_bytes(data);sha[m]=hashlib.sha256(data).hexdigest()
 dep[m]=re.findall(r'(?m)^public import '+re.escape(prefix)+r'([\w.]+)\s*$',data.decode())
 assert all(d in module_paths for d in dep[m]),(m,dep[m])
env=os.environ.copy()
env['LEAN_PATH']=str(out)+':'+':'.join(x for x in env.get('LEAN_PATH','').split(':') if x and Path(x).resolve()!=repo/'.lake/build/lib/lean')
(out/'manifest.json').write_text(json.dumps(sha,indent=2)+'\n')
def build(m):
 p=tf/module_paths[m].relative_to(src)
 cp=subprocess.run(['lean','--root',str(out),'-DwarningAsError=true','-o',str(p.with_suffix('.olean')),str(p)],cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 (out/(m+'.log')).write_text(cp.stdout)
 if cp.returncode:raise RuntimeError(m+'\n'+cp.stdout)
 for a in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',cp.stdout):
  assert set(x.strip() for x in a.split(',')) <= {'propext','Classical.choice','Quot.sound'},(m,a)
 return m
finished=set();pending=set(dep);running={}
print('Output:',out,'Modules:',len(dep),flush=True)
with ThreadPoolExecutor(max_workers=4) as pool:
 while pending or running:
  for m in sorted(list(pending)):
   if len(running)>=4:break
   if set(dep[m])<=finished:
    running[pool.submit(build,m)]=m;pending.remove(m)
  if not running:raise RuntimeError('cyclic dependency')
  done,_=wait(running, return_when=FIRST_COMPLETED)
  for f in done:
   m=f.result();running.pop(f);finished.add(m);print(len(finished),m,'PASS',flush=True)
print('Cold public module build PASS',flush=True)
