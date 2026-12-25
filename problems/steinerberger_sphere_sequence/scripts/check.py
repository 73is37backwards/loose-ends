from pathlib import Path
import tempfile, os, re, json, hashlib, subprocess
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
repo=Path(__file__).resolve().parents[3]
prefix='problems.steinerberger_sphere_sequence.lean.'
src=repo/'problems/steinerberger_sphere_sequence/lean'
out=Path(tempfile.mkdtemp(prefix='sphere-sequence-public-clean-'))
tf=out/'problems/steinerberger_sphere_sequence/lean';tf.mkdir(parents=True)
# Reuse only the separately checked variance dependency's compiled modules.
# The new problem's entire source closure is copied and rebuilt from scratch.
variance_build=repo/'.lake/build/lib/lean/problems/steinerberger_distance_variance'
if not variance_build.is_dir():
    raise SystemExit('Build the verified variance dependency first')
(out/'problems/steinerberger_distance_variance').symlink_to(variance_build,target_is_directory=True)
files=sorted(src.glob('*.lean'))
dep={p.stem:[] for p in files}
sha={}
for p in files:
 data=p.read_bytes()
 (tf/p.name).write_bytes(data);sha[p.name]=hashlib.sha256(data).hexdigest()
 dep[p.stem]=re.findall(r'(?m)^public import '+re.escape(prefix)+r'(\w+)\s*$',data.decode())
 assert all(d in dep for d in dep[p.stem])
env=os.environ.copy()
env['LEAN_PATH']=str(out)+':'+':'.join(x for x in env.get('LEAN_PATH','').split(':') if x and Path(x).resolve()!=repo/'.lake/build/lib/lean')
(out/'manifest.json').write_text(json.dumps(sha,indent=2)+'\n')
def build(m):
 p=tf/(m+'.lean')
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
