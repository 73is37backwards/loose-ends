"""Runs every row of far_cases.txt (or, with --check, only reads far_results.txt) and verifies that all bounds are below 0.1075 and that
the intervals cover [35.5,90] (first family) and [53.5,67] (third-gap family) with the parameters used in the paper.
usage: run_far.py path/to/far_bound [processes]   |   run_far.py --check"""
import re,subprocess,sys,os
from concurrent.futures import ThreadPoolExecutor
here=os.path.dirname(os.path.abspath(__file__)); cases=[l.split() for l in open(here+"/far_cases.txt")]; out=here+"/far_results.txt"
if sys.argv[1]!="--check":
    run=lambda c:subprocess.run([sys.argv[1]]+c,capture_output=True,text=True).stdout.strip() or "ERROR "+" ".join(c)
    with ThreadPoolExecutor(int(sys.argv[2]) if len(sys.argv)>2 else 2) as p: open(out,"w").write("\n".join(p.map(run,cases))+"\n")
R=[l.strip() for l in open(out)]; ok=len(R)==len(cases); worst=[0,0]; fam=[[],[]]
for c,l in zip(cases,R):
    m=re.match(r"OK\s+N=(\d+) k=([\d.]+) g1=\[([\d.]+),([\d.]+)\] delta=([\d.]+) w=(\d+) L0=(\d+) bound=(-?[\d.]+)",l)
    if not m: ok=False; print("bad row:",c,l); continue
    v=list(map(float,m.groups())); ok&=all(abs(a-float(b))<1e-9 for a,b in zip(v,c)) and v[7]<.1075; j=int(v[6]>0); worst[j]=max(worst[j],v[7]); fam[j].append(v)
def cover(F,lo,hi):
    x=lo
    for v in sorted(F,key=lambda v:v[2]):
        if v[2]>x+1e-9: return False
        x=max(x,v[3])
    return x>=hi-1e-9
ok&=cover(fam[0],35.5,90) and cover(fam[1],53.5,67) and all(v[5]==(8 if 53.5<=v[2]<67 else 0) for v in fam[0]) and all(v[5]==8 and v[6]==17 for v in fam[1])
print(len(fam[0]),"+",len(fam[1]),"cases; largest bounds",*worst,"PASS" if ok else "FAIL"); sys.exit(not ok)
