"""Exercise the unmodified Rules and Known kernels on positive and negative inputs.
Compile the original translation units without their driver main() in a temporary
directory, then append small readers. No source on disk is overwritten.
"""
import json, os, subprocess, sys, tempfile
from pathlib import Path
from checker import check, free, perfect, set_pairs, skeleton

DRIVER = r'''
int main(){
  SETUP
  int n;
  while(cin >> n){
    assert(n>=1 && n<=14);
    int val[56], mate[56]; fill(mate,mate+56,-1);
    for(int i=0;i<4*n;i++)cin>>val[i];
    for(int x=0;x<4*n;x++)if(val[x]>0)
       for(int y=0;y<4*n;y++)if(y!=x&&val[y]==val[x]){
          assert(mate[x]==-1);mate[x]=y;
       }
    int holes=0, unresolved=0, unmerged=0;
    for(int x=0;x<4*n;x++){
       holes+=val[x]<0;
       if(val[x]>0)assert(mate[x]>=0);
    }
    TEST
    cout<<unresolved<<" "<<unmerged<<endl;
  }
}
'''

RULES = r'''
    Layout board{};
    for(int x=0;x<4*n;x++)board.cell[x]=val[x]==0?O:val[x]<0?B:mate[x];
    Rules r;
    bool ok=r.run(board,n);
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)
      for(int a=0;a<4;a++)for(int b=0;b<a;b++)
        unresolved+=!r.sees(4*i+a,4*j+b);
    unmerged=r.outstanding;
    assert(ok==!unresolved);
'''

# Known accepts an active set. This driver grants it only legitimately activated
# edges. The seed for each missing corner is needed for lower37, as the original
# upper-bound driver is specialized to full displays. The DSU itself is unchanged.
KNOWN = r'''
    G u; u.m=n;
    Known k(u);
    bool active[56]={};
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)
      for(int a=0;a<4;a++)for(int b=0;b<a;b++){
        int x=4*i+a,y=4*j+b,z=4*i+b,w=4*j+a;
        if(val[x]<0||val[y]<0||val[z]<0||val[w]<0||
           (mate[x]==y&&mate[z]==w)) k.un(0,Known::tab[x][y]);
      }
    for(;;){
      bool changed=false;
      for(int x=0;x<4*n;x++){
        int y=mate[x];
        if(y<=x||active[x]||!k.known(x,y))continue;
        changed=active[x]=true;
        for(int z=0;z<4*n;z++)if(z!=x&&z!=y&&val[z]>=0)
            k.un(Known::tab[x][z],Known::tab[y][z]);
      }
      if(!changed)break;
    }
    for(int x=0;x<4*n;x++)if(mate[x]>x&&!active[x])unmerged++;
    for(int i=1;i<=3*n*(n-1);i++)unresolved+=k.rt(i)!=0;
    assert(k.complete(n)==!unresolved);
'''

def main():
    src=Path(__file__).resolve().parent
    data=src.parent/'data' if (src.parent/'data').is_dir() else src
    def load(f): return json.loads((data/f).read_text())
    C=[load('lower37.json'),load('false38.json')]
    S=skeleton((0,0,0,0))
    C.extend(set_pairs(S,P) for P in perfect(free(S)))
    expected=[]
    for M in C:
        v=check(M,details=True)
        expected.append((v['unknown'],v['unmerged']))
    assert len(C)==10397
    assert expected[:2]==[(0,0),(16,0)]
    assert sum(b==0 for a,b in expected[2:])==8
    assert all(a>0 for a,b in expected[2:])
    buf=''.join(' '.join(map(str,[len(M)]+sum(M,[])))+'\n' for M in C)
    for name,init,test in [('referee','init();',RULES),('grammar4','Known::prep();',KNOWN)]:
        raw=(src/(name+'.cpp')).read_text()
        assert raw.count('int main(')==1
        ctl=raw.split('int main(')[0]+DRIVER.replace('SETUP',init).replace('TEST',test)
        opts=['-std=c++20','-O2','-D_GLIBCXX_ASSERTIONS']
        if '--sanitize' in sys.argv:
            opts+=['-fsanitize=undefined','-fno-sanitize-recover=all']
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/'control.cpp';p.write_text(ctl)
            out=Path(d)/'control'
            subprocess.run([os.environ.get('CXX','g++'),*opts,str(p),'-o',str(out)],check=True)
            run=subprocess.run([str(out)],input=buf,text=True,stdout=subprocess.PIPE,check=True)
        got=[tuple(map(int,s.split())) for s in run.stdout.splitlines()]
        assert got==expected
        print(name,':',len(got),'matches; lower37 and false38 (unknown rectangles, unresolved pairs):',*got[:2])
    print('6 x 4: all 10395 perfect matchings fail, 8 despite full identification.')
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions must be enabled.')
    main()
