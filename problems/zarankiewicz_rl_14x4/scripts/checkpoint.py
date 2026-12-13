"""Generate a restartable variant; do not change the mathematical generation code.
Run: python checkpoint.py ; ./referee_resume 14 18
Optional stop for a rehearsal: STOP_AFTER=7.3 ./referee_resume 14 18
Fragments live in cwd/levels. On restart they must be a single intact prefix.
"""
from pathlib import Path
import hashlib,os,subprocess
src=Path('referee.cpp').read_text()
digest=hashlib.sha256(src.encode()).hexdigest()
assert digest=='2aa904351520065b47ef4433b867fce05c9af4f189eeabba96c08cfa72ad297f'
insert=Path('checkpoint.inc').read_text()
tag=hashlib.sha256((digest+'\n'+insert).encode()).hexdigest()
assert src.count('int main(int argc,char**argv){')==1 and src.count('   generate(n,g);')==1
src=src.replace('int main(int argc,char**argv){',insert.replace('REPLACE_DIGEST',tag)+'\nint main(int argc,char**argv){')
src=src.replace('\n   generate(n,g);','\n   if (restartable(n,g)) return 0;')
assert src.count('generate(n,g);')==1 and src.count('if (restartable(n,g)) return 0;')==1
Path('referee_resume.cpp').write_text(src)
subprocess.run([os.environ.get('CXX','g++'),'-std=c++20','-O3','-march=native','referee_resume.cpp','-o','referee_resume'],check=True)
print('Checkpoint label:',tag)
