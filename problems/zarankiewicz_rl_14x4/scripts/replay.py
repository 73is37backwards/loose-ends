"""Rebuild and compare the finite calculations. Only Python's standard library is used.
Usage: python3 scripts/replay.py [controls|reference|cross|all] [--sanitize]
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'data'
SRC = ROOT / 'scripts'
CXX = os.environ.get('CXX', 'g++')

def require(c, message):
    if not c:
        raise RuntimeError(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def validate():
    manifest = ROOT / 'MANIFEST.sha256'
    files = set()
    for rec in manifest.read_text().splitlines():
        x, name = rec.split('  ', 1)
        path = ROOT / name
        require(path.is_file() and sha(path) == x, 'Digest mismatch: ' + name)
        files.add(path)
    for path in [*SRC.iterdir(), *DATA.iterdir()]:
        if path.is_file() and path.suffix in ('.py','.cpp','.inc','.txt','.json'):
            require(path in files, 'Unlisted computational input: ' + path.name)
    print('Manifest and archived source hashes: OK', flush=True)
    for name in ['referee', 'grammar4']:
        m = json.loads((DATA / (name+'-metrics.json')).read_text())
        require(sha(SRC / (name+'.cpp')) == m['source_sha256'], name + ': changed engine')
        require(m['exit_code'] == 0 and m['summary'] in canonical(name).splitlines(),
                name + ': bad archived metadata')
        other = 'referee-checkpointed.txt' if name == 'referee' else 'grammar4-native.txt'
        require(normalize(canonical(name)) == normalize((DATA/other).read_text()), name+': archived logs differ')
    print('Both pairs of archived transcripts agree off the timing fields.', flush=True)

def canonical(name):
    return (DATA / (name + '-run.txt')).read_text()

def normalize(txt):
    return [re.sub(r' (?:time=|t=|t )[0-9.eE+-]+$', '', line)
            for line in txt.splitlines() if not line.startswith(('SAVED ', 'RESTORED '))]

def call(d, args, **kw):
    print('+', ' '.join(args), flush=True)
    return subprocess.run(args,cwd=d,check=True,**kw)

def tables(d):
    call(d, [sys.executable, 'tails.py'])
    for name in ['ppcodes.txt', 'tails.txt']:
        require((d/name).read_bytes() == (DATA/name).read_bytes(), 'Changed table: '+name)
    print('Both auxiliary tables regenerated verbatim.', flush=True)

def controls(d, sanitize):
    for name in ['lower37.json', 'proof37.json', 'false38.json']:
        shutil.copyfile(DATA/name,d/name)
    call(d,[sys.executable,'verify37.py'])
    call(d,[sys.executable,'layers.py'])
    call(d,[sys.executable,'checker.py'])
    require(json.loads((d/'lower37.json').read_text()) == json.loads((DATA/'lower37.json').read_text()),
            'The 15-row deletion did not reproduce the archived witness.')
    call(d,[sys.executable,'kernel_controls.py'] + (['--sanitize'] if sanitize else []))
    tables(d)
    for name in ['pp_structure.py','reframe.py','stress.py','audit_components.py','audit_frontier.py']:
        call(d,[sys.executable,name] + (['--full-core'] if name == 'stress.py' else []))
    print('Controls passed. These controls are NOT the full exclusion.', flush=True)

def search(d, name):
    metadata = json.loads((DATA / (name + '-metrics.json')).read_text())
    flags = ['-O3','-std=c++20']
    args = ['./'+name, *(['14','18'] if name == 'referee' else ['18','14','50000000'])]
    if name == 'referee':
        flags.append('-march=native')
    require(args==metadata['run'], 'Bad search parameters')
    call(d, [CXX,*flags,name+'.cpp','-o',name])
    # Stream all progress to stderr; require successful termination and no witness.
    print('+',' '.join(args),flush=True)
    with subprocess.Popen(args,cwd=d,text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as p:
        lines=[]
        for line in p.stderr:
            sys.stderr.write(line)
            lines.append(line)
            if 'HIT!' in line or 'OVERSIZE' in line or 'COMPLETE FROM TAIL' in line:
                p.kill()
                raise RuntimeError('Positive result: inspect before claiming exclusion')
        output=p.stdout.read()
        result=p.wait()
    require(result == 0 and not output,'Nonzero exit or witness: '+output[:1200])
    actual=''.join(lines)
    require(normalize(actual)==normalize(canonical(name)),
            'Replay counters differ from the archive. Check the build and column tie ordering.')
    print(name + ': complete; all reported counters agree with the archived run.', flush=True)

def main():
    if not __debug__: raise RuntimeError('Use Python with assertions enabled.')
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('mode',nargs='?',choices=['controls','reference','cross','all'],default='controls')
    ap.add_argument('--sanitize',action='store_true',help='Use UBSan in the small kernel tests only.')
    args=ap.parse_args()
    validate()
    with tempfile.TemporaryDirectory(prefix='rl-14x4-') as name:
        d=Path(name)
        for p in SRC.iterdir():
            if p.suffix in ('.py','.cpp','.inc'):
                shutil.copyfile(p,d/p.name)
        if args.mode in ('controls','all'):
            controls(d,args.sanitize)
        if args.mode in ('reference','all'):
            # No tables or data files are needed by the reference executable.
            with tempfile.TemporaryDirectory(prefix='rl-reference-') as second:
                private=Path(second)
                shutil.copyfile(SRC/'referee.cpp',private/'referee.cpp')
                search(private,'referee')
        if args.mode in ('cross','all'):
            if args.mode=='cross':tables(d)
            search(d,'grammar4')
if __name__=='__main__':main()
