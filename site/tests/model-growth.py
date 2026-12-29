"""The bytes fetched for existing models must stay independent of catalogue size."""
import gzip
import sys
from pathlib import Path
SITE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SITE))
from model_files import split
from data import BLOCK
source = (SITE / "assets/objects.js").read_text()
files = split(source)
first = next(BLOCK.finditer(source))
for total in (400, 500):
    more = "\n".join(first[0].replace(f"def('{first[1]}'", f"def('synthetic_{i:04d}'", 1)
                     for i in range(total - len(files) + 1))
    grown = split(source[:first.start()] + more + "\n" + source[first.start():])
    assert len(grown) == total + 1
    assert all(grown[name] == content for name, content in files.items()), "a new object changes old assets"
    assert all(len(gzip.compress(v.encode())) < 2048 for k,v in grown.items() if not k.endswith('/core.js'))
    print(f"{total} distinct definitions: identical shared core and existing files; each definition <2 KiB gzip")
