"""What each test looked at when it last passed. While all of that is the same, letter by letter, its answer is the same too, and test.py need not ask again.

Nobody has to keep a list: a test has a server of its own that writes down every file it is asked for, also those that do not exist. To these are added
the test itself, whatever its text names, the names of the pages and pictures, and the versions of the programs. Without arguments this file tests itself."""
import hashlib, importlib.util, json, os, platform, plistlib, re, subprocess, sys, tempfile, time
from functools import cache
from pathlib import Path

SITE = Path(__file__).resolve().parent.parent
@cache
def versions():
    """the programs that take part, and the options that change what they do"""
    ask = lambda *c: subprocess.run(c, capture_output=True, text=True).stdout.strip()
    chrome = os.environ.get("CHROME") or ("/Applications/Google Chrome.app/Contents/MacOS/Google Chrome" if sys.platform == "darwin" else "google-chrome")
    safari = Path("/Applications/Safari.app/Contents/Info.plist"); safari = plistlib.loads(safari.read_bytes()).get("CFBundleVersion") if safari.is_file() else None
    pillow = importlib.util.find_spec("PIL") and __import__("PIL").__version__
    return [safari, pillow, platform.platform(), platform.mac_ver()[0], sys.version, ask("node", "--version"), ask(chrome, "--version"), os.environ.get("FLAGS", ""), os.environ.get("CHROME", "")]

class Memory:
    def __init__(self, site=SITE, folder=None, versions=versions):
        self.site = site; self.dir = folder or site / "tests/.memory"; self.versions = versions
        self.known = [f for f in site.rglob("*") if f.is_file() and f.suffix in (".py", ".mjs", ".js", ".css", ".html", ".json", ".txt", ".swift") and "p" not in f.relative_to(site).parts[:1] and ".memory" not in f.parts]
    def place(self, name): return self.dir / re.sub(r"\W+", "-", name)
    def own(self, cmd):
        """the test, what its code names or imports, and so on. Another program that is named by one outside tests/ is mostly in a message: only imports and data count there"""
        out, left = set(), [Path(x) for x in cmd if Path(x).is_file() and Path(x).resolve().is_relative_to(self.site)]
        while left:
            f = left.pop()
            if f in out: continue
            out.add(f)
            if f.suffix not in (".py", ".mjs"): continue
            t = f.read_text(); t = re.sub(r'"""[\s\S]*?"""|(?<=\s)#[^\n]*', "", t) if f.suffix == ".py" else re.sub(r"/\*(?!\.)[\s\S]*?\*/", "", t)      # what is only said in a comment does not count
            words = set(re.findall(r"""['"`/]([\w-]+(?:\.[\w-]+)+)""", t))
            left += [k for k in self.known if k.name in words and (f.parent.name == "tests" or k.suffix in (".txt", ".json")) or k.suffix == ".py" and re.search(rf"\bimport\b[^\n]*\b{re.escape(k.stem)}\b", t)]
        return out
    def look(self, f):
        """what a file or a folder is now"""
        f = Path(f)
        if f.is_dir(): return "folder " + hashlib.sha1("\n".join(sorted(x.name for x in f.iterdir() if x.name[0] != ".")).encode()).hexdigest()
        return hashlib.sha1(f.read_bytes()).hexdigest() if f.is_file() else "nothing"
    def same(self, name, cmd, also=()):
        """nothing that the test looked at has changed since it passed"""
        try: d = json.loads((self.place(name) / "passed.json").read_text())
        except (OSError, ValueError): return False
        return d.get("also") == sorted(map(str, also)) and d["cmd"] == list(map(str, cmd)) and d["versions"] == self.versions() and {str(f) for f in self.own(cmd)} <= set(d["files"]) and all(self.look(f) == h for f, h in d["files"].items())
    def forget(self, name): (self.place(name) / "passed.json").unlink(missing_ok=True)
    def keep(self, name, cmd, served, since, also=()):
        """it has passed. If a file was touched meanwhile nobody knows which one was tested, and it will be asked again"""
        files = {*map(Path, served), *map(Path, also), *self.own(cmd), self.site / "p", self.site / "assets/o"}
        for f in [*files]:
            if f.is_dir() and f in map(Path, also): files |= {x for x in f.rglob("*") if x.is_file() and not any(p[0] == "." or p == "__pycache__" for p in x.relative_to(f).parts)}
        if any(f.is_file() and f.stat().st_mtime >= since for f in files): return False
        d = self.place(name); d.mkdir(parents=True, exist_ok=True); tmp = d / "passed.part"
        tmp.write_text(json.dumps(dict(cmd=list(map(str, cmd)), also=sorted(map(str, also)), versions=self.versions(), files={str(f): self.look(f) for f in sorted(files)}), indent=0)); os.replace(tmp, d / "passed.json"); return True

def itself():
    with tempfile.TemporaryDirectory(prefix="loose-ends-memory-") as d:
        s = Path(d).resolve() / "site"; put = lambda f, t: ((s / f).parent.mkdir(parents=True, exist_ok=True), (s / f).write_text(t), os.utime(s / f, (1, 1)))
        START = {"tests/a.mjs": "/* like other.mjs and 'other.mjs' */ import { x } from './lib.mjs'; read('answers.txt')", "tests/lib.mjs": "need('../assets/core.js')", "tests/b.py": "\"\"\"not 'other.mjs'\"\"\"\nimport os, data      # nor 'other.mjs'", "data.py": "T = 'answers.txt'", "tests/other.mjs": "0", "answers.txt": "1", "assets/core.js": "1", "assets/home.js": "1", "assets/o/x.avif": "1", "p/one.html": "1", "README.md": "1", "looks/a.png": "1"}
        for f, t in START.items(): put(f, t)
        v = ["1"]; M = lambda: Memory(s, versions=lambda: list(v)); a, b = ["node", s / "tests/a.mjs"], ["python3", s / "tests/b.py"]; served = [s / "p/one.html", s / "assets/home.js", s / "missing.js"]; bad = []
        also = [s / "looks"]
        def see(what, want, name="a", cmd=a):
            if M().same(name, cmd, also if name == "a" else ()) is not want: bad.append(f"  PROBLEM {what}: {name} is {'asked again' if want else 'not asked'}")
        def ready(): return M().keep("a", a, served, time.time(), also) and M().keep("b", b, [], time.time())
        see("before the first time", False); assert ready(); see("nothing has changed", True); see("nothing has changed", True, "b", b)
        for f, t, wa, wb in (("tests/a.mjs", "0", False, True), ("tests/lib.mjs", "0", False, True), ("assets/core.js", "2", False, True), ("answers.txt", "2", False, False), ("data.py", "2", True, False), ("assets/home.js", "2", False, True), ("p/one.html", "2", False, True), ("missing.js", "", False, True), ("looks/a.png", "2", False, True), ("tests/other.mjs", "2", True, True), ("README.md", "2", True, True)):
            was = (s / f).read_text() if (s / f).exists() else None; put(f, t); see(f, wa); see(f, wb, "b", b); put(f, was) if was is not None else (s / f).unlink(); see(f + " as it was", True)
        for f in ("p/two.html", "assets/o/y.avif"): put(f, "1"); see(f + " is new", False); (s / f).unlink(); see(f + " is gone again", True)
        (s / "assets/core.js").unlink(); see("a file that is gone", False); put("assets/core.js", "1"); see("another option", False, "a", [*a, "20"]); v[0] = "2"; see("another version", False); v[0] = "1"; see("the version as it was", True)
        also.append(s / "new.txt"); see("one more file in the list", False); also.pop(); see("the list as it was", True)
        M().forget("a"); see("after it failed", False); see("the other is not forgotten", True, "b", b); ready(); os.utime(s / "assets/home.js"); t = time.time() - 60
        if M().keep("a", a, served, t): bad.append("  PROBLEM a file that was touched while the test ran is taken as tested")
        (s / "tests/.memory/a/passed.json").write_text("{"); see("a broken record", False)
        print(*bad, sep="\n") if bad else print("a test is asked again when something that it looks at changes, and only then"); return bool(bad)
if __name__ == "__main__": sys.exit(itself())
