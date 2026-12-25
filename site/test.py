#!/usr/bin/env python3
"""python3 site/test.py [what] : builds the site and runs its tests, on a server of its own. The exit code is 0 only when every one passes.

quick    the build, the data, the mathematics and the search: without a browser, in a few seconds. add.py ends with this
all      quick, then everything in Chrome, the photographs, small mistakes written on purpose, which code has run, and Safari on a Mac (default)
ci       what does not depend on how fast the computer is: quick, every page at every width, the objects, hundreds of problems, small mistakes.
         A machine without a graphics card moves in jerks, and what plays and drags would fail there for no reason: run all before a pull request
accept   takes the drawings and new photographs of every screen as the good ones. Look at the pages first: this is the review
<name>   only the tests whose name contains it, such as: play, browser, safari. `mutants` also writes mistakes into what moves and is drawn: ten minutes
"""
import os, re, shutil, signal, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent; T = HERE / "tests"; LOOKS = T / "looks"; PY = sys.executable; MAC = sys.platform == "darwin"; LIMIT = 900
def node(name, *a): return ["node", str(T / name), *a]
def py(name, *a): return [PY, str(T / name), *a]
QUICK = {"check.py": py("check.py"), "check.js": node("check.js"), "core.js": node("core.js"), "small.py": py("small.py")}
CHROME = {"play": node("play.mjs"), **{f"browser {x}": node("browser.mjs", "", x) for x in ("use", "light", "dark", "pages", "narrow")}, "design": node("design.mjs"),
          "list": node("list.mjs", "25"), "visitor": node("visitor.mjs", "20"), "drawn": node("drawn.mjs"), "objects": node("objects.mjs"), "scale": py("scale.py")}
STILL = {k: CHROME[k] for k in ("browser pages", "browser narrow", "objects", "scale")}
SAFARI = {f"safari {x}": py("safari.py", x) for x in ("light", "dark", "phone", "narrow", "back")}
ALONE = {"browser speed": node("browser.mjs", "", "speed"), "safari smooth": py("safari.py", "smooth")}      # they measure time: nothing else may run
MUTANTS = {f"mutants {x}": py("mutants.py", x, n, str(time.localtime().tm_yday)) for x, n in (("core", "60"), ("data", "60"), ("pages", "16"))}      # other mistakes every day; without a number, all of them
SURE = {k: v for k, v in MUTANTS.items() if "pages" not in k}      # the pages take ten minutes, and what they find is seldom of today: by hand, with test.py mutants

def run(name, cmd, env=None):
    """one test. It fails with its exit code, with a PROBLEM in what it prints, by saying nothing at all, and by never ending"""
    t = time.time(); p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace", env={**os.environ, **(env or {})}, start_new_session=True)
    try: out = p.communicate(timeout=LIMIT)[0]
    except subprocess.TimeoutExpired: os.killpg(p.pid, signal.SIGKILL); out = p.communicate()[0] + f"\nPROBLEM: still running after {LIMIT} s"
    bad = p.returncode != 0 or "PROBLEM" in out or not out.strip(); L = [l for l in out.splitlines() if l.strip()]
    print(f"{'FAILS' if bad else 'ok   '} {name}, {time.time() - t:.0f} s" + (": " + L[-1].strip()[:150] if L and not bad else "")); bad and print(*["      " + l[:400] for l in ([l for l in L if "PROBLEM" in l] or L)[-25:]] or ["      it said nothing"], sep="\n"); sys.stdout.flush()
    return not bad
def group(tests, hands, env=None):
    with ThreadPoolExecutor(hands) as pool: return all(list(pool.map(lambda x: run(*x, env), tests.items())))

def dark():
    """the Mac is locked: then Safari draws nothing, and how smooth it is cannot be measured"""
    return MAC and re.search(r"CGSSessionScreenIsLocked</key>\s*<true/>", subprocess.run(["ioreg", "-n", "Root", "-d1", "-a"], capture_output=True, text=True, errors="replace").stdout) is not None

def built():
    """the pages are made, and made again in another order of chance: not one letter may change"""
    ok = run("build", [PY, str(HERE / "build.py")], {"PYTHONHASHSEED": "1"})
    if not ok: return False
    again = subprocess.run([PY, str(HERE / "build.py")], capture_output=True, text=True, env={**os.environ, "PYTHONHASHSEED": "2"}).stdout.strip()
    if not again.endswith("files changed: 0"): print("FAILS the same build twice:", again[-200:]); return False
    return True
def photographs(env, to): return run(f"photographs {to.name}", node("looks.mjs", str(to)), env)

def main(what):
    if what in ("-h", "--help"): print(__doc__); return True
    if not built(): return False
    hands = max(1, (os.cpu_count() or 2) // 3); every = {**QUICK, **CHROME, **(SAFARI if MAC else {}), **ALONE, **MUTANTS}; ok = True; left = []
    if what not in ("quick", "all", "ci", "accept"):
        some = {k: v for k, v in every.items() if what in k}
        if not some: print("no test is called", what + ". There are:", ", ".join(every)); return False
    if what == "quick": return group(QUICK, 4)
    sys.path.insert(0, str(HERE)); import serve; env = {"SITE_URL": serve.start()}
    if what not in ("all", "ci", "accept"):
        if "safari smooth" in some and dark(): del some["safari smooth"]; print("not checked: how smooth Safari is, because the screen is locked")
        return group(some, 1, env)
    with tempfile.TemporaryDirectory(prefix="loose-ends-test-") as d:
        d = Path(d); new = d / "new"; report = Path(tempfile.gettempdir()) / "loose-ends-looks"
        if what == "accept" and not run("drawn", node("drawn.mjs", "accept"), env): return False
        if what == "accept":      # twice: a screen that is never the same cannot be compared
            if not (photographs(env, new) and photographs(env, d / "again") and run("the same twice", py("looks.py", str(d / "again"), str(new), str(report)))): return False
            shutil.rmtree(LOOKS, ignore_errors=True); shutil.copytree(new, LOOKS); print(f"{len(list(LOOKS.glob('*.png')))} screens accepted"); return True
        if what == "ci":
            ok &= group(QUICK, 4) and group(STILL, 1, env); ok &= group(SURE, 1); print("not checked here: what moves, the photographs, Safari, speed"); return ok
        cover = d / "cover"; cover.mkdir(); seen = {**env, "COVER": str(cover)}
        ok &= group(QUICK, 4, {"NODE_V8_COVERAGE": str(cover)}); ok &= group(CHROME, hands, seen)
        ok &= run("cover", py("cover.py", str(cover)))
        if LOOKS.is_dir(): ok &= photographs(env, new) and run("looks", py("looks.py", str(new), str(LOOKS), str(report)))
        else: left.append("the photographs: none is accepted yet, see test.py accept")
        ok &= group(SURE, 1)
        if MAC: ok &= group(SAFARI, 3, env)
        else: left.append("Safari")
        ok &= group({"browser speed": ALONE["browser speed"]}, 1, env)
        if dark(): left.append("how smooth Safari is, because the screen is locked: test.py smooth")
        elif MAC: ok &= group({"safari smooth": ALONE["safari smooth"]}, 1, env)
    if left: print("not checked:", "; ".join(left))
    return ok

if __name__ == "__main__":
    t = time.time(); ok = main(sys.argv[1] if sys.argv[1:] else "all"); print(("everything passes" if ok else "something FAILS") + f", {time.time() - t:.0f} s"); sys.exit(not ok)
