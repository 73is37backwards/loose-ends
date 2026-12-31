#!/usr/bin/env python3
"""python3 site/test.py [what] : builds the site and runs its tests, on a server of its own. The exit code is 0 only when every one passes.

quick    the build, the data, the mathematics and the search: without a browser, in a few seconds. add.py ends with this
all      quick, then everything in Chrome, the photographs, small mistakes written on purpose, which code has run, and Safari on a Mac (default).
         A test is left out when nothing that it looks at has changed since it passed on this computer: tests/memory.py says how that is known
again    all, and every test, whatever it remembers
ci       what does not depend on how fast the computer is: quick, every page at every width, the objects, hundreds of problems, small mistakes,
         and the folder that is published.
         A machine without a graphics card moves in jerks, and what plays and drags would fail there for no reason: run all before a pull request
accept   takes the drawings and new photographs of every screen as the good ones. Look at the pages first: this is the review
<name>   only the tests whose name contains it, such as: play, browser, safari. `mutants` also writes mistakes into what moves and is drawn: ten minutes
"""
import os, re, shutil, signal, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path[:0] = [str(Path(__file__).resolve().parent), str(Path(__file__).resolve().parent / "tests")]; import memory, serve, pipeline
HERE = Path(__file__).resolve().parent; T = HERE / "tests"; LOOKS = T / "looks"; PY = sys.executable; MAC = sys.platform == "darwin"; LIMIT = 900
def node(name, *a): return ["node", str(T / name), *a]
def py(name, *a): return [PY, str(T / name), *a]
QUICK = {"model growth": py("model-growth.py"), "kernel graph": py("kernel_graph.py"), "check.py": py("check.py"), "metadata.py": py("metadata.py"), "formulas": py("tex_test.py"), "check.js": node("check.js"), "core.js": node("core.js"), "clash.js": node("clash.js"), "models.js": node("models.js"), "small.py": py("small.py"), "public records": py("public_records.py"), "private identities": py("private_identity.py"), "pipeline": py("pipeline_test.py"), "memory": py("memory.py")}; MEM = memory.Memory(); UNCHANGED = []
CHROME = {"reader": node("reader.mjs"), "metadata browser": node("metadata-browser.mjs"), "styles": node("styles.mjs"), "design": node("design.mjs"), "stage": node("stage.mjs"), "stage WebGL": node("stage.mjs", "webgl"), "core WebGPU": node("core-gpu.mjs"), **{f"play {k}": node("play.mjs", "", f"{k}/3") for k in (1, 2, 3)}, **{f"browser {x}": node("browser.mjs", "", x) for x in ("use", "translated", "light", "dark", "pages", "narrow")},
          "list": node("list.mjs", "25"), "visitor": node("visitor.mjs", "20"), "drawn": node("drawn.mjs"), "objects": node("objects.mjs"), "scale": py("scale.py"), "published": py("published.py")}
STILL = {k: CHROME[k] for k in ("styles", "reader", "metadata browser", "browser pages", "browser narrow", "browser translated", "objects", "scale", "published")}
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

# a day has mistakes of its own, but on code that has not changed they are not worth two minutes
name_of = lambda cmd: cmd[:-1] if "mutants.py" in str(cmd[1]) else cmd
def whole(): return [f for f in subprocess.run(["git", "ls-files", "-co", "--exclude-standard", "--", ".", "../RESULTS.md", "../problems/*/README.md"], cwd=HERE, capture_output=True, text=True, check=True).stdout.splitlines() if not re.match(r"[^/]*\.md$|tests/(drawn|safari|looks)", f)]
def asked(tests, hands, again=False, cover=None):
    """the tests that look at something that has changed since they passed. again: all of them. cover: the folder where each one leaves which code it ran"""
    def one(item):
        name, cmd = item; place = MEM.place(name) / "cover"; also = [HERE / f for f in whole()] if name.startswith(("scale", "mutants", "published")) else []
        if not again and MEM.same(name, name_of(cmd), also) and (cover is None or place.is_dir()): UNCHANGED.append(name); return True
        MEM.forget(name); log = set(); t = time.time(); env = {"SITE_URL": serve.start(log=log)}
        shutil.rmtree(place, ignore_errors=True)      # what an earlier version ran says nothing about this one
        if cover is not None: place.mkdir(parents=True); env["COVER"] = str(place)
        ok = run(name, cmd, env)
        if ok: MEM.keep(name, name_of(cmd), log, t, also)
        return ok
    with ThreadPoolExecutor(hands) as pool: return all(list(pool.map(one, tests.items())))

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

def screens(env, new, report, again):
    """the photographs are one test with two halves: it also looks at the accepted ones"""
    cmd = ["node", str(T / "looks.mjs"), str(T / "looks.py")]
    if not again and MEM.same("looks", cmd, [LOOKS]): UNCHANGED.append("looks"); return True
    MEM.forget("looks"); log = set(); t = time.time(); ok = photographs({"SITE_URL": serve.start(log=log)}, new) and run("looks", py("looks.py", str(new), str(LOOKS), str(report)))
    if ok: MEM.keep("looks", cmd, log, t, [LOOKS])
    return ok

def main(what):
    if what in ("-h", "--help"): print(__doc__); return True
    if pending := pipeline.pending_errors():
        print(*("PROBLEM: " + error for error in pending), sep="\n"); return False
    if not built(): return False
    hands = max(1, (os.cpu_count() or 2) // 3); every = {**QUICK, **CHROME, **(SAFARI if MAC else {}), **ALONE, **MUTANTS}; ok = True; left = []
    if what not in ("quick", "all", "again", "ci", "accept"):
        some = {k: v for k, v in every.items() if what in k}
        if not some: print("no test is called", what + ". There are:", ", ".join(every)); return False
    if what == "quick": return group(QUICK, 4)
    env = {"SITE_URL": serve.start()}; again = what == "again"
    if what not in ("all", "again", "ci", "accept"):
        if "safari smooth" in some and dark(): del some["safari smooth"]; print("not checked: how smooth Safari is, because the screen is locked")
        slow = {k: v for k, v in some.items() if k in ALONE or k in MUTANTS}      # they measure time, or use every core themselves
        return asked({k: v for k, v in some.items() if k not in slow}, hands, True) & asked(slow, 1, True)
    with tempfile.TemporaryDirectory(prefix="loose-ends-test-") as d:
        d = Path(d); new = d / "new"; report = Path(tempfile.gettempdir()) / "loose-ends-looks"
        if what == "accept" and not run("drawn", node("drawn.mjs", "accept"), env): return False
        if what == "accept":      # twice: a screen that is never the same cannot be compared
            if not (photographs(env, new) and photographs(env, d / "again") and run("the same twice", py("looks.py", str(d / "again"), str(new), str(report)))): return False
            shutil.rmtree(LOOKS, ignore_errors=True); shutil.copytree(new, LOOKS); print(f"{len(list(LOOKS.glob('*.png')))} screens accepted"); return True
        if what == "ci":
            ok &= group(QUICK, 4) and group(STILL, 1, env); ok &= group(SURE, 1); print("not checked here: what moves, the photographs, Safari, speed"); return ok
        cover = d / "cover"; cover.mkdir(); ok &= group(QUICK, 4, {"NODE_V8_COVERAGE": str(cover)}); ok &= asked(CHROME, hands, again, cover)
        for k in CHROME:
            for f in (MEM.place(k) / "cover").glob("*.json"): shutil.copy2(f, cover / f"{MEM.place(k).name}-{f.name}")
        ok &= run("cover", py("cover.py", str(cover)))
        if LOOKS.is_dir(): ok &= screens(env, new, report, again)
        else: left.append("the photographs: none is accepted yet, see test.py accept")
        ok &= asked(SURE, 1, again)
        if MAC: ok &= asked(SAFARI, 3, again)
        else: left.append("Safari")
        ok &= asked({"browser speed": ALONE["browser speed"]}, 1, again)
        if dark(): left.append("how smooth Safari is, because the screen is locked: test.py smooth")
        elif MAC: ok &= asked({"safari smooth": ALONE["safari smooth"]}, 1, again)
    if UNCHANGED: print(f"nothing that they look at has changed since they passed, {len(UNCHANGED)}:", ", ".join(UNCHANGED))
    if left: print("not checked:", "; ".join(left))
    return ok

if __name__ == "__main__":
    t = time.time(); ok = main(sys.argv[1] if sys.argv[1:] else "all")
    print(("everything passes" if ok else "something FAILS") + f", {time.time() - t:.0f} s"); sys.exit(not ok)
