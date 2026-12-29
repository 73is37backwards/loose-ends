"""python3 site/tests/mutants.py [part] [how many] [seed] : do the tests notice a mistake? One small mistake at a time is written into a copy of the site
(a sign turned, a number moved by one, a condition the other way round) and the tests must fail. What they let pass is printed: either a test is missing,
or the change makes no difference, and then its line belongs in SAME, with the reason. Parts: core (the mathematics and the search), data (reading and
building), pages (what moves and is drawn), objects (the 3D code). Without a part: core and data, all of them."""
import os, random, re, shutil, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
SITE = Path(__file__).resolve().parent.parent; REPO = SITE.parent; NODE = ["node"]; PY = [sys.executable]
os.environ["PYTHONDONTWRITEBYTECODE"] = "1"      # a compiled file is taken for good if the new text is as long and of the same second: the mistake would not be tried
PARTS = {
    "core": (["find.js", "s3-core.js", "s3-minima.js", "circle-core.js", "race-core.js", "spare-core.js", "windows-core.js", "layers.js"], [NODE + ["tests/core.js"], NODE + ["tests/check.js"]], 5, 60),
    "data": (["data.py", "tex.py", "build.py", "add.py", "trees.py"], [PY + ["build.py"], PY + ["tests/tex_test.py"], PY + ["tests/check.py", "--archive-repo", str(REPO)], PY + ["tests/small.py"], PY + ["tests/private_identity.py"]], 7, 90),
    "pages": (["catalogue.js", "circle.js", "proof.js", "tree.js", "climb.js", "terrain.js", "home.js", "race.js", "spare.js", "windows.js", "windows-view.js", "theatre.js", "flat.js", "stage.js", "shell.js", "model-input.js", "seeds.js"], [NODE + ["tests/drawn.mjs"], NODE + ["tests/play.mjs"], NODE + ["tests/browser.mjs", "", "use"], NODE + ["tests/list.mjs", "15"], NODE + ["tests/design.mjs"]], 2, 200),
    "objects": (["solid.js"], [NODE + ["tests/objects.mjs"]], 1, 200),
}
"""changes that make no difference: part of the line, the change, why"""
SAME = [l.split(" | ") for l in (SITE / "tests" / "same.txt").read_text().splitlines() if l and l[0] != "#"] if (SITE / "tests" / "same.txt").exists() else []
SWAP = [(r"===", "!=="), (r"!==", "==="), (r"(?<![=!<>])==(?!=)", "!="), (r"!=(?!=)", "=="), (r" < ", " >= "), (r" > ", " <= "), (r" <= ", " > "), (r" >= ", " < "), (r" && ", " || "), (r" \|\| ", " && "), (r" \+ ", " - "), (r" - ", " + "), (r" \* ", " / "), (r" % ", " * "),
        (r"\btrue\b", "false"), (r"\bfalse\b", "true"), (r"\bTrue\b", "False"), (r"\bFalse\b", "True"), (r" and ", " or "), (r" or ", " and "), (r"\bnot ", ""), (r"\bif \((?=[!\w])", "if (!"), (r"(?<![\w.#&\\-])\d+(?![\w.%])", None)]
def code(t, py):
    """which letters are code: not a comment, not a text, not a pattern"""
    on = bytearray(b"\1" * len(t)); kinds = [r'"""[\s\S]*?"""', r"#[^\n]*", r'"(?:\\.|[^"\\\n])*"', r"'(?:\\.|[^'\\\n])*'"] if py else [r"/\*[\s\S]*?\*/", r"(?<![:\\])//[^\n]*", r"'(?:\\.|[^'\\\n])*'", r'"(?:\\.|[^"\\\n])*"', r"(?<=[(,=] )/(?![*/])(?:\\.|\[(?:\\.|[^\]])*\]|[^/\\\n])+/|(?<=[(,=])/(?![*/])(?:\\.|\[(?:\\.|[^\]])*\]|[^/\\\n])+/", r"`[^`$]*`"]
    for m in re.finditer("|".join(kinds), t): on[m.start():m.end()] = bytes(m.end() - m.start())
    return on
def mistakes(name, t):
    on = code(t, name.endswith(".py")); L = []
    for a, b in SWAP:
        for m in re.finditer(a, t):
            if not all(on[m.start():m.end()]): continue
            new = str(int(m[0]) + 1) if b is None else b; n = t.count("\n", 0, m.start()); s = t.rfind("\n", 0, m.start()) + 1; L.append((name, m.start(), m[0], new, n + 1, t[max(s, m.start() - 46):m.start()] + f"⟦{m[0].strip()}→{new.strip()}⟧" + t[m.end():m.end() + 40].split("\n")[0]))
    return L
def place(name): return ("assets/" if name.endswith(".js") else "") + name
def near(a, b):
    try: os.link(a, b)
    except OSError: shutil.copy2(a, b)
def copy(top):
    for f in subprocess.run(["git", "ls-files", "-co", "--exclude-standard", "--", ".", ":!site"], cwd=REPO, capture_output=True, text=True, check=True).stdout.splitlines():
        if (REPO / f).is_file(): (top / f).parent.mkdir(parents=True, exist_ok=True); near(REPO / f, top / f)      # only read, never written
    shutil.copytree(SITE, top / "site", ignore=shutil.ignore_patterns("__pycache__", "*.webp", "o", "looks", ".memory")); (top / "site/assets/o").symlink_to(SITE / "assets/o"); return top / "site"
def run(site, tests, limit):
    """the first test that fails, or nothing"""
    env = {**os.environ}; env.pop("COVER", None); server = None
    if any(t[-1].endswith(".mjs") or ".mjs" in t[1] for t in tests):
        server = subprocess.Popen(PY + ["-c", "import sys,threading;sys.path.insert(0,'.');import serve;print(serve.start(),flush=True);threading.Event().wait()"], cwd=site, stdout=subprocess.PIPE, text=True); env["SITE_URL"] = server.stdout.readline().strip()
    try:
        for t in tests:
            p = subprocess.Popen(t, cwd=site, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, start_new_session=True)
            try: out, _ = p.communicate(timeout=limit)
            except subprocess.TimeoutExpired: os.killpg(p.pid, 9); return f"{t[1]}: no answer"
            if p.returncode: return t[1] + ": " + (next((l.strip() for l in out.splitlines() if "PROBLEM" in l or "Error" in l), out.strip()[-120:]))[:150]
    finally:
        if server: server.kill()
def main(part, many, seed):
    names, tests, hands, limit = PARTS[part]; T = {n: (SITE / place(n)).read_text() for n in names}; L = [m for n in names for m in mistakes(n, T[n])]; total = len(L); random.Random(seed).shuffle(L); L = L[:many] if many else L; t0 = time.time()
    with tempfile.TemporaryDirectory(prefix="loose-ends-mutants-") as d:
        free = []
        for i in range(hands): (Path(d) / str(i)).mkdir(); free.append(copy(Path(d) / str(i)))
        if x := run(free[0], tests, limit): sys.exit(f"the tests fail without any mistake: {x}")
        def one(m):
            site = free.pop(); name, at, old, new, line, near = m
            try:
                f = site / place(name); f.write_text(T[name][:at] + new + T[name][at + len(old):]); x = run(site, ([] if name.endswith(".py") or part == "core" else [PY + ["build.py"]]) + (tests[::-1] if name == "trees.py" else tests), limit); f.write_text(T[name])      # a mistake in trees.py has every proof read again: the small repository is asked first
                if part == "data": subprocess.run(PY + ["build.py"], cwd=site, capture_output=True)
                if not x and not any(a in m[5] for a, *_ in SAME): print(f"  PROBLEM {m[0]}:{m[4]}: nobody notices {m[5]}", flush=True)
                return m, x
            finally: free.append(site)
        with ThreadPoolExecutor(hands) as pool: R = list(pool.map(one, L))
    left = [m for m, x in R if not x]; same = [m for m in left if any(a in m[5] for a, *_ in SAME)]; left = [m for m in left if m not in same]
    if os.environ.get("TALK"): print(*(f"  {m[0]}:{m[4]} {m[5]}  <- {x}" for m, x in R if x), sep="\n")
    print(f"{part}: {len(R) - len(left) - len(same)} of {len(R)} mistakes are noticed ({total} possible), {len(same)} make no difference, {len(left)} pass unseen, {time.time() - t0:.0f} s"); return len(left)
if __name__ == "__main__":
    a = sys.argv[1:]; sys.exit(bool(sum([main(p, int(a[1]) if a[1:] else 0, int(a[2]) if a[2:] else 1) for p in ([a[0]] if a else ["core", "data"])])))
