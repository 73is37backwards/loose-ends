"""python3 site/tests/scale.py [folder] : the site as it could be one day. A copy with 400 problems and 10 experiences, with the longest texts that data.py lets in
and names full of signs, is built, checked and tried in Chrome (scale.mjs). With a folder, the copy stays there; without one, it goes at the end."""
import json, os, random, re, shutil, subprocess, sys, tempfile
from pathlib import Path
SITE = Path(__file__).resolve().parent.parent; REPO = SITE.parent; N = int(os.environ.get("SITE_SCALE_N", "400")); PLAYS = 10
if not 300 <= N <= 1000:
    raise SystemExit("SITE_SCALE_N must be between 300 and 1000")
top = Path(sys.argv[1]).resolve() if sys.argv[1:] else Path(tempfile.mkdtemp(prefix="loose-ends-scale-"))
if sys.argv[1:] and top.exists() and any(top.iterdir()): sys.exit(f"{top} is not empty")
def near(a, b):
    try: os.link(a, b)
    except OSError: shutil.copy2(a, b)
def grow():
    chance = random.Random(7); T = top / "site"; pick = chance.choice
    skip = lambda d, names: shutil.ignore_patterns("__pycache__", "looks", "p", *([] if Path(d).name == "thread" else ["*.webp"]))(d, names)      # the pictures of the objects are not needed, those of a stage are
    shutil.copytree(SITE, T, ignore=skip, dirs_exist_ok=True)      # copies, not links: these files are changed below
    for f in subprocess.run(["git", "ls-files", "-co", "--exclude-standard", "--", ".", ":!site"], cwd=REPO, capture_output=True, text=True, check=True).stdout.splitlines():
        if (REPO / f).is_file(): (top / f).parent.mkdir(parents=True, exist_ok=True); near(REPO / f, top / f)
    sys.path.insert(0, str(T)); import data
    assert data.HERE == T.resolve(), "the copy must read its own files"
    meta, _, E = data.load(); R = (T / "results.txt").read_text().splitlines(); own = {m[1]: (i, l) for i, l in enumerate(R) if l.startswith("|") and (m := re.match(r"\|\s*\[.*?\]\(problems/([a-z0-9_]+)/?\)", l))}
    LONG = "Is every Grothendieck–Ogg–Shafarevich characteristic of a pseudohyperbolic hypergraph at most <b>4 & 3</b> \"now\"?".ljust(data.LIMIT["question"], "?")[:data.LIMIT["question"] - 1] + "?"
    NAMES = ["Nguyễn", "O’Neill", "van der Waerden-Schoenenberger", "Ż", "Łukasiewicz", "Ångström", "de la Vallée Poussin", "Smith & Sons", "Ibn <al-Haytham>", "Čech", "Müller-Straße", "王小云"]; BY = ["Zoë van der Waerden-Schoenenberger", "Ana Pérez", "D'Arcy \"DT\" Thompson", "Bo <Li>"]
    P, A, L, seen, twins = [], [], {}, [s for s in own if s in meta and not meta[s]["brief"]], []      # only what has lines of its own can be copied with them
    for i in range(N - len(meta)):
        s, src = f"z{i:03}_grown", seen[i % len(seen)]; r = meta[src]; shutil.copytree(top / "problems" / src, top / "problems" / s, copy_function=near)
        f = top / "problems" / s / "README.md"; t = f.read_text().replace(f"../{src}", f"../{s}"); f.unlink()      # a new file: the old one is shared with the repository
        t = re.sub(r"^# (.+)", lambda m: f"# {m[1]} & <i>number</i> {i}" + " and so on" * (i % 9), t)
        if i % 5 == 0: t = re.sub(r"^\**Author:\**[^\n]*\n", "", t, flags=re.M).replace("\n## ", f"\n**Author:** {BY[i // 5 % 4]} (AI-assisted)\n\n## ", 1)
        # Synthetic duplicates are not new scholarly articles, even if a copied
        # PDF and a real author are present. Keep the rendering stress, not fake citations.
        for tex in f.parent.glob("*.tex"):
            # Keep source references to the original manuscript, rather than
            # leaving a dead link after removing the synthetic copy's TeX.
            t = t.replace(f"({tex.name})", f"(../{src}/{tex.name})")
            pdf = tex.with_suffix(".pdf")
            if pdf.exists(): t = t.replace(f"({pdf.name})", f"(../{src}/{pdf.name})")
            tex.unlink()
        f.write_text(t); twins.append((src, s)); at, line = own[src]
        # Each synthetic copy is a separate result group. Its original companion
        # folders were not cloned, and must stay assigned to the original row.
        row = data.cells(line.replace(f"problems/{src}", f"problems/{s}"))
        assert len(row) == 5
        row[3] = "-"
        L.setdefault(at, []).append("| " + " | ".join(row) + " |")
        who = ", ".join(sorted({pick(NAMES) if chance.random() < .3 else pick("BCDFGHKLMNPRSTVW") + pick("aeiouáéö") + pick(["ndr", "lk", "rt", "ss", "v", "mb"]) + pick(["ov", "ez", "ini", "berg", "son", "ić", "a"]) for _ in range(pick([1, 2, 2, 3, 5]))}))
        if i % 40 == 3: continue      # some are new, and nobody has written their lines yet
        P.append(f"{s} | {pick(list(data.FIELDS))} | {pick(['-', *map(str, range(1890, 2030, 3))])} | {who} | {LONG if i % 7 == 0 else r['q']}"); A.append(f"{s} | {('It is <u>so</u> & more. ' * 20)[:data.LIMIT['answer'] - 1].rstrip(' .') + '.' if i % 7 == 0 else r['short']}")
    # The synthetic problems copy the original Lean sources. Mirror their
    # audit-import inventory too, without fabricating #print axioms reports.
    audit = top / ".github/axioms.lean"
    source = audit.read_text()
    imports = []
    for src, slug in twins:
        imports.extend(
            line.replace(f"problems.{src}.lean.", f"problems.{slug}.lean.", 1)
            for line in source.splitlines()
            if line.startswith(f"import problems.{src}.lean.")
        )
    audit.unlink()  # the original is hardlinked, never modify it
    audit.write_text("\n".join([*imports, source]))
    (T / "results.txt").write_text("\n".join(x for i, l in enumerate(R) for x in (l, *L.get(i, []))) + "\n"); short = (top / "RESULTS.md").read_text().splitlines(); (top / "RESULTS.md").unlink()
    (top / "RESULTS.md").write_text("\n".join([*short, *(f"| {m[1]} | [{s}](problems/{s}) | | |" for src, s in twins if (m := re.search(rf"\| (\S+) \| \[[^]]*\]\(problems/{src}\)", "\n".join(short))))]) + "\n")
    for n, x in (("problems.txt", P), ("answers.txt", A)): (T / n).write_text((T / n).read_text() + "\n".join(x) + "\n")
    free = [x.split(" | ")[0] for x in P if x.split(" | ")[2] != "-"]; more = []
    for i in range(PLAYS - len(E)):
        e = dict(E[i % len(E)], page=f"play{i}", problem=free[i]); more.append(e); shutil.copy(T / f"src/{E[i % len(E)]['page']}.html", T / f"src/play{i}.html")
    (T / "experiences.json").write_text(json.dumps(E + more))
    return T
bad = 0
try:
    T = grow(); run = lambda *c, **k: subprocess.run([str(x) for x in c], **k).returncode
    bad = run(sys.executable, T / "build.py") or run(sys.executable, T / "tests/check.py", "--archive-repo", REPO)
    if not bad:
        import serve; url = serve.start(top)
        # Nothing here needs WebGL. An emulated graphics card would be what is measured: a computer without one draws these pages with its processor.
        flags = "--disable-gpu" if "swiftshader" in os.environ.get("FLAGS", "") else os.environ.get("FLAGS", "")
        bad = run("node", T / "tests/scale.mjs", *sys.argv[2:], env={**os.environ, "SITE_URL": url, "FLAGS": flags})
finally:
    if not sys.argv[1:]: shutil.rmtree(top)
sys.exit(bool(bad))
