"""Everything the site knows, read and checked in one place. build.py, add.py and tests/check.py all start here.

load() returns the problems and the experiences, or raises Bad with the full list of mistakes, each with its file and line.
Nothing is written before all of it is right.
"""
import hashlib, json, os, re, tempfile
from pathlib import Path
from tex import mathml

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ASSETS = HERE / "assets"
FIELDS = {
    "Number theory": "number",
    "Combinatorics": "combinatorics",
    "Graph theory": "graph",
    "Analysis": "analysis",
    "Algebra": "algebra",
    "Geometry": "geometry",
    "Probability": "probability",
}
# the headings of results.txt
OUTCOMES = {
    "Proofs": "Proved",
    "Refutations": "Refuted",
    "Partial results and specific cases": "Partial",
}
# the last column of results.txt
ORIGINS = {
    "new": "New here",
    "part": "Goes beyond earlier answers",
    "again": "Own proof, not the first",
    "check": "Check of an earlier proof",
}
SCOPES = {
    "lean": "Headline in Lean",
    "lean-conditional": "Lean with published premises",
    "lean-partial": "Partly in Lean",
    "written": "Written proof and checks",
}
# Only these README section headings are shown.
SECTIONS = ("Statement and result", "Prior work", "Verification")
PICTURES = ("light", "dark", "light-big", "dark-big")
COMMON = "loose_end"      # the object of a problem that has none of its own
HOME = "https://73is37backwards.github.io/loose-ends/"      # with an address of its own, only this changes
LIMIT = {"question": 110, "answer": 300}      # a card has room for four lines, an answer is a few sentences
SLUG = r"[a-z0-9_]+"
DRAFT = "# draft, to be written in plain words:"
FILES = {"problems.txt": 5, "answers.txt": 2, "heroes.txt": 4}

class Bad(Exception):
    def __init__(self, errors):
        super().__init__("\n".join(errors))
        self.errors = errors

def write(path, text):
    """a file is replaced in one step: a program that stops halfway leaves the old one whole"""
    path = Path(path)
    path.parent.mkdir(exist_ok=True)
    if path.exists() and path.read_text() == text:
        return False
    fd, tmp = tempfile.mkstemp(dir=path.parent, prefix=".", suffix=".part")
    try:
        with os.fdopen(fd, "w") as f:
            f.write(text)
        os.chmod(tmp, 0o644)
        os.replace(tmp, path)
    except BaseException:
        os.unlink(tmp)
        raise
    return True

def table(name, errors):
    """the lines of one of our files, by slug"""
    out = {}
    n = FILES[name]
    for i, l in enumerate((HERE / name).read_text().splitlines(), 1):
        if not l.strip() or l[0] == "#":
            continue
        r = [x.strip() for x in l.split(" | ")]
        if len(r) != n:
            errors.append(f"{name}:{i}: {len(r)} parts between ' | ', and there must be {n}")
            continue
        if not re.fullmatch(SLUG, r[0]):
            errors.append(f"{name}:{i}: {r[0]!r} is not the name of a folder")
            continue
        if r[0] in out:
            errors.append(f"{name}:{i}: {r[0]} is there twice")
            continue
        if not all(r):
            errors.append(f"{name}:{i}: an empty part")
            continue
        out[r[0]] = r[1:]
    return out

def drafts():
    return sorted({
        m for f in ("problems.txt", "answers.txt")
        for m in re.findall(rf"^{re.escape(DRAFT)}\n({SLUG})", (HERE / f).read_text(), re.M)
    })

BLOCK = re.compile(r"^  def\('(" + SLUG + r")', '((?:[^'\\]|\\.)*)'[^\n]*(?:\n(?!  \S)[^\n]*)*(?:\n  \}[^\n]*)?", re.M)

def objects():
    """each object, its caption, and a stamp of the code that draws it. A picture with another stamp is out of date (draw.mjs does the same sum).
    The empty lines that the other objects leave do not count: a new object is one drawing, not all of them again"""
    t = (ASSETS / "objects.js").read_text()
    rest = (ASSETS / "solid.js").read_text() + re.sub(r"\n+", "\n", BLOCK.sub("", t))
    L = list(BLOCK.finditer(t))
    return [(m[1], m[2].replace("\\'", "'"), hashlib.sha1((rest + m[0]).encode()).hexdigest()[:10]) for m in L]

# Protect pipes inside TeX expressions before splitting Markdown table cells.
cells = lambda l: [
    c.replace("\x01", "|").strip()
    for c in re.split(r"(?<!\\)\|", re.sub(r"\$[^$]*\$", lambda m: m[0].replace("|", "\x01"), l))[1:-1]
]

def results(errors):
    """the lines of results.txt: what each problem owns, and the problems that a later one extends"""
    own, later, conflicts, group = {}, {}, [], None
    for i, l in enumerate((HERE / "results.txt").read_text().splitlines(), 1):
        at = f"results.txt:{i}"
        if l.startswith("## "):
            group = OUTCOMES.get(l[3:].strip())
            if not group:
                errors.append(f"{at}: the site does not know the heading {l[3:]!r}; it knows {', '.join(OUTCOMES)}")
            continue
        if not l.startswith("|") or "problems/" not in l:
            continue
        c = cells(l)
        m = re.match(rf"\[.*?\]\(problems/({SLUG})/?\)", c[0]) if c else None
        if not m:
            errors.append(f"{at}: the line does not start with a link to problems/<folder>")
            continue
        if len(c) != 5:
            errors.append(f"{at}: {len(c)} columns, and there must be 5")
            continue
        if c[4] not in ORIGINS:
            errors.append(f"{at}: the origin is {c[4]!r}; it can be {', '.join(ORIGINS)}")
            continue
        if not group:
            continue
        if m[1] in own:
            errors.append(f"{at}: {m[1]} already has a line")
            continue
        scope, sep, detail = c[2].partition(": ")
        if not sep or scope not in SCOPES or not detail:
            errors.append(f"{at}: verification must begin with one of {', '.join(SCOPES)} followed by ': ' and a description")
            continue
        own[m[1]] = dict(outcome=group, result=c[1], check=detail, scope=scope, origin=c[4])
        for s in re.findall(rf"\]\(problems/({SLUG})/?\)", c[3]):
            if s == m[1]:
                continue
            parent = (m[1], group)
            previous = later.setdefault(s, parent)
            if previous != parent:
                conflicts.append((at, s, previous[0], parent[0]))
    for at, s, first, second in conflicts:
        if s not in own:
            errors.append(f"{at}: companion {s} has two result groups, {first} and {second}")
    return own, later

def readme(s, errors):
    """a README, taken apart"""
    at = f"problems/{s}/README.md"
    t = (ROOT / at).read_text()
    d = {}
    bad = lambda m: errors.append(f"{at}: {m}")
    m = re.match(r"# (.+)", t)
    d["title"] = m[1].strip() if m else ""
    if not m:
        bad("the first line is not a title")
    # Hide headings inside fenced code while splitting the sections.
    head, *parts = re.split(
        r"^## ",
        re.sub(r"^```.*?^```", lambda m: m[0].replace("\n## ", "\n\x02## "), t, flags=re.S | re.M),
        flags=re.M,
    )
    found = {}
    for k in ("Source", "Status", "Author"):      # the Author line is only there when somebody answers for the result
        m = re.search(rf"^\**{k}:\**\s*(.*?)(?=\n\s*\n|\n\**[A-Z][a-z]+:|\Z)", head, re.S | re.M)
        d[k.lower()] = re.sub(r"\\$", "", m[1].strip()).strip() if m else ""
        if not d[k.lower()] and (k != "Author" or m):
            bad(f"no {k} line before the first section" if k != "Author" else "the Author line is empty: leave it out")
    for p in parts:
        name, _, body = p.partition("\n")
        k = next((x for x in SECTIONS if name.startswith(x)), None)
        if not k:
            bad(f"the section {name.strip()!r} would not be on the site; the sections are {', '.join(SECTIONS)}")
        elif k in found:
            bad(f"two sections {k}")
        else:
            found[k] = body.replace("\x02", "").strip()
    d["st"], d["prior"], d["ver"] = (found.get(k, "") for k in SECTIONS)
    for k, v in (("Statement and result", d["st"]), ("Verification and files", d["ver"])):
        if not v:
            bad(f"no section {k}")
    if len(re.findall(r"^```", t, re.M)) % 2:
        bad("a ``` that is never closed")
    d["author"] = d["author"].replace("**", "")
    m = re.fullmatch(r"(?!none\b)([^()]+?)(\s*\([^()]+\))?", d["author"], re.I)
    d["by"] = m[1] if m else ""
    if d["author"] and not d["by"]:
        bad(f"the Author line is a name, or it is not there: {d['author']!r}")
    return d

def experiences(meta, errors):
    L = json.loads((HERE / "experiences.json").read_text())
    seen = set()
    for e in L:
        at = f"experiences.json: {e.get('page')}"
        bad = lambda m: errors.append(f"{at}: {m}")
        lack = [
            k for k in ("page", "problem", "kind", "tint", "name", "text",
                        "title", "desc", "picture") if not e.get(k)
        ]
        if lack:
            bad("lacks " + ", ".join(lack))
            continue
        if e["page"] in seen or e["page"] in ("index", "problems", "experiences"):
            bad("the name of the page is taken")
        seen.add(e["page"])
        if e["problem"] not in meta:
            bad(f"no problem {e['problem']}")
        elif meta[e["problem"]]["year"] is None or meta[e["problem"]]["who"] == "-":
            bad("its problem needs a year and names in problems.txt")
        if e["tint"] not in FIELDS.values():
            bad(f"no colour {e['tint']}")
        for f in (HERE / "src" / f"{e['page']}.html", ASSETS / f"{e['picture']}.avif"):
            if not f.exists():
                bad(f"no file {f.relative_to(HERE)}")
    if len({e.get("problem") for e in L}) != len(L):
        errors.append("experiences.json: two experiences of one problem")
    if not L:
        errors.append("experiences.json: the front door needs an experience")
    return L

def held(errors):
    """the results that stay off the site on purpose, each with its reason, from held.txt"""
    f = HERE / "held.txt"
    out = {}
    for i, l in enumerate(f.read_text().splitlines() if f.exists() else (), 1):
        if not l.strip() or l[0] == "#":
            continue
        s, _, why = l.partition(" | ")
        if not re.fullmatch(SLUG, s) or not why.strip() or s in out:
            errors.append(f"held.txt, line {i}: it must be a slug, once, and the reason: slug | why")
        out[s] = why
    return out

def plain(t):
    """a title or a result in words: a simple formula stays, and one that would read wrong without its layout becomes three dots"""
    def words(m):
        h = mathml(m[1])
        return "…" if re.search(r"<m(sup|sub|subsup|frac|sqrt|root|under|over|underover|table)\b", h) else re.sub(r"<[^>]+>|[\u2061-\u2064\u200b]", "", h)
    t = re.sub(r"\$([^$]+)\$", words, re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", t))
    return re.sub(r"\s+", " ", re.sub(r"[*`\\$]", "", t).replace("|", "∣")).strip()

def short(t, n):
    return t if len(t) <= n else t[:n - 1].rsplit(" ", 1)[0].rstrip(",;:") + "…"

def answer(s, own, later):
    """what stands in for the answer of a problem until somebody writes it: its line in results.txt, or the later result that extends it"""
    t = own[s]["result"] if s in own else f"This is an earlier step of {plain(readme(later[s][0], [])['title'])}."
    return re.sub(r"\s+", " ", re.sub(r"\$[^$]*\$", lambda m: m[0].replace(" | ", r" \mid "), t).replace(" | ", " ∣ "))

def waiting():
    """the problems that have no line in problems.txt and answers.txt, and that nobody keeps off the site. They are shown with what the
    repository says of them, and what it does not say (who asked, the year, the field) is left empty: it is never guessed"""
    return sorted({p.parent.name for p in ROOT.glob("problems/*/README.md")} - set(table("problems.txt", [])) - set(table("answers.txt", [])) - set(held([])))

def load():
    errors = []
    P, A, H = (table(f, errors) for f in FILES)
    folders = {p.parent.name for p in ROOT.glob("problems/*/README.md")}
    meta = {}
    for f, T in (("problems.txt", P), ("answers.txt", A)):
        for s in sorted(set(T) - folders):
            errors.append(f"{f}: there is no problems/{s}. If the folder has a new name, change it here too")
    for s in sorted(held(errors)):
        if s not in folders:
            errors.append(f"held.txt: there is no problems/{s}. If the folder has a new name, change it here too")
        if s in P or s in A:
            errors.append(f"held.txt: {s} is also in problems.txt or answers.txt. It is on the site or it is held, not both")
    for s in sorted(set(P) - set(A)):
        errors.append(f"answers.txt: no line for {s}")
    for s in sorted(set(A) - set(P)):
        errors.append(f"problems.txt: no line for {s}")
    # Associate result groups and companion folders, then validate the illustration inventory.
    own, later = results(errors)
    G = {}
    for s in sorted(set(own) | set(later)):
        if s not in folders:
            errors.append(f"results.txt: there is no problems/{s}")
    for s, cap, stamp in objects():
        if s in G:
            errors.append(f"assets/objects.js: two objects {s}")
        elif s != COMMON and s not in folders:
            errors.append(f"assets/objects.js: the object {s} has no problem")
        elif s != COMMON and s not in P and s not in A:
            errors.append(f"assets/objects.js: {s} has an object, and no line in problems.txt or answers.txt. Run: python3 site/add.py")
        elif s not in H:
            errors.append(f"heroes.txt: no picture of {s}. Run: python3 site/add.py")
        elif H[s][2] != stamp:
            errors.append(f"heroes.txt: the pictures of {s} are older than its code. Run: python3 site/add.py")
        elif lost := [x for x in PICTURES if not (ASSETS / f"o/{s}-{x}.avif").exists()]:
            errors.append(f"assets/o: {s} has no picture {', '.join(lost)}. Run: python3 site/add.py")
        G[s] = dict(cap=cap, place=H.get(s, ["", "", ""])[0], size=H.get(s, ["", "", ""])[1])
    for s in sorted(set(H) - set(G)):
        errors.append(f"heroes.txt: {s} has no object")
    if COMMON not in G:
        errors.append(f"assets/objects.js: {COMMON} is missing")
    for s in sorted(folders - set(P) - set(A) - set(own) - set(later)):
        errors.append(f"results.txt: no line for {s}")
    # Draft rows can skip selected editorial checks, but still must be valid data.
    D = set(drafts())
    brief = [s for s in waiting() if s in own or s in later]
    for s in brief:
        try:
            P[s] = [None, "-", "-", short(plain(readme(s, [])["title"]), LIMIT["question"])]
            A[s] = [answer(s, own, later)]
        except Exception as x:
            errors.append(f"problems/{s}: {type(x).__name__}: {x}")
        D.add(s)
    for s in sorted(folders & set(P) & set(A)):
        field, year, who, q = P[s]
        at = f"problems.txt: {s}"
        if field not in FIELDS and s not in brief:
            errors.append(f"{at}: the field {field!r} has no colour; the fields are {', '.join(FIELDS)}")
        if year != "-" and not re.fullmatch(r"1[5-9]\d\d|20\d\d", year):
            errors.append(f"{at}: the year is {year!r}")
        for w in who.split(";")[1:]:      # "recorded by" and "after" say by themselves what the name does there
            if not re.search(r"\((1[5-9]|20)\d\d\)$", w.strip()) and not re.match(r"[a-z]", w.strip()):
                errors.append(f"{at}: {w.strip()!r} comes after a semicolon and needs a year of its own, as in “Lassak (2005)”")
        if s not in D and not q.endswith("?"):
            errors.append(f"{at}: the question does not end with a question mark")
        if s not in D and not re.search(r"[.!?]$", A[s][0]):
            errors.append(f"answers.txt: {s}: the answer does not end with a full stop")
        for k, f, x in (("question", "problems.txt", q), ("answer", "answers.txt", A[s][0])):
            if len(x) > LIMIT[k] and not (k == "answer" and s in D):
                errors.append(f"{f}: {s}: the {k} has {len(x)} characters, and there is room for {LIMIT[k]}")
        for f, x in (("problems.txt", q), ("problems.txt", who)):
            if re.search(r"[$\\`]|\*\*|\]\(", x):
                errors.append(f"{f}: {s}: plain words only, without TeX or Markdown: {x!r}")
        d = meta[s] = dict(
            slug=s, field=field, year=int(year) if year.isdigit() else None,
            who=who, q=q, short=A[s][0], obj=s if s in G else COMMON, brief=s in brief, auto=s in D,
            **readme(s, errors),
        )
        if who == "-" and s not in D:
            errors.append(f"{at}: who posed it?")
        # Explicit classifications take precedence over a companion relation.
        if s in own:
            d.update(own[s])
            if d["status"].startswith("Already known") != (d["origin"] in ("again", "check")):
                errors.append(
                    f"results.txt: {s}: the origin {d['origin']!r} does not agree with its README. "
                    "“Already known” there is again or check here"
                )
        elif s in later:
            # Companions inherit origin and verification scope, never authorship.
            d["later"], d["outcome"] = later[s]
            parent = own[d["later"]]
            d["scope"], d["origin"] = parent["scope"], parent["origin"]
        else:
            errors.append(f"results.txt: no line for {s}")
            continue
        d["origin_key"] = d["origin"]
        d["origin"] = ORIGINS[d["origin_key"]]
        d["level"] = SCOPES[d["scope"]]
        f = ROOT / "problems" / s
        d["papers"] = [
            x.name for x in (f / "paper.pdf", *sorted(f.glob("*paper*.pdf")), f / "repair.pdf")
            if x.is_file()
        ]
        d["papers"] = list(dict.fromkeys(d["papers"]))
        d["paper"] = d["papers"][0] if d["papers"] else None
        d["lean"] = (f / "lean").is_dir()
    E = experiences(meta, errors)
    if errors:
        raise Bad(errors)
    return meta, G, E
