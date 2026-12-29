"""What hangs from what: reads the Lean files of a problem and says which theorem uses which.
A name is looked up as Lean does: in the namespaces that are open at that point, from the inside out. .github/trees.lean asks Lean itself, and what it says is compared with this at the end."""
import functools, hashlib, json, os, re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ID = r"(?:[^\W\d]|«[^»]*»)(?:[\w'!?₀-₉ₐ-ₜᵢ-ᵪ]|«[^»]*»)*"; NAME = rf"{ID}(?:\.(?:{ID}|\d+))*"; TOKEN = re.compile(rf"(?<![\w'₀-₉])(\.)?({NAME})")
KINDS = ("theorem", "lemma", "def", "abbrev", "instance", "structure", "inductive", "class", "opaque")
MODS = r"(?:(?:private|protected|noncomputable|public|nonrec|scoped|local|unsafe|partial|meta)\s+)*"
HEAD = re.compile(rf"((?:@\[[^\]]*\]\s*)*)({MODS})(\w+|#\w+|/--)(?=\s|$)")


def bare(t):
    """the same text, letter by letter, with spaces in the place of comments and of what is between quotes"""
    out = list(t); i = 0; n = len(t)
    def wipe(a, b): out[a:b] = ["\n" if c == "\n" else " " for c in t[a:b]]
    while i < n:
        if t.startswith("/-", i):
            j = i + 2; deep = 1
            while deep and j < n: k = 1 if t.startswith("/-", j) else -1 if t.startswith("-/", j) else 0; deep += k; j += 2 if k else 1
            wipe(i, j); i = j
        elif t.startswith("--", i): j = t.find("\n", i); j = n if j < 0 else j; wipe(i, j); i = j
        elif t[i] == '"':
            j = i + 1
            while j < n and t[j] != '"': j += 2 if t[j] == "\\" else 1
            wipe(i, j + 1); i = j + 1
        else: i += 1
    return "".join(out)


def split(b):
    """where the proof starts: the first := that is not inside brackets nor part of a let. Definitions by cases start at their first |"""
    deep = lets = 0
    for m in re.finditer(r"[(\[{⟨⦃]|[)\]}⟩⦄]|:=|\b(?:let|have|letI|haveI)\b|^\s*\||\bwhere\b", b, re.M):
        x = m[0].strip()
        if x in "([{⟨⦃": deep += 1
        elif x in ")]}⟩⦄": deep -= 1
        elif deep: continue
        elif x == ":=":
            if not lets: return m.start()
            lets -= 1
        elif x in ("|", "where"): return m.start()
        else: lets += 1
    return len(b)


@functools.cache
def read(path):
    """the declarations of a file, each with its place and with the names that are open there"""
    t = (ROOT / path).read_text(); b = bare(t); L = []; starts = [m.start() for m in re.finditer(r"^(?=[^\s)\]}⟩|])", b, re.M)]; frames = [{"ns": "", "open": [], "var": []}]; attrs = None
    docs = {m.end(): m for m in re.finditer(r"/--(.*?)-/", t, re.S)}
    here = lambda k: [x for f in frames for x in f[k]]; space = lambda: next((f["ns"] for f in reversed(frames) if f["ns"] is not None), "")
    once = {"open": [], "var": []}
    for a, z in zip(starts, starts[1:] + [len(b)]):
        c = b[a:z].rstrip(); h = HEAD.match(c)
        while m := re.match(r"(?:open|omit|include|set_option|variable)\b[^\n]*?\bin(?:\s+|$)", c):      # a command for the next one alone
            if c.startswith("open"): once["open"] += m[0].split()[1:-1]
            c = c[m.end():]; a += m.end()
            if not c.strip(): break
            h = HEAD.match(c)
        if not c.strip(): continue
        if re.fullmatch(r"(?:@\[[^\]]*\]\s*)+", c): attrs = a if attrs is None else attrs; continue      # attributes in a line of their own: the comment is before them
        if not h: attrs = None; continue
        w = h[3]
        rest = c[h.end():].strip()
        if w == "namespace": frames.append({"ns": ".".join(x for x in (space(), rest) if x), "open": [], "var": []})
        elif w == "section": frames.append({"ns": space(), "open": [], "var": []})
        elif w == "end" and len(frames) > 1: frames.pop()
        elif w == "open": frames[-1]["open"] += [x for x in re.sub(r"\b(?:scoped|hiding|renaming)\b|\([^)]*\)", " ", rest).split() if re.fullmatch(NAME, x)]
        elif w == "variable": frames[-1]["var"].append((a, a + len(c)))
        elif w in KINDS and (m := re.match(rf"\s*(?:\(priority[^)]*\)\s*)?({NAME})?", c[h.end():])):
            n = m[1] or ""; at = a + h.start(2); end = a + len(c); s = a + h.end() + split(c[h.end():])
            name = n[7:] if n.startswith("_root_.") else n and ".".join(x for x in (space(), n) if x); before = t[:attrs if attrs is not None else a].rstrip(); doc = docs.get(len(before))
            L.append({"name": name, "private": "private" in h[2].split(), "kind": "theorem" if w == "lemma" else w, "file": str(path), "line": t.count("\n", 0, at) + 1, "ns": space(), "open": here("open") + once["open"], "vars": here("var"), "at": (at, s, end), "doc": " ".join(doc[1].split()) if doc else "", "bare": b, "text": t})
        attrs = None; once = {"open": [], "var": []}
    return L


@functools.cache
def imports(path):
    return [p for m in re.finditer(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", bare((ROOT / path).read_text()), re.M) if (p := Path(m[1].replace(".", "/") + ".lean")).parts[0] == "problems" and (ROOT / p).exists()]


def gather(paths):
    """every declaration of the files and of those that they import"""
    seen = {}; todo = [Path(p) for p in paths]
    while todo:
        p = todo.pop()
        if p not in seen: seen[p] = read(p); todo += imports(p)
    return seen


LOCAL = re.compile(rf"\b(?:have|let|set|by_cases)[ ]+({ID})(?=[ ]*[:({{\[])|(?:\b(?:fun|intro)|[∀∃λ])[ ]+({ID}(?:[ ]+{ID})*)|\b(?:obtain|rintro)\b([^\n;:<]*)")
OPENS = re.compile(rf"\b(?:{'|'.join(KINDS)})\s+{NAME}|\b(?:fun|have\s+{ID})\b|[∀∃λ]")
GROUP = re.compile(rf"\s*([(\[{{⦃])(?:({ID}(?:[ ]+{ID})*)\s*:(?!=))?")


def given(b, a, z):
    """the letters that a declaration starts with, as x and h in (x : ℕ) (h : 0 < x)"""
    out = []
    while (m := GROUP.match(b, a, z)):
        out += (m[2] or "").split(); deep = 1; a = m.end(1)
        while deep and a < z: deep += (b[a] in "([{⦃⟨") - (b[a] in ")]}⦄⟩"); a += 1
    return out


def typed(text, h):
    """the first word of the type that a text gives to a letter: Same, for (h : Same a b)"""
    m = re.search(rf"[(\[{{⦃⟨,\s]{re.escape(h)}(?:\s+{ID})*\s*:(?!=)\s*(?:\(|@|∀[^,]*,\s*|∃[^,]*,\s*)*({NAME})", text); return m and m[1].split(".")[-1]


def names(d, table, last):
    """what a declaration uses, with the place of each name: (from, to, declaration). A name after a point, as in h.trans, belongs to the type of h: it counts when the text says that type, or when the type can be no other"""
    a, s, z = d["at"]; out = []; b = d["bare"]; own = d["name"].split("."); space = d["ns"].split(".") if d["ns"] else []; text = " ".join(b[x:y] for x, y in d["vars"]) + " " + b[a:z]
    S = list(dict.fromkeys(".".join(w[:i]) for w in (own[:-1], space) for i in range(len(w), -1, -1))); S.sort(key=lambda x: -len(x)); P = [*S, *(".".join(x for x in (s, o) if x) for o in d["open"] for s in S)]
    find = lambda x: table.get(x[7:]) if x.startswith("_root_.") else next((table[y] for p in P if (y := p + "." + x if p else x) in table), None)
    said = lambda x, y: {w for m in LOCAL.finditer(b, x, y) for g in m.groups() if g for w in re.findall(ID, g)}.union(*(given(b, m.end(), y) for m in OPENS.finditer(b, x, y)))
    head = HEAD.match(b, a, s); first = OPENS.match(b, head.start(3), s) if head else None; begin = set().union(given(b, first.end(), s) if first else (), *(given(b, x + 8, y) for x, y in d["vars"]))
    local = [begin | said(a, s), begin | said(s, z)]      # a letter may have the name of a definition. What ∃ names in a statement is not there in its proof
    for m in TOKEN.finditer(b, a, z):
        parts = m[2].split("."); at = m.start(2); hit = None; kind = None
        if not m[1]:
            k = 0 if parts[0] in local[at >= s] else next((k for k in range(len(parts), 0, -1) if (hit := find(".".join(parts[:k])))), 0)      # h.trans may be the name h.trans, or trans of h
            if hit: end = at + len(".".join(parts[:k])); out.append((at, end, hit)); at = end + 1; parts = parts[k:]; kind = hit
            else: kind = typed(text, parts[0]); at += len(parts[0]) + 1; parts = parts[1:]
        if b[at - 2:at - 1] == ")":      # (foo x).trans: the type is what foo says
            deep = 0; k = at - 2
            while k > a:
                deep += (b[k] == ")") - (b[k] == "(")
                if not deep: break
                k -= 1
            if h := re.match(rf"[(\s@]*({NAME})", b[k:at]): kind = find(h[1]) or typed(text, h[1])
        for q in parts:
            C = last.get(q, ()); T = lambda c: c["name"].split(".")[-2]
            c = next((c for c in C if (T(c) == kind if isinstance(kind, str) else kind and re.search(rf"(?<![\w.]){re.escape(T(c))}\b", kind["bare"][kind["at"][0]:kind["at"][1]]))), None)
            if c: out.append((at, at + len(q), c))
            kind = c; at += len(q) + 1
    return [x for x in out if x[2] is not d]


def identity(d):
    return d["file"], d["name"]


def home(d): return f"{Path(d['file']).parts[1]} {d['name']}"      # two problems may give the same name to two theorems


@functools.cache
def kernel():
    """Only an explicitly supplied, exact-commit kernel artifact is authoritative."""
    if path := os.environ.get("LEAN_SITE_GRAPH"):
        from kernel_graph import Reader
        return Reader(path, ROOT)
    return None


class Code:
    """the declarations that a problem can see, and what each of them uses"""
    def __init__(self, slug):
        self.files = gather(sorted(p.relative_to(ROOT) for p in (ROOT / "problems" / slug).glob("lean/**/*.lean"))); self.all = [d for p in sorted(self.files) for d in self.files[p]]
        self.table = {d["name"]: d for d in self.all if d["name"]}; self.last = {}; self.slug = slug; self.seen = {}
        counts = {}
        for d in self.all:
            if d["name"]: counts[d["name"]] = counts.get(d["name"], 0) + 1
        self.collisions = {n for n, count in counts.items() if count > 1}
        # A public headline may share its spelling with a private declaration.
        # Only the public declaration can satisfy the headline audit.
        for d in self.all:
            if d["name"] in self.collisions and not d["private"]:
                self.table[d["name"]] = d
        self.local_tables = {}
        for d in self.all:
            if "." in d["name"]: self.last.setdefault(d["name"].split(".")[-1], []).append(d)

        self.references = {self.ref(d): d for d in self.all if d["name"]}
        exact = kernel()
        self.kernel_holders = exact.theorem_edges(self.files, self.table) if exact else None

    def ref(self, d):
        if d["name"] in self.collisions:
            return d["file"].removesuffix(".lean").replace("/", ".") + ":" + d["name"]
        return d["name"]

    def correction_home(self, d):
        return f"{Path(d['file']).parts[1]} {self.ref(d)}"

    def names(self, d):
        if id(d) not in self.seen:
            table, last = self.table, self.last
            if self.collisions:
                file = d["file"]
                if file not in self.local_tables:
                    scope = {n: q for n, q in self.table.items() if n not in self.collisions or not q["private"]}
                    scope.update({q["name"]: q for q in self.files[Path(file)] if q["name"] in self.collisions})
                    short = {n: [q for q in values if q["name"] not in self.collisions or not q["private"] or q["file"] == file]
                             for n, values in self.last.items()}
                    self.local_tables[file] = scope, short
                table, last = self.local_tables[file]
            self.seen[id(d)] = names(d, table, last)
        return self.seen[id(d)]

    def holders(self, d):
        """the theorems that hold this one, in the order in which its proof names them. A definition stands for the theorems inside it"""
        if self.kernel_holders is not None:
            return self.kernel_holders(d)
        out = {}; seen = {identity(d)}; todo = [d]
        while todo:
            for *_, x in self.names(todo.pop()):
                if identity(x) in seen: continue
                seen.add(identity(x))
                if x["kind"] == "theorem": out[identity(x)] = x
                else: todo.append(x)
        # Legacy corrections with ambiguous source names are not looked
        # up. A new module-qualified correction can be audited unambiguously.
        for n in KNOWN.get(self.correction_home(d), ()):
            if n[0] == "-" and n[1:] in self.references:
                out.pop(identity(self.references[n[1:]]), None)
            elif n in self.references:
                x = self.references[n]
                out.setdefault(identity(x), x)
        return list(out.values())


def known():
    """what Lean says and the text of a proof does not show: a theorem more or, with a dash, one that is named there and that the proof does not use"""
    f = ROOT / "site/threads.txt"; return {a: b.split() for l in (f.read_text().splitlines() if f.exists() else ()) if not l.startswith("#") for a, _, b in [l.partition(": ")]}
KNOWN = known()


def axioms():
    f = ROOT / "site/axioms.txt"
    return {name: raw.strip().split(", ") if raw.strip() else [] for line in (f.read_text().splitlines() if f.exists() else ()) if line and not line.startswith("#") for name, _, raw in [line.partition(":")]}

AXIOMS = axioms()


def heads(slug, code):
    """the theorems that are the result: those that .github/axioms.lean lists, without the ones that only serve another"""
    f = ROOT / ".github/axioms.lean"; L = list(dict.fromkeys(re.findall(r"^#print axioms\s+(\S+)", f.read_text() if f.exists() else "", re.M))); home = Path("problems") / slug
    H = [d for n in L if (d := code.table.get(n)) and d["kind"] == "theorem" and not d["private"] and home in Path(d["file"]).parents]; below = set()
    for h in H:
        todo = [h]
        while todo:
            for x in code.holders(todo.pop()):
                if identity(x) not in below: below.add(identity(x)); todo.append(x)
    return [h for h in H if identity(h) not in below]


def tree(slug):
    """a proof as the page needs it: its pieces from the result up, each with its code and with the places of the names that lead to another piece or definition. Places are counted in letters, from the start of the piece; "o" is where it starts in its file"""
    code = Code(slug); H = heads(slug, code)
    if not H: return None
    at = {}; L = []; todo = list(H)
    for d in todo:      # the list grows while it is read
        if identity(d) in at: continue
        at[identity(d)] = len(L); L.append(d); todo += code.holders(d) if d["kind"] == "theorem" else []; todo += [x for *_, x in code.names(d) if x["kind"] != "theorem"]
    F = list(dict.fromkeys(d["file"] for d in L)); out = []
    for d in L:
        a, s, z = d["at"]; b = d["bare"][a:z]; z = a + len(b.rstrip()); links = {(x, y, at[identity(n)]) for x, y, n in code.names(d) if identity(n) in at}
        vars_ = [d["text"][x:y].strip() for x, y in d["vars"] if set(re.findall(ID, d["bare"][x:y].split(":")[0])) & set(re.findall(ID, d["bare"][a:s]))]
        out.append({"a": None if d["private"] else AXIOMS.get(d["name"]), "n": d["name"], "k": d["kind"], "f": F.index(d["file"]), "l": d["line"], "o": a, "d": d["doc"], "v": vars_, "c": d["text"][a:z], "s": len(d["text"][a:s].rstrip()), "x": [[x - a, y - x, i] for x, y, i in sorted(links)], "u": [at[identity(x)] for x in code.holders(d)] if d["kind"] == "theorem" else []})
        if d["name"] in code.collisions:
            # Hash URLs for private homonyms carry the actual owning module.
            out[-1]["h"] = code.ref(d)
            if d["private"]: out[-1]["private"] = True
    return {"heads": [at[identity(h)] for h in H], "files": F, "marks": [hashlib.sha1((ROOT / f).read_bytes()).hexdigest()[:6] for f in F], "all": out}


FOLDER = ROOT / "site/assets/t"
def leaf(path):
    """the name under which the site keeps the text of a file of code: that of its module. assets/proof.js makes the same one"""
    return path.removesuffix(".lean").replace("/", ".") + ".txt"


def stamp(slug):
    """what the tree of a problem is read from: its code, the code that it imports, and this file. Nothing, when it has no code"""
    seen = {}; todo = sorted((ROOT / "problems" / slug).glob("lean/**/*.lean"))
    for p in todo:      # the list grows while it is read
        if p not in seen and p.exists(): seen[p] = p.read_bytes(); todo += [ROOT / (m.decode().replace(".", "/") + ".lean") for m in re.findall(rb"import\s+(?:all\s+)?(problems\.\S+)", seen[p])]
    rest = [f.read_bytes() for f in (Path(__file__), ROOT / "site/threads.txt", ROOT / "site/axioms.txt", ROOT / ".github/axioms.lean") if f.exists()]
    if exact := kernel():
        rest.extend([exact.stamp, (ROOT / "site/kernel_graph.py").read_bytes()])
    return seen and hashlib.sha1(b"\0".join([*rest, *(x for p, b in sorted(seen.items()) for x in (str(p.relative_to(ROOT)).encode(), b))])).hexdigest()


def fresh(slug, now):
    """whether the tree that was read last is still good. Its stamp is beside it, in a file that is not published"""
    f = FOLDER / f".{slug}"; return f.exists() and f.read_text() == now


def kept(slug):
    """the tree as the text that goes to the page, or nothing. It is read again only when something in the code, or here, has changed"""
    now = stamp(slug); f = FOLDER / f"{slug}.json"
    if not now: return None
    if not fresh(slug, now):
        T = tree(slug); FOLDER.mkdir(exist_ok=True); f.unlink(missing_ok=True); (FOLDER / f".{slug}").write_text(now)
        if T: f.write_text(json.dumps(T, ensure_ascii=False, separators=(",", ":")))
    if not f.exists(): return None
    text = f.read_text(); T = json.loads(text); return {"text": text, "n": sum(d["k"] == "theorem" for d in T["all"]), "files": len({d["f"] for d in T["all"] if d["k"] == "theorem"})}


def all_kept(slugs):
    """the trees of many problems. To read them all is a minute of work, so several processors share it"""
    new = [s for s in slugs if (now := stamp(s)) and not fresh(s, now)]
    if len(new) > 7:
        n = min(6, os.cpu_count() or 1); P = [subprocess.Popen([sys.executable, __file__, "read", *new[i::n]]) for i in range(n)]
        for x in P: x.wait()
    return {s: kept(s) for s in slugs}


def compared(rows):
    """what Lean says of each theorem against what is read here. rows: the lines of .github/trees.lean. Returns the line that threads.txt needs for each theorem, empty for most"""
    real = {}
    for l in rows:
        _, n, m, u = l.rstrip("\n").split("\t"); real.setdefault(m, {})[n] = u.split()
    lines = {}
    plain = functools.cache(lambda n: re.sub(r"^_private\..*?\.0\.", "", n))
    for s in sorted({m.split(".")[1] for m in real}):
        c = Code(s); used = {n: u for p in c.files for n, u in real.get(".".join(p.with_suffix("").parts), {}).items()}
        if c.collisions:
            # The compiler export already has module information. Compare
            # module-qualified identities rather than aliasing private names.
            from kernel_graph import project
            records = {
                n: {"module": m, "uses": u}
                for p in c.files for m in [".".join(p.with_suffix("").parts)]
                for n, u in real.get(m, {}).items()
            }
            holds = project(records, c.files)
            for d in c.all:
                if d["kind"] != "theorem" or Path(d["file"]).parts[1] != s: continue
                true = {c.ref(x) for x in holds(d)}
                key = c.correction_home(d)
                was = KNOWN.pop(key, None)
                try:
                    mine = {c.ref(x) for x in c.holders(d)}
                finally:
                    if was is not None: KNOWN[key] = was
                lines[key] = [*("-" + x for x in sorted(mine - true)), *sorted(true - mine)]
            continue
        def owner(n):      # Lean cuts a proof in parts: foo._proof_3 belongs to foo
            n = plain(n)
            while n and n not in c.table: n = n.rpartition(".")[0]
            return n
        parts = {}; own = {n: owner(n) for n in used}
        for n, a in own.items(): parts.setdefault(a or n, []).append(n)
        for d in c.all:
            if d["kind"] != "theorem" or Path(d["file"]).parts[1] != s or d["name"] not in parts: continue
            true = set(); seen = {d["name"]}; todo = [d["name"]]
            while todo:
                for p in parts.get(todo.pop(), ()):
                    for x in used[p]:
                        k = own.get(x) or x
                        if k in seen: continue
                        seen.add(k)
                        if k in c.table and c.table[k]["kind"] == "theorem": true.add(k)
                        else: todo.append(k)
            was = KNOWN.pop(home(d), None); mine = {x["name"] for x in c.holders(d)}
            if was is not None: KNOWN[home(d)] = was
            lines[home(d)] = [*("-" + x for x in sorted(mine - true)), *sorted(true - mine)]
    return lines


def main(argv):
    """read slug …: reads these proofs into assets/t/. rows.txt [write]: compares with what Lean says, and writes threads.txt"""
    if argv[0] == "read":
        for s in argv[1:]: kept(s)
        return
    LINES = compared(open(argv[0])); late = {k: v for k, v in LINES.items() if v != KNOWN.get(k, [])}
    if "write" in argv:
        (ROOT / "site/threads.txt").write_text("# What the text of a proof does not show: a theorem that it uses, as in h.trans, and with a dash one that it names and Lean does not need. Written by site/trees.py from what .github/trees.lean says\n" + "".join(f"{k}: {' '.join(v)}\n" for k, v in sorted({**KNOWN, **LINES}.items()) if v)); late = {}
    wrong = [(k, x[1:]) for k, v in sorted(late.items()) for x in v if x[0] == "-" and x not in KNOWN.get(k, ())]
    print(*(("::error::site/threads.txt needs " if os.environ.get("GITHUB_ACTIONS") else "") + f"{k}: {' '.join(v)}" for k, v in sorted(late.items())), *(f"NOT IN LEAN {a} -> {b}" for a, b in wrong), sep="\n")
    print(len(LINES), "theorems compared with Lean,", sum(map(bool, LINES.values())), "need a line of threads.txt,", len(wrong), "threads that are drawn are not in Lean"); return bool(late)      # missing and false threads both fail the audit


if __name__ == "__main__": sys.exit(main(sys.argv[1:]))
