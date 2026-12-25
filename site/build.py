#!/usr/bin/env python3
"""Build the catalogue and one page per problem from RESULTS.md and the READMEs.

Usage: python3 site/build.py            (only the standard library is needed)
Hand-written input: site/problems.txt and site/answers.txt. Objects and their captions: site/assets/objects.js.
Output: every site/*.html and site/p/. New problems come in with site/add.py.
"""
import html, json, math, re
from pathlib import Path
from tex import mathml

HERE = Path(__file__).resolve().parent; ROOT = HERE.parent
GH = "https://github.com/73is37backwards/loose-ends/"
PLAY = {"oneill_spiro_s3": ("triangles.html", "How few triangles fill a circle?"), "dfpp_nearly_ramsey_triangles": ("circle.html", "Paint this circle"), "zelinsky_anti_tau": ("race.html", "A race between numbers")}
ROOMS = " ".join(p[:-5] for p, _ in PLAY.values())      # the experiences, for the name of the site and for the front door
esc = html.escape
G = {m[1]: m[2].replace("\\'", "'") for m in re.finditer(r"^  def\('([a-z0-9_]+)', '((?:[^'\\]|\\.)*)'", (HERE / "assets" / "objects.js").read_text(), re.M)}

# ---- Markdown, only what the READMEs use ----
def link(url, base):
    if re.match(r"https?:", url): return url
    if url.startswith("#"): return GH + "blob/main/" + base + "/README.md" + url
    path, _, frag = url.partition("#"); p = (ROOT / base / path).resolve()
    rel = p.relative_to(ROOT)
    if p.exists() is False: raise SystemExit(f"broken link {url} in {base}")
    m = re.fullmatch(r"problems/([a-z0-9_]+)", str(rel))
    if m and m[1] in G: return f"{m[1]}.html"
    return GH + ("tree" if p.is_dir() else "blob") + "/main/" + str(rel) + ("#" + frag if frag else "")
def inline(t, base):
    keep = []
    def put(h): keep.append(h); return f"\x00{len(keep) - 1}\x00"
    t = re.sub(r"`([^`]+)`", lambda m: put(f"<code>{esc(m[1])}</code>"), t)
    t = re.sub(r"\$\$(.+?)\$\$", lambda m: put(mathml(m[1], True)), t, flags=re.S)
    t = re.sub(r"\$([^$]+?)\$([.,;:)]?)", lambda m: put(f'<span class="wide-m">{mathml(m[1])}</span>') + m[2] if len(m[1]) > 44 else put(f'<span class="nb">{mathml(m[1])}{m[2]}</span>') if m[2] else put(mathml(m[1])), t)
    t = esc(t, quote=False)
    t = re.sub(r"\[((?:[^\[\]]|\[[^\]]*\])+)\]\(((?:[^()\s]|\([^()]*\))+)\)", lambda m: put(f'<a href="{esc(link(html.unescape(m[2]), base))}">') + m[1] + put("</a>"), t)
    t = re.sub(r"&lt;(https?://[^&]+)&gt;", lambda m: put(f'<a href="{m[1]}">{m[1]}</a>'), t)
    t = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", t); t = re.sub(r"(?<![\w*])\*(?!\s)(.+?)(?<!\s)\*(?![\w*])", r"<em>\1</em>", t)
    t = re.sub(r"\\\n|  \n", "<br>", t); t = re.sub(r"\\([*_|\\])", r"\1", t)
    while "\x00" in t: t = re.sub("\x00(\\d+)\x00", lambda m: keep[int(m[1])], t)
    return t
def md(t, base):
    out = []; L = t.strip("\n").split("\n"); i = 0
    while i < len(L):
        l = L[i]
        if not l.strip(): i += 1
        elif l.startswith("```"):
            j = i + 1
            while not L[j].startswith("```"): j += 1
            out.append("<pre><code>" + esc("\n".join(L[i + 1:j])) + "</code></pre>"); i = j + 1
        elif m := re.match(r"(#{2,5}) (.*)", l): out.append(f"<h3>{inline(m[2], base)}</h3>"); i += 1
        elif l.startswith("|"):
            j = i
            while j < len(L) and L[j].startswith("|"): j += 1
            rows = [[c.strip() for c in re.split(r"(?<!\\)\|", re.sub(r"\$[^$]*\$", lambda m: m[0].replace("|", "\x01"), r).strip().strip("|"))] for r in L[i:j]]
            cell = lambda c: inline(c.replace("\x01", "|"), base)
            out.append('<div class="scroll"><table><thead><tr>' + "".join(f"<th>{cell(c)}</th>" for c in rows[0]) + "</tr></thead><tbody>" + "".join("<tr>" + "".join(f"<td>{cell(c)}</td>" for c in r) + "</tr>" for r in rows[2:]) + "</tbody></table></div>"); i = j
        elif re.match(r"\s*([-*]|\d+\.) ", l):
            tag = "ol" if re.match(r"\s*\d", l) else "ul"; items = []
            while i < len(L) and L[i].strip():
                if m := re.match(r"\s*([-*]|\d+\.) (.*)", L[i]): items.append(m[2])
                else: items[-1] += "\n" + L[i].strip()
                i += 1
                if i + 1 < len(L) and not L[i].strip() and re.match(r"\s*([-*]|\d+\.) ", L[i + 1]): i += 1
            out.append(f"<{tag}>" + "".join(f"<li>{inline(x, base)}</li>" for x in items) + f"</{tag}>")
        else:
            j = i
            while j < len(L) and L[j].strip() and not re.match(r"```|#{2,5} |\||[-*] ", L[j]): j += 1
            j = max(j, i + 1); b = "\n".join(L[i:j])
            out.append(inline(b, base) if re.fullmatch(r"\s*\$\$[^$]+\$\$\s*", b) else f"<p>{inline(b, base)}</p>"); i = j
    return "\n".join(out)

# ---- data ----
meta = {}
for l in (HERE / "problems.txt").read_text().splitlines():
    if l and l[0] != "#":
        s, field, year, who, q = [x.strip() for x in l.split(" | ")]; meta[s] = dict(slug=s, field=field, year=None if year == "-" else int(year), who=who, q=q)
for l in (HERE / "answers.txt").read_text().splitlines():
    if l and l[0] != "#": s, a = l.split(" | ", 1); meta[s]["short"] = a.strip()
assert not [s for s in meta if "short" not in meta[s]], "answers.txt is not complete"
folders = {p.parent.name for p in ROOT.glob("problems/*/README.md")}
if folders - set(meta): raise SystemExit("new problems: " + ", ".join(sorted(folders - set(meta))) + "\nrun: python3 site/add.py")
if (set(meta) | set(G)) - folders - {"loose_end"}: raise SystemExit("not in problems/: " + ", ".join(sorted((set(meta) | set(G)) - folders - {"loose_end"})))
group = None; NAMES = {"Proofs": "Proved", "Refutations": "Refuted", "Partial results and specific cases": "Partial"}
for l in (ROOT / "RESULTS.md").read_text().splitlines():
    if l.startswith("## "): group = NAMES[l[3:]]
    if not l.startswith("| ["): continue
    c = [x.replace("\x01", "|").strip() for x in re.split(r"(?<!\\)\|", re.sub(r"\$[^$]*\$", lambda m: m[0].replace("|", "\x01"), l))[1:-1]]
    own = re.search(r"\(problems/([a-z0-9_]+)/?\)", c[0])[1]
    for s in dict.fromkeys(re.findall(r"problems/([a-z0-9_]+)", l)):
        if s == own: meta[s].update(outcome=group, result=c[1], check=c[2], files=c[3])
        else: meta[s].setdefault("later", own); meta[s].setdefault("outcome", group)
def part(t, name):
    m = re.search(rf"^## {name}[^\n]*\n(.*?)(?=^## |\Z)", t, re.S | re.M); return m[1].strip() if m else ""
missing = [s for s, d in meta.items() if "outcome" not in d]
if missing: raise SystemExit("not in RESULTS.md: " + ", ".join(missing))
for s, d in meta.items():
    d["obj"] = s if s in G else "loose_end"
    t = (ROOT / "problems" / s / "README.md").read_text(); d["title"] = re.match(r"# (.*)", t)[1]; head = t.split("\n## ")[0]
    get = lambda k: re.sub(r"\\$", "", re.search(rf"^\**{k}:\**\s*(.*?)(?=\n\s*\n|\n\**[A-Z][a-z]+:|\Z)", head, re.S | re.M)[1].strip()).strip()
    d["source"], d["status"], d["author"] = get("Source"), get("Status"), get("Author").replace("**", "")
    d["mine"] = "Álex Lidón Murcia (" in d["author"]
    d["cap"] = G[d["obj"]]; d["st"], d["prior"], d["ver"] = part(t, "Statement and result"), part(t, "Prior work"), part(t, "Verification"); assert d["st"] and d["ver"], s
    k = d.get("check") or meta[d["later"]]["check"]; d["level"] = "Fully in Lean" if k == "Lean" else "Partly in Lean" if "Lean" in k and not k.startswith("Paper") else "Paper and checks"
    f = ROOT / "problems" / s; d["paper"] = next((x for x in ("paper.pdf", "all-prime-paper.pdf") if (f / x).exists()), None); d["lean"] = (f / "lean").is_dir(); d["scripts"] = (f / "scripts").is_dir()

FIELDS = {"Number theory": "number", "Combinatorics": "combinatorics", "Graph theory": "graph", "Analysis": "analysis", "Algebra": "algebra", "Geometry": "geometry", "Probability": "probability"}
SCRIPTS = ("shell",); FLAT = ("shell", "flat")      # the 3D code is loaded by shell.js when somebody turns an object
HEAD = """<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{title}</title><meta name="description" content="{desc}">
<script>try{{const t=localStorage.getItem("theme");if(t=="light"||t=="dark")document.documentElement.dataset.theme=t}}catch{{}}addEventListener("pagereveal",e=>{{if(e.viewTransition)for(const k of["ready","finished","updateCallbackDone"])e.viewTransition[k].catch(()=>{{}})}})</script>
<link rel="icon" href="{up}assets/icon.svg" type="image/svg+xml"><link rel="preload" href="{up}assets/font/SchibstedGrotesk.woff2" as="font" type="font/woff2" crossorigin><link rel="stylesheet" href="{up}assets/site.css">{js}</head>
<body><a class="skip" href="#main">Skip to content</a>
"""
NAV = """<header class="nav"><div class="wrap"><div class="home"><a class="brand" href="{up}index.html" data-up="{up}" data-rooms="{rooms}" aria-describedby="dice">Loose Ends</a><span class="dice" id="dice"><svg viewBox="0 0 24 12" aria-hidden="true"><path d="M23 6H1M6 1 1 6l5 5"/></svg>Open a random experience</span><span class="beta">beta</span></div>
<nav class="tray" aria-label="Main"><a href="{up}experiences.html"{e}>Experiences</a><a href="{up}problems.html"{p}>Problems</a></nav>
<div class="tray theme" role="group" aria-label="Colours"><button type="button" data-t="light" aria-pressed="false" aria-label="Light"><svg viewBox="0 0 20 20"><circle cx="10" cy="10" r="3.6"/><path d="M10 1.6v1.8M10 16.6v1.8M1.6 10h1.8M16.6 10h1.8M4 4l1.3 1.3M14.7 14.7 16 16M16 4l-1.3 1.3M5.3 14.7 4 16"/></svg></button><button type="button" data-t="auto" aria-pressed="true" aria-label="Same as the system"><svg viewBox="0 0 20 20"><circle cx="10" cy="10" r="7.4"/><path d="M10 2.6a7.4 7.4 0 0 1 0 14.8z" fill="currentColor"/></svg></button><button type="button" data-t="dark" aria-pressed="false" aria-label="Dark"><svg viewBox="0 0 20 20"><path d="M16.8 11.9A7.3 7.3 0 0 1 8.1 3.2a7.3 7.3 0 1 0 8.7 8.7z"/></svg></button></div></div></header>
"""
FOOT = """<footer class="foot"><div class="wrap"><p>Loose Ends publishes proofs, counterexamples and partial results on open problems, checked in Lean where possible.</p><p><a href="https://github.com/73is37backwards/loose-ends">Source on GitHub</a> · <a href="https://github.com/73is37backwards/loose-ends/issues">Report a mistake</a></p></div></footer>
"""
def pic(s, up=""):
    return "".join(f'<img class="{t}" src="{up}assets/o/{s}-{t}.avif" width="560" height="526" alt="" loading="lazy" decoding="async">' for t in ("light", "dark"))

# the large pictures of the top of each page: their place and size, written by draw.mjs
HERO = {l.split(" | ")[0]: l.split(" | ")[1:] for l in (HERE / "heroes.txt").read_text().splitlines() if l and l[0] != "#"}; assert set(HERO) == set(G), "run node site/draw.mjs"
def hero(s): return "".join(f'<img class="{t}" src="../assets/o/{s}-{t}-big.avif" {HERO[s][1]} alt="" loading="lazy" decoding="async" draggable="false">' for t in ("light", "dark"))

def write(name, page):
    """scripts go last and in order: there every browser waits for the style sheet before running them (Safari does not with defer)"""
    js = "".join(f'<script src="{x}"></script>' for x in re.findall(r'<link rel="preload" href="([^"]+)" as="script">', page)); assert page.count("</body>") == 1
    (HERE / name).write_text(page.replace("</body>", js + "</body>"))
def head(title, desc, up="", extra=(), e=False, p=False, css="", base=SCRIPTS):
    js = "".join(f'<link rel="preload" href="{up}assets/{x}.js" as="script">' for x in (*base, *extra)); cur = ' aria-current="page"'
    return HEAD.format(title=title, desc=desc, up=up, js=css + js + "<noscript><style>.theme,.beads,.bar,#count,.disc,main button,.tray{display:none!important}</style></noscript>") + NAV.format(up=up, rooms=ROOMS, e=cur if e else "", p=cur if p else "")
(HERE / "p").mkdir(exist_ok=True)      # pages are written over; tests/check.py reports one that no problem has

order = sorted(meta, key=lambda s: (meta[s]["year"] or 9999, s))
tint = lambda d: f'style="--t:var(--{FIELDS[d["field"]]})"'
HAS = '<span class="has">Experience</span>'
def card(d, up=""):
    s = d["slug"]; words = " ".join([d["q"], d["title"], d["who"], d["field"], re.sub(r"\$[^$]*\$|[\\*_]", " ", d.get("result", ""))]).lower()
    data = "" if up else f' data-s="{s}" data-outcome="{d["outcome"]}" data-field="{d["field"]}" data-year="{d["year"] or ""}" data-level="{d["level"]}" data-author="{"Álex Lidón Murcia" if d["mine"] else "AI-generated"}" data-who="{esc(d["who"])}" data-words="{esc(words)}"{" data-play" if s in PLAY else ""}'
    return f'<a class="card" href="{"" if up else "p/"}{s}.html" {tint(d)}{data}><span class="pic">{pic(d["obj"], up)}</span><span class="tag {d["outcome"].lower()}">{d["outcome"]}{HAS if s in PLAY else ""}</span><span class="t"><span class="q">{esc(d["q"])}</span><span class="by">{str(d["year"]) + ", " if d["year"] else ""}{esc(d["who"].split(";")[0])}</span></span></a>'

for i, s in enumerate(order):
    d = meta[s]; base = f"problems/{s}"; files = []
    if s in PLAY: files.append(f'<a class="btn" href="../{PLAY[s][0]}">Play with it</a>')
    if d["paper"]: files.append(f'<a class="btn{" line" if files else ""}" href="{GH}blob/main/{base}/{d["paper"]}">Read the paper</a>')
    if d["lean"]: files.append(f'<a class="btn line" href="{GH}tree/main/{base}/lean">Lean proof</a>')
    files.append(f'<a class="btn line" href="{GH}tree/main/{base}">All files</a>')
    if not any('class="btn"' in x for x in files): files[0] = files[0].replace("btn line", "btn")
    near = [x for x in order if x != s and meta[x]["field"] == d["field"]]; near.sort(key=lambda x: (meta[x]["who"] != d["who"], abs((meta[x]["year"] or 0) - (d["year"] or 0)), x))
    if len(near) < 4: near += [x for x in order if x != s and x not in near][:4 - len(near)]
    later = f'<p class="note">This is an earlier step. It is extended by <a href="{d["later"]}.html">{esc(meta[d["later"]]["q"])}</a></p>' if "later" in d and "result" not in d else ""
    answer = f'<section class="answer"><h2>{ {"Proved": "The answer", "Refuted": "The answer", "Partial": "What is known here"}[d["outcome"]]}</h2><p>{inline(d["short"], ".")}</p>' + (f'<p class="exact">{inline(d["result"].rstrip(".") + ".", ".")}</p>' if "result" in d else "") + "</section>" + later
    how = f'<p class="how">{ {"Lean": "The result is checked in full by Lean.", "Paper + checks": "Written proof, with computer checks."}.get(d["check"]) or inline(d["check"], base) }</p>' if d.get("check") else ""
    facts = [("Posed by", esc(d["who"])), ("Year of the source", d["year"] or "Not recorded"), ("Field", d["field"]), ("Status", inline(d["status"][:1].upper() + d["status"][1:], base)), ("Author of the result", inline(d["author"][:1].upper() + d["author"][1:], base)), ("Source", inline(d["source"], base))]
    page = head(esc(d["title"].replace("$", "").replace("_", "")) + " · Loose Ends", esc(d["q"] + " " + (d["short"] if "$" not in d["short"] else d["outcome"] + ".")), "../") + f"""<main id="main">
<div class="top wrap" {tint(d)}><div class="txt"><p class="tag {d["outcome"].lower()}">{d["outcome"]}</p><h1>{esc(d["q"]).replace("-", chr(0x2011))}</h1><p class="formal">{inline(d["title"], base)}</p><div class="row">{"".join(files)}</div></div>
<figure><div class="obj" data-o="{d["obj"]}" role="img" aria-label="{esc(d["cap"])}" style="{HERO[d["obj"]][0]}">{hero(d["obj"])}</div><figcaption>{esc(d["cap"]).replace(" : ", "\u202f:\u202f")}</figcaption></figure></div>
<div class="wrap body"><div class="text">{answer}
<section><h2>In full</h2>{md(d["st"], base)}</section>
{f'<section><h2>What was known before</h2>{md(d["prior"], base)}</section>' if d["prior"] else ""}
<section><h2>What has been checked</h2>{how}{md(d["ver"], base)}</section></div>
<aside><dl>{"".join(f"<div><dt>{a}</dt><dd>{b}</dd></div>" for a, b in facts)}</dl></aside></div>
<div class="wrap more"><h2>{"More in " + d["field"].lower() if d["field"] != "Probability" else "More problems"}</h2><div class="cards">{"".join(card(meta[x], "../") for x in near[:4])}</div></div></main>
""" + FOOT + "</body></html>\n"
    write(f"p/{s}.html", page)

n = len(meta); count = lambda k, v: sum(d[k] == v for d in meta.values())
X = '<svg viewBox="0 0 20 20"><path d="M4 4l12 12M16 4 4 16"/></svg>'
# ---- what the search of the catalogue reads: every README as plain text. The page asks for it when somebody goes to the search ----
SAYS = {"Proved": "Proved, solved, true", "Refuted": "Refuted, disproved, false, counterexample", "Partial": "Partial, partly settled, open"}
def plain(t, base):
    """simple formulas stay; one that would read wrong without its layout becomes three dots"""
    h = re.sub(r"<math.*?</math>", lambda m: "…" if re.search(r"<m(sup|sub|subsup|frac|sqrt|root|under|over|underover|table)\b", m[0]) else re.sub(r"<[^>]+>", "", m[0]), md(t, base), flags=re.S)
    h = html.unescape(re.sub(r"<[^>]+>", "", re.sub(r"</(p|li|h3|td|th|pre|tr)>|<br>", " ", h))); h = re.sub(r"[\u2061-\u2064\u200b]", "", h); return re.sub(r"\s+", " ", re.sub(r"…(\s*…)+", "…", h)).strip()
def texts(d):
    s = d["slug"]; base = f"problems/{s}"; raw = (ROOT / base / "README.md").read_text(); body = lambda t: plain(re.sub(r"^!\[.*$", "", t, flags=re.M), base)
    refs = [m[1] for m in re.finditer(r"arxiv\.org/(?:abs|pdf)/(\d{4}\.\d{4,5}|[a-z-]+/\d{7})", raw)] + [m[1] for m in re.finditer(r"doi\.org/(10\.[^\s>\])]+)", raw)]
    return {k: v for k, v in dict(q=d["q"], title=plain(d["title"], base), who=d["who"], author="Álex Lidón Murcia" if d["mine"] else "AI-generated", field=d["field"], year=f'{d["year"]}, {d["year"] // 10 * 10}s' if d["year"] else "", ref=", ".join(dict.fromkeys(refs)), id=" ".join(x.lstrip("0") or x for x in s.split("_")), outcome=SAYS[d["outcome"]] + (", experience, interactive, play" if s in PLAY else ""), answer=plain(d["short"], base), result=plain(d.get("result", ""), base), source=body(d["source"] + "\n\n" + d["status"]), level=d["level"], st=body(d["st"]), prior=body(d["prior"]), ver=body(d["ver"])).items() if v}
(HERE / "assets" / "texts.json").write_text(json.dumps({s: texts(meta[s]) for s in order}, ensure_ascii=False, separators=(",", ":")))

page = head("Problems · Loose Ends", f"{n} open problems and what happened to them, with papers and Lean proofs.", extra=("find", "catalogue"), p=True, base=FLAT) + f"""<main id="main">
<section class="wrap intro"><h1>{n} loose ends</h1><p>Questions that mathematicians left open, and what became of them: {count("outcome", "Proved")} proved, {count("outcome", "Refuted")} refuted, {count("outcome", "Partial")} settled in part. Each one has its own object, built from its mathematics.</p>
<div class="beads"><canvas id="beads" aria-hidden="true"></canvas></div></section>
<section id="all" aria-label="All problems"><div class="bar wrap"><div class="find"><svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="10" cy="10" r="7"/><path d="M15.4 15.4 22 22"/></svg><input id="q" type="search" aria-label="Search problems" placeholder="Name, word or year" autocomplete="off" spellcheck="false"><button type="button" id="wipe" aria-label="Clear the search">{X}</button></div>
<div class="tools"><div class="tray" id="outcome" role="group" aria-label="Outcome"><button type="button" data-v="" aria-pressed="true">All</button>{"".join(f'<button type="button" data-v="{v}" aria-pressed="false"><span class="mark {v.lower()}"></span>{v}</button>' for v in ("Proved", "Refuted", "Partial"))}</div><button type="button" class="tog" id="more" aria-expanded="false" aria-controls="drops"><span>Filters</span><span class="n" aria-hidden="true"></span><svg viewBox="0 0 12 12" aria-hidden="true"><path d="M2 4l4 4 4-4"/></svg></button><div id="drops"><button type="button" class="tog" id="play" aria-pressed="false">With an experience</button>{"".join(f'<div class="drop {k}"><button type="button" aria-expanded="false" aria-haspopup="menu"><span>{t}</span><span class="n" aria-hidden="true"></span><svg viewBox="0 0 12 12" aria-hidden="true"><path d="M2 4l4 4 4-4"/></svg></button></div>' for k, t in (("field", "Field"), ("decade", "Period"), ("who", "Posed by"), ("level", "Proof"), ("author", "Result by")))}</div>{"".join(f'<div class="drop {k}"><button type="button" aria-expanded="false" aria-haspopup="menu"><span>{t}</span><span class="n" aria-hidden="true"></span><svg viewBox="0 0 12 12" aria-hidden="true"><path d="M2 4l4 4 4-4"/></svg></button></div>' for k, t in (("right", "Oldest first"),))}</div>
<div class="state"><span id="count" role="status">{n} problems</span><button type="button" id="reset" hidden>Clear all</button></div></div>
<div class="results wrap" id="results"><div class="cards" id="cards">{"".join(card(meta[s]) for s in order)}</div><div id="none" hidden><p>No problem matches all of this.</p><button class="btn line" type="button" id="reset2">Clear all</button></div></div></section></main>
""" + FOOT + "</body></html>\n"
write("problems.html", page)
rooms = [("s3", "triangles.html", "How few triangles fill a circle?", "Two mathematicians made a prediction. One picture shows that it was wrong.", "analysis", "refuted", "A conjecture from 2021. Refuted"), ("circle", "circle.html", "Paint this circle", "Use two colours, any way you like. One triangle always catches you.", "number", "proved", "A conjecture from 2023. Proved"), ("race", "race.html", "A race between numbers", "Blue numbers against gold ones, up to any limit you choose. After 3, blue is always ahead.", "algebra", "proved", "A conjecture from 2002. Proved")]
write("experiences.html", head("Experiences · Loose Ends", "Problems you can touch: play with them, and see why the answer is what it is.", extra=("s3-core", "circle-core", "race-core", "stage", "seeds", "rooms"), e=True, base=FLAT) + '<main id="main"><h1 class="sr">Experiences</h1>' + "".join(f'<section class="room" style="--t:var(--{t});{"margin-top:-80px" if not i else ""}"><canvas class="paper disc" data-room="{s}" role="img" aria-label="{esc(name)}"></canvas><div class="wrap txt"><div><p class="tag {o}">{tag}</p><h2>{name}</h2><p>{text}</p></div><a class="btn" href="{href}">Start</a></div></section>' for i, (s, href, name, text, t, o, tag) in enumerate(rooms)) + "</main>\n" + FOOT + "</body></html>\n")
def pair(*v):
    """two triangles on eight points, as a small picture"""
    at = lambda i: "%.1f %.1f" % (50 + 40 * math.sin(i * math.pi / 4), 50 - 40 * math.cos(i * math.pi / 4)); tri = lambda t, c: f'<path class="{c}" d="M{at(t[0])}L{at(t[1])}L{at(t[2])}Z"/>'
    return '<svg viewBox="0 0 100 100" aria-hidden="true"><circle class="p" cx="50" cy="50" r="50"/>' + tri(v[:3], "b") + tri(v[3:], "s") + "".join('<circle cx="{}" cy="{}" r="3.4"/>'.format(*at(i).split()) for i in range(8)) + "</svg>"
# where the ink of each figure starts and ends, and how far it advances, in em, at weight 650: numbers are centred by their ink
FIG = dict(zip("0123456789", ((.04, .588, .628), (.026, .321, .393), (.027, .552, .592), (.025, .564, .598), (.024, .596, .619), (.035, .576, .609), (.039, .574, .611), (.021, .54, .561), (.034, .572, .606), (.038, .573, .612))))
def ink(d): L = [FIG[c] for c in str(d)]; return (L[0][0] + sum(x[2] for x in L[:-1]) + L[-1][1]) / 2
def divs(n, kind):
    """the divisors of n as numbered dots, and n itself in its colour"""
    L = [d for d in range(1, n + 1) if n % d == 0]; o = "".join(f'<circle cx="{24 + 52 * i}" cy="24" r="{22}" class="{kind if d == n else "p"}"/><text x="{24 + 52 * i - 20 * ink(d):.2f}" y="31.03" class="{kind if d == n else "p"}">{d}</text>' for i, d in enumerate(L))
    return f'<svg viewBox="0 0 308 48" role="img" aria-label="The divisors of {n}: {", ".join(map(str, L))}">{o}</svg>'
def page_of(name, title, desc, extra):
    t = (HERE / "src" / f"{name}.html").read_text(); t = re.sub(r"\$([^$]+)\$", lambda m: mathml(m[1]), t); t = re.sub(r"\{\{pair ([\d ]+)\}\}", lambda m: pair(*map(int, m[1].split())), t); t = re.sub(r"\{\{divs (\d+) (\w+)\}\}", lambda m: divs(int(m[1]), m[2]), t)
    write(f"{name}.html", head(title, desc, extra=extra, e=True, base=FLAT).replace('class="nav"', 'class="nav over"') + t + "</main>\n" + FOOT + "</body></html>\n")
page_of("triangles", "Loose Ends: how few triangles fill a circle?", "A conjecture about triangles on a circle, and the picture that refutes it.", ("s3-core", "s3-minima", "stage", "home", "circle-core", "rooms"))
door = ", ".join(f'"{r}"' for r in ROOMS.split())
write("index.html", HEAD.format(title="Loose Ends", desc="Open problems in mathematics, and what became of them. Pictures to play with, papers and Lean proofs.", up="", js="").replace("<script>try", f"""<script>{{let L=[{door}];try{{const x=localStorage.getItem("last");L=L.filter(r=>r!==x)}}catch{{}}document.documentElement.style.visibility="hidden";const to=L[Math.floor(Math.random()*L.length)];try{{localStorage.setItem("last",to)}}catch{{}}location.replace(to+".html")}}</script><script>try""", 1)
      + '<main id="main" class="wrap door"><h1>Loose Ends</h1><p>Open problems in mathematics, and what became of them.</p><div class="row">' + "".join(f'<a class="btn line" href="{p}">{esc(q)}</a>' for p, q in PLAY.values()) + '<a class="btn" href="problems.html">All problems</a></div></main></body></html>\n')
page_of("circle", "Loose Ends: paint this circle", "Paint a circle in two colours, any way you like. One triangle always finds three corners of the same colour.", ("circle-core", "race-core", "stage", "seeds", "circle", "rooms"))
page_of("race", "Loose Ends: a race between numbers", "Blue numbers against gold ones. Zelinsky predicted in 2002 that after 3 blue is always ahead.", ("race-core", "s3-core", "stage", "seeds", "race", "rooms"))
print(f"{n} problems:", {k: count("outcome", k) for k in ("Proved", "Refuted", "Partial")}, {k: count("level", k) for k in ("Fully in Lean", "Partly in Lean", "Paper and checks")}, "with a named author:", sum(d["mine"] for d in meta.values()))
