#!/usr/bin/env python3
"""Build the site: the experiences, the list and one page per problem.

Usage: python3 site/build.py            (Python 3.12 or later; only the standard library)
Input: the README of each problem; problems.txt, answers.txt, results.txt, experiences.json, src/ and assets/ here. data.py reads and checks it.
Output: every site/*.html, site/p/, assets/texts.json and assets/t/, the proofs in Lean, which trees.py reads. They are written at the end, all or none, and pages of problems that no longer exist go.
"""
import hashlib, html, json, math, re, sys
import data, trees, metadata, css, exports, model_files
from tex import mathml

HERE, ROOT, FIELDS = data.HERE, data.ROOT, data.FIELDS; GH = "https://github.com/73is37backwards/loose-ends/"
def stop(errors): print(*errors, sep="\n"); raise SystemExit(f"{len(errors)} mistake{'s' * (len(errors) != 1)}: nothing was written")
try: meta, G, ROOMS = data.load()
except data.Bad as b: stop(b.errors)
PLAY = {e["problem"]: e for e in ROOMS}; errors = []; OUT = {}
esc = html.escape
for sheet, source in css.bundles((HERE / "src/site.css").read_text()).items():
    OUT[f"assets/{sheet}.css"] = css.compact(source)

# Drawings and their stamp use the complete, untouched source.
try:
    OUT.update(model_files.split((data.ASSETS / "objects.js").read_text()))
except ValueError as error:
    stop([f"assets/objects.js: {error}"])


# ---- Markdown, only what the READMEs use ----
def link(url, base):
    if re.match(r"https?:", url): return url
    if url.startswith("#"): return GH + "blob/main/" + base + "/README.md" + url
    path, _, frag = url.partition("#"); p = (ROOT / base / path).resolve()
    if not p.is_relative_to(ROOT) or not p.exists(): errors.append(f"{'results.txt or answers.txt' if base == '.' else base + '/README.md'}: broken link {url}"); return "#"
    rel = p.relative_to(ROOT)
    m = re.fullmatch(r"problems/([a-z0-9_]+)", str(rel))
    if m and m[1] in meta: return f"{m[1]}.html"
    return GH + ("tree" if p.is_dir() else "blob") + "/main/" + str(rel) + ("#" + frag if frag else "")
def inline(t, base):
    keep = []
    def put(h): keep.append(h); return f"\x00{len(keep) - 1}\x00"
    t = re.sub(r"`([^`]+)`", lambda m: put(f"<span><code>{esc(m[1])}</code></span>"), t)
    t = re.sub(r"\$\$(.+?)\$\$", lambda m: put(mathml(m[1], True)), t, flags=re.S)
    t = re.sub(r"\$([^$]+?)\$([.,;:)]?)", lambda m: put(f'<span class="wide-m">{mathml(m[1])}</span>') + m[2] if len(re.sub(r"[{}_^\s]", "", re.sub(r"\\[a-zA-Z]+", "x", re.sub(r"\\(?:left|right|[bB]igg?[lr]?)\b", "", m[1])))) > 20 else put(f'<span class="nb">{mathml(m[1])}{m[2]}</span>') if m[2] else put(mathml(m[1])), t)
    t = esc(t, quote=False)
    t = re.sub(r"!(?=\[[^\]]*\]\()", "", t)      # a picture of a README becomes a link to it
    t = re.sub(r"\[((?:[^\[\]]|\[[^\]]*\])+)\]\(((?:[^()\s]|\([^()]*\))+)\)", lambda m: put(f'<a href="{esc(link(html.unescape(m[2]), base))}">') + m[1] + put("</a>"), t)
    t = re.sub(r"&lt;(https?://[^&]+)&gt;", lambda m: put(f'<a href="{m[1]}">{m[1]}</a>'), t)
    t = re.sub(r"(?<![\w/])https?://(?:\([^\s<>&()\x00]*\)|[^\s<>&()\x00]|&amp;)+(?<![.,;:])", lambda m: put(f'<a href="{m[0]}">{m[0]}</a>'), t)
    t = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", t); t = re.sub(r"(?<![\w*])\*(?!\s)(.+?)(?<!\s)\*(?![\w*])", r"<em>\1</em>", t); t = re.sub(r"(?<![\w\\])_(?![\s_])(.+?)(?<![\s\\])_(?!\w)", r"<em>\1</em>", t)
    t = re.sub(r"\\\n|  \n", "<br>", t); t = re.sub(r"\\([*_|\\])", r"\1", t)
    while "\x00" in t: t = re.sub("\x00(\\d+)\x00", lambda m: keep[int(m[1])], t)
    return t
def code_block(text, language="", label="Copy code"):
    lang = re.sub(r"[^a-zA-Z0-9_+.-]", "", language)
    code_class = f' class="language-{esc(lang)}"' if lang else ""
    # All three labels occupy the same grid cell, including the hidden ones.
    # Their natural sizes reserve the control's footprint, even after text zoom.
    labels = "".join(f'<span class="copy-{state}">{word}</span>' for state, word in
                     (("idle", "Copy"), ("done", "Copied"), ("manual", "Selected")))
    heading = esc(language or "Code")
    tools = (f'<div class="code-tools"><span class="code-caption"><span>{heading}</span>'
             '<span class="manual-hint" aria-hidden="true">Use your copy command.</span></span>'
             f'<button type="button" class="btn line copy-code" aria-label="{esc(label)}">'
             f'<span class="copy-label" aria-hidden="true">{labels}</span></button>'
             '<span role="status" class="sr copy-status" aria-atomic="true"></span></div>')
    pre = f'<pre><code{code_class} translate="no">{esc(text)}</code></pre>'
    return '<div class="code-block">' + tools + pre + '</div>'


def md(t, base):
    out = []; L = t.strip("\n").split("\n"); i = 0
    while i < len(L):
        l = L[i]
        if not l.strip(): i += 1
        elif l.startswith("```"):
            j = i + 1
            while not L[j].startswith("```"): j += 1
            out.append(code_block("\n".join(L[i + 1:j]), l[3:].strip())); i = j + 1
        elif re.match(r"^> ?", l):
            j = i
            while j < len(L) and re.match(r"^> ?", L[j]): j += 1
            out.append("<blockquote>" + md("\n".join(re.sub(r"^> ?", "", x) for x in L[i:j]), base) + "</blockquote>"); i = j
        elif m := re.match(r"(#{2,5}) (.*)", l): out.append(f"<h3>{inline(m[2], base)}</h3>"); i += 1
        elif l.startswith("|"):
            j = i
            while j < len(L) and L[j].startswith("|"): j += 1
            rows = [[c.strip() for c in re.split(r"(?<!\\)\|", re.sub(r"\$[^$]*\$", lambda m: m[0].replace("|", "\x01"), r).strip().strip("|"))] for r in L[i:j]]
            cell = lambda c: inline(c.replace("\x01", "|"), base)
            out.append('<div class="scroll"><table><thead><tr>' + "".join(f"<th>{cell(c)}</th>" for c in rows[0]) + "</tr></thead><tbody>" + "".join("<tr>" + "".join(f"<td>{cell(c)}</td>" for c in r) + "</tr>" for r in rows[2:]) + "</tbody></table></div>"); i = j
        elif re.match(r"\s*([-*]|\d+\.) ", l):
            tag = "ol" if re.match(r"\s*\d", l) else "ul"; items = []; other = r"[-*] " if tag == "ol" else r"\d+\. "      # a list of the other kind is another list
            while i < len(L) and L[i].strip() and not re.match(other, L[i]):
                if m := re.match(r"\s*([-*]|\d+\.) (.*)", L[i]): items.append(m[2])
                else: items[-1] += "\n" + L[i].strip()
                i += 1
                if i + 1 < len(L) and not L[i].strip() and re.match(r"\s*([-*]|\d+\.) ", L[i + 1]): i += 1
            out.append(f"<{tag}>" + "".join(f"<li>{inline(x, base)}</li>" for x in items) + f"</{tag}>")
        else:
            j = i + 1
            while j < len(L) and L[j].strip() and not re.match(r"```|#{2,5} |\||[-*] |>", L[j]): j += 1
            b = "\n".join(L[i:j])
            out.append(inline(b, base) if re.fullmatch(r"\s*\$\$[^$]+\$\$\s*", b) else f"<p>{inline(b, base)}</p>"); i = j
    return "\n".join(out)

TIMES, LAST = exports.chronology(ROOT)
OUT.update(exports.exports(meta, lambda text, base: metadata.strip_markup(inline(text, base)), TIMES, LAST))

HOME = data.HOME; BASE = re.sub(r"https?://[^/]+", "", HOME)      # where the site lives, and its path there
SCRIPTS = ("shell",); FLAT = ("shell", "flat")      # the 3D code is loaded by model-input.js when somebody turns an object
HEAD = """<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{title}</title><meta name="description" content="{desc}">
<script>try{{const t=localStorage.getItem("theme");if(t=="light"||t=="dark")document.documentElement.dataset.theme=t}}catch{{}}addEventListener("pagereveal",e=>{{if(e.viewTransition)for(const k of["ready","finished","updateCallbackDone"])e.viewTransition[k].catch(()=>{{}})}})</script>
<link rel="icon" href="{up}assets/icon.svg" type="image/svg+xml"><link rel="apple-touch-icon" href="{up}assets/icon.png"><link rel="preload" href="{up}assets/font/SchibstedGrotesk.woff2" as="font" type="font/woff2" crossorigin><link rel="stylesheet" href="{up}assets/{sheet}.css">{js}<meta name="generator" content="site/build.py"></head>
<body><a class="skip" href="#main">Skip to content</a>
"""
NAV = """<header class="nav"><div class="wrap"><div class="home"><a class="brand" href="{up}index.html" aria-label="Loose Ends home" translate="no">Loose Ends</a><span class="beta" translate="no">beta</span></div>
<nav class="tray" aria-label="Main"><a href="{up}experiences.html"{e}>Experiences</a><a href="{up}problems.html"{p}>Problems</a></nav>
<div class="tray theme" role="group" aria-label="Colours"><button type="button" data-t="light" aria-pressed="false" aria-label="Light"><svg viewBox="0 0 20 20"><circle cx="10" cy="10" r="3.6"/><path d="M10 1.6v1.8M10 16.6v1.8M1.6 10h1.8M16.6 10h1.8M4 4l1.3 1.3M14.7 14.7 16 16M16 4l-1.3 1.3M5.3 14.7 4 16"/></svg></button><button type="button" data-t="auto" aria-pressed="true" aria-label="Same as the system"><svg viewBox="0 0 20 20"><circle cx="10" cy="10" r="7.4"/><path d="M10 2.6a7.4 7.4 0 0 1 0 14.8z" fill="currentColor"/></svg></button><button type="button" data-t="dark" aria-pressed="false" aria-label="Dark"><svg viewBox="0 0 20 20"><path d="M16.8 11.9A7.3 7.3 0 0 1 8.1 3.2a7.3 7.3 0 1 0 8.7 8.7z"/></svg></button></div></div></header>
"""
REPO_DOI = re.search(r'^doi:\s*"([^"\n]+)"', (ROOT / "CITATION.cff").read_text(), re.M)[1]
TOOLCHAIN = (ROOT / "lean-toolchain").read_text().strip().split(":", 1)[-1]
MATHLIB = next(p for p in json.loads((ROOT / "lake-manifest.json").read_text())["packages"] if p["name"] == "mathlib")
FOOT = f"""<footer class="foot"><div class="wrap">
<div class="colophon"><p class="foot-label">About Loose Ends</p><p>Álex Lidón Murcia curates the results. Signed results have been personally checked; unsigned results obtained with AI have not been checked as thoroughly. Priority claims are provisional. <a href="{GH}blob/main/README.md#authorship">Authorship note</a></p></div>
<nav aria-label="Repository"><p class="foot-label">Repository</p><ul><li><a href="{GH}">Source on GitHub</a></li><li><a href="https://doi.org/{esc(REPO_DOI)}">DOI {esc(REPO_DOI)}</a></li><li><a href="{GH}blob/main/CITATION.cff">Citation</a> · <a href="{GH}blob/main/LICENSE">Licence</a></li></ul></nav>
<nav aria-label="Contributions"><p class="foot-label">Contributions</p><ul><li><a href="{GH}blob/main/CONTRIBUTING.md">Contribute</a> · <a href="{GH}issues">Report a mistake</a></li><li><a href="{GH}blob/main/REVIEW.md">Review policy</a> · <a href="{GH}blob/main/PRIORITY.md">Priority policy</a></li></ul></nav>
</div></footer>
"""
def pic(s, up=""):
    return "".join(f'<img class="{t}" src="{up}assets/o/{s}-{t}.avif" width="560" height="526" alt="" loading="lazy" decoding="async">' for t in ("light", "dark"))

def hero(s): return "".join(f'<img class="{t}" src="../assets/o/{s}-{t}-big.avif" {G[s]["size"]} alt="" loading="lazy" decoding="async" draggable="false">' for t in ("light", "dark"))

def stamped(m):
    """a file of assets/ is asked for with a stamp of its content, so nobody ever mixes an old script or picture with a new page"""
    p = m[1].partition("assets/")[2]
    if p not in STAMP: STAMP[p] = hashlib.sha1(OUT["assets/" + p].encode() if "assets/" + p in OUT else (data.ASSETS / p).read_bytes()).hexdigest()[:6]
    return f"{m[1]}?v={STAMP[p]}"
STAMP = {}
def shared(name, page):
    """what other places show of a page when somebody shares its link: its title, its first words and a picture (share.mjs makes them).
    The question of a problem says more than its formal title. Whoever reads the page without scripts, as they do, finds the front door too"""
    title = re.search(r"<h1[^>]*>(.*?)</h1>", page)[1] if name.startswith("p/") and not name.endswith("-proof.html") else re.search(r"<title>(.*?)(?: · Loose Ends)?</title>", page)[1]
    desc = re.search(r'<meta name="description" content="([^"]*)"', page)[1]; desc = desc[len(title):].strip() if desc.startswith(title) else desc; here = HOME + ("" if name == "index.html" else name); picture = HOME + "share/" + (name[:-5].removesuffix("-proof")) + ".jpg"
    if name == "404.html": return '<meta name="robots" content="noindex">'
    PUBLIC.append(here)
    up = "../" if name.startswith("p/") else ""
    discovery = f'<link rel="alternate" type="application/json" title="Loose Ends catalogue" href="{up}catalogue.json">'
    if "feed.xml" in OUT:
        discovery += f'<link rel="alternate" type="application/atom+xml" title="Loose Ends catalogue updates" href="{up}feed.xml">'
    return discovery + f'<link rel="canonical" href="{here}"><meta property="og:site_name" content="Loose Ends"><meta property="og:type" content="{"article" if name.startswith("p/") else "website"}"><meta property="og:title" content="{title}"><meta property="og:description" content="{desc}"><meta property="og:url" content="{here}"><meta property="og:image" content="{picture}"><meta property="og:image:width" content="1200"><meta property="og:image:height" content="630"><meta name="twitter:card" content="summary_large_image">'
PUBLIC = []

def write(name, page):
    """scripts go last and in order: there every browser waits for the style sheet before running them (Safari does not with defer)"""
    js = "".join(f'<script src="{x}"></script>' for x in re.findall(r'<link rel="preload" href="([^"]+)" as="script">', page)); assert page.count("</body>") == 1
    page = page.replace('<meta name="generator"', shared(name, page) + '<meta name="generator"')
    OUT[name] = re.sub(r'(?<=[" ])((?:\.\./|/[\w-]+/)?assets/[\w./-]+\.(?:js|css|avif|json|svg|png))(?=[" ])', stamped, page.replace("</body>", js + "</body>"))
def head(title, desc, up="", extra=(), e=False, p=False, css="", base=SCRIPTS):
    js = "".join(f'<link rel="preload" href="{up}assets/{x}.js" as="script">' for x in (*base, *extra)); cur = ' aria-current="page"'
    return HEAD.format(title=title, desc=desc, up=up, sheet="experiences" if e else "site", js=css + js + "<noscript><style>.theme,.beads,.bar,#count,.disc,main button,main .tray,main .random,#object-help{display:none!important}</style></noscript>") + NAV.format(up=up, e=cur if e else "", p=cur if p else "")

order = sorted(meta, key=lambda s: (meta[s]["year"] or 9999, s))
tint = lambda d: f'style="--t:var(--{FIELDS[d["field"]]})"'
HAS = '<span class="has">Experience</span>'
def citation_status(d):
    """The README's Author line is the only source of signed authorship."""
    return ("Signed papers" if d["by"] and d["author"] != d["by"] else "Signed result" if d["by"] else "Unsigned result")
def status_name(d):
    return d["outcome"] + " · Already known" if d["origin_key"] in ("again", "check") else d["outcome"]
def scope_note(d):
    return " · ".join((d["level"], citation_status(d)))
def card(d, up=""):
    s = d["slug"]
    data = "" if up else f' data-s="{s}" data-outcome="{d["outcome"]}" data-field="{d["field"]}" data-year="{d["year"] or ""}" data-level="{d["level"]}" data-origin="{d["origin"]}" data-author="{esc(d["by"])}" data-who="{esc(d["who"].strip("-"))}"{" data-play" if s in PLAY else ""}'
    return f'<a class="card" href="{"" if up else "p/"}{s}.html" {tint(d)}{data}><span class="pic">{pic(d["obj"], up)}</span><span class="tag {d["outcome"].lower()}">{status_name(d)}{HAS if s in PLAY else ""}</span><span class="t"><span class="q">{esc(d["q"])}</span><span class="by" translate="no">{esc(", ".join(x for x in (str(d["year"] or ""), d["who"].split(";")[0].strip("-")) if x))}</span><span class="by">{esc(scope_note(d))}</span></span></a>'

def posers(d):
    raw = re.sub(r"recorded by|and others|\(\d+\)", "", d["who"].strip("-"))
    return {x.strip().lower() for x in re.split(r"[,;]", raw) if x.strip()}
def problem(s):
    d = meta[s]; base = f"problems/{s}"; files = []
    if s in PLAY: files.append(f'<a class="btn" href="../{PLAY[s]["page"]}.html">Play with it</a>')
    articles = metadata.papers(ROOT, d)
    for i, paper in enumerate(d["papers"]):
        label = "Read the paper" if i == 0 else "Repair and distance paper" if paper == "repair.pdf" else f"Additional paper ({i + 1})"
        files.append(f'<a class="btn line" href="{GH}blob/main/{base}/{paper}">{label}</a>')
    if s in TREES: files.append(f'<a class="btn line" href="{s}-proof.html">Explore Lean proof</a>')
    elif d["lean"]: files.append(f'<a class="btn line" href="{GH}tree/main/{base}/lean">Lean development</a>')
    files.append(f'<a class="btn line" href="{GH}tree/main/{base}">All files</a>')
    who = posers(d)
    near = sorted((x for x in order if x != s), key=lambda x: (
        0 if d.get("later") == x or meta[x].get("later") == s else 1,
        0 if who and (who & posers(meta[x])) else 1,
        0 if meta[x]["field"] == d["field"] else 1,
        abs((meta[x]["year"] or 0) - (d["year"] or 0)),
        x,
    ))[:4]
    later = f'<p class="note">This is an earlier step. It is extended by {f'<a href="{d["later"]}.html">{esc(meta[d["later"]]["q"])}</a>' if d["later"] in meta else f'<a href="{GH}tree/main/problems/{d["later"]}">a later result</a>'}</p>' if "later" in d else ""
    answer = f'<section class="answer"><h2>{ {"Proved": "The answer", "Refuted": "The answer", "Partial": "What is known here"}[d["outcome"]]}</h2><p>{inline(d["short"], ".")}</p>' + (f'<p class="exact">{inline(d["result"].rstrip(".") + ".", ".")}</p>' if "result" in d else "") + "</section>" + later
    # The explicit classification covers the indexed statement, not all remarks in the files.
    detail = d.get("check", "")
    how = f'<p class="how">{inline(detail.rstrip(".") + ".", ".")}</p>' if detail and detail != "Lean" else ""
    review = f'{esc(citation_status(d))} · {inline(d["author"], base)}' if d["by"] else esc(citation_status(d))
    facts = [("Origin", esc(d["origin"])),
             ("Verification", esc(d["level"])),
             ("Authorship", review),
             ("Posed by", esc(d["who"]) if d["who"] != "-" else "Not recorded"),
             ("Source year", d["year"] or "Not recorded"), ("Field", d["field"]),
             ("Status", inline(d["status"][:1].upper() + d["status"][1:], base)),
             ("Source", inline(d["source"], base))]
    environment = ""
    if d["lean"]:
        environment = (f'<p class="environment">Proof environment: <a href="{GH}blob/main/lean-toolchain">Lean {esc(TOOLCHAIN.removeprefix("v"))}</a>'
                       f' · <a href="{esc(MATHLIB["url"])}/tree/{esc(MATHLIB["rev"])}">Mathlib {esc(MATHLIB["inputRev"])} ({esc(MATHLIB["rev"][:10])})</a></p>')
    if (ROOT / "palomar" / s / "formalization.yaml").exists():
        bundle = f'<a href="{GH}tree/main/palomar/{s}">Palomar submission files</a>'
        if s in metadata.PALOMAR:
            record, version = metadata.PALOMAR[s]
            bundle += f' · <a href="https://palomar-registry.org/entry?id={record}&amp;version={version}">Registered proof (v{version})</a>'
        else:
            bundle += ' (registration not confirmed)'
        facts.append(("Palomar", bundle))
    words = metadata.strip_markup(inline(d["short"], "."))
    title = metadata.strip_markup(inline(d["title"], base))
    citations = ""
    if articles:
        entries = []
        for a in articles:
            archive = f' · <a href="https://doi.org/{esc(a["doi"])}">Zenodo preprint archive</a>' if a["doi"] else ""
            entries.append(f'<div class="citation-entry"><p><a href="{esc(a["url"])}">{a["html_title"]}</a></p>'
                           f'<p class="credit">{esc(a["author"])} · {esc(a["year"])}{archive}</p>'
                           + code_block(metadata.bibtex(a), "BibTeX", "Copy citation") + '</div>')
        citations = '<section class="citations"><h2>' + ('Cite this paper' if len(entries) == 1 else 'Cite these papers') + '</h2>' + "".join(entries) + '</section>'

    page = head(esc(title) + " · Loose Ends", esc(d["q"] + " " + words), "../", extra=("journal", "model-input")) + f"""<main id="main">
<div class="top wrap" {tint(d)}><div class="txt"><p class="tag {d["outcome"].lower()}">{status_name(d)}</p><h1>{esc(d["q"]).replace("-", chr(0x2011))}</h1><p class="formal">{inline(re.sub(r"(?<![\w$-])([a-z])-(?=[a-z])", lambda m: m[1] + chr(0x2011), d["title"]), base)}</p><div class="row">{"".join(files)}</div></div>
<figure class="model-figure"><div class="obj" data-o="{d["obj"]}" data-code="../assets/solid.js ../assets/models/core.js ../assets/models/{d["obj"]}.js" style="{G[d["obj"]]["place"]}"><div class="model-control" role="img" aria-labelledby="model-caption">{hero(d["obj"])}</div></div><figcaption><span id="model-caption">{esc(G[d["obj"]]["cap"]).replace(" : ", "\u202f:\u202f")}</span><span id="object-help" hidden>Use the arrow keys or drag the model to rotate it.</span></figcaption></figure></div>
<div class="wrap body"><div class="text">{answer}
<section><h2>Statement and result</h2>{md(d["st"], base)}</section>
{f'<section><h2>Prior work</h2>{md(d["prior"], base)}</section>' if d["prior"] else ""}
<section><h2>Verification</h2>{how}{md(d["ver"], base)}{environment}</section>{citations}</div><aside class="details-rail" aria-label="Problem details"><dl>{"".join(f"<div><dt>{a}</dt><dd>{b}</dd></div>" for a, b in facts)}</dl></aside></div>
<nav class="wrap more" aria-labelledby="related-title"><h2 id="related-title">More problems</h2><div class="cards">{"".join(card(meta[x], "../") for x in near)}</div></nav></main>
""" + FOOT + "</body></html>\n"
    page = page.replace('<meta name="generator"', metadata.citation_head(articles) + '<meta name="generator"')
    write(f"p/{s}.html", page)
TREES = {}
def first(s, T):
    """what the page of a proof says when it opens, as tell() in climb.js writes it: nothing moves when the proof arrives"""
    D = json.loads(T["text"]); A, H = D["all"], D["heads"]; many = len(H) > 1; p = A[H[0]]; up = len(H) if many else len(p["u"]); down = 0 if many else sum(H[0] in q["u"] for q in A); n = sum(q["k"] == "theorem" for q in A)
    name = "The result" if many else re.sub(r"(?<=[._])(?=.)", "<wbr>", esc(p["n"].split(".")[-1]))
    if many:
        where = f'<a href="{GH}tree/main/problems/{s}/lean">On GitHub</a>'
    else:
        # trees.heads selects the result's own files; dependencies do not
        # become its headline, so the initial file is relative to this problem.
        path = D["files"][p["f"]]; file = path.removeprefix(f"problems/{s}/lean/")
        where = f'<a href="{GH}blob/main/{esc(path)}#L{p["l"]}" title="{esc(file)}, line {p["l"]}"><span class="source-file" translate="no">{esc(file)}</span><span class="source-line">, line {p["l"]}</span></a>'
    raw = [A[i].get("a") for i in H]
    ax = sorted({a for row in raw for a in row}) if all(row is not None for row in raw) else None
    exact = "Axioms not audited for this piece" if ax is None else "Audited axioms: " + ", ".join(ax) if ax else "No axioms (audited)"
    subject = ("Headline audit incomplete" if ax is None else "Union of audited headlines") if many else p["n"]
    detail = "Some headlines have no report; the union is unknown." if many and ax is None else exact
    dot = {"Proved": "leaf", "Refuted": "red", "Partial": "leaf"}[meta[s]["outcome"]]
    d = meta[s]
    tag_cls = "partial" if d["scope"] != "lean" or d["outcome"] == "Partial" else d["outcome"].lower()
    ax_html = esc(detail) if (ax is None or not ax) else '<span class="ax-sr">Audited axioms: </span>' + '<span class="ax-sr">, </span>'.join(f'<span class="ax-chip">{esc(a)}</span>' for a in ax)
    guide = f'''<details class="reader-guide"><summary>Guide<svg viewBox="0 0 12 12" aria-hidden="true"><path d="M2 4l4 4 4-4"/></svg></summary>
<div class="guide-body" tabindex="0" role="region" aria-label="Reader guide">
<div class="guide-head"><p class="tag {tag_cls}">{esc(d["level"])}</p><a id="axiom-evidence" href="../axioms.txt" title="{esc(exact)}">Audit report</a></div>
<div class="guide-sec"><h3>Axioms</h3><p id="audit-subject"{"" if many else ' translate="no"'}>{esc(subject)}</p><p id="audit-set">{ax_html}</p></div>
<div class="guide-sec"><h3>Graph</h3><ul class="guide-legend"><li><i class="{dot}"></i>Result</li><li><i class="sun"></i>Used more than once</li><li><i class="blue"></i>Used once</li><li><i class="ink"></i>Hangs from Mathlib</li><li><i class="def"></i>Definition</li><li><i class="beam"></i>Mathlib &amp; axioms</li></ul></div>
<div class="guide-sec guide-foot"><h3>Shortcuts</h3><dl class="guide-keys">
<div><dt>Reader</dt><dd><span><kbd>/</kbd> Find</span><span><kbd>?</kbd> Guide</span><span><kbd>←</kbd> <kbd>→</kbd> Step</span></dd></div>
<div id="graph-keys"><dt>Graph</dt><dd><span><kbd>↑</kbd> Uses</span><span><kbd>↓</kbd> Parent</span><span><kbd>←</kbd> <kbd>→</kbd> Sibling</span><span><kbd>Home</kbd> Result</span></dd></div>
<div><dt>Lists</dt><dd><span><kbd>↑</kbd> <kbd>↓</kbd> Move</span><span><kbd>Enter</kbd> Open</span></dd></div>
<div><dt>Panels</dt><dd><span><kbd>Esc</kbd> Close</span></dd></div>
</dl></div></div></details>'''
    off = " disabled"
    tray = "".join(f'<button type="button" aria-pressed="{"true" if k == many else "false"}"{off if no else ""}>{x}</button>' for k, (x, no) in enumerate([("Its file", many), (f"Hangs from {up or 'Mathlib'}", not up), (f"Holds {down}", not down)]))
    return f'<h2{"" if many else ' translate="no"'}>{name}</h2>', where, guide, tray, off if n + many == 1 else ""
def proof(s):
    """the page that shows what a proof in Lean hangs from. Reading the code takes a while, so what was read stays until the code changes"""
    d = meta[s]; T = READ[s]
    if not T: return
    TREES[s] = T; OUT[f"assets/t/{s}.json"] = T["text"]; n, files = T["n"], T["files"]; told = f"{n} theorems in {files} files" if files > 1 else f"{n} theorems" if n > 1 else "One theorem"
    for f in json.loads(T["text"])["files"]: OUT["assets/t/" + trees.leaf(f)] = (ROOT / f).read_text()      # the files that the page shows beside the mobile
    dot = {"Proved": "leaf", "Refuted": "red", "Partial": "leaf"}[d["outcome"]]
    # one screen that does not scroll: no foot, and the bar at the top takes its own place
    title, where, guide, tray, last = first(s, T)
    page = head(esc("Lean development: " + d["title"].replace("$", "").replace("_", "")) + " · Loose Ends", esc(f"{d['level']}. {d['q']} {told}; dependencies read from Lean code. See the problem page for exact verification scope."), "../", extra=("proof", "tree", "layers", "climb"), base=FLAT).replace('<html lang="en">', '<html lang="en" class="app">').replace('class="nav"', f'class="nav solid" {tint(d)}')
    write(f"p/{s}-proof.html", page + f"""<main id="main" {tint(d)}><div class="climb" id="proof" data-tree="../assets/t/{s}.json" data-at="{GH}blob/main/" data-code="{GH}tree/main/problems/{s}/lean" data-colour="{dot}"{" data-loose" if d["outcome"] == "Partial" else ""}>
<section id="piece" aria-label="The Lean code"><div class="piece-head"><div class="about" aria-live="polite">{title}</div></div>
<div class="piece-bar"><div class="tray" role="group" aria-label="What to read">{tray}<button type="button" aria-pressed="false" aria-keyshortcuts="/" title="Press / to find a piece">Find</button></div><p class="place">{where}</p><div class="of"><h1><a href="{s}.html" title="{esc(d["q"])}">Problem</a></h1>{guide}</div></div><div class="pane" tabindex="0" role="region" aria-label="What is read"></div></section>
<div class="sight"><canvas id="whole" tabindex="0" role="application" aria-label="Whole dependency graph" aria-describedby="graph-keys" aria-keyshortcuts="ArrowUp ArrowDown ArrowLeft ArrowRight Home"></canvas><canvas id="mobile" tabindex="0" role="application" aria-label="Proof dependencies, piece by piece" aria-describedby="graph-keys" aria-keyshortcuts="ArrowUp ArrowDown ArrowLeft ArrowRight Home" hidden></canvas></div>
<div class="hold"><div class="tray" role="group" aria-label="How much of the proof"><button type="button" aria-pressed="true">Whole proof</button><button type="button" aria-pressed="false">Piece by piece</button></div>
<div class="steer" role="group" aria-label="Step through proof"><button class="btn line" type="button" id="home" disabled><i class="{dot}"></i>Result</button><button class="btn line" type="button" id="back" disabled>Back</button><button class="btn line" type="button" id="next"{last}>Next</button></div></div>
</div></main>
</body></html>
""")
READ = trees.all_kept(order)
for s in order:
    try: proof(s); problem(s)
    except Exception as x: errors.append(f"problems/{s}: {type(x).__name__}: {x}")
HELD = sorted(data.held([])); WAIT = [*data.waiting(), *HELD]; LINES = data.results([])[0] if WAIT else {}
for s in WAIT:      # no page yet, but its README must be one that can be read: better to know now than on the day it comes in
    d = data.readme(s, errors); base = f"problems/{s}"
    try: [f(d[k], base) for f, K in ((inline, ("title", "status", "author", "source")), (md, ("st", "prior", "ver"))) for k in K]; [inline(LINES[s][k], ".") for k in ("result", "check") if s in LINES]
    except Exception as x: errors.append(f"{base}: {type(x).__name__}: {x}")
if errors: stop(list(dict.fromkeys(errors)))

n = len(meta); count = lambda k, v: sum(d[k] == v for d in meta.values())
X = '<svg viewBox="0 0 20 20"><path d="M4 4l12 12M16 4 4 16"/></svg>'
# ---- what the search of the catalogue reads: every README as plain text. The page asks for it when somebody goes to the search ----
SAYS = {"Proved": "Proved, solved, true", "Refuted": "Refuted, disproved, false, counterexample", "Partial": "Partial, partly settled, open"}
def plain(t, base):
    """simple formulas stay; one that would read wrong without its layout becomes three dots"""
    rendered = re.sub(r'<div class="code-tools">.*?</div>', "", md(t, base), flags=re.S)
    h = re.sub(r"<math.*?</math>", lambda m: "…" if re.search(r"<m(sup|sub|subsup|frac|sqrt|root|under|over|underover|table)\b", m[0]) else re.sub(r"<[^>]+>", "", m[0]), rendered, flags=re.S)
    h = html.unescape(re.sub(r"<[^>]+>", "", re.sub(r"</(p|li|h3|td|th|pre|tr)>|<br>", " ", h))); h = re.sub(r"[\u2061-\u2064\u200b]", "", h); return re.sub(r"\s+", " ", re.sub(r"…(\s*…)+", "…", h)).strip()
def texts(d):
    s = d["slug"]; base = f"problems/{s}"; raw = (ROOT / base / "README.md").read_text(); body = lambda t: plain(re.sub(r"^!\[.*$", "", t, flags=re.M), base)
    refs = [m[1] for m in re.finditer(r"arxiv\.org/(?:abs|pdf)/(\d{4}\.\d{4,5}|[a-z-]+/\d{7})", raw)] + [m[1] for m in re.finditer(r"doi\.org/(10\.[^\s>\])]+)", raw)]
    return {k: v for k, v in dict(q=d["q"], title=plain(d["title"], base), who=d["who"].strip("-"), author=d["by"], field=d["field"], year=f'{d["year"]}, {d["year"] // 10 * 10}s' if d["year"] else "", ref=", ".join(dict.fromkeys(refs)), id=" ".join(x.lstrip("0") or x for x in s.split("_")), outcome=SAYS[d["outcome"]] + (", experience, interactive, play" if s in PLAY else ""), answer=plain(d["short"], "."), result=plain(d.get("result", ""), "."), source=body(d["source"] + "\n\n" + d["status"]), level=d["level"], st=body(d["st"]), prior=body(d["prior"]), ver=body(d["ver"])).items() if v}
OUT["assets/texts.json"] = json.dumps({s: texts(meta[s]) for s in order}, ensure_ascii=False, separators=(",", ":"))

# the dots above the list, in as many rows as keep them readable: a wide drawing on a screen, a squarer one on a phone
grid = lambda k, rows: f"--r{k}:{rows};--c{k}:{math.ceil(n / rows)}"; beads = grid(1, max(3, round(math.sqrt(n / 9.8)))) + ";" + grid(2, max(3, math.ceil(n / 38)))
own = " Each one has its own object, built from its mathematics." if all(d["obj"] != data.COMMON for d in meta.values()) else ""      # it is said only when it is true
page = head("Problems · Loose Ends", f"{n} open problems and what happened to them, with papers and Lean proofs.", extra=("find", "catalogue"), p=True, base=FLAT) + f"""<main id="main">
<section class="wrap intro"><h1>{n} loose ends</h1><p>Questions that mathematicians left open, and what became of them: {count("outcome", "Proved")} proved, {count("outcome", "Refuted")} refuted, {count("outcome", "Partial")} settled in part.{own}</p>
<div class="beads" style="{beads}"><canvas id="beads" aria-hidden="true"></canvas></div></section>
<section id="all" aria-label="All problems" data-texts="assets/texts.json"><div class="bar wrap"><div class="find"><svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="10" cy="10" r="7"/><path d="M15.4 15.4 22 22"/></svg><input id="q" type="search" aria-label="Search problems" placeholder="Name, word or year" autocomplete="off" spellcheck="false"><button type="button" id="wipe" aria-label="Clear the search">{X}</button></div>
<div class="tools"><div class="tray" id="outcome" role="group" aria-label="Outcome"><button type="button" data-v="" aria-pressed="true">All</button>{"".join(f'<button type="button" data-v="{v}" aria-pressed="false"><span class="mark {v.lower()}"></span>{v}</button>' for v in ("Proved", "Refuted", "Partial"))}</div><button type="button" class="tog" id="more" aria-expanded="false" aria-controls="drops"><span>Filters</span><span class="n" translate="no" aria-hidden="true"></span><svg viewBox="0 0 12 12" aria-hidden="true"><path d="M2 4l4 4 4-4"/></svg></button><div id="drops"><button type="button" class="tog" id="play" aria-pressed="false">With an experience</button>{"".join(f'<div class="drop {k}"><button type="button" aria-expanded="false" aria-haspopup="menu"><span>{t}</span><span class="n" translate="no" aria-hidden="true"></span><svg viewBox="0 0 12 12" aria-hidden="true"><path d="M2 4l4 4 4-4"/></svg></button></div>' for k, t in (("field", "Field"), ("decade", "Period"), ("who", "Posed by"), ("level", "Proof"), ("author", "Result by"), ("origin", "Origin")))}</div>{"".join(f'<div class="drop {k}"><button type="button" aria-expanded="false" aria-haspopup="menu"><span>{t}</span><span class="n" translate="no" aria-hidden="true"></span><svg viewBox="0 0 12 12" aria-hidden="true"><path d="M2 4l4 4 4-4"/></svg></button></div>' for k, t in (("right", "Oldest first"),))}</div>
<div class="state"><span id="count" role="status">{n} problems</span><button type="button" id="reset" hidden>Clear all</button></div></div>
<div class="results wrap" id="results"><div class="cards" id="cards">{"".join(card(meta[s]) for s in order)}</div><div id="none" hidden><p>No problem matches all of this.</p><button class="btn line" type="button" id="reset2">Clear all</button></div></div></section></main>
""" + FOOT + "</body></html>\n"
write("problems.html", page)
def names(who): L = [x.strip() for x in who.split(";")[0].split(",")]; return " and ".join([", ".join(L[:-1]), L[-1]] if L[1:] else L)
def tag(e, long=False):
    """what an experience is about. The names, the year and the outcome are those of its problem"""
    d = meta[e["problem"]]; return f'{e["kind"]} by {esc(names(d["who"]))}, {d["year"]}. {d["outcome"]}' if long else f'{e["kind"]} from {d["year"]}. {d["outcome"]}'
kind = lambda e: meta[e["problem"]]["outcome"].lower(); libs = lambda *L: [x for x in data.LIBS if any(x in y for y in L)]
def room(e):
    """the link to an experience at the end of another"""
    return f'<a class="room link" href="{e["page"]}.html" style="--t:var(--{e["tint"]})"><canvas class="paper disc" data-room="{e["room"]}" aria-hidden="true"></canvas><div class="wrap txt"><div><p class="tag {kind(e)}">{tag(e)}</p><h2>{esc(e["name"])}</h2><p>{esc(e["text"])}</p></div><span class="btn line">Start</span></div></a>'
def random_button():
    return f'<a class="btn line random" href="{ROOMS[0]["page"]}.html" data-rooms="{esc(" ".join(e["page"] for e in ROOMS))}">Random experience</a>' if ROOMS else ""
write("experiences.html", head("Experiences · Loose Ends", "Problems you can touch: play with them, and see why the answer is what it is.", extra=(*libs(*(e["room_needs"] for e in ROOMS)), "rooms"), e=True, base=FLAT) + '<main id="main"><h1 class="sr">Experiences</h1>' + "".join(f'<section class="room" style="--t:var(--{e["tint"]});{"margin-top:-80px" if not i else ""}">{f"<div class=\"exp-top\">{random_button()}</div>" if not i else ""}<canvas class="paper disc" data-room="{e["room"]}" role="img" aria-label="{esc(e["name"])}"></canvas><div class="wrap txt"><div><p class="tag {kind(e)}">{tag(e)}</p><h2>{esc(e["name"])}</h2><p>{esc(e["text"])}</p></div><div class="row"><a class="btn line" href="{e["page"]}.html">Start</a></div></div></section>' for i, e in enumerate(ROOMS)) + "</main>\n" + FOOT + "</body></html>\n")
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
def lean(at, path, name):
    """a link to a theorem. Its line is looked up in the file, so it is right after any change to the proof"""
    f = ROOT / path; L = [i for i, l in enumerate(f.read_text().splitlines(), 1) if re.match(rf"(?:\w+ )*(?:theorem|lemma) {re.escape(name)}\b", l)] if f.exists() else []
    if len(L) != 1: errors.append(f"{at}: {path} states {name} {len(L)} times"); return name
    return f'<a href="{GH}blob/main/{path}#L{L[0]}">{name}</a>'
TICK = '<svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="10.5"/><path d="M7 12.6l3.4 3.4 6.8-7.6"/></svg>'
def page_of(i, e):
    at = f"src/{e['page']}.html"; after = ROOMS[(i + 1) % len(ROOMS)]; t = (HERE / at).read_text(); t = re.sub(r"\$\$([^$]+)\$\$", lambda m: mathml(m[1], True), t); t = re.sub(r"\$([^$]+)\$([.,;:)]?)", lambda m: f'<span class="nb">{mathml(m[1])}{m[2]}</span>' if m[2] else mathml(m[1]), t)
    FILL = {"pair": lambda *v: pair(*map(int, v)), "divs": lambda k, c: divs(int(k), c), "lean": lambda p, x: lean(at, p, x), "tag": lambda: f'<p class="tag {kind(e)}"><a href="p/{e["problem"]}.html">{tag(e, True)}</a></p>', "next": lambda: room(after),
            "part": lambda n, *name: f'<p class="part"><span role="img" aria-label="Part {int(n)} of 5">' + "".join('<i class="on"></i>' if k < int(n) else "<i></i>" for k in range(5)) + f'</span>{" ".join(name)}</p>',
            "step": lambda n, m, *name: f'<p class="part"><span role="img" aria-label="Step {int(n)} of {int(m)}" style="grid-template-columns:repeat({int(m)},16px)">' + "".join('<i class="on"></i>' if k < int(n) else "<i></i>" for k in range(int(m))) + f'</span>{" ".join(name)}</p>',
            "task": lambda *text: f'<p class="task">{TICK}<span>{" ".join(text)}</span></p>'}
    def fill(m):
        k, *v = m[1].split()
        try: return FILL[k](*v)
        except (KeyError, TypeError, ValueError): errors.append(f"{at}: {m[0]} is not understood"); return ""
    t = re.sub(r"\{\{([^{}]*)\}\}", fill, t)
    write(e["page"] + ".html", head(esc(e["title"]), esc(e["desc"]), extra=(*libs(e["needs"], after["room_needs"]), e["script"], "rooms"), e=True, base=FLAT).replace('class="nav"', 'class="nav over"') + t + "</main>\n" + FOOT + "</body></html>\n")
for i, e in enumerate(ROOMS): page_of(i, e)
FRONT_CURATED = (
    "steinerberger_sphere_sequence", "haar_induced_cycles", "zelinsky_primitive_density",
    "erdos_0835", "bras_amoros_even_gap_growth", "tao_asymmetric_bsg",
    "balanced_beta_designs", "boskovic_keszegh_oriented_saturation", "demirov_trifonov_gd_sets",
    "nathanson_product_intersections", "lamaison_sun_zhou_tight_cycles", "txgraffiti_0003",
    "augmented_happy_functions", "ivan_jaffe_fork_isolate", "oriented_prime_near_uniform_saturation",
    "kimberling_moses_complementary", "erdos_0727", "prime_tournament_blowup_saturation",
)
def front_objects():
    """Curate cohesive floating 3D sculptural objects (spheres, tori, rings, polyhedra) for the landing stage."""
    picks = [s for s in FRONT_CURATED if s in meta and meta[s]["obj"] != data.COMMON]
    if not picks:
        seen = set()
        for s in order:
            d = meta[s]
            if d["obj"] == data.COMMON or d["obj"] in seen: continue
            seen.add(d["obj"]); picks.append(s)
            if len(picks) >= 18: break
    return json.dumps([
        dict(s=s, light=f"assets/o/{meta[s]['obj']}-light.avif", dark=f"assets/o/{meta[s]['obj']}-dark.avif",
             q=meta[s]["q"], y=meta[s]["year"] or "", f=meta[s]["field"], t=FIELDS[meta[s]["field"]],
             k=meta[s]["outcome"].lower(), l=meta[s]["outcome"])
        for s in picks
    ], ensure_ascii=False, separators=(",", ":"))
# The front door opens with a live interactive constellation of catalogue objects, and live counts from the same model.
landing = (HERE / "src/index.html").read_text()
# what became of the problems: each count leads to its part of the list
fates = "".join(
    f'<a href="problems.html?outcome={k}"><span class="mark {k.lower()}" aria-hidden="true"></span><span><span class="num">{count("outcome", k)}</span> {word}</span></a>'
    for k, word in (("Proved", "proved"), ("Refuted", "refuted"), ("Partial", "partial")) if count("outcome", k)
)
landing = (landing.replace("{{fates}}", fates).replace("{{problems}}", str(n)).replace("{{lean}}", str(count("level", "Headline in Lean")))
           .replace("{{experiences}}", str(len(ROOMS))).replace("{{object}}", pic(data.COMMON))
           .replace("{{random}}", random_button()).replace("{{front}}", esc(front_objects())))
write("index.html", head("Loose Ends", "Open problems in mathematics, and what became of them. Explore interactive mathematics, proofs and verification.", extra=("front",), base=FLAT).replace('class="nav"', 'class="nav over"') + landing + FOOT + "</body></html>\n")

# GitHub shows this page for every address that does not exist, at any depth: its links start at the root
write("404.html", head("404 · Page not found · Loose Ends", "This page does not exist.", BASE, extra=("lost",), base=FLAT).replace('class="nav"', 'class="nav over"') + f"""<main id="main">
<section class="opening lost" id="lost">
  <canvas id="field" aria-hidden="true"></canvas>
  <div class="wrap opening-stage">
    <div class="opening-core lost-core">
      <div class="lost-knot"><div class="obj fixed" role="img" aria-label="A red thread with two loose ends." style="{G[data.COMMON]["place"]}">{hero(data.COMMON).replace("../", BASE)}</div></div>
      <p class="lost-code"><span class="mark refuted" aria-hidden="true"></span><span class="num">404</span> · Page not found</p>
      <h1>This thread <br>leads nowhere</h1>
      <p class="lost-path" id="lost-path">The address does not match any page.</p>
      <div class="row"><a class="btn line" href="{BASE}problems.html">Problems</a><a class="btn line" href="{BASE}experiences.html">Experiences</a><a class="btn line" href="{BASE}index.html">Home</a></div>
    </div>
  </div>
</section>
</main>
""" + FOOT + "</body></html>\n")
OUT["sitemap.xml"] = '<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n' + "".join(f"<url><loc>{x}</loc></url>\n" for x in PUBLIC) + "</urlset>\n"

if errors: stop(list(dict.fromkeys(errors)))
changed = sum(data.write(HERE / k, t) for k, t in OUT.items())
if "feed.xml" not in OUT: (HERE / "feed.xml").unlink(missing_ok=True)
for f in [*HERE.glob("*.html"), *(HERE / "p").glob("*.html")]:      # only pages that this program wrote
    if str(f.relative_to(HERE)) not in OUT and '<meta name="generator" content="site/build.py">' in f.read_text(): f.unlink(); print("gone:", f.relative_to(HERE))
for f in (HERE / "assets/t").glob("*.txt"):      # code that no page shows any more
    if "assets/t/" + f.name not in OUT: f.unlink()
for f in (HERE / "assets/models").glob("*.js"):
    if f"assets/models/{f.name}" not in OUT: f.unlink()
if new := [s for s in WAIT if s not in HELD]: print(len(new), "not in the site yet:", *new, "(python3 site/add.py brings them in)")
if HELD: print(len(HELD), "kept off the site by held.txt:", *HELD)
print(f"{n} problems:", {k: count("outcome", k) for k in ("Proved", "Refuted", "Partial")}, {k: count("level", k) for k in data.SCOPES.values()}, "with a named author:", sum(bool(d["by"]) for d in meta.values()), "files changed:", changed)
