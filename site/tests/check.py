"""python3 site/tests/check.py : checks the data, and the links, ids, formulas, scripts, pictures and weight of the built pages."""
import argparse, gzip, json, re, subprocess, sys
from collections import Counter
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urlparse

SITE = Path(__file__).resolve().parent.parent; REPO = SITE.parent; sys.path.insert(0, str(SITE))
import data, trees, pipeline, font_coverage
parser = argparse.ArgumentParser()
parser.add_argument("--archive-repo", type=Path, default=REPO, help="real source Git checkout for synthetic site fixtures")
args = parser.parse_args()
GH = re.compile(r'https://github\.com/73is37backwards/loose-ends/(?:blob|tree)/main/([^#?]*)(?:#L(\d+))?')
VOID = set('area base br col embed hr img input link meta source track wbr'.split())

class Page(HTMLParser):
    def __init__(s, f):
        super().__init__(); s.f, s.ids, s.links, s.stack, s.bad, s.noalt, s.text, s.h1, s.mute, s.refs = f, Counter(), [], [], [], 0, [], 0, [], []
        s.prose = set()
        s.feed(f.read_text()); s.close()
        if s.stack: s.bad.append(f'unclosed {s.stack}')
    def handle_starttag(s, t, a):
        a = dict(a); s.h1 += t == 'h1'
        if 'id' in a: s.ids[a['id']] += 1
        for k in ('href', 'src'):
            if k in a: s.links.append(a[k] or '')
        for k in ('aria-controls', 'aria-describedby', 'aria-labelledby', 'for'):
            if k in a: s.refs.append(a[k])
        if t == 'img' and 'alt' not in a: s.noalt += 1
        if t == 'a' and 'href' not in a: s.bad.append('a link that leads nowhere')
        if t == 'canvas' and not a.get('aria-label') and a.get('aria-hidden') != 'true': s.bad.append(f'a drawing without a description: {a}')
        if t not in VOID: s.stack.append(t)
    def handle_startendtag(s, t, a): s.handle_starttag(t, a); s.stack and t not in VOID and s.stack.pop()
    def handle_endtag(s, t):
        if s.stack and s.stack[-1] == t: s.stack.pop()
        else: s.bad.append(f'</{t}> inside {s.stack[-3:]}')
    def handle_data(s, d):
        if not {'script', 'style', 'code'} & set(s.stack):
            s.text.append(d)
            if not {'math', 'pre'} & set(s.stack):
                s.prose.update(d)

errors, count = [], Counter(); ROOT = urlparse(data.HOME).path
def place(f, l):
    """the file behind an address of the page f. The page for wrong addresses starts them at the root"""
    x = unquote(urlparse(l).path); return (SITE / x[len(ROOT):] if x.startswith(ROOT) else f.parent / x).resolve()
try: meta, G, ROOMS = data.load()
except data.Bad as b: print(*b.errors, sep='\n'); print(f'{len(b.errors)} problems found'); sys.exit(1)
files = [*SITE.glob('*.html'), *(SITE / 'p').glob('*.html')]
pages = {f.resolve(): Page(f) for f in files}
font_errors, new_fallback = font_coverage.check(SITE, set().union(*(p.prose for p in pages.values())))
errors.extend(font_errors)
if new_fallback:
    print("New system-font fallback in rendered prose:", font_coverage.describe(new_fallback))
errors.extend(pipeline.archive_errors(((f.relative_to(SITE), url) for f, p in pages.items() for url in p.links), args.archive_repo))
for f, p in pages.items():
    say = lambda m: errors.append(f'{f.relative_to(SITE)}: {m}')
    for b in p.bad: say(b)
    for i, n in p.ids.items():
        if n > 1: say(f'id {i} used {n} times')
    for i in p.refs:
        if i not in p.ids: say(f'nothing has the id {i}')
    if p.noalt: say(f'{p.noalt} images without alt')
    if p.h1 != 1: say(f'{p.h1} main titles')
    text = ' '.join(p.text)
    for m in re.finditer(r'<m(?:frac|sup|sub|sqrt)>(?:<m[in][^>]*>[^<]*</m[in]>)?<mo[^>]*>[],;()=[{}|]</mo></m', f.read_text()): say(f'a formula that swallowed a sign: {m[0]}')
    for m in re.findall(r'\\[a-zA-Z]+|\$[^$\s]|\*\*\w|\{\{|\bundefined\b|\bNaN\b', text): say(f'raw code {m!r}')
    for l in p.links:
        g = GH.match(l)
        if g:
            count['repository'] += 1; t = REPO / unquote(g[1])
            if not t.exists(): say(f'not in the repository: {g[1]}')
            elif g[2]:
                lines = t.read_text().splitlines() if t.is_file() else []
                if not 1 <= int(g[2]) <= len(lines) or not re.search(r'\b(theorem|lemma)\b', lines[int(g[2]) - 1]): say(f'no theorem on that line: {l}')
        elif pipeline.ARCHIVE.fullmatch(urlparse(l).path) and urlparse(l).netloc.lower() == 'github.com' and urlparse(l).scheme == 'https': count['historical repository'] += 1
        elif l.startswith(data.HOME): count['public'] += 1; (SITE / (l[len(data.HOME):] or 'index.html')).is_file() or say(f'missing {l!r}')
        elif urlparse(l).scheme: count['external, not tested'] += 1
        else:
            u = urlparse(l); t = place(f, l) if u.path else f
            count['internal'] += 1
            if not l or l == '#' or not t.is_file(): say(f'missing {l!r}')
            elif u.fragment and t in pages and u.fragment not in pages[t].ids: say(f'missing anchor {l}')

# files that nobody asks for. Those that git ignores do not go out
used = {place(f, l) for f, p in pages.items() for l in p.links if not urlparse(l).scheme}
used |= {place(f, l.split('?')[0]) for f in pages for l in re.findall(r'(?:data-tree|srcset)="([^"]+)"', f.read_text())}
used |= {place(f, u.split('?')[0]) for f in pages for v in re.findall(r'data-(?:code|gl|gpu)="([^"]+)"', f.read_text()) for u in v.split()}
used |= {(SITE / 'assets' / m).resolve() for m in re.findall(r'url\(([^)"]+)\)', (SITE / 'assets/site.css').read_text())}
used |= {SITE / 'assets' / m for m in ('texts.json', 'solid.js', 'objects.js', *(f'o/{data.COMMON}-{t}.avif' for t in ('light', 'dark', 'light-big', 'dark-big')))}      # loaded by a script, and kept for new problems
kept = set(subprocess.run(['git', 'ls-files', '-co', '--exclude-standard', 'assets'], cwd=SITE, capture_output=True, text=True).stdout.split('\n')) - {''}
for f in (SITE / 'assets').rglob('*'):
    n = str(f.relative_to(SITE))
    if f.is_file() and f.suffix != '.txt' and f.name[0] != '.' and f.resolve() not in used and (n in kept or not kept) and f.stem != data.COMMON: errors.append(f'no page uses {n}')      # the common object waits for a problem without a proof in Lean
objects = list(G); slugs = set(meta)
for p in objects:
    for t in ('light', 'dark', 'light-big', 'dark-big'):
        if not (SITE / f'assets/o/{p}-{t}.avif').exists(): errors.append(f'no picture: {p}-{t}')
proofs = {f.stem.removesuffix('-proof') for f in files if f.stem.endswith('-proof')}
if {f.stem for f in files if f.parent.name == 'p' and not f.stem.endswith('-proof')} != slugs or proofs - slugs: errors.append('pages and problems differ')
for s in sorted(slugs):      # rule: threads. What a page draws is a proof that ends: everything hangs from Mathlib, nothing from itself, and every name leads to where it says
    f = SITE / f'assets/t/{s}.json'; to = f'href="{s}-proof.html"' in (SITE / f'p/{s}.html').read_text()
    if to != (s in proofs) or s in proofs and not f.exists(): errors.append(f'{s}: the problem and the page of its proof do not lead to each other'); continue
    if s not in proofs: continue
    T = json.loads(f.read_text()); D = T['all']; say = lambda m: errors.append(f'the proof of {s}: {m}'); done = set(); text = [(REPO / x).read_text() for x in T['files']]; code = [x.splitlines() for x in text]
    if any(not (SITE / 'assets/t' / trees.leaf(x)).exists() or (SITE / 'assets/t' / trees.leaf(x)).read_text() != y for x, y in zip(T['files'], text)): say('the text of a file is missing, or old')
    left = [i for i, d in enumerate(D) if d['k'] == 'theorem']; count['theorems drawn'] += len(left)
    while left and (now := [i for i in left if done.issuperset(D[i]['u'])]): done.update(now); left = [i for i in left if i not in done]
    if left: say(f'{D[left[0]]["n"]} hangs from itself')
    seen = set(T['heads']); todo = list(seen)
    while todo: new = set(D[todo.pop()]['u']) - seen; seen |= new; todo += new
    if seen != {i for i, d in enumerate(D) if d['k'] == 'theorem'}: say('some theorems hold nothing')
    # The initial reader guide distinguishes an unknown audit from a
    # completed audit with an empty axiom set, and displays actual axiom chips.
    headline_reports = [D[i].get("a") for i in T["heads"]]
    report = re.search(r'<p id="audit-set">(.*?)</p>', (SITE / f'p/{s}-proof.html').read_text())
    if not report:
        say("missing initial axiom report")
    elif any(a is None for a in headline_reports):
        expected = "Some headlines have no report; the union is unknown." if len(T["heads"]) > 1 else "Axioms not audited for this piece"
        if report[1] != expected: say("the initial guide confuses an unknown audit with an audited result")
    elif not any(headline_reports):
        if report[1] != "No axioms (audited)": say("the initial guide does not show the audited empty axiom set")
    else:
        expected = sorted({a for row in headline_reports for a in row})
        if re.findall(r'<span class="ax-chip">([^<]+)</span>', report[1]) != expected:
            say("the initial guide omits or adds axioms")
    for d in D:
        if d.get('a') != (None if d.get('private') else trees.AXIOMS.get(d['n'])): say(f"incorrect axiom evidence for {d['n']}")
        if d['n'].split('.')[-1] not in ' '.join(code[d['f']][d['l'] - 1:d['l'] + 3]): say(f'{d["n"]} is not on line {d["l"]} of its file')
        if text[d['f']][d['o']:d['o'] + len(d['c'])] != d['c']: say(f'{d["n"]} is not where it says in its file')
        for x, n, i in d['x']:
            if not D[i]['n'].split('.')[-1] == d['c'][x:x + n].split('.')[-1]: say(f'in {d["n"]}, {d["c"][x:x + n]!r} leads to {D[i]["n"]}')
if {f.stem for f in files if f.parent == SITE} != {'index', '404', 'problems', 'experiences', *(e['page'] for e in ROOMS)}: errors.append('there are pages at the top that nothing writes')

# No model scripts are requested until interaction on a suitable device.
for slug, d in meta.items():
    page = SITE / "p" / f"{slug}.html"
    if not page.exists():
        continue
    source = page.read_text()
    lazy = re.findall(r'data-code="([^"]+)"', source)
    if f'../assets/f/{slug}-light.svg' in source:      # the figure of its proof is a picture and nothing else
        if d["obj"] != data.COMMON or lazy or "model-input.js" in source: errors.append(f"{slug}: a figure with the code of an object")
        continue
    wanted = ["../assets/solid.js", "../assets/models/core.js", f'../assets/models/{d["obj"]}.js']
    if len(lazy) != 1 or [x.split("?")[0] for x in lazy[0].split()] != wanted:
        errors.append(f"{slug}: incorrect lazy model asset list")
    if any(re.search(r'(?:src|href)="' + re.escape(x) + r'\?', source) for x in wanted):
        errors.append(f"{slug}: eager model download")

for f in files:      # rule: scripts-last
    s = f.read_text(); tags = re.findall(r'<script\b[^>]*src=[^>]*>', s)
    if (not tags or any('defer' in x or 'async' in x for x in tags) or s.index(tags[0]) < s.index('</footer>' if '</footer>' in s else '</main>')): errors.append(f'{f.relative_to(SITE)}: scripts must go last, without defer')
    for x in re.findall(r'(?:src|href|data-code|data-texts|data-tree|data-gl|data-gpu)="([^"]*assets/[^"]*)"', s):
        for y in x.split():
            if not re.search(r'\?v=[0-9a-f]{6}$', y) and not y.endswith('.woff2'): errors.append(f'{f.relative_to(SITE)}: {y} has no stamp, so an old copy could be used with a new page')

# weight, as it travels. More than this is a decision, not an accident: make the thing lighter, or raise the number here
kb = lambda *F: sum(len(gzip.compress(f.read_bytes())) for f in F) / 1024; A = SITE / 'assets'; N = len(meta)
def weigh(name, is_, most):
    if is_ > most: errors.append(f'{name} weighs {is_:.1f} KB, and the limit is {most:.1f} KB')
for sheet in ('site.css', 'experiences.css'):
    weigh(sheet, kb(A / sheet), 11)
weigh('the list', kb(SITE / 'problems.html'), 4 + .3 * N); weigh('texts.json', kb(A / 'texts.json'), 4 + .75 * N);
for s in objects:
    weigh(f'3D definition for {s}', kb(A / 'models' / f'{s}.js'), 2)
    weigh(f'3D code for {s}', kb(A / 'solid.js', A / 'models/core.js', A / 'models' / f'{s}.js'), 22)
for e in ROOMS:      # a stage brings its own machine: its scripts, and with them the page and its data. What is compressed already counts as it is
    t = SITE / f'{e["page"]}.html'; s = t.read_text(); code = [SITE / m for m in re.findall(r'<script src="(assets/[\w/-]+\.js)', s)]; carried = [SITE / m for m in re.findall(r'<link rel="preload" as="fetch" href="(assets/[^"?]+)', s)]
    for engine in ('gl', 'gpu'):      # there are two engines, and a visitor only ever fetches one of them
        own = [SITE / m for m in re.findall(r'(assets/[\w/.-]+)\?', re.search(rf'data-{engine}="([^"]+)"', s)[1])]; js = code + [f for f in own if f.suffix == '.js']; data_ = carried + [f for f in own if f.suffix != '.js']
        weigh(f'the scripts of {t.name} ({engine})', kb(*js), {'gl': 92, 'gpu': 108}[engine]); weigh(f'{t.name} with its scripts and data ({engine})', kb(t, *js, *(f for f in data_ if f.suffix not in ('.gz', '.webp'))) + sum(f.stat().st_size for f in data_ if f.suffix in ('.gz', '.webp')) / 1024, 565)
for s in proofs: t = SITE / f'p/{s}-proof.html'; weigh(f'{t.name} with its scripts', kb(t, *(A / m for m in re.findall(r'<script src="../assets/([\w-]+\.js)', t.read_text()))), 40); weigh(f'the code of {s}', kb(A / f't/{s}.json'), 320)
for f in (A / 'f').glob('*.svg'): weigh(f'the figure {f.stem}', kb(f), 24)
for s in objects:
    for t, most in (('light', 48), ('dark', 48), ('light-big', 96), ('dark-big', 96)):
        f = A / f'o/{s}-{t}.avif'
        if f.exists(): weigh(f'the picture {s}-{t}', f.stat().st_size / 1024, most)

# Scope is authored explicitly; it must agree with the source files and the actual
# axiom audit's module inventory. This detects drift, not mathematical coverage.
axiom_sources = (REPO / '.github/axioms.lean').read_text()
for slug, d in meta.items():
    modules = list((REPO / 'problems' / slug / 'lean').rglob('*.lean'))
    audited = bool(re.search(r'^import problems\.' + re.escape(slug) + r'\.lean\.', axiom_sources, re.M))
    if d['scope'] == 'written' and (modules or audited):
        errors.append(f'{slug}: written scope conflicts with Lean sources or axiom imports')
    if d['scope'] != 'written' and (not modules or not audited):
        errors.append(f'{slug}: Lean scope needs Lean sources and an axiom-audit import')

# RESULTS.md has only what is new here: a problem whose status starts with "Already known" stays out of it, and every other one is in it
short = re.findall(r'\| (\S+) \| \[[^]]*\]\(problems/([a-z0-9_]+)\)', (REPO / 'RESULTS.md').read_text()); listed = Counter(s for _, s in short); every = data.results([])[0]; new = {s for s in every if not data.readme(s, [])['status'].startswith('Already known')}
for s in sorted(new - set(listed)): errors.append(f'RESULTS.md: no line for {s}. If somebody proved it before, its status must start with "Already known"')
for s in sorted(set(listed) - new): errors.append(f'RESULTS.md: {s} was already known, or has no line of its own in results.txt')
for s, n in listed.items():
    if n > 1: errors.append(f'RESULTS.md: {n} lines for {s}')
for icon, s in short:
    if s in every and icon != {'Proved': '✅', 'Refuted': '❌', 'Partial': '🟡'}[every[s]['outcome']]: errors.append(f'RESULTS.md: {s} has {icon}, and results.txt says {every[s]["outcome"]}')

for f in files:      # rule: files-line. What is filled leads on inside the site; a paper, a proof and the files are lines
    for c, to, word in re.findall(r'<a class="(btn[^"]*)" href="([^"]*)"[^>]*>([^<]*)', f.read_text()):
        if c == 'btn' and (to.startswith('http') and not to.startswith(data.HOME) or f.parent.name == 'p' and word != 'Play with it'): errors.append(f'{f.relative_to(SITE)}: the button {word!r} is filled')
for f in files:      # rule: no-scroll-hint
    if re.search(r'>[^<]*\bscroll (to|down)\b', f.read_text(), re.I): errors.append(f'{f.relative_to(SITE)}: it tells the reader to scroll')
# every rule of the contract that is marked as checked has a test that says so
tests = ''.join(f.read_text() for f in (SITE / 'tests').glob('*') if f.suffix in ('.py', '.mjs', '.js')); design = (SITE / 'DESIGN.md').read_text()
rules = re.findall(r'✓ `([a-z0-9-]+)`', design); named = {x for m in re.findall(r'\brule: ([a-z0-9-]+(?:, [a-z0-9-]+)*)', tests) for x in m.split(', ')} - {'name'}
if len(rules) != len(set(rules)) or len(rules) != design.count('✓') - 1: errors.append('DESIGN.md: every ✓ needs a name of its own after it')
for x in sorted(set(rules) - named): errors.append(f'DESIGN.md: no test says it checks the rule {x}')
for x in sorted(named - set(rules)): errors.append(f'a test checks the rule {x}, and DESIGN.md does not have it')

unread = set(data.drafts()) | {s for s in slugs if meta[s]['brief']}
for s in sorted(slugs):      # rule: not-read-yet
    page = (SITE / f'p/{s}.html').read_text().split('<nav class="wrap more"')[0]
    if ('not reviewed yet' in page) != (s in unread): errors.append(f'p/{s}.html: ' + ('nobody has read it, and it does not say so' if s in unread else 'it says that nobody has read it'))
own = sorted(slugs - set(objects))
if own: print('note: without an object of their own:', *own[:9], *(['...'] if own[9:] else []))
if brief := [s for s in sorted(slugs) if meta[s]['brief']]: print('note: shown with what the repository says of them, without a line in problems.txt:', *brief)
if data.drafts(): print('note: still a draft in problems.txt or answers.txt:', *data.drafts())
print(len(files), 'pages,', len(objects), 'objects, links:', dict(count))
print(*errors[:40], sep='\n'); len(errors) > 40 and print('and', len(errors) - 40, 'more')
print(f'{len(errors)} problems found' if errors else 'all checks passed'); sys.exit(bool(errors))
