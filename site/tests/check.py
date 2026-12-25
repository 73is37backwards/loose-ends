"""python3 site/tests/check.py : checks links, ids, formulas, objects and unused files of the built pages."""
import re, sys
from collections import Counter
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urlparse

SITE = Path(__file__).resolve().parent.parent
REPO = SITE.parent
GH = re.compile(r'https://github\.com/73is37backwards/loose-ends/(?:blob|tree)/main/([^#?]*)')
VOID = set('area base br col embed hr img input link meta source track wbr'.split())

class Page(HTMLParser):
    def __init__(s, f):
        super().__init__(); s.f, s.ids, s.links, s.stack, s.bad, s.noalt, s.text = f, Counter(), [], [], [], 0, []
        s.feed(f.read_text()); s.close()
        if s.stack: s.bad.append(f'unclosed {s.stack}')
    def handle_starttag(s, t, a):
        a = dict(a)
        if 'id' in a: s.ids[a['id']] += 1
        for k in ('href', 'src'):
            if a.get(k): s.links.append(a[k])
        if t == 'img' and 'alt' not in a: s.noalt += 1
        if t not in VOID: s.stack.append(t)
    def handle_startendtag(s, t, a): s.handle_starttag(t, a); s.stack and t not in VOID and s.stack.pop()
    def handle_endtag(s, t):
        if s.stack and s.stack[-1] == t: s.stack.pop()
        else: s.bad.append(f'</{t}> inside {s.stack[-3:]}')
    def handle_data(s, d):
        if not {'script', 'style', 'code'} & set(s.stack): s.text.append(d)

errors, count = [], Counter()
files = [*SITE.glob('*.html'), *(SITE / 'p').glob('*.html')]
pages = {f.resolve(): Page(f) for f in files}
for f, p in pages.items():
    say = lambda m: errors.append(f'{f.relative_to(SITE)}: {m}')
    for b in p.bad: say(b)
    for i, n in p.ids.items():
        if n > 1: say(f'id {i} used {n} times')
    if p.noalt: say(f'{p.noalt} images without alt')
    text = ' '.join(p.text)
    for m in re.findall(r'\\[a-zA-Z]+|\$[^$\s]', text): say(f'raw TeX {m!r}')
    for l in p.links:
        g = GH.match(l)
        if g:
            count['repository'] += 1
            if not (REPO / unquote(g[1])).exists(): say(f'not in the repository: {g[1]}')
        elif urlparse(l).scheme: count['external, not tested'] += 1
        else:
            u = urlparse(l); t = (f.parent / unquote(u.path)).resolve() if u.path else f
            count['internal'] += 1
            if not t.exists(): say(f'missing {l}')
            elif u.fragment and t in pages and u.fragment not in pages[t].ids: say(f'missing anchor {l}')
used = {(f.parent / unquote(urlparse(l).path)).resolve() for f, p in pages.items() for l in p.links if not urlparse(l).scheme}
used |= {(SITE / 'assets' / m).resolve() for m in re.findall(r'url\(([^)"]+)\)', (SITE / 'assets/site.css').read_text())}
used |= {SITE / 'assets' / m for m in ('texts.json', 'solid.js', 'objects.js', 'o/loose_end-light.avif', 'o/loose_end-dark.avif', 'o/loose_end-light-big.avif', 'o/loose_end-dark-big.avif')}      # loaded by shell.js, and kept for new problems
for f in (SITE / 'assets').rglob('*'):
    if f.is_file() and f.suffix != '.txt' and f.name[0] != '.' and f.resolve() not in used: errors.append(f'no page uses {f.relative_to(SITE)}')
objects = re.findall(r"^  def\('(\w+)'", (SITE / 'assets/objects.js').read_text(), re.M)
slugs = {d.name for d in (REPO / 'problems').iterdir() if (d / 'README.md').exists()}
for p in objects:
    for t in ('light', 'dark', 'light-big', 'dark-big'):
        if not (SITE / f'assets/o/{p}-{t}.avif').exists(): errors.append(f'no picture: {p}-{t}')
for f in files:
    s = f.read_text(); body = s.find('<script src=')      # index.html only sends the visitor to an experience
    if f.name != 'index.html' and ('defer' in s or body < s.index('</footer>')): errors.append(f'scripts must go last, without defer: {f.name}')
if len(set(objects)) != len(objects) or set(objects) - slugs - {'loose_end'}: errors.append(f'objects without a problem: {set(objects) - slugs - {"loose_end"}}')
if slugs - set(objects): print('note: with the common object, waiting for one of their own:', *sorted(slugs - set(objects)))
drafts = sorted(set(re.findall(r'^# draft.*\n(\w+)', (SITE / 'problems.txt').read_text() + '\n' + (SITE / 'answers.txt').read_text(), re.M)))
if drafts: print('note: still a draft in problems.txt or answers.txt:', *drafts)
if {f.stem for f in files if f.parent.name == 'p'} != slugs: errors.append('pages and problems differ')
print(len(files), 'pages,', len(objects), 'objects, links:', dict(count))
print(*errors[:40], sep='\n'); print(f'{len(errors)} problems found' if errors else 'all checks passed'); sys.exit(bool(errors))
