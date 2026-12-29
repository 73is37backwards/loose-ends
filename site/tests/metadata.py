"""Check generated scientific metadata, citation scope and Markdown regressions."""
import html
import json
import re
import sys
from pathlib import Path

SITE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(SITE))
import data, metadata

D = data.load()[0]
all_papers = []
for slug, d in D.items():
    page = (SITE / 'p' / f'{slug}.html').read_text()
    desc = html.unescape(re.search(r'<meta name="description" content="([^"]*)"', page)[1])
    assert desc.startswith(d['q'] + ' '), slug
    assert '$' not in desc and '\\' not in desc, (slug, desc)
    og = html.unescape(re.search(r'<meta property="og:description" content="([^"]*)"', page)[1])
    assert og == desc or desc.endswith(og), slug
    articles = metadata.papers(data.ROOT, d)
    all_papers.extend(articles)
    structured = re.findall(r'<script type="application/ld\+json">(.*?)</script>', page)
    assert bool(structured) == bool(articles), slug
    if not articles:
        assert 'name="citation_author"' not in page and 'class="citation-entry"' not in page and 'aria-label="Copy citation"' not in page, slug
    else:
        graph = json.loads(structured[0])['@graph']
        assert len(graph) == len(articles), slug
        assert all(g['@type'] == 'ScholarlyArticle' and g['author']['name'] == d['by'] for g in graph), slug
        for article in articles:
            assert html.escape(metadata.bibtex(article)) in page, slug
            assert article['url'] in page, slug
        assert 'name="citation_pdf_url"' in page, slug
    if d['lean']:
        assert 'blob/main/lean-toolchain' in page and 'mathlib4/tree/' in page, slug
    if (data.ROOT / 'palomar' / slug / 'formalization.yaml').exists():
        assert f'tree/main/palomar/{slug}' in page, slug
        if slug in metadata.PALOMAR:
            record, version = metadata.PALOMAR[slug]
            assert f'entry?id={record}&amp;version={version}' in page, slug
        else:
            assert 'registration not confirmed' in page, slug
# No accidental invented manuscript: all five PDFs currently signed and linked.
assert len(all_papers) >= 5
assert {p['filename'] for p in metadata.papers(data.ROOT, D['erdos_0835'])} == {'paper.pdf', 'repair.pdf'}
assert 'Its area is always below (π+√(3))/6' in (SITE/'p/reduced_body_max_area.html').read_text()
assert '<blockquote><p>If ' in (SITE/'p/pales_power_mean_stability.html').read_text()
assert 'class="language-' in ''.join((SITE/'p'/f'{s}.html').read_text() for s in D)
assert 'aria-label="Copy citation"' in (SITE/'p/erdos_0835.html').read_text()
assert metadata.strip_markup('<p>For <math><mfrac><mi>a</mi><mi>b</mi></mfrac></math>.</p>') == 'For a/b.'
assert metadata.strip_markup('<math><mfrac><mrow><mi>a</mi><mo>+</mo><mn>1</mn></mrow><mi>b</mi></mfrac></math>') == '(a+1)/b'
assert metadata.strip_markup('<math><mover accent="true"><mi>f</mi><mo>ˆ</mo></mover></math>') == 'hat(f)'
assert metadata.strip_markup('<math><msup><mrow><mi>a</mi><mo>+</mo><mi>b</mi></mrow><mn>2</mn></msup></math>') == '(a+b)^(2)'
print(f'checked {len(D)} descriptions, {len(all_papers)} signed citations, Palomar scope and Markdown')
