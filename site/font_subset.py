#!/usr/bin/env python3
"""Optional developer check: python3 site/font_subset.py (FontTools + brotli).
To update fonts, run pyftsubset on the original OFL Schibsted Grotesk variable
fonts with --unicodes-file=<file emitted by --characters>; keep the two faces
separate and do not obtain a new version of the font merely to add glyphs.
This tool is intentionally not a dependency of the stdlib-only site build.
"""
import re
import json
from font_coverage import codepoints
import sys
import unicodedata
from pathlib import Path

SITE = Path(__file__).resolve().parent
prose = [*SITE.parent.glob('problems/*/README.md'), *SITE.glob('*.txt')]
sources = [*prose, *SITE.glob('src/*.html'), *SITE.glob('assets/*.js'), SITE/'build.py']
text = '\n'.join(re.sub(r'\$[^$]*\$', '', p.read_text()) for p in sources)
# Preserve ASCII and all Latin-1 (including future accents), as well as
# characters already present in the authored text and interface.
points = set(range(32, 127)) | set(range(160, 256)) | {ord(c) for c in text if c.isprintable()}
if '--characters' in sys.argv:
    print(','.join(f'U+{n:04X}' for n in sorted(points)))
    raise SystemExit(0)

try:
    from fontTools.ttLib import TTFont
except ImportError as e:
    raise SystemExit('Install FontTools and brotli in your development environment to inspect WOFF2.') from e

authored = '\n'.join(re.sub(r'\$[^$]*\$', '', p.read_text()) for p in prose)
latin = {ord(c) for c in authored if 'LATIN' in unicodedata.name(c, '') and unicodedata.category(c) in ('Lu', 'Ll')}
failed = False
inventory = json.loads((SITE / 'font-coverage.json').read_text())['faces']
for p in sorted((SITE/'assets/font').glob('*.woff2')):
    cmap = set(TTFont(p).getBestCmap())
    if cmap != codepoints(inventory[p.name]["cmap"]):
        print(f"{p.name}: recorded coverage differs from its real cmap")
        failed = True
    missing = latin - cmap
    print(f'{p.name}: {len(cmap)} glyph mappings; Latin fallback:', ''.join(chr(n) for n in sorted(missing)) or 'none')
    # The intentionally narrower italic face and technical symbols use the
    # existing system fallback. Alert if normal prose needs the fallback.
    if 'Italic' not in p.name and missing:
        failed = True
raise SystemExit(int(failed))
