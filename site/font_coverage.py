"""Audit characters in the built pages without adding a site-build dependency."""
import hashlib
import json


def codepoints(ranges):
    values = set()
    for chunk in ranges.split():
        limits = [int(x, 16) for x in chunk.split("-")]
        values.update(range(limits[0], limits[-1] + 1))
    return values


def check(site, prose):
    inventory = json.loads((site / "font-coverage.json").read_text())
    fonts = site / "assets/font"
    issues = []
    actual = {f.name for f in fonts.glob("*.woff2")}
    if set(inventory["faces"]) != actual:
        issues.append("the WOFF2 inventory does not match the font files")
    for filename, face in inventory["faces"].items():
        if filename in actual and hashlib.sha256((fonts / filename).read_bytes()).hexdigest() != face["sha256"]:
            issues.append(f"{filename} changed; re-audit its real cmap using site/font_subset.py")
    regular = inventory["faces"]["SchibstedGrotesk.woff2"]
    missing = {ord(c) for c in prose if ord(c) > 127 and c.isprintable()} - codepoints(regular["cmap"])
    review = sorted(missing - codepoints(inventory["reviewed_fallback"]))
    return issues, review


def describe(points):
    import unicodedata
    return ", ".join(f"{chr(n)} (U+{n:04X} {unicodedata.name(chr(n), 'unnamed')})" for n in points)
