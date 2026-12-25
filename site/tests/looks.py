"""python3 site/tests/looks.py new accepted report : compares two folders of photographs. Every screen that is not the same is a problem until somebody looks at it.
A picture of each difference goes to the folder report: before, after, and where. `python3 site/test.py accept` takes the new ones as good."""
import re, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from PIL import Image, ImageChops, ImageFilter
new, old, report = map(Path, sys.argv[1:4]); A, B = ({f.name for f in d.glob("*.png")} for d in (new, old)); report.mkdir(parents=True, exist_ok=True)
for f in report.glob("*.png"): f.unlink()
def look(n):
    a, b = Image.open(new / n).convert("RGB"), Image.open(old / n).convert("RGB")
    if a.size != b.size: d = None; what = f"was {b.size[0]}x{b.size[1]}, is {a.size[0]}x{a.size[1]}"
    else:      # a pixel is different when a channel moves more than 24 of 255; the edge of a letter drawn again moves less
        r, g, bl = ImageChops.difference(a, b).split(); d = ImageChops.lighter(ImageChops.lighter(r, g), bl).point(lambda v: 255 if v > 24 else 0); k = d.histogram()[255]
        if k < 12: return None
        # Chrome scales a picture a little differently from one visit to the next: specks along its edges, never a solid patch
        if k < 450 and re.search(r"\.(more|list|search|chosen|\d)\.", n) and not d.filter(ImageFilter.MinFilter(3)).getbbox(): return None
        what = f"{k} pixels, in {d.getbbox()}"
    W = Image.new("RGB", (a.width * 2 + b.width if d else a.width + b.width, max(a.height, b.height)), "#888"); W.paste(b, (0, 0)); W.paste(a, (b.width, 0)); d and W.paste(d, (b.width + a.width, 0)); W.save(report / n); return f"  PROBLEM {n[:-4]} looks different: {what}"
with ThreadPoolExecutor(6) as t: L = [x for x in t.map(look, sorted(A & B)) if x]
L += [f"  PROBLEM {n[:-4]} is new: nobody has looked at it" for n in sorted(A - B)] + [f"  PROBLEM {n[:-4]} is no longer there" for n in sorted(B - A)]
print(*L[:30], sep="\n"); len(L) > 30 and print("  and", len(L) - 30, "more"); print(f"{len(L)} of {len(A | B)} screens are not the accepted ones" if L else f"{len(A)} screens, all as accepted"); sys.exit(bool(L))
