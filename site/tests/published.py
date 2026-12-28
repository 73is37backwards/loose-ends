"""python3 site/tests/published.py : makes the folder that the public gets, puts it alone on a server that behaves like GitHub, and walks through it."""
import os, subprocess, sys, tempfile
from pathlib import Path
SITE = Path(__file__).resolve().parent.parent; sys.path.insert(0, str(SITE)); import publish, serve
with tempfile.TemporaryDirectory(prefix="loose-ends-public-") as d:
    out = Path(d).resolve() / "site"; publish.main(out)
    extra = [str(f.relative_to(out)) for f in out.rglob("*") if f.is_file() and f.suffix not in (".html", ".js", ".css", ".avif", ".jpg", ".png", ".svg", ".woff2", ".xml") and f.name not in ("texts.json", "OFL.txt") and not (f.parent.name == "t" and f.suffix in (".json", ".txt"))]
    if extra: print("PROBLEM: the public does not need", *extra[:9])
    # an address that is broken on purpose has to be seen
    (out / "problems.html").rename(out / "gone.html"); lost = publish.broken(out); (out / "gone.html").rename(out / "problems.html")
    if not any(x.startswith("sitemap.xml") for x in lost) or not any(x.startswith("experiences.html") for x in lost) or not any(x.startswith("404.html") for x in lost): print("PROBLEM: a page is gone and publish.py does not see it:", lost[:5])
    url = serve.start(Path(d).resolve()).replace("/site/", serve.PUBLIC)
    sys.exit(subprocess.run(["node", str(SITE / "tests/published.mjs"), str(out)], env={**os.environ, "SITE_URL": url}).returncode or bool(extra))
