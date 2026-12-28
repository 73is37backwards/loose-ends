"""Publication gates shared by the test runner, HTML audit and Pages packager."""
import re
import subprocess
from collections import defaultdict
from html.parser import HTMLParser
from urllib.parse import unquote, urlsplit

import data

ARCHIVE = re.compile(r"/73is37backwards/loose-ends/(blob|tree)/([0-9a-fA-F]{40})/(.+)")


def pending_errors():
    waiting = data.waiting()
    return [f"{slug}: missing from problems.txt and answers.txt; run python3 site/add.py" for slug in waiting]


def archive_target(url):
    """Return the requested historical object, or None for a different URL."""
    u = urlsplit(url)
    if u.scheme != "https" or u.netloc.lower() != "github.com":
        return None
    match = ARCHIVE.fullmatch(u.path)
    if not match:
        return None
    kind, sha, path = match.groups()
    path = unquote(path).rstrip("/")
    if not path or any(p in ("", ".", "..") for p in path.split("/")) or any(ord(c) < 32 or ord(c) == 127 for c in path):
        raise ValueError(f"invalid historical repository path: {url}")
    return kind, sha.lower(), path


def archive_errors(refs, repo):
    """Check all commit/path pairs in one Git batch, deduplicating repeated links.

    refs gives (source, URL). A historical blob or tree must exist in the named
    commit, not merely in today's checkout. Missing history is an error.
    """
    targets = defaultdict(list)
    errors = []
    for source, url in refs:
        try:
            target = archive_target(url)
        except ValueError as exc:
            errors.append(f"{source}: {exc}")
            continue
        if target:
            targets[target].append(source)
    if not targets:
        return errors
    queries = sorted({sha for _, sha, _ in targets} | {f"{sha}:{path}" for _, sha, path in targets})
    try:
        # --batch-check is the equivalent of cat-file existence/type checks, in
        # one process. It also distinguishes a blob from a tree or a non-commit.
        result = subprocess.run(
            ["git", "cat-file", "--batch-check=%(objecttype)"],
            cwd=repo, input="\n".join(queries) + "\n",
            text=True, capture_output=True, check=True,
        )
    except (OSError, subprocess.CalledProcessError) as exc:
        return errors + [f"cannot check historical repository links in {repo}: {exc}; fetch the full Git history"]
    lines = result.stdout.splitlines()
    if len(lines) != len(queries):
        return errors + ["git cat-file gave an incomplete answer for historical repository links"]
    types = dict(zip(queries, lines))
    for (kind, sha, path), sources in targets.items():
        name = f"{sha}:{path}"
        if types[sha] != "commit":
            reason = f"{sha} is not an available commit (fetch the full Git history)"
        elif types[name] != kind:
            reason = f"{name} is not a {kind}"
        else:
            continue
        errors.append(f"{sources[0]}: historical repository link: {reason}")
    return errors


class LinkParser(HTMLParser):
    def __init__(self):
        super().__init__()
        self.urls = []

    def handle_starttag(self, tag, attrs):
        self.urls.extend(value for key, value in attrs if key in ("href", "src") and value)


def page_links(pages):
    for path in pages:
        parser = LinkParser()
        parser.feed(path.read_text())
        parser.close()
        for url in parser.urls:
            yield path, url
