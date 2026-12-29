#!/usr/bin/env python3
"""Which checks a change needs, and whether all of them passed. Used by workflows/ci.yml; test_changes.py tries it.

changes.py                   reads the event of GitHub from the environment, and writes lean, site, pages, manifest and plan = true or false
changes.py gate              reads the results of the jobs from NEEDS: every job that was needed must have passed

lean      something that Lean compiles, or the way it is compiled
site      the website itself: all its tests
pages     only what the website reads from the problems: it is built and read again, and the folder for the public is made
manifest  the research SHA-256 manifests and problem README contract
plan      this very file and the workflow that uses it: then everything is checked too

When it is not known what changed, everything is checked.
"""
import json, os, re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent; CHECKS = ("lean", "site", "pages", "manifest", "plan"); ALL = {k: True for k in CHECKS}
EVERYTHING = r"\.github/(workflows/ci\.yml|changes\.py|test_changes\.py)"
LEAN = r".*\.lean|lakefile\.(toml|lean)|lake-manifest\.json|lean-toolchain|\.github/((?:check|test)_axioms\.py|orphans\.py|workflows/lean\.yml)|site/(trees\.py|kernel_graph\.py|tests/kernel_(graph|smoke)\.py|threads\.txt|axioms\.txt)"
SITE = r"site/(?!(README|DESIGN)\.md$).*|\.github/workflows/(site|publish)\.yml"
BUTTONS = r"problems/[^/]+/[^/]*paper[^/]*\.pdf"
MANIFEST = r"problems/[^/]+/.*|\.github/(check_manifests|test_manifests|check_readmes|test_readmes)\.py|templates/problem-readme\.md|site/(data\.py|results\.txt)"
PAGES = r"RESULTS\.md|\.github/axioms\.lean|problems/[^/]+/lean/.*\.lean|problems/[^/]+/README\.md|site/(README|DESIGN)\.md"


def quoted(root=ROOT):
    """the Lean files whose theorems the pages link to, line by line"""
    return {p for f in sorted((root / "site/src").glob("*.html")) for p in re.findall(r"\{\{lean (\S+) ", f.read_text())}


def needed(files, quoted=frozenset()):
    """files: pairs of a letter (A added, D deleted, anything else changed) and a path"""
    some = lambda pattern: any(re.fullmatch(pattern, f) for _, f in files)
    if some(EVERYTHING): return dict(ALL)
    site = some(SITE)
    # a file that is gone can leave a broken link in a page, and a new paper gives it a button. The page of a proof shows its code
    pages = some(PAGES) or any(f in quoted or k == "D" or k == "A" and re.fullmatch(BUTTONS, f) for k, f in files)
    return {"lean": some(LEAN), "site": site, "pages": pages and not site, "manifest": some(MANIFEST), "plan": False}


def changed(base, head="HEAD", cwd=ROOT):
    """what is different between two commits. A file with a new name is one deleted and one added; -z keeps names with accents as they are"""
    out = subprocess.run(["git", "diff", "--name-status", "--no-renames", "-z", base, head, "--"], cwd=cwd, capture_output=True, text=True, check=True).stdout.split("\0")
    return list(zip(out[::2], out[1::2]))


def base_of(event, before):
    """what a change is compared with. A pull request is tried as a merge, and its first parent is main as it is now"""
    return {"pull_request": "HEAD^1", "push": before}.get(event)


def plan(event, before, cwd=ROOT):
    base = base_of(event, before)
    if event == "schedule": return {**{k: False for k in CHECKS}, "lean": True, "manifest": True}, "the weekly compilation from scratch and manifest audit"
    if not base or not base.strip("0"): return dict(ALL), "asked for by hand, or without a commit to compare with"
    try: files = changed(base, cwd=cwd)
    except subprocess.CalledProcessError as e: return dict(ALL), "git cannot compare: " + e.stderr.strip()
    return needed(files, quoted(cwd)), "\n".join(f"{k} {f}" for k, f in files) or "nothing changed"


def gate(needs):
    """the jobs that had to run and did not pass. A job may only be skipped when the plan says so"""
    first = needs.get("changes", {}); bad = [] if first.get("result") == "success" else ["changes: " + str(first.get("result"))]
    for job, r in needs.items():
        if job == "changes": continue
        want = (first.get("outputs") or {}).get(job)
        if r["result"] != ("success" if want == "true" else "skipped") or want not in ("true", "false"): bad.append(f"{job}: {r['result']}, and it was {'' if want == 'true' else 'not '}needed")
    return bad


def main(argv):
    if argv == ["gate"]:
        bad = gate(json.loads(os.environ["NEEDS"])); print("\n".join(bad) or "every check that this change needs has passed"); return bool(bad)
    checks, why = plan(os.environ.get("GITHUB_EVENT_NAME", ""), os.environ.get("BEFORE", "")); lines = "".join(f"{k}={str(v).lower()}\n" for k, v in checks.items()); print(why, lines, sep="\n\n")
    if "GITHUB_OUTPUT" in os.environ:
        with open(os.environ["GITHUB_OUTPUT"], "a") as f: f.write(lines)
    if "GITHUB_STEP_SUMMARY" in os.environ:
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as f: f.write("Checks that this change needs: " + (", ".join(k for k, v in checks.items() if v) or "none") + "\n")
    return 0


if __name__ == "__main__": sys.exit(main(sys.argv[1:]))
