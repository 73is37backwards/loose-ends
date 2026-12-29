"""Verify every requested Lean axiom report and forbid nonstandard axioms."""

import re
import sys
from collections import Counter
from pathlib import Path


STANDARD = {"propext", "Classical.choice", "Quot.sound"}
REQUEST = re.compile(r"^\s*#print axioms\s+(\S+)\s*$", re.MULTILINE)
REPORT = re.compile(
    r"^'(.+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",
    re.MULTILINE,
)


def check(requests: str, output: str) -> dict[str, set[str]]:
    expected = Counter(REQUEST.findall(requests))
    if not expected:
        raise ValueError("No axiom checks requested")
    found = Counter()
    reports = {}
    for match in REPORT.finditer(output):
        name, raw = match.groups()
        axioms = set() if raw is None else {a.strip() for a in raw.split(",") if a.strip()}
        forbidden = axioms - STANDARD
        if forbidden:
            raise ValueError(f"{name} uses nonstandard axioms: {', '.join(sorted(forbidden))}")
        found[name] += 1
        if name in reports and reports[name] != axioms:
            raise ValueError(f"Inconsistent reports for {name}")
        reports[name] = axioms
    if expected != found:
        missing = dict(expected - found)
        unexpected = dict(found - expected)
        raise ValueError(f"Axiom reports do not match requests: missing={missing}, unexpected={unexpected}")
    print(f"{sum(found.values())} of {sum(expected.values())} theorems use only standard axioms (or fewer)")
    return reports


def evidence(reports):
    return "".join(name + ":" + (" " + ", ".join(sorted(axioms)) if axioms else "") + "\n" for name, axioms in sorted(reports.items()))


def check_evidence(path, reports, write=False):
    expected = evidence(reports)
    old = path.read_text() if path.exists() else ""
    actual = "".join(line + "\n" for line in old.splitlines() if not line.startswith("#"))
    if write:
        path.write_text("# Exact headline axiom sets from Lean; regenerate with .github/check_axioms.py (see site/README.md).\n" + expected)
    elif actual != expected:
        raise ValueError(f"{path} does not match the actual Lean axiom reports; regenerate with --write")


if __name__ == "__main__":
    if len(sys.argv) not in (3, 4, 5) or len(sys.argv) == 5 and sys.argv[4] != "--write":
        sys.exit("usage: check_axioms.py AXIOMS_LEAN LEAN_OUTPUT [EVIDENCE [--write]]")
    try:
        reports = check(Path(sys.argv[1]).read_text(), Path(sys.argv[2]).read_text())
        if len(sys.argv) >= 4:
            check_evidence(Path(sys.argv[3]), reports, len(sys.argv) == 5)
    except (OSError, ValueError) as error:
        sys.exit(str(error))
