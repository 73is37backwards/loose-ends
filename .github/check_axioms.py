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


def check(requests: str, output: str) -> None:
    expected = Counter(REQUEST.findall(requests))
    if not expected:
        raise ValueError("No axiom checks requested")
    found = Counter()
    for match in REPORT.finditer(output):
        name, raw = match.groups()
        axioms = set() if raw is None else {a.strip() for a in raw.split(",") if a.strip()}
        forbidden = axioms - STANDARD
        if forbidden:
            raise ValueError(f"{name} uses nonstandard axioms: {', '.join(sorted(forbidden))}")
        found[name] += 1
    if expected != found:
        missing = dict(expected - found)
        unexpected = dict(found - expected)
        raise ValueError(f"Axiom reports do not match requests: missing={missing}, unexpected={unexpected}")
    print(f"{sum(found.values())} of {sum(expected.values())} theorems use only standard axioms (or fewer)")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: check_axioms.py AXIOMS_LEAN LEAN_OUTPUT")
    try:
        check(Path(sys.argv[1]).read_text(), Path(sys.argv[2]).read_text())
    except (OSError, ValueError) as error:
        sys.exit(str(error))
