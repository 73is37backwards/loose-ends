#!/usr/bin/env python3
"""Check all tracked research SHA-256 manifests, including notes/lean-sources.sha256.

Manifest entries are either root-relative (paths starting with problems/) or
relative to their problem folder. Do not silently skip a missing or malformed
entry; reject mixed bases, duplicates and paths escaping the repository.
"""
import hashlib
import re
import sys
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parent.parent
NAMES = {"SHA256SUMS", "MANIFEST.sha256"}
LINE = re.compile(r"^([0-9a-fA-F]{64})[ \t]+(\*?)(.+)$")


def manifests(root):
    return sorted(p for p in (root / "problems").rglob("*")
                  if p.is_file() and (p.name in NAMES or p.name.endswith(".sha256")))


def check_manifest(root, manifest):
    root = root.resolve()
    relative = manifest.resolve().relative_to(root)
    problem = root / relative.parts[0] / relative.parts[1]
    errors, seen, bases = [], set(), set()
    count = 0
    for number, line in enumerate(manifest.read_text(encoding="utf-8").splitlines(), 1):
        if not line or line.startswith("#"):
            continue
        match = LINE.fullmatch(line)
        if not match:
            errors.append(f"{relative}:{number}: malformed SHA-256 entry")
            continue
        expected, _, name = match.groups()
        path = PurePosixPath(name)
        if not path.parts or path.is_absolute() or ".." in path.parts:
            errors.append(f"{relative}:{number}: unsafe path {name!r}")
            continue
        base = root if path.parts[0] == "problems" else problem
        bases.add(base)
        target = (base / Path(*path.parts)).resolve()
        if not target.is_relative_to(problem):
            errors.append(f"{relative}:{number}: target outside its problem: {name}")
            continue
        if target in seen:
            errors.append(f"{relative}:{number}: duplicate target: {name}")
            continue
        seen.add(target)
        count += 1
        if not target.is_file():
            errors.append(f"{relative}:{number}: missing file {name}")
            continue
        actual = hashlib.sha256(target.read_bytes()).hexdigest()
        if actual != expected.lower():
            errors.append(f"{relative}:{number}: checksum mismatch for {name}: {actual}")
    if len(bases) > 1:
        errors.append(f"{relative}: mixed path bases")
    if not count:
        errors.append(f"{relative}: empty manifest")
    return count, errors


def check_all(root=ROOT):
    files = manifests(root)
    count, errors = 0, []
    for manifest in files:
        n, problems = check_manifest(root, manifest)
        count += n
        errors += problems
    return len(files), count, errors


def main():
    n, count, errors = check_all()
    for error in errors:
        print(error, file=sys.stderr)
    print(f"Checked {count} entries in {n} SHA-256 manifests; {len(errors)} errors.")
    return bool(errors)


if __name__ == "__main__":
    sys.exit(main())
