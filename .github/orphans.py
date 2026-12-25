#!/usr/bin/env python3
"""Removes what Lake compiled from files that are gone. Used by workflows/lean.yml after it brings back the compiled proofs.

Lake never deletes them, and an import of a module without a source still loads its old copy: without this, a proof that has been
deleted or renamed could go on passing the check of the axioms.
"""
import sys
from pathlib import Path


def orphans(root):
    """every compiled file whose module has no source. A module is the name up to the first point: main.olean.private comes from main.lean"""
    root = Path(root)
    return [f for top in (root / ".lake/build/lib/lean", root / ".lake/build/ir") for f in sorted(top.rglob("*")) if not f.is_dir()
            and f.name.split(".")[0] + ".lean" not in {x.name for x in (root / f.relative_to(top)).parent.glob("*.lean")}]      # by name, also where capital letters do not count


if __name__ == "__main__":
    gone = orphans(sys.argv[1] if sys.argv[1:] else Path(__file__).resolve().parent.parent)
    for f in gone: f.unlink()
    print(f"{len(gone)} compiled files without a source were removed")
