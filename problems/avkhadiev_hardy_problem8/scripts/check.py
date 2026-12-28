"""Check the exact local import closure, then audit all its declarations.

From the repository root, first run:
    lake build problems.avkhadiev_hardy_problem8.lean.main
Then run:
    python3 problems/avkhadiev_hardy_problem8/scripts/check.py

The already-built modules are checked by Lean's kernel-based axiom collector.
This complements, rather than replaces, the repository build and CI.
"""
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
PREFIX = "problems.avkhadiev_hardy_problem8.lean."
SOURCES = HERE.parent / "lean"

files = {p.stem: p for p in SOURCES.glob("*.lean")}
audit_text = (HERE / "audit.lean").read_text()
owned = set(re.findall(r"`" + re.escape(PREFIX) + r"([A-Za-z0-9_]+)", audit_text))

pending = ["main"]
closure = set()
while pending:
    module = pending.pop()
    if module in closure:
        continue
    if module not in files:
        raise SystemExit(f"Missing local source module: {module}")
    closure.add(module)
    pending.extend(
        re.findall(
            r"(?m)^(?:public )?import " + re.escape(PREFIX) + r"([A-Za-z0-9_]+)\s*$",
            files[module].read_text(),
        )
    )

if closure != set(files) or closure != owned:
    raise SystemExit(
        "Import closure, source inventory, and audit allowlist differ: "
        f"unaudited={sorted(closure - owned)}, "
        f"unreachable={sorted((set(files) | owned) - closure)}"
    )

print(f"Verified the exact local source closure: {len(closure)} modules.", flush=True)
subprocess.run(
    ["lake", "env", "lean", "-DwarningAsError=true", str(HERE / "audit.lean")],
    cwd=REPO,
    check=True,
)
