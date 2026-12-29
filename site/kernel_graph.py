"""Pack exact compiler graph records: kernel_graph.py rows.jsonl output/.

The archive is build evidence, not reconstructed from source spelling.
It includes compiler-generated and private constants. Missing ranges are
null, not guesses. Edges only point to constants of repository modules.
"""
import argparse
import gzip
import hashlib
import json
import re
import subprocess
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
KEYS = {"name", "module", "kind", "uses", "axioms", "range"}


def packed(rows, expected):
    modules = defaultdict(dict)
    seen_heads = set()
    for no, line in enumerate(rows, 1):
        try:
            row = json.loads(line)
            if set(row) != KEYS:
                raise ValueError("unexpected record keys")
            n, m = row["name"], row["module"]
            if not isinstance(n, str) or not n or not re.fullmatch(r"problems\.[\w.]+", m):
                raise ValueError("invalid name or owning module")
            if row["kind"] not in ("t", "d", "a", "o"):
                raise ValueError("invalid constant kind")
            for key in ("uses", "axioms"):
                values = row[key]
                if (not isinstance(values, list) or not all(isinstance(s, str) and s for s in values)
                        or values != sorted(set(values))):
                    raise ValueError(f"{key} must be a sorted, unique list")
            r = row["range"]
            if r is not None and not (
                isinstance(r, list) and len(r) == 2 and
                all(isinstance(p, list) and len(p) == 2 and all(type(x) is int for x in p)
                    and p[0] >= 1 and p[1] >= 0 for p in r) and r[0] <= r[1]
            ):
                raise ValueError("invalid source range")
            if modules[m].setdefault(n, row) != row:
                raise ValueError(f"inconsistent records for {m}:{n}")
            if n in expected:
                if set(row["axioms"]) != expected[n]:
                    raise ValueError(f"{n}: compiler and headline axiom reports differ")
                seen_heads.add(n)
        except (ValueError, KeyError, TypeError) as exc:
            raise ValueError(f"kernel export line {no}: {exc}") from exc
    if not modules:
        raise ValueError("empty kernel export")
    if missing := expected.keys() - seen_heads:
        raise ValueError("kernel export misses headlines: " + ", ".join(sorted(missing)[:10]))
    names = {name for declarations in modules.values() for name in declarations}
    for declarations in modules.values():
        for row in declarations.values():
            if missing := set(row["uses"]) - names:
                raise ValueError(f"{row['name']} references absent constants: {sorted(missing)[:5]}")
    return modules


def save(rows, evidence, out, commit, toolchain, root=None):
    expected = {}
    for line in evidence.splitlines():
        if line and not line.startswith("#"):
            key, value = line.split(":", 1)
            expected[key] = set(filter(None, value.strip().split(", ")))
    if not expected:
        raise ValueError("no headline axiom evidence")
    modules = packed(rows, expected)
    out.mkdir(exist_ok=True, parents=True)
    if any(out.iterdir()):
        raise ValueError("the graph evidence directory must be empty")
    def encoded(obj):
        return json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode() + b"\n"
    manifest = {"schema": 1, "commit": commit, "toolchain": toolchain, "modules": {}}
    with (out / "threads.tsv").open("w") as tsv:
        for module, declarations in sorted(modules.items()):
            ordered = [declarations[n] for n in sorted(declarations)]
            payload = encoded(ordered)
            filename = module + ".json.gz"
            (out / filename).write_bytes(gzip.compress(payload, mtime=0))
            manifest["modules"][module] = {
                "file": filename, "count": len(ordered), "sha256": hashlib.sha256(payload).hexdigest(),
            }
            if root is not None:
                source = root / (module.replace(".", "/") + ".lean")
                manifest["modules"][module]["source_sha256"] = hashlib.sha256(source.read_bytes()).hexdigest()
            for row in ordered:
                print(row["kind"], row["name"], module, " ".join(row["uses"]), sep="\t", file=tsv)
    (out / "manifest.json").write_bytes(encoded(manifest))
    return len(modules), sum(map(len, modules.values()))


class Reader:
    """Optional exact-commit build input; never falls back to guessed edges."""
    def __init__(self, path, root):
        self.path = Path(path)
        self.root = root
        raw = (self.path / "manifest.json").read_bytes()
        self.stamp = hashlib.sha256(raw).digest()
        self.index = json.loads(raw)
        sha = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
        toolchain = (root / "lean-toolchain").read_text().strip()
        if (self.index["schema"], self.index["commit"], self.index["toolchain"]) != (1, sha, toolchain):
            raise ValueError("the kernel graph belongs to a different commit, toolchain or schema")
        self.modules = {}

    def declarations(self, files):
        result = {}
        for file, parsed in files.items():
            module = ".".join(file.with_suffix("").parts)
            if module not in self.modules:
                index = self.index["modules"].get(module)
                if not index:
                    if any(d["name"] for d in parsed):
                        raise ValueError(f"{module}: declarations are absent from kernel evidence")
                    continue
                if index["file"] != module + ".json.gz":
                    raise ValueError(f"{module}: invalid kernel graph path")
                payload = gzip.decompress((self.path / index["file"]).read_bytes())
                source_digest = hashlib.sha256((self.root / file).read_bytes()).hexdigest()
                if (hashlib.sha256(payload).hexdigest() != index["sha256"]
                        or source_digest != index["source_sha256"]):
                    raise ValueError(f"{module}: stale source or corrupt kernel evidence")
                rows = json.loads(payload)
                if len(rows) != index["count"] or any(row["module"] != module for row in rows):
                    raise ValueError(f"{module}: wrong kernel graph records")
                self.modules[module] = {row["name"]: row for row in rows}
            result.update(self.modules[module])
        return result

    def theorem_edges(self, files, table):
        """Project elaborated auxiliaries and definitions onto named source theorems."""
        rows = self.declarations(files)
        return project(rows, files)


def project(rows, files):
    # Every source declaration has an owning module. Private names
    # are unique in Lean, but their printed source names need not be.
    source = {
        (str(file), d["name"]): d for file, declarations in files.items()
        for d in declarations if d["name"]
    }
    def owner(raw):
        module = rows[raw]["module"]
        file = module.replace(".", "/") + ".lean"
        name = re.sub(r"^_private\." + re.escape(module) + r"\.\d+\.", "", raw)
        while name:
            if (file, name) in source:
                return file, name
            name = name.rpartition(".")[0]
        # An elaborated auxiliary without a source declaration is
        # traversed as its own raw constant, not joined to another file.
        return None, raw
    owners = {raw: owner(raw) for raw in rows}
    parts = defaultdict(list)
    for raw, declaration in owners.items():
        parts[declaration].append(raw)

    def holds(d):
        name = d["file"], d["name"]
        if name not in parts:
            raise ValueError(f"{name}: no kernel evidence for the displayed theorem")
        out = set()
        seen = {name}
        todo = [name]
        while todo:
            for raw in parts[todo.pop()]:
                for dep in rows[raw]["uses"]:
                    if dep not in owners:
                        raise ValueError(f"{raw}: dependency outside the recorded import closure: {dep}")
                    declaration = owners[dep]
                    if declaration in seen:
                        continue
                    seen.add(declaration)
                    if declaration in source and source[declaration]["kind"] == "theorem":
                        out.add(declaration)
                    else:
                        todo.append(declaration)
        # Preserve the old deterministic name ordering; module breaks ties.
        return [source[n] for n in sorted(out, key=lambda x: (x[1], x[0]))]
    return holds


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=Path)
    parser.add_argument("out", type=Path)
    a = parser.parse_args()
    sha = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    with a.rows.open() as stream:
        counts = save(stream, (ROOT / "site/axioms.txt").read_text(), a.out,
                      sha, (ROOT / "lean-toolchain").read_text().strip(), ROOT)
    print(f"{counts[1]} kernel declarations in {counts[0]} modules")
