"""Compile a real module with pinned Lean; no Mathlib or network is needed."""
import gzip
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

SITE = Path(__file__).resolve().parents[1]
ROOT = SITE.parent


def run(cmd, root, env=None, ok=True):
    return subprocess.run(cmd, cwd=root, env={**os.environ, **(env or {})},
                          text=True, capture_output=True, check=ok)


with tempfile.TemporaryDirectory() as temp:
    root = Path(temp)
    module = "problems.fixture.lean.Base"
    source = root / (module.replace(".", "/") + ".lean")
    source.parent.mkdir(parents=True)
    source.write_text(
        "namespace Fixture\n"
        "theorem left (a : Prop) (h : a ∧ True) : a := h.left\n"
        "theorem propEq (a : Prop) : (a ∧ True) = a := propext ⟨left a, fun h => ⟨h, trivial⟩⟩\n"
        "theorem leftTrue : True := trivial\n"
        "private theorem helper : True := leftTrue\n"
        "theorem viaLeft : True := helper\n"
        "end Fixture\n"
    )
    # Two distinct private declarations with exactly the same source name.
    # The second uses its own public dependency, not the first declaration.
    second = source.with_name("Second.lean")
    second.write_text(
        "namespace Fixture\n"
        "theorem right : True := trivial\n"
        "private theorem helper : True := right\n"
        "theorem viaRight : True := helper\n"
        "end Fixture\n"
    )
    third = source.with_name("Public.lean")
    third.write_text("namespace Fixture\ntheorem helper : True := trivial\nend Fixture\n")
    site, gh = root / "site", root / ".github"
    site.mkdir()
    gh.mkdir()
    for name in ("trees.py", "kernel_graph.py"):
        shutil.copy(SITE / name, site)
    shutil.copy(ROOT / "lean-toolchain", root)
    shutil.copy(ROOT / ".github/trees.lean", gh)
    (gh / "axioms.lean").write_text("#print axioms Fixture.propEq\n#print axioms Fixture.viaLeft\n#print axioms Fixture.viaRight\n#print axioms Fixture.helper\n")
    (site / "axioms.txt").write_text("Fixture.left:\nFixture.propEq: propext\nFixture.viaLeft:\nFixture.viaRight:\nFixture.helper:\n")
    (site / "threads.txt").write_text("fixture Fixture.propEq: -Fixture.left\n")
    run(["git", "init", "-q"], root)
    run(["git", "add", "."], root)
    run(["git", "-c", "user.name=Fixture", "-c", "user.email=fixture@example.org",
         "-c", "commit.gpgsign=false", "commit", "-qm", "compiler fixture"], root)
    env = {"LEAN_PATH": str(root)}
    run(["lean", "-o", str(source.with_suffix(".olean")), str(source)], root, env)
    run(["lean", "-o", str(second.with_suffix(".olean")), str(second)], root, env)
    run(["lean", "-o", str(third.with_suffix(".olean")), str(third)], root, env)
    raw = run(["lean", "--run", ".github/trees.lean", "--jsonl", module,
               "problems.fixture.lean.Second", "problems.fixture.lean.Public"], root, env).stdout
    rows = {r["name"]: r for line in raw.splitlines() if (r := json.loads(line))}
    assert rows["Fixture.left"]["axioms"] == []
    assert rows["Fixture.propEq"]["axioms"] == ["propext"]
    assert rows["Fixture.propEq"]["uses"] == ["Fixture.left"]
    assert rows["Fixture.propEq"]["range"][0] == [3, 0]
    (root / "raw.jsonl").write_text(raw)
    run([sys.executable, "site/kernel_graph.py", "raw.jsonl", "graph"], root)
    # The historic TSV auditor must also distinguish the two private
    # helpers rather than accepting one union of their dependencies.
    compared = (
        "import json, trees; "
        "print(json.dumps(trees.compared(open('../graph/threads.tsv'))))"
    )
    differences = json.loads(run([sys.executable, "-c", compared], site, env).stdout)
    helpers = {k: v for k, v in differences.items() if k.endswith(":Fixture.helper")}
    assert len(helpers) == 3 and not any(helpers.values()), helpers
    assert not differences["fixture Fixture.viaLeft"] and not differences["fixture Fixture.viaRight"]
    # Inject a false cross-module edge into one raw private helper.
    tsv = root / "graph/threads.tsv"
    original_tsv = tsv.read_text()
    old = next(line for line in original_tsv.splitlines()
               if "Base.0.Fixture.helper\t" in line)
    altered = old.rsplit("\t", 1)[0] + "\tFixture.right"
    tsv.write_text(original_tsv.replace(old, altered))
    bad = json.loads(run([sys.executable, "-c", compared], site, env).stdout)
    wrong = next(v for k, v in bad.items() if k.endswith("Base:Fixture.helper"))
    assert set(wrong) == {"-Fixture.leftTrue", "Fixture.right"}, wrong
    tsv.write_text(original_tsv)
    env["LEAN_SITE_GRAPH"] = str(root / "graph")
    query = "import json, trees; print(json.dumps(trees.tree('fixture')))"
    def read(ok=True):
        return run([sys.executable, "-c", query], site, env, ok=ok)
    value = json.loads(read().stdout)
    main = next(p for p in value["all"] if p["n"] == "Fixture.propEq")
    assert [value["all"][i]["n"] for i in main["u"]] == ["Fixture.left"]
    def assert_private_graph(value):
        all_ = value["all"]
        helpers = [d for d in all_ if d["n"] == "Fixture.helper"]
        assert len(helpers) == 3 and len({d["h"] for d in helpers}) == 3
        public, = [d for d in helpers if not d.get("private")]
        assert public["a"] == [] and value["files"][public["f"]].endswith("Public.lean")
        assert public in [all_[i] for i in value["heads"]]
        assert all(d["a"] is None for d in helpers if d.get("private"))
        for caller, filename, dependency in (
            ("Fixture.viaLeft", "Base.lean", "Fixture.leftTrue"),
            ("Fixture.viaRight", "Second.lean", "Fixture.right"),
        ):
            d = next(p for p in all_ if p["n"] == caller)
            helper, = [all_[i] for i in d["u"] if all_[i]["n"] == "Fixture.helper"]
            assert value["files"][helper["f"]].endswith(filename)
            assert [all_[i]["n"] for i in helper["u"]] == [dependency]
            assert any(all_[i] is helper for _, _, i in d["x"])
    assert_private_graph(value)
    # Offline source mode must also avoid crossing the file boundary.
    assert_private_graph(json.loads(run([sys.executable, "-c", query], site,
                                        {"LEAN_SITE_GRAPH": ""}).stdout))
    original = source.read_text()
    source.write_text(original + "\n-- uncommitted source\n")
    assert "stale source" in read(False).stderr
    source.write_text(original)
    blob = root / "graph" / (module + ".json.gz")
    blob.write_bytes(gzip.compress(b"[]"))
    assert "corrupt kernel evidence" in read(False).stderr
    print("Real compiler edges, range and axioms; source edits and corrupt records rejected")
