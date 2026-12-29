"""python3 .github/test_changes.py : the plan of the checks, tried on every kind of change, in real git repositories, and against the workflows."""
import re, subprocess, tempfile, unittest
from pathlib import Path

import changes as c, orphans

HERE = Path(__file__).resolve().parent; Q = frozenset({"problems/a/lean/main.lean"})
on = lambda *files: {k for k, v in c.needed([(f[0], f[2:]) if f[1:2] == " " else ("M", f) for f in files], Q).items() if v}


class Plan(unittest.TestCase):
    def test_each_kind(self):
        for files, want in {
            ("problems/b/lean/main.lean",): {"lean", "pages"}, ("site/trees.py",): {"lean", "site"}, ("site/threads.txt",): {"lean", "site"}, ("site/axioms.txt",): {"lean", "site"}, (".github/trees.lean",): {"lean"}, ("palomar/x/challenge.lean",): {"lean"}, ("problems/b/scripts/audit.lean",): {"lean"}, (".github/axioms.lean",): {"lean", "pages"}, (".github/check_axioms.py",): {"lean"}, (".github/test_axioms.py",): {"lean"}, (".github/orphans.py",): {"lean"},
            ("lean-toolchain",): {"lean"}, ("lake-manifest.json",): {"lean"}, ("lakefile.toml",): {"lean"}, (".github/workflows/lean.yml",): {"lean"},
            ("site/assets/site.css",): {"site"}, ("site/problems.txt",): {"site"}, ("site/results.txt",): {"site", "manifest"}, ("site/tests/play.mjs",): {"site"}, (".github/workflows/site.yml",): {"site"}, (".github/workflows/publish.yml",): {"site"}, ("site/README.md",): {"pages"}, ("site/DESIGN.md",): {"pages"}, ("site/tests/README.md",): {"site"},
            ("RESULTS.md",): {"pages"}, ("problems/b/README.md",): {"pages"}, ("problems/b/notes/README.md",): set(), ("problems/a/lean/main.lean",): {"lean", "pages"},
            ("problems/b/paper.tex", "problems/b/paper.pdf"): set(), ("A problems/b/scripts/run.py",): set(), ("A problems/b/paper.pdf",): {"pages"}, ("A problems/b/lean/main.lean",): {"lean", "pages"}, ("A problems/b/paper.tex",): set(), ("D problems/b/scripts/run.py",): {"pages"}, ("D problems/b/lean/old.lean",): {"lean", "pages"}, ("D palomar/x/README.md",): {"pages"}, ("D REVIEW.md",): {"pages"}, ("D site/tests/play.mjs",): {"site"},
            ("problems/zarankiewicz_rl_14x4/data/x.txt",): {"manifest"}, ("problems/zarankiewicz_rl_14x4/README.md",): {"manifest", "pages"},
            ("problems/b/README.md", "RESULTS.md", "problems/b/lean/main.lean", ".github/axioms.lean"): {"lean", "pages"}, ("problems/b/README.md", "site/problems.txt"): {"site"},
            ("AGENTS.md",): set(), ("README.md",): set(), ("LICENSE",): set(), (".github/dependabot.yml",): set(), (): set(),
            (".github/workflows/ci.yml",): set(c.CHECKS), (".github/changes.py",): set(c.CHECKS), (".github/test_changes.py", "README.md"): set(c.CHECKS),
        }.items():
            expected = want | ({"manifest"} if any("problems/" in f for f in files) else set())
            self.assertEqual(on(*files), expected, files)

    def test_graph_changes_require_lean_and_site(self):
        for name in ("site/kernel_graph.py", "site/tests/kernel_graph.py", "site/tests/kernel_smoke.py"):
            self.assertEqual(on(name), {"lean", "site"})

    def test_manifest_plan(self):
        self.assertEqual(on("problems/b/notes/priority.md"), {"manifest"})
        self.assertEqual(on("problems/b/SHA256SUMS"), {"manifest"})
        self.assertEqual(on(".github/check_manifests.py"), {"manifest"})
        self.assertEqual(on(".github/test_manifests.py"), {"manifest"})
        self.assertEqual(on(".github/check_readmes.py"), {"manifest"})
        self.assertEqual(on(".github/test_readmes.py"), {"manifest"})
        self.assertEqual(on("templates/problem-readme.md"), {"manifest"})
        self.assertEqual(on("site/data.py"), {"site", "manifest"})
        self.assertNotIn("manifest", on("README.md"))

    def test_every_lean_file_of_the_repository(self):
        L = subprocess.run(["git", "ls-files", "-z"], cwd=c.ROOT, capture_output=True, text=True, check=True).stdout.split("\0")[:-1]
        for f in L:
            n = on(f)
            if f.endswith(".lean"): self.assertIn("lean", n, f)
            if f.startswith("site/"): self.assertTrue(n & {"site", "pages"}, f)
        self.assertTrue(all((c.ROOT / f).is_file() for f in c.quoted()) and c.quoted())


class Orphans(unittest.TestCase):
    def test_only_what_has_no_source_goes(self):
        with tempfile.TemporaryDirectory() as d:
            put = lambda f: ((Path(d) / f).parent.mkdir(parents=True, exist_ok=True), (Path(d) / f).write_text(""))
            for f in ("problems/a/lean/main.lean", "problems/a/lean/k3/x.lean", "problems/b/README.md", "problems/c/lean/Main.lean"): put(f)
            keep = [f".lake/build/{x}" for x in ("lib/lean/problems/a/lean/main.olean", "lib/lean/problems/a/lean/main.olean.private.hash", "ir/problems/a/lean/main.setup.json", "lib/lean/problems/a/lean/k3/x.trace")]
            gone = [f".lake/build/{x}" for x in ("lib/lean/problems/a/lean/old.olean", "ir/problems/a/lean/k3.c", "lib/lean/problems/b/lean/main.olean", "lib/lean/problems/c/lean/main.olean", "ir/problems/zz/lean/main.ir.sig.hash")]
            for f in (*keep, *gone): put(f)
            self.assertEqual({str(f.relative_to(d)) for f in orphans.orphans(d)}, set(gone))
        with tempfile.TemporaryDirectory() as d: self.assertEqual(orphans.orphans(d), [])


class Git(unittest.TestCase):
    def setUp(self):
        self.t = tempfile.TemporaryDirectory(); self.addCleanup(self.t.cleanup); self.d = Path(self.t.name); self.git("init", "-qb", "main")
        for f in ("problems/b/lean/x.lean", "problems/b/README.md", "site/assets/a.css", "notes.md"): self.put(f, f * 30)
        self.first = self.commit()

    def git(self, *a): return subprocess.run(["git", "-c", "user.name=x", "-c", "user.email=x@example.org", "-c", "commit.gpgsign=false", *a], cwd=self.d, capture_output=True, text=True, check=True).stdout.strip()
    def put(self, f, t): p = self.d / f; p.parent.mkdir(parents=True, exist_ok=True); p.write_text(t)
    def commit(self): self.git("add", "-A"); self.git("commit", "-qm", "x", "--allow-empty"); return self.git("rev-parse", "HEAD")
    def plan(self, event, before=""): return {k for k, v in c.plan(event, before, self.d)[0].items() if v}

    def test_a_pull_request_is_compared_with_main_as_it_is_now(self):
        self.git("checkout", "-qb", "mine"); self.put("notes.md", "mine"); self.commit(); self.git("checkout", "-q", "main"); self.put("site/assets/a.css", "main moved"); self.commit()
        self.git("checkout", "-q", "--detach"); self.git("merge", "-q", "--no-ff", "mine", "-m", "merge"); self.assertEqual(self.plan("pull_request"), set())
        self.git("checkout", "-q", "mine"); self.put("problems/b/lean/x.lean", "mine"); self.commit(); self.git("checkout", "-q", "--detach", "main"); self.git("merge", "-q", "--no-ff", "mine", "-m", "merge"); self.assertEqual(self.plan("pull_request"), {"lean", "pages", "manifest"})

    def test_a_push_of_several_commits(self):
        self.put("problems/b/lean/x.lean", "new"); self.commit(); self.put("notes.md", "new"); self.commit(); self.assertEqual(self.plan("push", self.first), {"lean", "pages", "manifest"})

    def test_a_new_name_is_seen_from_both_sides(self):
        self.git("mv", "problems/b/lean/x.lean", "problems/b/x.txt"); self.commit(); self.assertEqual(self.plan("push", self.first), {"lean", "pages", "manifest"})

    def test_strange_names(self):
        self.put("problems/b/lean/Erdős 1.lean", "x"); self.put('problems/b/lean/"q"\n.lean', "x"); self.commit(); self.assertEqual(self.plan("push", self.first), {"lean", "pages", "manifest"})

    def test_when_in_doubt_everything(self):
        for event, before in (("push", "0" * 40), ("push", "1" * 40), ("push", ""), ("pull_request", ""), ("workflow_dispatch", ""), ("", "")): self.assertEqual(self.plan(event, before), set(c.CHECKS), (event, before))
        self.assertEqual(self.plan("schedule"), {"lean", "manifest"}); self.assertEqual(self.plan("push", self.first), set())


class Gate(unittest.TestCase):
    def ok(self, lean, site, want_lean, want_site, first="success"): return not c.gate({"changes": {"result": first, "outputs": {"lean": want_lean, "site": want_site}}, "lean": {"result": lean}, "site": {"result": site}})

    def test_only_what_was_needed_and_passed(self):
        self.assertTrue(self.ok("success", "skipped", "true", "false")); self.assertTrue(self.ok("skipped", "skipped", "false", "false")); self.assertTrue(self.ok("success", "success", "true", "true"))
        for r in ("failure", "cancelled", "skipped"): self.assertFalse(self.ok(r, "skipped", "true", "false"), r); self.assertFalse(self.ok("skipped", r, "false", "true"), r)
        for first in ("failure", "cancelled", "skipped"): self.assertFalse(self.ok("skipped", "skipped", "false", "false", first)); self.assertFalse(self.ok("skipped", "skipped", "", "", first))
        self.assertFalse(self.ok("skipped", "skipped", "", "")); self.assertFalse(self.ok("success", "skipped", "false", "false")); self.assertTrue(c.gate({}))


class Workflows(unittest.TestCase):
    def test_they_use_what_the_plan_gives(self):
        t = (HERE / "workflows/ci.yml").read_text(); out = re.search(r"    outputs:\n((?:      .*\n)+)", t)[1]; given = set(re.findall(r"^      (\w+): \$\{\{ steps\.plan\.outputs\.\1 \}\}$", out, re.M))
        self.assertEqual(given, {"lean", "site", "pages"}); self.assertEqual(set(re.findall(r"steps\.plan\.outputs\.(\w+)", t)), set(c.CHECKS)); self.assertEqual(set(re.findall(r"needs\.changes\.outputs\.(\w+)", t)), given)
        jobs = re.findall(r"^  (\w+):\n", t.split("\njobs:\n")[1], re.M); self.assertEqual(jobs, ["changes", "lean", "site", "build", "publish"]); self.assertIn("needs: [changes, lean, site]\n    if: always()", t)
        for j in ("lean", "site"): self.assertIn("workflow_call:", (HERE / f"workflows/{j}.yml").read_text()); self.assertIn(f"  {j}:\n    needs: changes\n    if: needs.changes.outputs.{j} == 'true'\n    uses: ./.github/workflows/{j}.yml\n", t)

    def test_only_main_is_published_and_only_after_the_gate(self):
        t = (HERE / "workflows/ci.yml").read_text().split("\n  publish:\n")[1]; self.assertIn("needs: [changes, build]\n", t); self.assertIn("if: ${{ !cancelled() && needs.build.result == 'success' && github.event_name == 'push' && github.ref == 'refs/heads/main' && (", t); self.assertNotIn("always()", t)
        p = (HERE / "workflows/publish.yml").read_text(); self.assertIn("if: github.ref == 'refs/heads/main'\n", p); self.assertIn("ref: main\n", p)
        for f in (HERE / "workflows").glob("*.yml"): self.assertEqual("pages: write" in f.read_text(), f.name in ("ci.yml", "publish.yml"), f.name)

    def test_nothing_else_starts_by_itself(self):
        for f in (HERE / "workflows").glob("*.yml"): t = f.read_text(); self.assertEqual("pull_request:" in t, f.name == "ci.yml", f.name); self.assertIn("permissions:\n  contents: read\n", t); self.assertNotRegex(t, r"uses: [^.\s]\S*@(?![0-9a-f]{40} # v)")


if __name__ == "__main__": unittest.main()
