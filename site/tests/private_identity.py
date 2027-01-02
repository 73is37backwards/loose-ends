"""Regression for actual homonymous private helpers in Hardy."""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import trees


class PrivateHelpers(unittest.TestCase):
    def test_hardy_homonyms_are_local(self):
        c = trees.Code("hardy_finite_interval")
        name = "HardyInterval.continuous_P"
        helpers = {Path(d["file"]).name: d for d in c.all if d["name"] == name}
        self.assertEqual(set(helpers), {"Asymptotic.lean", "Time.lean", "Extremal.lean"})
        self.assertEqual({x["name"] for x in c.holders(helpers["Asymptotic.lean"])},
                         {"HardyInterval.hasDerivAt_P"})
        for file in ("Time.lean", "Extremal.lean"):
            self.assertNotIn("HardyInterval.hasDerivAt_P",
                             {x["name"] for x in c.holders(helpers[file])})
        for d in c.all:
            for _, _, target in c.names(d):
                if target["name"] == name:
                    self.assertEqual(d["file"], target["file"])
        graph = trees.tree("hardy_finite_interval")
        ids = [d["h"] for d in graph["all"] if d["n"] == name]
        self.assertGreater(len(ids), 1)
        self.assertEqual(len(ids), len(set(ids)))


    def test_a_public_name_wins_over_a_private_one(self):
        # Whichever file is read last, the name means the public declaration.
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            source = root / "problems/fixture/lean"
            source.mkdir(parents=True)
            for public, private in (("First", "Second"), ("Second", "First")):
                (source / f"{public}.lean").write_text("namespace Fixture\ntheorem same : True := trivial\nend Fixture\n")
                (source / f"{private}.lean").write_text("namespace Fixture\nprivate theorem same : True := trivial\nend Fixture\n")
                with patch.object(trees, "ROOT", root):
                    trees.read.cache_clear()
                    trees.imports.cache_clear()
                    try:
                        found = trees.Code("fixture").table["Fixture.same"]
                    finally:
                        trees.read.cache_clear()
                        trees.imports.cache_clear()
                self.assertEqual(Path(found["file"]).name, f"{public}.lean")

    def test_a_name_after_a_point_is_the_one_of_its_own_file(self):
        # h.step, where two files have a private Rel.step: each file means its own.
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            source = root / "problems/fixture/lean"
            source.mkdir(parents=True)
            for file in ("First", "Second"):
                (source / f"{file}.lean").write_text(
                    f"namespace Fixture\nprivate theorem Rel.step : True := trivial\n"
                    f"theorem use{file} (h : Rel) : True := h.step\nend Fixture\n")
            with patch.object(trees, "ROOT", root), patch.object(trees, "KNOWN", {}):
                trees.read.cache_clear()
                trees.imports.cache_clear()
                try:
                    code = trees.Code("fixture")
                    for file in ("First", "Second"):
                        found = code.holders(code.table[f"Fixture.use{file}"])
                        self.assertEqual([(x["name"], Path(x["file"]).name) for x in found], [("Fixture.Rel.step", f"{file}.lean")])
                finally:
                    trees.read.cache_clear()
                    trees.imports.cache_clear()

    def test_negative_thread_correction_removes_only_the_named_dependency(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            source = root / "problems/fixture/lean"
            source.mkdir(parents=True)
            (source / "main.lean").write_text(
                "namespace Fixture\ntheorem left : True := trivial\n"
                "theorem right : True := trivial\n"
                "theorem caller : True := by have := left; exact right\nend Fixture\n")
            with patch.object(trees, "ROOT", root), patch.object(trees, "KNOWN", {}):
                trees.read.cache_clear()
                trees.imports.cache_clear()
                try:
                    code = trees.Code("fixture")
                    caller = code.table["Fixture.caller"]
                    self.assertEqual({x["name"] for x in code.holders(caller)}, {"Fixture.left", "Fixture.right"})
                    with patch.object(trees, "KNOWN", {code.correction_home(caller): ["-Fixture.left"]}):
                        self.assertEqual({x["name"] for x in code.holders(caller)}, {"Fixture.right"})
                finally:
                    trees.read.cache_clear()
                    trees.imports.cache_clear()

    def test_comparison_checks_both_wrong_and_missing_edges(self):
        # A plain TSV fixture exercises the comparison even on a site-only
        # runner, which has no Lean executable. kernel_smoke.py independently
        # checks the same shape against a real compiled Lean environment.
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            source = root / "problems/fixture/lean"
            source.mkdir(parents=True)
            rows = []
            for module, leaf, caller in (
                ("First", "left", "viaLeft"), ("Second", "right", "viaRight"),
            ):
                full = f"problems.fixture.lean.{module}"
                private = f"_private.{full}.0.Fixture.helper"
                (source / f"{module}.lean").write_text(
                    f"namespace Fixture\ntheorem {leaf} : True := trivial\n"
                    f"private theorem helper : True := {leaf}\n"
                    f"theorem {caller} : True := helper\nend Fixture\n"
                )
                rows.extend([
                    f"t\tFixture.{leaf}\t{full}\t\n",
                    f"t\t{private}\t{full}\tFixture.{leaf}\n",
                    f"t\tFixture.{caller}\t{full}\t{private}\n",
                ])
            with patch.object(trees, "ROOT", root), patch.object(trees, "KNOWN", {}):
                trees.read.cache_clear()
                trees.imports.cache_clear()
                trees.kernel.cache_clear()
                try:
                    clean = trees.compared(rows)
                    self.assertTrue(clean)
                    self.assertTrue(all(not v for v in clean.values()), clean)
                    # Replace one real edge with an erroneous cross-module edge.
                    # Both directions must be reported, not just one of them.
                    bad = list(rows)
                    bad[1] = bad[1].replace("\tFixture.left\n", "\tFixture.right\n")
                    differences = trees.compared(bad)
                    key = "fixture problems.fixture.lean.First:Fixture.helper"
                    self.assertEqual(differences[key], ["-Fixture.left", "Fixture.right"])
                    for other, value in differences.items():
                        if other != key:
                            self.assertEqual(value, [], other)
                finally:
                    trees.read.cache_clear()
                    trees.imports.cache_clear()
                    trees.kernel.cache_clear()

if __name__ == "__main__":
    unittest.main()
