"""Independent controls for packing the compiler graph without Mathlib."""
import gzip
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from kernel_graph import packed, save


def row(n, uses=(), axioms=(), source=((1, 0), (1, 9))):
    return json.dumps(dict(name=n, module="problems.demo.Main", kind="t",
                           range=source, uses=list(uses), axioms=list(axioms)))


class CompilerEvidence(unittest.TestCase):
    def test_round_trip(self):
        rows = [row("P.main", ["P.base"], ["propext"]), row("P.base"), row("P.base")]
        with tempfile.TemporaryDirectory() as d:
            output = Path(d)
            self.assertEqual(save(rows, "P.main: propext\n", output, "abc", "pin"), (1, 2))
            payload = json.loads(gzip.decompress((output / "problems.demo.Main.json.gz").read_bytes()))
            self.assertEqual(payload, [json.loads(rows[1]), json.loads(rows[0])])
            self.assertEqual((output / "threads.tsv").read_text().splitlines()[-1].split("\t")[-1], "P.base")

    def test_failure_controls(self):
        for rows, expected, why in [
            ([], {}, "empty"), ([row("P.base")], {"P.main": set()}, "misses headline"),
            ([row("P.main")], {"P.main": {"propext"}}, "reports differ"),
            ([row("P.main", source=[[2, 0], [1, 0]])], {}, "range"),
            ([row("P.main", ["P.no"])], {}, "absent"),
            ([row("P.main"), row("P.main", axioms=["propext"])], {}, "inconsistent"),
            ([row("P.main", ["P.x", "P.x"])], {}, "unique"),
        ]:
            with self.subTest(why=why), self.assertRaisesRegex(ValueError, why):
                packed(rows, expected)


if __name__ == "__main__":
    unittest.main()
