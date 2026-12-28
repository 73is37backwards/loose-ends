"""Regression tests for the manifest checker, including failure controls."""
import hashlib
import tempfile
import unittest
from pathlib import Path

import check_manifests as c


class Manifests(unittest.TestCase):
    def setUp(self):
        td = tempfile.TemporaryDirectory()
        self.addCleanup(td.cleanup)
        self.root = Path(td.name)
        self.problem = self.root / "problems/a"
        self.problem.mkdir(parents=True)
        self.file = self.problem / "data.txt"
        self.file.write_text("proof\n")
        self.digest = hashlib.sha256(self.file.read_bytes()).hexdigest()

    def manifest(self, text, name="SHA256SUMS"):
        p = self.problem / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)
        return p

    def test_bases_and_binary_marker(self):
        self.manifest(f"{self.digest}  ./data.txt\n")
        self.manifest(f"{self.digest} *problems/a/data.txt\n", "notes/lean-sources.sha256")
        self.assertEqual(c.check_all(self.root), (2, 2, []))

    def test_mismatch_and_missing(self):
        self.manifest(f"{'0'*64}  data.txt\n{self.digest}  gone.txt\n")
        n, count, errors = c.check_all(self.root)
        self.assertEqual((n, count, len(errors)), (1, 2, 2))
        self.assertIn("checksum mismatch", errors[0])
        self.assertIn("missing file", errors[1])

    def test_malformed_duplicate_escape_and_mixed(self):
        p = self.manifest(f"{self.digest}  data.txt\n{self.digest}  ./data.txt\n"
                          f"{self.digest}  problems/a/data.txt\n"
                          f"{self.digest}  ../secret.txt\nnot a digest\n")
        _, errors = c.check_manifest(self.root, p)
        self.assertTrue(any("duplicate" in e for e in errors))
        self.assertTrue(any("unsafe" in e for e in errors))
        self.assertTrue(any("malformed" in e for e in errors))
        self.assertTrue(any("mixed" in e for e in errors))

    def test_empty(self):
        p = self.manifest("")
        self.assertIn("empty manifest", c.check_manifest(self.root, p)[1][0])


if __name__ == "__main__":
    unittest.main()
