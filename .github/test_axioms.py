"""The published evidence is exact, including empty axiom sets."""
import tempfile
import unittest
from pathlib import Path

from check_axioms import check, check_evidence


class EvidenceTest(unittest.TestCase):
    def test_exact_reports(self):
        requests = '#print axioms A\n#print axioms B\n#print axioms C\n'
        output = "'A' does not depend on any axioms\n'B' depends on axioms: [propext]\n'C' depends on axioms: [propext,\n Classical.choice]\n"
        reports = check(requests, output)
        self.assertEqual(reports, {'A': set(), 'B': {'propext'}, 'C': {'propext', 'Classical.choice'}})
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / 'axioms.txt'
            check_evidence(path, reports, write=True)
            check_evidence(path, reports)
            original = path.read_text()
            for broken in (original.replace('B: propext', 'B:'), original.replace('A:\n', ''), original.replace('A:', 'A: Quot.sound'), original + 'D:\n'):
                path.write_text(broken)
                with self.assertRaises(ValueError):
                    check_evidence(path, reports)
        with self.assertRaises(ValueError):
            check(requests, output.replace('propext', 'sorryAx'))
        with self.assertRaises(ValueError):
            check(requests, output.splitlines()[0])


if __name__ == '__main__':
    unittest.main()
