import unittest
from check_readmes import check_readme

GOOD = """# A problem

**Source:** [Original](https://example.org)\\
**Status:** Proved; for positive integers.

## Statement and result

The exact claim.

## Prior work

The earlier result.

## Verification and files

Lean proves the claim.
"""


class TestReadmes(unittest.TestCase):
    def test_valid(self):
        self.assertEqual(check_readme(GOOD), ("Proved", []))
        signed = GOOD.replace("positive integers.", "positive integers.\\\n**Author:** A. Person")
        self.assertEqual(check_readme(signed), ("Proved", []))
        known = GOOD.replace("Proved;", "Already known;")
        self.assertEqual(check_readme(known), ("Already known", []))

    def test_wrong_category(self):
        self.assertTrue(check_readme(GOOD.replace("Proved;", "Possibly solved;"))[1])

    def test_missing_or_duplicate_section(self):
        for bad in (GOOD.replace("## Prior work", "## History"),
                    GOOD.replace("## Prior work", "## Verification and files"),
                    GOOD.replace("The earlier result.", "")):
            self.assertTrue(check_readme(bad)[1])

    def test_bad_metadata(self):
        for bad in (GOOD.replace("**Source:**", "**Reference:**"),
                    GOOD.replace("**Status:**", "**Author:**"),
                    GOOD.replace("example.org)\\", "example.org)"),
                    GOOD.replace("example.org)\\", "example.org)\\\\"),
                    GOOD.replace("positive integers.", "positive integers.\\"),
                    GOOD.replace("**Status:**", "**Source:** twice\n**Status:**")):
            self.assertTrue(check_readme(bad)[1])

    def test_fenced_heading_is_not_section(self):
        fenced = GOOD.replace("The exact claim.", "```text\n## Not a heading\n```")
        self.assertEqual(check_readme(fenced), ("Proved", []))


if __name__ == "__main__":
    unittest.main()
