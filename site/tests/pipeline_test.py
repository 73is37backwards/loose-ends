"""Positive and negative controls for publication gates, using actual Git objects."""
import importlib.util
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

SITE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(SITE))
import data
import pipeline
import publish

URL = "https://github.com/73is37backwards/loose-ends"


class HistoricalLinks(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.repo = Path(self.temp.name)
        self.git("init", "-qb", "main")
        self.put("notes/old proof.md", "old proof")
        self.old = self.commit()
        self.blob = self.git("rev-parse", f"{self.old}:notes/old proof.md")
        (self.repo / "notes/old proof.md").unlink()
        self.put("notes/new.md", "new proof")
        self.new = self.commit()

    def git(self, *args):
        return subprocess.run(
            ["git", "-c", "user.name=Site Test", "-c", "user.email=site@example.org",
             "-c", "commit.gpgsign=false", *args],
            cwd=self.repo, text=True, capture_output=True, check=True,
        ).stdout.strip()

    def put(self, path, text):
        p = self.repo / path
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-qm", "test")
        return self.git("rev-parse", "HEAD")

    def check(self, *links):
        return pipeline.archive_errors((("README", l) for l in links), self.repo)

    def test_exact_old_commit_even_after_file_removed(self):
        self.assertFalse((self.repo / "notes/old proof.md").exists())
        self.assertEqual(self.check(
            f"{URL}/blob/{self.old}/notes/old%20proof.md",
            f"{URL}/tree/{self.old}/notes/",
            f"{URL}/blob/{self.new}/notes/new.md?plain=1#L1",
            f"{URL}/blob/main/notes/new.md",  # main handled by check.py
            "https://github.com/another/project/blob/" + self.old + "/no.md",
        ), [])

    def test_missing_and_wrong_kind(self):
        for url in (
            f"{URL}/blob/{self.old}/notes/new.md",
            f"{URL}/blob/{self.new}/notes/old%20proof.md",
            f"{URL}/blob/{self.old}/notes",
            f"{URL}/tree/{self.old}/notes/old%20proof.md",
            f"{URL}/blob/{'0' * 40}/notes/new.md",
            f"{URL}/blob/{self.blob}/notes/new.md",
            f"{URL}/blob/{self.old}/notes/%0Anew.md",
            f"{URL}/blob/{self.old}/notes/%2E%2E/new.md",
        ):
            with self.subTest(url=url):
                self.assertEqual(len(self.check(url)), 1)
        missing = f"{URL}/blob/{self.old}/notes/new.md"
        self.assertEqual(len(self.check(missing, missing)), 1)

    def test_no_git_history_fails_closed(self):
        with tempfile.TemporaryDirectory() as d:
            self.assertTrue(pipeline.archive_errors(
                [("README", f"{URL}/blob/{self.old}/notes/old%20proof.md")], d))

    def test_html_link_extraction(self):
        self.put("page.html", f'<a href="{URL}/tree/{self.old}/notes">archive</a>')
        self.assertEqual(pipeline.archive_errors(
            pipeline.page_links([self.repo / "page.html"]), self.repo), [])
        self.put("page.html", f'<a href="{URL}/blob/{self.old}/notes/new.md">bad archive</a>')
        self.assertEqual(len(pipeline.archive_errors(
            pipeline.page_links([self.repo / "page.html"]), self.repo)), 1)


class NewResults(unittest.TestCase):
    def test_a_result_without_lines_is_shown_unless_it_is_held(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "site").mkdir()
            (root / "site/problems.txt").write_text("")
            (root / "site/answers.txt").write_text("")
            problem = root / "problems/new_problem/README.md"
            problem.parent.mkdir(parents=True)
            problem.write_text("# A new result")
            with patch.object(data, "ROOT", root), patch.object(data, "HERE", root / "site"):
                self.assertEqual(data.waiting(), ["new_problem"])
                (root / "site/held.txt").write_text("new_problem | not yet\n")
                self.assertEqual(data.waiting(), [])
                (root / "site/held.txt").unlink()
                (root / "site/problems.txt").write_text("new_problem | Algebra | 2026 | X | Why?\n")
                (root / "site/answers.txt").write_text("new_problem | Yes.\n")
                self.assertEqual(data.waiting(), [])


class WorkflowParity(unittest.TestCase):
    def test_full_history_and_identical_software_rendering(self):
        workflows = SITE.parent / ".github/workflows"
        flags = []
        for name in ("ci.yml", "site.yml", "publish.yml"):
            text = (workflows / name).read_text()
            with self.subTest(workflow=name):
                self.assertIn("fetch-depth: 0", text)
                flags.extend(re.findall(r"^\s*FLAGS:\s*(.*?)$", text, re.M))
        self.assertEqual(len(flags), 3)
        self.assertEqual(set(flags), {"--use-angle=swiftshader --enable-unsafe-swiftshader"})


if __name__ == "__main__":
    unittest.main()
