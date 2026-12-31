"""Offline checks for papers.json updates and the rules that keep it current."""

import contextlib
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from build import check_recorded, paper_pdf
from update_paper import default_category, update, update_hexagon
from zenodo import ORCID

OLD, NEW = b"%PDF-1.7 first", b"%PDF-1.7 second version"


def record(record_id, index, is_last, pdf):
    return {
        "id": record_id, "conceptdoi": "10.5281/zenodo.100", "doi": f"10.5281/zenodo.{record_id}",
        "links": {"versions": "https://zenodo.org/api/records/100/versions"},
        "files": [{"key": "p.pdf", "checksum": "md5:" + hashlib.md5(pdf).hexdigest(), "size": len(pdf)}],
        "metadata": {"title": "Example", "creators": [{"name": "Graham, P.", "orcid": ORCID}],
                     "description": "<p>Abstract.</p>", "publication_date": f"2026-01-0{index + 1}",
                     "resource_type": {"type": "publication"},
                     "relations": {"version": [{"index": index, "is_last": is_last}]}},
    }


class UpdatePaperTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.folder = self.root / "results" / "example"
        (self.folder / "paper").mkdir(parents=True)
        self.manifest = self.root / "papers.json"
        self.local(OLD, 101)

    def local(self, pdf, record_id):
        (self.folder / "paper" / "paper.pdf").write_bytes(pdf)
        doi = f"10.5281/zenodo.{record_id}"
        (self.folder / "README.md").write_text(f"Archived on Zenodo: [doi:{doi}](https://doi.org/{doi})\n")

    def papers(self):
        return json.loads(self.manifest.read_text())

    def git(self, *args):
        subprocess.run(["git", "-C", str(self.root), "-c", "user.name=T", "-c", "user.email=t@example.org",
                        "-c", "commit.gpgsign=false", "-c", "tag.gpgsign=false", *args], check=True, capture_output=True)

    def test_hexagon_ids_are_matched_by_title_and_kept(self):
        with patch("update_paper.fetch", return_value=record(101, 0, True, OLD)):
            update(self.root, self.manifest, "example", "Geometry")
        export = self.root / "works.jsonl"
        works = [{"title": "Example", "url": "https://hexagonmath.org/abs/2612.00001v2"},
                 {"title": "Another", "url": "https://hexagonmath.org/abs/2612.00002v1"}]
        export.write_text("\n".join(map(json.dumps, works)))
        for _ in range(2):
            with contextlib.redirect_stderr(io.StringIO()) as stderr:
                update_hexagon(self.manifest, export)
            self.assertIn("2612.00002", stderr.getvalue())
            self.assertEqual(self.papers()[0]["hexagon_id"], "2612.00001")
        with patch("update_paper.fetch", return_value=record(101, 0, True, OLD)):
            update(self.root, self.manifest, "example")
        self.assertEqual(self.papers()[0]["hexagon_id"], "2612.00001")
        export.write_text(json.dumps(dict(works[0], url="https://hexagonmath.org/abs/2612.00003v1")))
        with self.assertRaisesRegex(ValueError, "already recorded"):
            update_hexagon(self.manifest, export)

    def test_new_paper_then_new_version(self):
        first = record(101, 0, True, OLD)
        with patch("update_paper.fetch", return_value=first) as fetch:
            update(self.root, self.manifest, "example", "Geometry")
        self.assertEqual(fetch.call_count, 1)
        check_recorded(self.root, self.papers())

        self.git("init", "-q")
        self.git("add", ".")
        self.git("commit", "-qm", "first")
        self.git("tag", "example-v1")
        self.local(NEW, 102)
        self.assertEqual(paper_pdf(self.root, self.papers()[0]), OLD)
        with self.assertRaisesRegex(ValueError, "update_paper.py example"):
            check_recorded(self.root, self.papers())

        versions = [record(101, 0, False, OLD), record(102, 1, True, NEW)]
        with patch("update_paper.fetch", return_value=versions[1]) as fetch:
            update(self.root, self.manifest, "example")
        self.assertEqual(fetch.call_count, 1)
        (paper,) = self.papers()
        self.assertEqual((paper["category"], paper["latest_record_id"], len(paper["versions"])), ("Geometry", 102, 2))
        self.assertEqual(paper_pdf(self.root, paper), NEW)
        check_recorded(self.root, [paper])

    def test_missing_history_is_read_from_zenodo(self):
        self.local(NEW, 102)
        versions = [record(101, 0, False, OLD), record(102, 1, True, NEW)]
        with patch("update_paper.fetch", return_value=versions[1]), patch("update_paper.records", return_value=versions):
            update(self.root, self.manifest, "example", "Geometry")
        self.assertEqual([v["record_id"] for v in self.papers()[0]["versions"]], [101, 102])

    def test_category_defaults_to_the_subject_code(self):
        tex = self.folder / "paper" / "paper.tex"
        for text, category in (("\\textbf{MSC 2020:} 05C31, 05C38.", "Graph theory"), ("MSC 2020: 05A15", "Combinatorics"),
                               ("MSC 2020: 68R15", "Combinatorics"), ("No code", "")):
            tex.write_text(text)
            self.assertEqual(default_category(record(101, 0, True, OLD), tex), category)

    def test_wrong_pdf_leaves_the_file_unchanged(self):
        self.manifest.write_text("[]")
        with patch("update_paper.fetch", return_value=record(101, 0, True, NEW)), \
                self.assertRaisesRegex(ValueError, "differs from the latest Zenodo PDF"):
            update(self.root, self.manifest, "example")
        self.assertEqual(self.papers(), [])

    def test_unpublished_results_are_skipped(self):
        (self.folder / "README.md").write_text("Not published. Cites 10.5281/zenodo.5.\n")
        check_recorded(self.root, [])
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaisesRegex(ValueError, "Archived on Zenodo"):
            update(self.root, self.manifest, "example")


if __name__ == "__main__":
    unittest.main()
