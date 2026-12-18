"""Test optional paper credits and compare two complete site builds."""

import html
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

from build import summary_html
from summaries import concurrent_work, summary_parts


ROOT = Path(__file__).resolve().parents[1]


class ConcurrentWorkTests(unittest.TestCase):
    def test_unchanged_summary_without_credit(self):
        summaries = json.loads((ROOT / "site/plain_summaries.json").read_text(encoding="utf-8"))
        credits = concurrent_work(ROOT)
        for slug in summaries.keys() - credits.keys():
            with self.subTest(slug=slug):
                text = summaries[slug].strip()
                self.assertEqual(summary_html(text, None), html.escape(text))

    def test_escaped_credit_with_or_without_plain_text_note(self):
        credit = {"url": "https://example.org/?a=1&b=2", "label": 'A & "B"', "timeline": "X < Y"}
        plain = "A < B."
        with_note = plain + ' A & "B" X < Y'
        expected = ('A &lt; B. <br><br><a href="https://example.org/?a=1&amp;b=2">'
                    'A &amp; &quot;B&quot;</a> X &lt; Y')
        for text in (plain, with_note):
            self.assertEqual(summary_html(text, credit), expected)
            self.assertEqual(" ".join(summary_parts(text, credit)), with_note)

    def test_optional_file_and_invalid_entries(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            path = root / "site/concurrent_work.json"
            path.parent.mkdir()
            self.assertEqual(concurrent_work(root), {})
            valid = {"url": "https://example.org/", "label": "Example", "timeline": "Earlier."}
            for change in ({"url": "http://example.org/"}, {"url": "javascript:void(0)"},
                           {"url": "https://user@host/"}, {"label": " "},
                           {"timeline": "One\nTwo"}, {"extra": "field"}):
                path.write_text(json.dumps({"example": {**valid, **change}}), encoding="utf-8")
                with self.subTest(change=change), self.assertRaises(ValueError):
                    concurrent_work(root)


def compare_builds(before, after):
    def files(root):
        return {p.relative_to(root) for p in root.rglob("*") if p.is_file()}

    case = unittest.TestCase()
    paths = files(before)
    case.assertIn(Path("index.html"), paths)
    case.assertEqual(paths, files(after))
    changed = {p for p in paths if (before / p).read_bytes() != (after / p).read_bytes()}
    expected = {Path("papers") / slug / "index.html" for slug in concurrent_work(ROOT)}
    case.assertEqual(changed, expected)
    print(f"Compared {len(paths)} files. Only the {len(expected)} credited pages changed.")


if __name__ == "__main__":
    if len(sys.argv) == 3:
        compare_builds(Path(sys.argv[1]), Path(sys.argv[2]))
    else:
        unittest.main()
