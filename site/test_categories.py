import unittest

from build import FILTER_SCRIPT, category_filter, display_name, document
from check import Page, check_page


class CategoryTests(unittest.TestCase):
    def test_filter_counts_papers_and_hides_other_categories(self):
        papers = [{"category": name} for name in ("Number theory", "Geometry", "Geometry", "")]
        menu, style = category_filter(papers)
        for option in (">All (4)<", 'value="geometry">Geometry (2)<', 'value="number-theory">Number theory (1)<'):
            self.assertIn(option, menu)
        self.assertEqual(menu.count("<option"), 3)
        self.assertIn(".papers li:not(.number-theory)", style)

    def test_author_is_shown_given_name_first(self):
        self.assertEqual(display_name("Doe, Jane A."), "Jane A. Doe")
        self.assertEqual(display_name("Example Collaboration"), "Example Collaboration")

    def test_only_the_exact_filter_script_is_accepted(self):
        menu, style = category_filter([{"category": "Geometry"}])
        source = document("Example", menu, extra_style=style, script=FILTER_SCRIPT)
        check_page(Page(source), "index", [FILTER_SCRIPT])
        script = f"<script>{FILTER_SCRIPT}</script>"
        for changed in (source.replace(script, ""), source.replace(script, script * 2),
                        source.replace("read();", "alert();")):
            with self.subTest(changed=changed), self.assertRaisesRegex(ValueError, "inline script"):
                check_page(Page(changed), "index", [FILTER_SCRIPT])
        with self.assertRaisesRegex(ValueError, "inline script"):
            check_page(Page(source), "paper")


if __name__ == "__main__":
    unittest.main()
