import unittest
from unittest.mock import patch

from build import document
from check import Page, check_page

TOKEN = "0123456789abcdef" * 2


class AnalyticsTests(unittest.TestCase):
    def test_empty_token_adds_no_script(self):
        with patch("build.ANALYTICS_TOKEN", ""):
            source = document("Example", "<p>Example</p>")
            self.assertNotIn("<script", source)
            check_page(Page(source), "example")

    def test_only_the_exact_script_is_accepted(self):
        with patch("build.ANALYTICS_TOKEN", TOKEN):
            source = document("Example", "<p>Example</p>")
            check_page(Page(source), "example")
            script = source[source.index("<script"):source.index("</body>")]
            for changed in (source.replace(script, ""), source.replace(script, script * 2),
                            source.replace(TOKEN, "f" * 32), source.replace("static.", "other."),
                            source.replace("<script ", '<script onload="" ')):
                with self.subTest(changed=changed), self.assertRaises(ValueError):
                    check_page(Page(changed), "example")
        with patch("build.ANALYTICS_TOKEN", ""), self.assertRaisesRegex(ValueError, "Unexpected assets"):
            check_page(Page(source), "example")

    def test_malformed_token_fails_the_build(self):
        with patch("build.ANALYTICS_TOKEN", '"><script>'), self.assertRaisesRegex(ValueError, "ANALYTICS_TOKEN"):
            document("Example", "<p>Example</p>")


if __name__ == "__main__":
    unittest.main()
