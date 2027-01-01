import unittest
import xml.etree.ElementTree as ET

import build
from check import Page
from feed import ATOM, FEED_LINK, FEED_SIZE, feed_xml


def paper(slug, *dates):
    return {"slug": slug, "title": "Bounds & <cycles>", "authors": ["Graham, Peter"], "category": "Graph theory",
            "first_version_date": dates[0], "versions": [{"date": date} for date in dates]}


class FeedTests(unittest.TestCase):
    def feed(self, papers):
        text = feed_xml(papers, "https://example.org/", {p["slug"]: "Is a < b?" for p in papers}, {}, build.display_name)
        return ET.fromstring(text.encode()), "{" + ATOM + "}"

    def test_revision_changes_only_the_updated_date(self):
        root, atom = self.feed([paper("new", "2026-12-30"), paper("old", "2026-11-01", "2026-12-31")])
        new, old = root.findall(atom + "entry")
        self.assertEqual(old.findtext(atom + "id"), "https://example.org/papers/old/")
        self.assertEqual(old.findtext(atom + "published"), "2026-11-01T00:00:00Z")
        self.assertEqual(old.findtext(atom + "updated"), "2026-12-31T00:00:00Z")
        self.assertEqual(root.findtext(atom + "updated"), "2026-12-31T00:00:00Z")
        self.assertEqual(new.findtext(atom + "title"), "Bounds & <cycles>")
        self.assertEqual(new.findtext(atom + "summary"), "Is a < b?")
        self.assertEqual(new.findtext(f"{atom}author/{atom}name"), "Peter Graham")

    def test_feed_keeps_the_newest_papers(self):
        root, atom = self.feed([paper(f"p{n}", "2026-12-30") for n in range(FEED_SIZE + 5)])
        self.assertEqual(len(root.findall(atom + "entry")), FEED_SIZE)
        self.assertEqual(root.find(atom + "entry").findtext(atom + "id"), "https://example.org/papers/p0/")

    def test_only_the_exact_feed_link_is_accepted(self):
        page = Page(build.document("T", "<h1>T</h1>", head=FEED_LINK))
        self.assertEqual((page.feeds, page.unsafe), (1, False))
        self.assertTrue(Page(build.document("T", "<h1>T</h1>", head=FEED_LINK.replace("feed.xml", "//x.test/f"))).unsafe)
        self.assertTrue(Page(build.document("T", "<h1>T</h1>" + FEED_LINK)).unsafe)


if __name__ == "__main__":
    unittest.main()
