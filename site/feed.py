"""Write the Atom feed of new papers."""

import xml.etree.ElementTree as ET

from summaries import summary_parts

FEED_FILE = "feed.xml"
FEED_SIZE = 50
FEED_LINK = f'<link rel="alternate" type="application/atom+xml" title="Clank Lab papers" href="{FEED_FILE}">'
ATOM = "http://www.w3.org/2005/Atom"


def feed_xml(papers, base_url, summaries, concurrent, author):
    """Return the feed of the newest papers, given newest first. IDs and first dates never change."""
    def add(parent, name, text=None, **attributes):
        node = ET.SubElement(parent, name, attributes)
        node.text = text
        return node

    papers = papers[:FEED_SIZE]
    updated = [max(version["date"] for version in paper["versions"]) + "T00:00:00Z" for paper in papers]
    feed = ET.Element("feed", xmlns=ATOM)
    add(feed, "title", "Clank Lab")
    add(feed, "id", base_url)
    add(feed, "link", href=base_url)
    add(feed, "link", rel="self", type="application/atom+xml", href=base_url + FEED_FILE)
    add(feed, "updated", max(updated))
    for paper, changed in zip(papers, updated):
        url = base_url + "papers/" + paper["slug"] + "/"
        entry = add(feed, "entry")
        add(entry, "title", paper["title"])
        add(entry, "id", url)
        add(entry, "link", href=url)
        add(entry, "published", paper["first_version_date"] + "T00:00:00Z")
        add(entry, "updated", changed)
        for name in paper["authors"]:
            add(add(entry, "author"), "name", author(name))
        if paper.get("category"):
            add(entry, "category", term=paper["category"])
        text = " ".join(filter(None, summary_parts(summaries[paper["slug"]], concurrent.get(paper["slug"]))))
        add(entry, "summary", text)
    ET.indent(feed)
    return '<?xml version="1.0" encoding="utf-8"?>\n' + ET.tostring(feed, encoding="unicode") + "\n"
