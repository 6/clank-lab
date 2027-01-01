#!/usr/bin/env python3
"""Build a small paper website from papers.json, without network access (Python 3.9+)."""

import argparse
from collections import Counter
from datetime import date
import hashlib
import html
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import shutil
import sys
from urllib.parse import urlsplit

from feed import FEED_FILE, FEED_LINK, feed_xml
from figures import FIGURE_FILE, figure_entry, read_figure
from maths import render_html
from releases import paper_release_links, tagged_files
from summaries import concurrent_work, paper_summaries, summary_parts
from zenodo import DOI_BASE, ORCID

ORCID_URL = "https://orcid.org/" + ORCID
HEXAGONMATH_URL = "https://hexagonmath.org/users/user_34f7771c-55f9-4295-9a0b-ab78a094744f"
BASE_URL = "https://clanklab.org/"
MAX_PDF = 5_000_000  # Decimal MB, conservatively below 5 MiB.
MAX_SUMMARY_WORDS = 100
ARCHIVED = re.compile(r"^Archived on Zenodo: \[doi:(10\.5281/zenodo\.\d+)\]", re.MULTILINE)
PDF_LINK_LABEL = "Read the paper (PDF)"
AI_CREDIT = "Produced by AI models under the author's direction."
AI_CREDIT_HTML = html.escape(AI_CREDIT)
SITE_CREDIT = "Research produced by AI models under the author's direction."
AI_CREDIT_LINE = re.compile(r"<p>\s*" + re.escape(AI_CREDIT_HTML) + r"\s*</p>|\s*"
                            + re.escape(AI_CREDIT_HTML) + r"(?=\s*(?:</p>|$))")
# Require a disclosure about the paper itself before removing the short credit.
AUTHOR_AI_ATTRIBUTION = re.compile(
    r"\b(?:(?:were|was) (?:produced|generated|written|developed) by AI (?:models?|systems?)\b"
    r"[^.!?]*\bunder the author['’]s direction"
    r"|this (?:paper|work|study) (?:was|is) (?:assisted by AI"
    r"|(?:produced|generated|written|developed) (?:by AI|with AI assistance)))\b", re.IGNORECASE)
MASCOT_FILE = "snowman.gif"
MASCOT_ALT = "Snowman in a snow globe"
BOOK_FILE = "book.gif"
ICON_FILE = "favicon.ico"
IMAGE_FILES = (MASCOT_FILE, BOOK_FILE, ICON_FILE)
# Decorative, so their alt text is empty: the links around them already say where they go.
MASCOT_IMAGE = f'<img src="../../{MASCOT_FILE}" alt="">'
SITE_LINKS = f'<a href="../../">{MASCOT_IMAGE}Clank Lab</a> › <a href="../../#papers">All papers</a>'
BOOK_IMAGE = f'<img src="../../{BOOK_FILE}" alt="">'
# Cloudflare Web Analytics site token (public, not a secret). Empty disables analytics.
ANALYTICS_TOKEN = "def81e7808e74f5892703cd1e4f68521"
# Fonts are left to the browser on purpose: serif text. Visited links keep the same blue.
STYLE = """:root{color-scheme:light dark}
html{-webkit-text-size-adjust:100%}
body{margin:0;background:light-dark(#f1f6fa,#121212);font-size:18px;line-height:1.5}
main{max-width:42rem;padding:1rem 1.4rem 3rem}
h1{font-size:1.8rem;line-height:1.2;margin:.5rem 0}
h2{font-size:1.3rem;line-height:1.3}
h1,p,li,code,a{overflow-wrap:anywhere}
a{color:light-dark(#00e,#8ab4f8);text-decoration:none}a:hover,a:focus-visible{text-decoration:underline}
hr{margin:1.25rem 0;border:0;border-top:1px solid light-dark(#bbb,#555)}
.intro{display:flex;align-items:center;gap:1rem;margin:.25rem 0 1.75rem}.intro h1{margin:0;font-size:1.5rem}.intro p{margin:.2rem 0 0}
.mascot{margin:0;flex:none}.mascot img{display:block;width:80px;height:80px}
.papers-bar{display:flex;flex-wrap:wrap;align-items:baseline;justify-content:space-between;gap:.25rem 1rem;padding-bottom:.5rem;border-bottom:1px solid light-dark(#bbb,#555)}.papers-bar>*{margin:0}
@media(max-width:33rem){.intro{gap:.8rem}.intro p{line-height:1.35}.mascot img{width:72px;height:72px}}
.papers{list-style:none;padding:0}.papers li{margin:0 0 1.1rem}.papers li div{font-size:16px;color:light-dark(#555,#aaa)}
h3{font-size:1.1rem;margin:1.5rem 0 .75rem}
.category{font-style:italic}
.filter select{font:inherit;max-width:100%}
math[display="block"]{display:block;overflow-x:auto;padding:.25em 0}
.links{margin:0}
@media(pointer:coarse){.paper-title,.links a{display:inline-flex;align-items:center;min-height:44px;min-width:44px}.filter select{min-height:44px}
.links{display:flex;flex-wrap:wrap;align-items:center;gap:0 .5rem}}"""


PAPER_STYLE = """
.site,.paper-links,.records{display:flex;flex-wrap:wrap;align-items:center;gap:0 .4rem}
.site a,.paper-pdf{display:inline-flex;align-items:center;gap:.4rem}.site img{width:26px;height:26px}
.site{margin-bottom:1.1rem}.byline{margin:.5rem 0 1rem}
.paper-pdf{font-weight:bold;gap:.2rem}.paper-pdf img{width:33px;height:23px}
@media(max-width:33rem){.records{flex-basis:100%}.before-records{display:none}}
.records a{min-width:0}
.abstract-text{overflow-x:auto;overflow-y:hidden}.abstract-text>:first-child{margin-top:0}"""

FIGURE_STYLE = """
.paper-figure{margin:1.5rem 0}
.paper-figure img{display:block;max-width:100%;height:auto;background:light-dark(transparent,white)}
@media(prefers-color-scheme:light){.paper-figure img{mix-blend-mode:multiply}}
.paper-figure figcaption{font-size:.9rem;margin-top:.5rem}"""


def summary_html(summary, credit):
    if not credit:
        return html.escape(summary)
    plain, _ = summary_parts(summary, credit)
    url, label, timeline = (html.escape(credit[key]) for key in ("url", "label", "timeline"))
    return f'{html.escape(plain)} <br><br><a href="{url}">{label}</a> {timeline}'


def version_date(day):
    published = date.fromisoformat(day)
    months = ("Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec")
    return f"{months[published.month - 1]} {published.day}, {published.year}"


def version_date_line(version, *, updated=False, show_number=False):
    day = version["date"]
    published = f'<time datetime="{day}">{version_date(day)}</time>'
    if updated:
        return f'<span class="update-date">updated {published} (v{version["number"]})</span>'
    number = f' (v{version["number"]})' if show_number else ""
    return f'<span class="publication-date">{published}{number}</span>'


class AbstractHTML(HTMLParser):
    """Keep basic public abstract formatting, without attributes or assets."""
    allowed = {"p", "br", "em", "strong", "b", "i", "sub", "sup", "ul", "ol", "li", "code"}
    blocked = {"script", "style", "iframe", "object", "svg"}

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.parts = []
        self.hidden = 0

    def handle_starttag(self, tag, attrs):
        if tag in self.blocked:
            self.hidden += 1
        elif not self.hidden and tag in self.allowed:
            self.parts.append("<" + tag + ">")

    def handle_endtag(self, tag):
        if tag in self.blocked:
            self.hidden = max(0, self.hidden - 1)
        elif not self.hidden and tag in self.allowed and tag != "br":
            self.parts.append("</" + tag + ">")

    def handle_data(self, text):
        if not self.hidden:
            self.parts.append(html.escape(text))


def abstract_html(source):
    parser = AbstractHTML()
    parser.feed(source)
    parser.close()
    return "".join(parser.parts)


def paper_abstract(source):
    abstract = abstract_html(source)
    without_credit, count = AI_CREDIT_LINE.subn("", abstract)
    text = html.unescape(re.sub(r"<[^>]+>", "", without_credit))
    text = " ".join(text.split())
    if not text and not count:
        raise ValueError("Missing Zenodo abstract")
    if AUTHOR_AI_ATTRIBUTION.search(text):
        return without_credit, False
    return (abstract if count else abstract + f"<p>{AI_CREDIT_HTML}</p>"), True


# Keeps the chosen category in the address (#number-theory) for reloads and links.
FILTER_SCRIPT = """(() => {
const menu = document.querySelector(".filter select");
const read = () => {
  const key = location.hash.slice(1);
  menu.value = [...menu.options].some(option => option.value === key) ? key : "all";
};
read();
addEventListener("hashchange", read);
menu.addEventListener("change", () => history.replaceState(null, "",
  menu.value === "all" ? location.pathname + location.search : "#" + menu.value));
})()"""


def display_name(author):
    """Turn Zenodo's "Family, Given" into "Given Family" for the page; citation tags keep Zenodo's form."""
    family, comma, given = author.partition(", ")
    return f"{given} {family}" if comma else author


def hexagon_url(paper):
    """Return the paper's Hexagon page, which shows its newest version, or "" if it has none."""
    identifier = paper.get("hexagon_id", "")
    if identifier and not re.fullmatch(r"\d{4}\.\d{5}", identifier):
        raise ValueError(f"Invalid Hexagon ID for {paper['slug']}: {identifier}")
    return "https://hexagonmath.org/abs/" + identifier if identifier else ""


def category_id(category):
    return re.sub(r"[^a-z0-9]+", "-", category.lower()).strip("-")


def category_filter(papers):
    """Return the category menu and the styles that hide other papers."""
    counts = sorted(Counter(paper["category"] for paper in papers if paper["category"]).items())
    options = f'<option value="all" selected>All ({len(papers)})</option>' + "".join(
        f'<option value="{category_id(name)}">{html.escape(name)} ({count})</option>' for name, count in counts)
    menu = f'<p class="filter"><label>Category: <select autocomplete="off">{options}</select></label></p>'
    style = "".join(
        f'\nmain:has(option[value="{key}"]:checked) :is(.papers li:not(.{key}),.month:not(:has(.{key}))){{display:none}}'
        for key in (category_id(name) for name, _ in counts))
    return menu, style


def analytics_attributes():
    return {"type": "module", "src": "https://static.cloudflareinsights.com/beacon.min.js",
            "data-cf-beacon": json.dumps({"token": ANALYTICS_TOKEN})}


def analytics_script():
    if not ANALYTICS_TOKEN:
        return ""
    if not re.fullmatch(r"[0-9a-f]{32}", ANALYTICS_TOKEN):
        raise ValueError("ANALYTICS_TOKEN must be 32 lowercase hexadecimal characters")
    attributes = " ".join(f'{name}="{html.escape(value, quote=True)}"'
                          for name, value in analytics_attributes().items())
    return f"<script {attributes}></script>"


def document(title, body, tags=(), extra_style="", script="", head="", root=""):
    meta = "\n".join(f'<meta name="{name}" content="{html.escape(value, quote=True)}">'
                     for name, value in tags)
    inline = f"<script>{script}</script>" if script else ""
    return (f'<!doctype html>\n<html lang="en"><head><meta charset="utf-8">\n'
            f'<meta name="viewport" content="width=device-width,initial-scale=1">\n'
            f'<title>{html.escape(title)}</title>\n{meta}\n'
            f'<link rel="icon" href="{root}{ICON_FILE}">\n'
            f'<style>{STYLE}{extra_style}</style>\n'
            f'{head}</head><body><main>{render_html(body)}</main>{inline}{analytics_script()}</body></html>\n')


def load_papers(manifest):
    papers = json.loads(manifest.read_text(encoding="utf-8"))
    if not papers:
        raise ValueError("No papers in " + manifest.name)
    return sorted(papers, key=lambda p: (p["first_version_date"], p["slug"]), reverse=True)


def displayed_versions(paper):
    versions = paper["versions"]
    return versions if len(versions) == 1 else [versions[0], versions[-1]]


def check_recorded(checkout, papers):
    """Every Zenodo DOI in a result's README must be in papers.json. Unpublished results are skipped."""
    known = {paper["slug"]: {v["doi"] for v in paper["versions"]} for paper in papers}
    missing = []
    for readme in sorted((checkout / "results").glob("*/README.md")):
        slug = readme.parent.name
        for doi in ARCHIVED.findall(readme.read_text(encoding="utf-8")):
            if doi not in known.get(slug, ()):
                missing.append(f"{slug} ({doi}): run python3 site/update_paper.py {slug} and commit site/papers.json")
    if missing:
        raise ValueError("Published papers missing from papers.json:\n" + "\n".join(missing))


def paper_pdf(checkout, paper):
    """Return the published PDF: the current file, or the tagged one while a new version is being released."""
    slug = paper["slug"]
    path = f"results/{slug}/paper/paper.pdf"
    current = checkout / path
    candidates = [current.read_bytes()] if current.is_file() else []
    if not candidates or hashlib.md5(candidates[0]).hexdigest() != paper["pdf_md5"]:
        candidates += tagged_files(checkout, slug, path)
    for data in candidates:
        if data.startswith(b"%PDF-") and len(data) == paper["pdf_size"] and hashlib.md5(data).hexdigest() == paper["pdf_md5"]:
            return data
    raise ValueError(f"No PDF for {slug} matches papers.json; if a new version is on Zenodo, "
                     f"run python3 site/update_paper.py {slug}")


def paper_figure(checkout, slug, folder):
    entry = figure_entry(checkout, slug)
    if entry is None:
        return ""
    try:
        data = read_figure(checkout, slug, entry)
    except (OSError, ValueError) as error:
        print(f"WARNING: Skipping figure for {slug}: {error}", file=sys.stderr)
        return ""
    (folder / FIGURE_FILE).write_bytes(data)
    alt, caption = html.escape(entry["alt"], quote=True), html.escape(entry["caption"])
    return (f'<figure class="paper-figure"><img src="{FIGURE_FILE}" alt="{alt}">'
            f'<figcaption>{caption}</figcaption></figure>')


def build(checkout, output, base_url, manifest):
    parsed = urlsplit(base_url)
    if (parsed.scheme not in ("http", "https") or not parsed.hostname
            or parsed.username or parsed.password or parsed.query or parsed.fragment
            or re.search(r"[\s<>\"\\]", base_url)):
        raise ValueError("--base-url must be an absolute HTTP(S) URL without query or fragment")
    base_url = base_url.rstrip("/") + "/"
    if output.exists() and any(output.iterdir()):
        raise ValueError("Output directory must be empty (use a fresh output directory)")
    papers = load_papers(manifest)
    check_recorded(checkout, papers)
    release_links = paper_release_links(checkout, (paper["slug"] for paper in papers))
    summaries = paper_summaries(checkout, (paper["slug"] for paper in papers))
    concurrent = concurrent_work(checkout)
    output.mkdir(parents=True, exist_ok=True)
    listing, locations, warnings = [], [base_url], []
    month = None
    credits = 0
    for paper in papers:
        slug, title = paper["slug"], paper["title"]
        folder = output / "papers" / slug
        folder.mkdir(parents=True)
        (folder / (slug + ".pdf")).write_bytes(paper_pdf(checkout, paper))
        page_url = base_url + "papers/" + slug + "/"
        tags = [("citation_title", title)]
        tags += [("citation_author", author) for author in paper["authors"]]
        tags += [("citation_publication_date", paper["first_version_date"].replace("-", "/")),
                 ("citation_pdf_url", page_url + slug + ".pdf"),
                 ("citation_doi", paper["concept_doi"]), ("citation_publisher", "Zenodo")]
        doi_url = DOI_BASE + paper["concept_doi"]
        figure = paper_figure(checkout, slug, folder)
        release_url = release_links.get(slug)
        code_link = f' · <a href="{release_url}">Code and proofs</a>' if release_url else ""
        versions = displayed_versions(paper)
        multiple_versions = len(versions) > 1
        published = version_date_line(versions[0], show_number=multiple_versions)
        updated = ", " + version_date_line(versions[1], updated=True) if multiple_versions else ""
        doi_link = f'<a class="paper-doi" href="{doi_url}">DOI</a>'
        hexagon = hexagon_url(paper)
        hexagon_link = f' · <a href="{hexagon}">Hexagon</a>' if hexagon else ""
        pdf_link = f'<a class="paper-pdf" href="{slug}.pdf">{PDF_LINK_LABEL}{BOOK_IMAGE}</a>'
        abstract, kept_credit = paper_abstract(paper["abstract"])
        credits += kept_credit
        body = ('<nav class="links site" aria-label="Site">' + SITE_LINKS + '</nav>'
                f'<h1>{html.escape(title)}</h1><p class="byline"><span class="authors">{html.escape(", ".join(map(display_name, paper["authors"])))}</span> · '
                f'{published}{updated}</p><p class="links paper-links">{pdf_link} <span class="before-records">·</span> '
                f'<span class="records">{doi_link}{hexagon_link}{code_link}</span></p><hr>'
                '<section class="paper-summary" aria-labelledby="paper-summary-heading">'
                '<h2 id="paper-summary-heading">In short</h2>'
                f'<p class="summary-text">{summary_html(summaries[slug], concurrent.get(slug))}</p></section>'
                '<section aria-labelledby="paper-abstract-heading">'
                '<h2 id="paper-abstract-heading">Abstract</h2>'
                f'<div class="abstract-text">{abstract}</div></section>{figure}')
        extra_style = PAPER_STYLE + (FIGURE_STYLE if figure else "")
        (folder / "index.html").write_text(document(title, body, tags, extra_style, root="../../"), encoding="utf-8")
        day = date.fromisoformat(paper["first_version_date"])
        if month != (day.year, day.month):
            listing.append(("</ul></section>" if month else "")
                           + f'<section class="month"><h3>{day:%B %Y}</h3><ul class="papers">')
            month = (day.year, day.month)
        category = paper["category"]
        if not category:
            warnings.append("No category in papers.json: " + slug)
        label = f'<span class="category">{html.escape(category)}</span> · ' if category else ""
        listing.append(f'<li class="{category_id(category)}"><a class="paper-title" href="papers/{slug}/"><span>{html.escape(title)}</span></a>'
                       f'<div>{label}<time datetime="{day.isoformat()}">{day:%b} {day.day}</time></div></li>')
        locations.append(page_url)
        words = len(summary_parts(summaries[slug], concurrent.get(slug))[0].split())
        if words > MAX_SUMMARY_WORDS:
            warnings.append(f"Summary exceeds {MAX_SUMMARY_WORDS} words: {slug} ({words})")
        if paper["pdf_size"] > MAX_PDF:
            warnings.append(f"PDF exceeds 5 MB: {slug} ({paper['pdf_size']} bytes)")
    menu, filter_style = category_filter(papers)
    for name in IMAGE_FILES:
        shutil.copyfile(Path(__file__).with_name(name), output / name)
    index = (f'<header class="intro"><figure class="mascot"><img src="{MASCOT_FILE}" alt="{MASCOT_ALT}"></figure>'
             f'<div><h1>Clank Lab</h1><p>{html.escape(SITE_CREDIT)}</p>'
             f'<p class="links"><a href="{ORCID_URL}">ORCID</a> · <a href="{HEXAGONMATH_URL}">Hexagon</a></p></div></header>'
             f'<div class="papers-bar"><h2 id="papers">Papers</h2>{menu}</div>'
             + "\n".join(listing) + "</ul></section>")
    (output / "index.html").write_text(document("Clank Lab", index, extra_style=filter_style, script=FILTER_SCRIPT, head=FEED_LINK), encoding="utf-8")
    (output / FEED_FILE).write_text(feed_xml(papers, base_url, summaries, concurrent, display_name), encoding="utf-8")
    (output / "robots.txt").write_text(f"User-agent: *\nAllow: /\nSitemap: {base_url}sitemap.xml\n", encoding="utf-8")
    sitemap = '<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
    sitemap += "".join("<url><loc>" + html.escape(url) + "</loc></url>\n" for url in locations) + "</urlset>\n"
    (output / "sitemap.xml").write_text(sitemap, encoding="utf-8")
    largest = max(papers, key=lambda p: p["pdf_size"])
    print(f"Standalone AI credit: {credits} kept; {len(papers) - credits} omitted")
    print(f"Built {len(papers)} papers; largest PDF: {largest['pdf_size']:,} bytes ({largest['slug']}); warnings: {len(warnings)}")
    for warning in warnings:
        print("WARNING: " + warning)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="Public clank-lab checkout containing results/*/paper/paper.pdf")
    parser.add_argument("output", type=Path, help="Empty output directory")
    parser.add_argument("--base-url", default=BASE_URL, help="Public site root (default: %(default)s)")
    parser.add_argument("--manifest", type=Path, default=Path(__file__).with_name("papers.json"))
    args = parser.parse_args()
    try:
        build(args.checkout, args.output, args.base_url, args.manifest)
    except (OSError, ValueError, KeyError) as error:
        parser.exit(1, f"Build failed: {error}\n")


if __name__ == "__main__":
    main()
