#!/usr/bin/env python3
"""Check a generated paper site against papers.json, without network access (Python 3.9+)."""

import argparse
from collections import defaultdict
from datetime import date
import hashlib
import html
from html.parser import HTMLParser
import ipaddress
import json
from pathlib import Path
import re
import shutil
import subprocess
import unicodedata
from urllib.parse import unquote, urlsplit
import xml.etree.ElementTree as ET

import build
from build import (BOOK_IMAGE, DOI_BASE, HEXAGONMATH_URL, ICON_FILE, IMAGE_FILES, MASCOT_ALT, MASCOT_FILE,
                   MASCOT_IMAGE, ORCID_URL, PDF_LINK_LABEL, SITE_CREDIT,
                   check_recorded, displayed_versions, paper_abstract, version_date)
from feed import FEED_FILE, FEED_LINK, feed_xml
from figures import FIGURE_FILE, figure_entry, verify_figure
from maths import has_math, split_math
from releases import paper_release_links
from summaries import concurrent_work, paper_summaries, summary_parts

MAX_PDF = 5_000_000
BASE_URL = "https://clanklab.org/"
FORBIDDEN = {
    "run identifier": r"\b(?=[0-9a-f]{12}\b)(?=[0-9a-f]*[a-f])[0-9a-f]{12}\b|\b[0-9a-f]{8}(?:-[0-9a-f]{4}){3}-[0-9a-f]{12}\b|\brun[_ -]?id\s*[:=]\s*\S+",
    "private path": r"(?:/(?:home|Users|root|tmp|private|var|mnt|opt|workspace|workspaces)/|[a-z]:[\\/](?:Users|Windows)[\\/]|file://|~/)",
    "private hostname": r"\b(?:localhost|[\w-]+(?:\.[\w-]+)*\.(?:internal|local|lan|private|intranet))\b",
    "email address": r"[\w.!#$%&'*+/=?^`{|}~-]+@[\w-]+(?:\.[\w-]+)+",
}


# Nekovář's numbered references in the published mock-plectic paper.
# Match only the two full citation spans in that exact PDF.
IPV4_CITATION_SPANS = {
    "c29d979925b33f7981d98127c30396c23e4bd4982a7d82c5fff5cc5f5fbd4ce4": (
        r"\[10,\s+10\.3\.5\.1\.1–5,\s+10\.7\.11\.1–7\]",
        r"\[10,\s+10\.3\.5\.7–8,\s+10\.6\.6–8\]",
    ),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


class Page(HTMLParser):
    def __init__(self, source):
        super().__init__(convert_charrefs=True)
        self.in_head = False
        self.in_body = False
        self.headings = []
        self.in_heading = False
        self.meta = defaultdict(list)
        self.links = []
        self.dates = []
        self.version_dates = []
        self.version_entry = None
        self.paper_sections = []
        self.paper_section = None
        self.body = []
        self.text = []
        self.attributes = []
        self.styles = 0
        self.beacons = 0
        self.feeds = 0
        self.icons = []
        self.decorations = []
        self.images = []
        self.captions = []
        self.visible = []
        self.stack = []
        self.in_math = False
        self.in_annotation = False
        self.literal_dollar = False
        self.hidden = False
        self.math_count = 0
        self.annotations = 0
        self.unsafe = False
        self.inline_scripts = []
        self.feed(source)
        self.close()

    def handle_starttag(self, tag, attrs):
        attributes = dict(attrs)
        classes = attributes.get("class", "").split()
        self.stack.append((tag, self.in_math, self.in_annotation, self.literal_dollar, self.hidden,
                           self.version_entry, self.paper_section))
        if tag == "math":
            self.in_math = True
            self.math_count += 1
            self.visible.append("\n")
        if tag == "annotation" and self.in_math and attributes.get("encoding") == "application/x-tex":
            self.in_annotation = True
            self.annotations += 1
        if "tex-dollar" in classes:
            self.literal_dollar = True
            self.visible.append("\n")
        self.hidden |= tag in {"script", "style", "template"} or "hidden" in attributes
        self.attributes.extend(value for _, value in attrs if value)
        if tag == "head":
            self.in_head = True
        if tag == "body":
            self.in_body = True
        if tag == "h1":
            self.in_heading = True
            self.headings.append("")
        if tag == "meta" and self.in_head:
            self.meta[attributes.get("name", "")].append(attributes.get("content", ""))
        if tag == "a" and self.in_body:
            self.links.append(attributes.get("href", ""))
        if tag == "span" and self.in_body and not self.hidden and {"publication-date", "update-date"}.intersection(classes):
            self.version_entry = dict(classes=classes, dates=[], text="")
            self.version_dates.append(self.version_entry)
        if self.in_body and not self.hidden:
            section = None
            if tag == "h2":
                section = {"paper-summary-heading": "summary heading",
                           "paper-abstract-heading": "abstract heading"}.get(attributes.get("id"))
            elif tag == "p" and "summary-text" in classes:
                section = "summary"
            elif tag == "a" and "paper-pdf" in classes:
                section = "PDF link"
            elif tag == "a" and "paper-doi" in classes:
                section = "DOI link"
            elif tag == "div" and "abstract-text" in classes:
                section = "abstract"
            if section:
                self.paper_section = (section, [])
                self.paper_sections.append(self.paper_section)
        if tag == "time":
            value = attributes.get("datetime", "")
            self.dates.append(value)
            if self.version_entry is not None and not self.hidden:
                self.version_entry["dates"].append(value)
        self.styles += tag == "style"
        decoration = self.in_body and self.get_starttag_text() in {MASCOT_IMAGE, BOOK_IMAGE}
        if decoration:
            self.decorations.append(self.get_starttag_text())
        if tag == "img" and not decoration:
            self.unsafe |= (not self.in_body or self.hidden or not any(item[0] == "figure" for item in self.stack)
                            or len(attrs) != 2 or attributes.keys() != {"src", "alt"})
            self.images.append((attributes.get("src"), attributes.get("alt")))
        if tag == "figcaption":
            self.captions.append("")
        beacon = (tag == "script" and self.in_body and bool(build.ANALYTICS_TOKEN)
                  and len(attrs) == len(attributes) and attributes == build.analytics_attributes())
        self.beacons += beacon
        inline = tag == "script" and self.in_body and not attrs
        if inline:
            self.inline_scripts.append("")
        feed = tag == "link" and self.in_head and self.get_starttag_text() == FEED_LINK
        self.feeds += feed
        icon = tag == "link" and self.in_head and attrs[:1] == [("rel", "icon")] and len(attrs) == 2
        if icon:
            self.icons.append(attributes.get("href"))
        if not beacon and not inline and not feed and not icon and (tag in {"link", "script", "iframe", "object", "embed", "form", "video", "audio", "source"}
                or "katex-error" in classes
                or any(name.startswith("on") or (name in {"src", "srcset"} and tag != "img")
                       for name in attributes)):
            self.unsafe = True
        if tag in {"area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "param", "source", "track", "wbr"}:
            self.stack.pop()

    def handle_endtag(self, tag):
        for index in range(len(self.stack) - 1, -1, -1):
            if self.stack[index][0] == tag:
                (_, self.in_math, self.in_annotation, self.literal_dollar, self.hidden,
                 self.version_entry, self.paper_section) = self.stack[index]
                del self.stack[index:]
                break
        if tag == "head":
            self.in_head = False
        if tag == "body":
            self.in_body = False
        if tag == "h1":
            self.in_heading = False

    def handle_data(self, text):
        self.text.append(text)
        if self.stack and self.stack[-1][0] == "script" and self.inline_scripts:
            self.inline_scripts[-1] += text
        if any(item[0] == "figcaption" for item in self.stack):
            self.captions[-1] += text
        # Recover source text from MathML annotations for completeness checks.
        # MathML tokens repeat that content and are excluded here.
        if not self.in_math or self.in_annotation:
            semantic = r"\$" if self.literal_dollar else text
            if self.in_body:
                self.body.append(semantic)
            if self.in_heading:
                self.headings[-1] += semantic
            if self.paper_section and not self.hidden:
                self.paper_section[1].append(semantic)
        if self.in_body and not (self.in_math or self.literal_dollar or self.hidden):
            self.visible.append(text)
            if self.version_entry is not None:
                self.version_entry["text"] += text


def check_page(page, label, inline_scripts=()):
    require(page.inline_scripts == list(inline_scripts), "Unexpected or missing inline script in " + label)
    require(not page.unsafe and page.styles == 1, "Unexpected assets, script, or stylesheet in " + label)
    require(page.beacons == bool(build.ANALYTICS_TOKEN), "Missing or repeated analytics script in " + label)
    require(page.meta["viewport"] == ["width=device-width,initial-scale=1"], "Missing mobile viewport in " + label)
    require(not has_math("".join(page.visible)), "Unrendered math in visible text in " + label)
    require(page.math_count == page.annotations, "Missing math accessibility/source annotation in " + label)
    for name, values in page.meta.items():
        if name.startswith("citation_"):
            require(all(not re.search(r"</?[A-Za-z][^>]*>", value) for value in values),
                    "HTML in " + name + " in " + label)


def check_versions(page, versions, label):
    require(len(page.version_dates) == len(versions), "Incorrect number of version date lines in " + label)
    for role, version, line in zip(("publication", "update"), versions, page.version_dates):
        day = version["date"]
        expected_text = ("" if role == "publication" else "updated ") + version_date(day)
        if len(versions) > 1:
            expected_text += f' (v{version["number"]})'
        require(f"{role}-date" in line["classes"] and line["dates"] == [day]
                and " ".join(line["text"].split()) == expected_text, f"Incorrect {role} date line in {label}")
    require(page.dates == [version["date"] for version in versions], "Incorrect dates in " + label)


def source_text(nodes):
    # The page parser recovers TeX from MathML annotations, without the original delimiters.
    return "".join(raw if tex is None else tex for node in nodes for raw, tex, _ in split_math(node))


def check_paper_content(page, summary, zenodo_abstract, label):
    expected_sections = ["PDF link", "DOI link", "summary heading", "summary", "abstract heading", "abstract"]
    require([name for name, _ in page.paper_sections] == expected_sections,
            "Missing or misplaced DOI link, PDF link, summary, or abstract in " + label)
    pdf_link, doi_link, summary_heading, shown_summary, abstract_heading, shown_abstract = (
        " ".join("".join(parts).split()) for _, parts in page.paper_sections
    )
    require(summary_heading == "In short" and abstract_heading == "Abstract",
            "Incorrect summary or abstract heading in " + label)
    require(shown_summary == " ".join(source_text([summary]).split()),
            "Summary differs from source in " + label)
    require(doi_link == "DOI", "Incorrect DOI link label in " + label)
    require(pdf_link == PDF_LINK_LABEL, "Incorrect PDF link label in " + label)
    expected_abstract, kept_credit = paper_abstract(zenodo_abstract)
    require(shown_abstract == " ".join(source_text(Page(expected_abstract).text).split()),
            "Abstract or AI credit differs from papers.json in " + label)
    return kept_credit


def normal(text):
    # Ignore layout, accents, TeX punctuation, and PDF ligatures; keep every letter/digit.
    text = unicodedata.normalize("NFKD", text).casefold()
    return "".join(char for char in text if char.isalnum())


def read_deny(path):
    # One regex per line; blank lines and lines starting with # are ignored.
    patterns = []
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if line.strip() and not line.lstrip().startswith("#"):
            patterns.append((f"{path.name} line {number}", re.compile(line.strip(), re.IGNORECASE)))
    require(bool(patterns), "Deny file has no patterns")
    return patterns


def scan(text, label, deny=(), *, pdf_sha256=None):
    # The public profile URL contains an ID that resembles a private run identifier.
    decoded = unquote(html.unescape(text)).replace(HEXAGONMATH_URL, " ")
    for kind, pattern in FORBIDDEN.items():
        require(not re.search(pattern, decoded, re.IGNORECASE), f"Privacy scan: {kind} in {label}")
    for kind, pattern in deny:
        require(not pattern.search(decoded), f"Privacy scan: {kind} in {label}")
    ipv4_text = decoded
    for citation in IPV4_CITATION_SPANS.get(pdf_sha256, ()):
        ipv4_text = re.sub(citation, " ", ipv4_text)
    for value in re.findall(r"(?<![\d.])(?:\d{1,3}\.){3}\d{1,3}(?![\d.])", ipv4_text):
        try:
            address = ipaddress.ip_address(value)
        except ValueError:
            continue
        require(address.is_global, f"Privacy scan: private IP address in {label}")
    for value in re.findall(r"\[([0-9a-f:]+)\]", decoded, re.IGNORECASE):
        try:
            address = ipaddress.ip_address(value)
        except ValueError:
            continue
        require(address.is_global, f"Privacy scan: private IP address in {label}")


def pdf_text(tool, path, first_page=False):
    args = [tool, "-enc", "UTF-8"]
    if first_page:
        args += ["-f", "1", "-l", "1"]
    result = subprocess.run(args + [str(path), "-"], capture_output=True, timeout=60)
    require(result.returncode == 0, "pdftotext failed for " + path.name)
    return result.stdout.decode("utf-8")


def check(output, base_url, manifest, screenshots=None, deny=(), checkout=None):
    if checkout is None:
        checkout = Path(__file__).resolve().parents[1]
    base_url = base_url.rstrip("/") + "/"
    base = urlsplit(base_url)
    require(base.scheme in {"http", "https"} and base.hostname and not base.query
            and not base.fragment and not base.username and not base.password,
            "Invalid --base-url")
    papers = json.loads(manifest.read_text(encoding="utf-8"))
    require(bool(papers), "Manifest has no papers")
    slugs = [paper["slug"] for paper in papers]
    require(len(set(slugs)) == len(slugs), "Duplicate manifest slug")
    require(len({p["concept_doi"] for p in papers}) == len(papers), "Duplicate concept DOI")
    check_recorded(checkout, papers)
    release_links = paper_release_links(checkout, slugs)
    summaries = paper_summaries(checkout, slugs)
    concurrent = concurrent_work(checkout)
    expected_pages = {"index.html"} | {f"papers/{slug}/index.html" for slug in slugs}
    expected_pdfs = {f"papers/{slug}/{slug}.pdf" for slug in slugs}
    expected_files = expected_pages | expected_pdfs | {"robots.txt", "sitemap.xml", FEED_FILE, *IMAGE_FILES}
    actual_files = {p.relative_to(output).as_posix() for p in output.rglob("*") if p.is_file()}
    require(expected_files <= actual_files, "Missing generated site files")
    tool = shutil.which("pdftotext")
    warnings = [] if tool else ["pdftotext unavailable: PDF title and extracted full-text privacy checks skipped"]
    pages = {}
    for path in sorted(output.rglob("*")):
        label = path.relative_to(output).as_posix()
        require(not path.is_symlink(), "Unexpected symlink in output")
        scan(label, "output filename", deny)
        if not path.is_file() or path.suffix == ".pdf" or label in IMAGE_FILES:
            continue
        source = path.read_text(encoding="utf-8")
        scan(source, label, deny)
        if path.suffix == ".html":
            page = Page(source)
            scan(" ".join(page.text + page.attributes), label, deny)
            check_page(page, label, [build.FILTER_SCRIPT] if label == "index.html" else ())
            require(not re.search(r"@import|url\s*\(", source, re.IGNORECASE), "External stylesheet asset in " + label)
            pages[label] = page
    index = pages["index.html"]
    require([label for label, page in pages.items() if page.feeds] == ["index.html"] and index.feeds == 1,
            "The index alone must advertise the feed")
    require(index.images == [(MASCOT_FILE, MASCOT_ALT)] and not index.captions, "Unexpected figure on index")
    for name in IMAGE_FILES:
        require((output / name).read_bytes() == Path(__file__).with_name(name).read_bytes(), name + " differs from source")
    require(index.icons == [ICON_FILE] and not index.decorations, "Incorrect icon or images on the index")
    require(SITE_CREDIT in index.visible, "Missing AI credit on the index")
    ordered = sorted(papers, key=lambda p: (p["first_version_date"], p["slug"]), reverse=True)
    links = [f"papers/{p['slug']}/" for p in ordered]
    require('<h2 id="papers">' in (output / "index.html").read_text(encoding="utf-8"), "Missing papers anchor on index")
    require(index.links == [ORCID_URL, HEXAGONMATH_URL] + links, "Index profile or title links missing or not newest first")
    require(index.dates == [p["first_version_date"] for p in ordered], "Incorrect index dates")
    menu, _ = build.category_filter(papers)
    require(menu in (output / "index.html").read_text(encoding="utf-8"), "Incorrect category filter on index")
    largest = (0, "")
    credits = 0
    for paper in papers:
        slug, title = paper["slug"], paper["title"]
        label = f"papers/{slug}/index.html"
        require(re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", slug), "Invalid result folder slug")
        doi_match = re.fullmatch(r"10\.5281/zenodo\.(\d+)", paper["concept_doi"])
        require(doi_match, "Invalid Zenodo concept DOI")
        day = date.fromisoformat(paper["first_version_date"]).isoformat()
        versions = displayed_versions(paper)
        require(versions[-1]["record_id"] == paper["latest_record_id"] and versions[0]["date"] == day,
                "Inconsistent version history in papers.json for " + slug)
        page_url = base_url + f"papers/{slug}/"
        pdf_url = page_url + slug + ".pdf"
        page = pages[label]
        wanted = {"citation_title": [title], "citation_author": paper["authors"],
                  "citation_publication_date": [day.replace("-", "/")],
                  "citation_pdf_url": [pdf_url], "citation_doi": [paper["concept_doi"]],
                  "citation_publisher": ["Zenodo"]}
        require(bool(paper["authors"]), "No authors for " + label)
        for name, values in wanted.items():
            require(page.meta[name] == values, f"Incorrect {name} in {label}")
        require(len(page.headings) == 1 and normal(page.headings[0]) == normal(title), "Incorrect visible title in " + label)
        check_versions(page, versions, label)
        credit = concurrent.get(slug)
        summary, note = summary_parts(summaries[slug], credit)
        expected_summary = summary + " " + note if note else summary
        credits += check_paper_content(page, expected_summary, paper["abstract"], label)
        doi_url = DOI_BASE + paper["concept_doi"]
        entry = figure_entry(checkout, slug)
        require(entry is not None or not (page.images or page.captions), "Unlisted figure in " + label)
        if entry is not None:
            require(page.images == [(FIGURE_FILE, entry["alt"])] and entry["alt"].strip(),
                    "Missing or incorrect figure image or alt text in " + label)
            require(page.captions == [entry["caption"]], "Missing or incorrect figure caption in " + label)
            relative_figure = f"papers/{slug}/{FIGURE_FILE}"
            try:
                verify_figure((output / relative_figure).read_bytes(), entry)
            except ValueError as error:
                raise ValueError(f"{relative_figure}: {error}") from error
            expected_files.add(relative_figure)
        visible = normal(" ".join(page.body))
        require(all(normal(build.display_name(author)) in visible for author in paper["authors"]), "Missing visible author in " + label)
        require(page.icons == ["../../" + ICON_FILE] and page.decorations == [MASCOT_IMAGE, BOOK_IMAGE],
                "Incorrect icon or images in " + label)
        expected_links = ["../../", "../../#papers", slug + ".pdf", doi_url]
        if paper.get("hexagon_id"):
            expected_links.append(build.hexagon_url(paper))
        if slug in release_links:
            expected_links.append(release_links[slug])
        if credit:
            expected_links.append(credit["url"])
        require(page.links == expected_links, "Incorrect paper links in " + label)
        parsed = urlsplit(page.meta["citation_pdf_url"][0])
        require(parsed.scheme == base.scheme and parsed.netloc == base.netloc
                and parsed.path.rsplit("/", 1)[0] == urlsplit(page_url).path.rstrip("/")
                and not parsed.query and not parsed.fragment, "PDF URL must be absolute and in the page directory")
        relative = unquote(parsed.path[len(base.path):])
        pdf = output / relative
        require(pdf.resolve() == (output / "papers" / slug / (slug + ".pdf")).resolve()
                and pdf.is_file(), "PDF URL does not resolve to the adjacent PDF")
        size = pdf.stat().st_size
        require(size <= MAX_PDF, f"PDF exceeds 5 MB: {slug} ({size} bytes)")
        require(size == paper["pdf_size"], "PDF size differs from manifest: " + slug)
        data = pdf.read_bytes()
        require(data.startswith(b"%PDF-"), "Not a PDF: " + slug)
        require(hashlib.md5(data).hexdigest() == paper["pdf_md5"], "PDF MD5 differs from manifest: " + slug)
        if tool:
            first = pdf_text(tool, pdf, first_page=True)
            require(normal(title) in normal(first), "Title absent from PDF page 1: " + slug)
            scan(pdf_text(tool, pdf), "PDF text: " + slug, deny,
                 pdf_sha256=hashlib.sha256(data).hexdigest())
        largest = max(largest, (size, slug))
    require(actual_files == expected_files, "Generated file inventory differs from manifest")
    expected_urls = {base_url} | {base_url + f"papers/{slug}/" for slug in slugs}
    tree = ET.parse(output / "sitemap.xml")
    urls = [node.text for node in tree.findall("{*}url/{*}loc")]
    require(len(urls) == len(expected_urls) and set(urls) == expected_urls, "Sitemap differs from paper inventory")
    require((output / FEED_FILE).read_text(encoding="utf-8")
            == feed_xml(ordered, base_url, summaries, concurrent, build.display_name), "Feed differs from the papers")
    robots = (output / "robots.txt").read_text(encoding="utf-8")
    require(robots == f"User-agent: *\nAllow: /\nSitemap: {base_url}sitemap.xml\n",
            "robots.txt must allow all crawling and advertise the sitemap")
    print(f"Content PASS: {len(papers)} summaries match their source; standalone AI credit: {credits} kept, {len(papers) - credits} omitted")
    if screenshots is not None:
        require(output.resolve() != screenshots.resolve() and output.resolve() not in screenshots.resolve().parents,
                "Save screenshots outside the generated site")
        node = shutil.which("node")
        if node is None:
            warnings.append("Node unavailable: mobile render skipped")
        else:
            script = Path(__file__).resolve().with_name("mobile-check.cjs")
            slug = max(papers, key=lambda paper: len(paper["title"]))["slug"]
            result = subprocess.run([node, str(script), str(output.resolve()), slug, str(screenshots.resolve())],
                                    capture_output=True, text=True, timeout=60)
            if result.returncode == 77:
                warnings.append(result.stdout.strip())
            else:
                require(result.returncode == 0, "Mobile render failed: " + result.stderr.strip())
                print(result.stdout.strip())
    print(f"PASS: {len(papers)} papers; largest PDF: {largest[0]:,} bytes ({largest[1]}); warnings: {len(warnings)}")
    for warning in warnings:
        print("WARNING: " + warning)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--checkout", type=Path, help="Public Git checkout with release tags (default: this script's repository)")
    parser.add_argument("--base-url", default=BASE_URL)
    parser.add_argument("--manifest", type=Path, default=Path(__file__).with_name("papers.json"))
    parser.add_argument("--deny-file", type=Path, help="Optional extra privacy patterns, one regex per line, kept outside the public copy")
    parser.add_argument("--screenshots", type=Path, help="Optional 375px Chromium check; save screenshots outside the site (Node and Playwright required)")
    args = parser.parse_args()
    try:
        deny = read_deny(args.deny_file) if args.deny_file else ()
        check(args.output, args.base_url, args.manifest, args.screenshots, deny, args.checkout)
    except (OSError, ValueError, KeyError, subprocess.TimeoutExpired, ET.ParseError) as error:
        parser.exit(1, f"Check failed: {error}\n")


if __name__ == "__main__":
    main()
