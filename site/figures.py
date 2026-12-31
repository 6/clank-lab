"""Find each paper's figure and verify that the SVG is safe to publish."""

import hashlib
import html
import json
from pathlib import Path
import re
import xml.etree.ElementTree as ET

FIGURES = json.loads(Path(__file__).with_name("figures.json").read_text(encoding="utf-8"))
FIGURE_FILE = "figure.svg"
README_IMAGE = re.compile(r'!\[([^\]]*)\]\(([^)\s]+)\)|<img\b[^>]*>')
SVG = "{http://www.w3.org/2000/svg}"


def figure_entry(checkout, slug):
    """Return the figures.json entry, else the first SVG in the result's README with its alt text as the caption."""
    if slug in FIGURES:
        return FIGURES[slug]
    folder = checkout / "results" / slug
    if not (folder / "README.md").is_file():
        return None
    for match in README_IMAGE.finditer((folder / "README.md").read_text(encoding="utf-8")):
        alt, path = match[1], match[2]
        if path is None:
            attributes = dict(re.findall(r'(\w+)="([^"]*)"', match[0]))
            alt, path = html.unescape(attributes.get("alt", "")), attributes.get("src", "")
        source = (folder / path).resolve()
        if (path.endswith(".svg") and "://" not in path and alt.strip()
                and folder.resolve() in source.parents and source.is_file()):
            return {"path": path, "alt": alt.strip(), "caption": alt.strip(),
                    "sha256": hashlib.sha256(source.read_bytes()).hexdigest()}
    return None


def verify_figure(data, entry):
    if hashlib.sha256(data).hexdigest() != entry["sha256"]:
        raise ValueError("SVG SHA-256 mismatch")
    if b"<!ENTITY" in data or re.search(rb"<\?(?!xml\s)", data):
        raise ValueError("Unexpected SVG entity or processing instruction")
    try:
        root = ET.fromstring(data)
    except ET.ParseError as error:
        raise ValueError("Invalid SVG") from error
    if root.tag != SVG + "svg":
        raise ValueError("Invalid SVG root")
    for element in root.iter():
        tag = element.tag.rsplit("}", 1)[-1].lower()
        if tag in {"script", "foreignobject", "a", "animate", "animatetransform", "animatemotion", "set"}:
            raise ValueError("Unexpected active SVG element")
        for attr, value in element.attrib.items():
            name = attr.rsplit("}", 1)[-1].lower()
            if name.startswith("on"):
                raise ValueError("Unexpected SVG event handler")
            if name == "href" and not (
                re.fullmatch(r"#[\w.-]+", value)
                or tag == "image" and re.fullmatch(r"data:image/png;base64,[a-zA-Z0-9+/=\s]+", value)
            ):
                raise ValueError("Unexpected SVG reference")


def read_figure(checkout, slug, entry):
    """Read an entry's path in the result's folder, or site/figures/<slug>.svg if it has none."""
    source = checkout / "results" / slug / entry["path"] if "path" in entry else checkout / "site" / "figures" / f"{slug}.svg"
    data = source.read_bytes()
    verify_figure(data, entry)
    return data
