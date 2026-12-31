#!/usr/bin/env python3
"""Update site/papers.json from Zenodo after a paper is published or its record is edited."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

from build import ARCHIVED
from zenodo import (API, ORCID, fetch, fetch_records, manifest_entry, public_papers, records, version_entry,
                    version_history, version_relation)


# Default category by MSC 2020 area. Graph theory (05C) is split from the rest of 05.
AREAS = {
    "05C": "Graph theory", "05": "Combinatorics", "06": "Combinatorics", "68R15": "Combinatorics",
    "08": "Algebra", "13": "Algebra", "15": "Algebra", "16": "Algebra", "17": "Algebra", "18": "Algebra", "19": "Algebra",
    "11": "Number theory", "12": "Number theory", "14": "Algebraic geometry", "20": "Group theory", "22": "Group theory",
    "26": "Analysis", "28": "Analysis", "30": "Analysis", "31": "Analysis", "32": "Analysis", "33": "Analysis",
    "40": "Analysis", "41": "Analysis", "42": "Analysis", "43": "Analysis", "44": "Analysis", "45": "Analysis",
    "46": "Analysis", "47": "Analysis", "49": "Analysis", "34": "Differential equations", "35": "Differential equations",
    "37": "Dynamical systems", "51": "Geometry", "52": "Geometry", "53": "Geometry", "54": "Topology", "55": "Topology",
    "57": "Topology", "58": "Topology", "60": "Probability", "82": "Probability", "62": "Statistics",
    "68": "Theoretical computer science", "94": "Theoretical computer science", "91": "Game theory", "70": "Physics", "76": "Physics",
    "78": "Physics", "80": "Physics", "81": "Physics", "83": "Physics", "85": "Astronomy", "92": "Biology",
}


def default_category(record, tex):
    """Return the category of the first MSC 2020 code in the Zenodo keywords or the paper, or ""."""
    source = " ".join(k for k in record["metadata"].get("keywords", []) if "MSC" in k)
    if not source and tex.is_file():
        source = tex.read_text(encoding="utf-8")
    code = re.search(r"(?:MSC|subjclass|Mathematics Subject Classification)[\s\S]{0,120}?\b(\d\d[A-Z-]\d\d)\b", source)
    return next((AREAS[code[1][:n]] for n in (5, 3, 2) if code[1][:n] in AREAS), "") if code else ""


def read_paper(record_id, known=()):
    """Return a paper's latest record and version history.

    Zenodo's version list can lag behind a new record, so extend the known history when it is complete.
    """
    record = fetch(f"{API}/{record_id}")
    relation = version_relation(record)
    if relation["is_last"] and len(known) >= relation["index"]:
        if not any(person.get("orcid") == ORCID for person in record["metadata"]["creators"]):
            raise ValueError(f"Zenodo record {record_id} is not by the site's author")
        return record, [*known[:relation["index"]], version_entry(record)]
    ((latest, versions),) = public_papers(list(records(record["links"]["versions"])))
    return latest, version_history(latest, versions)


def update(checkout, manifest, slug, category=None):
    papers = json.loads(manifest.read_text(encoding="utf-8")) if manifest.exists() else []
    old = next((paper for paper in papers if paper["slug"] == slug), {})
    folder = checkout / "results" / slug
    dois = ARCHIVED.findall((folder / "README.md").read_text(encoding="utf-8"))
    if not dois and not old:
        raise ValueError(f"results/{slug}/README.md has no 'Archived on Zenodo' line")
    # A README can name an older version than papers.json; either ID leads to the full history.
    record, history = read_paper(dois[-1].rsplit(".", 1)[1] if dois else old["latest_record_id"], old.get("versions", ()))
    entry = manifest_entry(record, history)
    if old and old["concept_doi"] != entry["concept_doi"]:
        raise ValueError(f"{slug} is already recorded as {old['concept_doi']}, not {entry['concept_doi']}")
    if any(p["concept_doi"] == entry["concept_doi"] and p["slug"] != slug for p in papers):
        raise ValueError(f"{entry['concept_doi']} belongs to another paper in papers.json")
    if hashlib.md5((folder / "paper" / "paper.pdf").read_bytes()).hexdigest() != entry["pdf_md5"]:
        raise ValueError(f"results/{slug}/paper/paper.pdf differs from the latest Zenodo PDF")
    if category is None:
        category = old.get("category") or default_category(record, folder / "paper" / "paper.tex")
    entry.update(slug=slug, category=category)
    write(manifest, [paper for paper in papers if paper["slug"] != slug] + [entry])
    if not entry["category"]:
        print(f"WARNING: {slug} has no category; pass --category", file=sys.stderr)


def update_all(manifest):
    """Refresh every recorded paper with one paged query."""
    papers = json.loads(manifest.read_text(encoding="utf-8"))
    live = {record["conceptdoi"]: manifest_entry(record, version_history(record, versions))
            for record, versions in public_papers(fetch_records())}
    missing = [paper["slug"] for paper in papers if paper["concept_doi"] not in live]
    if missing:
        raise ValueError("Not found on Zenodo: " + ", ".join(missing))
    write(manifest, [dict(live[p["concept_doi"]], slug=p["slug"], category=p.get("category", "")) for p in papers])


def write(manifest, papers):
    papers.sort(key=lambda p: (p["first_version_date"], p["slug"]), reverse=True)
    manifest.write_text(json.dumps(papers, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def main():
    site = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("slug", nargs="?", help="Result folder name")
    parser.add_argument("--category", help="Subject shown on the homepage")
    parser.add_argument("--all", action="store_true", help="Refresh every recorded paper, e.g. after editing several records")
    parser.add_argument("--checkout", type=Path, default=site.parent)
    parser.add_argument("--manifest", type=Path, default=site / "papers.json")
    args = parser.parse_args()
    if args.all == bool(args.slug) or (args.all and args.category is not None):
        parser.error("Give one slug, or --all without --category")
    try:
        if args.all:
            update_all(args.manifest)
        else:
            update(args.checkout, args.manifest, args.slug, args.category)
    except (OSError, ValueError, KeyError) as error:
        parser.exit(1, f"Update failed: {error}\n")


if __name__ == "__main__":
    main()
