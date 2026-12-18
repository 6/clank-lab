"""Read public paper summaries by result slug."""

import json
from urllib.parse import urlsplit


def paper_summaries(checkout, slugs):
    try:
        entries = json.loads((checkout / "site" / "plain_summaries.json").read_text(encoding="utf-8"))
    except FileNotFoundError as error:
        raise ValueError("Missing site/plain_summaries.json") from error
    if not isinstance(entries, dict):
        raise ValueError("site/plain_summaries.json must map result slugs to strings")
    summaries, invalid = {}, []
    for slug in slugs:
        summary = entries.get(slug)
        if not isinstance(summary, str) or not summary.strip():
            invalid.append(slug)
        else:
            summaries[slug] = summary.strip()
    if invalid:
        raise ValueError("Missing, blank, or invalid plain_summary for " + ", ".join(sorted(invalid)))
    return summaries


def concurrent_work(checkout):
    """Optional credits keyed by paper slug, with one HTTPS link per entry."""
    path = checkout / "site" / "concurrent_work.json"
    if not path.exists():
        return {}
    entries = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(entries, dict):
        raise ValueError("concurrent_work.json must map slugs to credits")
    for slug, entry in entries.items():
        if (not isinstance(entry, dict) or set(entry) != {"url", "label", "timeline"}
                or not all(isinstance(v, str) and v.strip() and len(v.splitlines()) == 1
                           and v == v.strip() for v in entry.values())):
            raise ValueError("Invalid concurrent work entry for " + slug)
        url = entry["url"]
        parsed = urlsplit(url)
        if (parsed.scheme != "https" or not parsed.hostname or parsed.username is not None
                or any(c.isspace() or ord(c) < 32 or c in '<>"\\' for c in url)):
            raise ValueError("Invalid concurrent work URL for " + slug)
    return entries


def summary_parts(summary, credit):
    """The plain summary can already include the note before the link is deployed."""
    if not credit:
        return summary, ""
    note = credit["label"] + " " + credit["timeline"]
    return summary.removesuffix(" " + note), note
