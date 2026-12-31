"""Read paper metadata from Zenodo. Only update_paper.py uses this; builds and checks stay offline."""

from datetime import date
from email.utils import parsedate_to_datetime
from http.client import IncompleteRead
import json
import re
import socket
import ssl
import sys
import time
from urllib.error import HTTPError, URLError
from urllib.parse import urlencode, urlsplit
from urllib.request import Request, urlopen

API = "https://zenodo.org/api/records"
DOI_BASE = "https://doi.org/"
ORCID = "0009-0007-8493-1505"


def public_url(url):
    parsed = urlsplit(url)
    if parsed.scheme != "https" or parsed.netloc != "zenodo.org":
        raise ValueError("Download/API URL must be on https://zenodo.org")
    return url


def retry_reason(error):
    """Name a busy-server status, timeout or dropped connection worth retrying, else None."""
    if isinstance(error, HTTPError):
        return f"HTTP {error.code}" if error.code in (429, 500, 502, 503, 504) else None
    if isinstance(error, URLError):
        # urlopen wraps socket, DNS and TLS errors raised while connecting or sending.
        # A certificate that fails verification will fail again.
        error = error.reason
        transient = isinstance(error, OSError) and not isinstance(error, ssl.SSLCertVerificationError)
    else:
        # Reading the status line, headers or body raises these unwrapped (RemoteDisconnected
        # is a ConnectionError). Other OSErrors, such as local file errors, are not retried.
        transient = isinstance(error, (TimeoutError, socket.timeout, ConnectionError, IncompleteRead))
    if not transient:
        return None
    return type(error).__name__ + (f": {error}" if str(error) else "")


def fetch(url, *, landing_record=None):
    """Read Zenodo metadata, or verify a DOI's Zenodo landing page.

    Retries busy-server statuses, timeouts and dropped connections, up to five attempts in all.
    """
    if landing_record is None:
        public_url(url)
    elif not re.fullmatch(r"https://doi\.org/10\.5281/zenodo\.\d+", url):
        raise ValueError(f"Invalid Zenodo DOI URL: {url}")
    for attempt in range(5):
        try:
            request = Request(url, headers={"User-Agent": "ZenodoPaperSite/1.0"})
            with urlopen(request, timeout=60) as response:
                public_url(response.url)
                if landing_record is not None:
                    path = urlsplit(response.url).path.rstrip("/")
                    if response.status != 200 or path not in {f"/records/{landing_record}", f"/record/{landing_record}"}:
                        raise ValueError(f"{url} resolved to {response.url}, expected Zenodo record {landing_record}")
                    return
                return json.load(response)
        except (OSError, IncompleteRead) as error:  # HTTPError and URLError are OSErrors.
            reason = retry_reason(error)
            if reason is None or attempt == 4:
                raise
            http_error = isinstance(error, HTTPError)
            delay = 60 if http_error and error.code == 429 else 2 ** attempt
            retry_after = error.headers.get("Retry-After") if http_error else None
            if retry_after:
                try:
                    delay = max(delay, float(retry_after))
                except ValueError:
                    delay = max(delay, parsedate_to_datetime(retry_after).timestamp() - time.time())
            print(f"Retrying {url} in {delay:.0f}s ({attempt + 1}/4) after {reason}", file=sys.stderr)
            # Bound each pause so the caller can interrupt long server backoffs.
            while delay > 0:
                pause = min(delay, 60)
                time.sleep(pause)
                delay -= pause


def records(url):
    seen = set()
    while url:
        result = fetch(url)
        hits = result["hits"]["hits"]
        for record in hits:
            if record["id"] in seen:
                raise ValueError("Repeated record while paging Zenodo; retry the build")
            seen.add(record["id"])
            yield record
        total = result["hits"]["total"]
        if isinstance(total, dict):
            total = total["value"]
        url = result.get("links", {}).get("next")
        if not url and len(seen) == total:
            return
        if not hits or not url:
            raise ValueError("Zenodo pagination ended before the reported total")


def fetch_records():
    """Read every version of every record in one paged query; never query papers one by one."""
    params = dict(q="creators.orcid:" + ORCID, all_versions="true", size=25, page=1, sort="-mostrecent")
    return list(records(API + "?" + urlencode(params)))


def public_papers(all_records):
    """Return (latest record, all its versions) for each publication."""
    histories = {}
    for record in all_records:
        if not any(person.get("orcid") == ORCID for person in record["metadata"]["creators"]):
            raise ValueError("Search returned a record without the requested author")
        histories.setdefault(record["conceptdoi"], []).append(record)
    papers = []
    for concept, versions in histories.items():
        latest = [record for record in versions if version_relation(record)["is_last"]]
        if len(latest) != 1 or sorted(version_relation(v)["index"] for v in versions) != list(range(len(versions))):
            raise ValueError("Incomplete Zenodo version history for " + concept)
        if latest[0]["metadata"]["resource_type"]["type"] == "publication":
            papers.append((latest[0], versions))
    return papers


def version_relation(record):
    return record["metadata"]["relations"]["version"][0]


def version_history(record, versions):
    """Return every version, oldest first, as stored in papers.json."""
    concept = record["conceptdoi"]
    if any(item["conceptdoi"] != concept for item in versions):
        raise ValueError(f"Unrelated Zenodo version returned for {concept}")
    first = [item for item in versions if version_relation(item)["index"] == 0]
    latest = [item for item in versions if version_relation(item)["is_last"]]
    if len(first) != 1 or [item["id"] for item in latest] != [record["id"]]:
        raise ValueError(f"Cannot identify first and latest Zenodo versions for {concept}")
    return [version_entry(item) for item in sorted(versions, key=lambda item: version_relation(item)["index"])]


def version_entry(record):
    doi = record["doi"]
    if doi == record["conceptdoi"] or not re.fullmatch(r"10\.5281/zenodo\.\d+", doi):
        raise ValueError(f"Invalid Zenodo version DOI for record {record['id']}")
    # Display Zenodo's metadata.publication_date for every version.
    day = date.fromisoformat(record["metadata"]["publication_date"]).isoformat()
    return dict(number=version_relation(record)["index"] + 1, date=day, doi=doi, record_id=record["id"])


def manifest_entry(record, history):
    metadata = record["metadata"]
    pdfs = [item for item in record.get("files", []) if item["key"].lower().endswith(".pdf")]
    if len(pdfs) != 1:
        raise ValueError(f"Expected exactly one paper PDF in record {record['id']}")
    if not re.fullmatch(r"md5:[0-9a-f]{32}", pdfs[0]["checksum"]):
        raise ValueError("Missing or unsupported Zenodo PDF checksum")
    return dict(title=metadata["title"], authors=[p["name"] for p in metadata["creators"]],
                first_version_date=history[0]["date"], concept_doi=record["conceptdoi"],
                latest_record_id=record["id"], versions=history, pdf_filename=pdfs[0]["key"],
                pdf_md5=pdfs[0]["checksum"][4:], pdf_size=pdfs[0]["size"], abstract=metadata["description"])
