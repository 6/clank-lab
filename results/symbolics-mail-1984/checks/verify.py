"""Recover five native mail headers from the public Stanford PDP-10 word listings."""
from __future__ import annotations

import argparse
from dataclasses import dataclass, replace
from datetime import datetime, timedelta, timezone
from email.utils import parseaddr, parsedate_to_datetime
import hashlib
import os
from pathlib import Path
import re
import sys
import tempfile
from urllib.request import Request, urlopen


@dataclass(frozen=True)
class Record:
    offset: int                 # first digit inside the Message-ID angle brackets
    author: str
    stamp: str                  # timestamp encoded by the identifier, in sender-local time
    serial: str                 # sequence number and author initials
    host: str
    sender: str                 # exact Date field value
    receipt: str                # local Stanford time, including the original spacing
    mailbox: str                # mailbox name in the same header's From field
    transfer: str               # Chaosnet transfer number and clock
    gateway: str = "SCRC-STONY-BROOK"
    mail_host: str = "SCRC-STONY-BROOK.ARPA"


@dataclass(frozen=True)
class Listing:
    name: str
    version: int
    capture: str                # Internet Archive snapshot of this file version
    count: int
    digest: str
    records: tuple[Record, ...]

    @property
    def urls(self) -> tuple[str, str, str]:
        path = f"{self.name}.MSG%5BCOM,LSP%5D{self.version}_blob"
        original = f"https://www.saildart.org/{path}"
        snapshot = f"https://web.archive.org/web/{self.capture}id_/https://saildart.org/{path}"
        return snapshot, original, "https://r.jina.ai/" + original


CLOBOR = Listing("CLOBOR", 2, "20240114235519", 34783, "30ca5ac522696cb462fc4c2109bd2d54684017b1eefef94aba72d4282b891cce", (
    Record(45296, "David A. Moon", "1984-10-31T23:18:06", "9.MOON", "EUPHRATES.SCRC.Symbolics",
           "Wed, 31 Oct 84 23:18 EST", "31 Oct 84  22:11:09 PST", "Moon",
           "97920; Wed 31-Oct-84 23:15:59-EST", "SCRC-QUABBIN"),
    Record(61435, "Robert W. Kerns", "1984-11-02T10:24:53", "9.RWK", "HUDSON.SCRC.Symbolics.COM",
           "Fri, 2 Nov 84 10:24 EST", "2 Nov 84  16:51:33 PST", "RWK",
           "119875; Fri 2-Nov-84 10:25:05-EST"),
    Record(66540, "David A. Moon", "1984-11-02T22:04:27", "4.MOON", "EUPHRATES.SCRC.Symbolics.COM",
           "Fri, 2 Nov 84 22:04 EST", "2 Nov 84  19:06:55 PST", "Moon",
           "120516; Fri 2-Nov-84 22:04:45-EST"),
    Record(74773, "Daniel L. Weinreb", "1984-11-16T13:03:18", "9.DLW", "CHICOPEE.SCRC.Symbolics.COM",
           "Fri, 16 Nov 84 13:03 EST", "16 Nov 84  12:54:54 PST", "DLW",
           "128489; Fri 16-Nov-84 13:03:54-EST", mail_host="SCRC-QUABBIN.ARPA"),
))
CLVALI = Listing("CLVALI", 1, "20240115001232", 12136, "03b470fcace78ba1732871da6553a608984ef6433072d1981223585354f782da", (
    Record(48394, "Robert W. Kerns", "1984-11-08T21:33:26", "0.RWK", "HUDSON.SCRC.Symbolics.COM",
           "Thu, 8 Nov 84 21:33 EST", "9 Nov 84  02:46:18 PST", "RWK",
           "123755; Thu 8-Nov-84 21:32:33-EST"),
))
REGISTRATION = datetime.fromisoformat("1985-03-15T05:00:00+00:00")
EST = timezone(timedelta(hours=-5))
WORD = re.compile(rb"(?<![0-9])[0-7]{12}(?![0-9])")
ID_PREFIX = b"Message-ID: <"


def words_from_listing(raw: bytes, source: Listing) -> list[int]:
    heading = f"Octal listing of {source.count} PDP-10 words:".encode()
    if raw.count(heading) != 1:
        raise ValueError(f"{source.name}: expected one octal listing heading")
    tokens = WORD.findall(raw.partition(heading)[2])
    if len(tokens) != source.count:
        raise ValueError(f"{source.name}: expected {source.count} words, found {len(tokens)}")
    return [int(token, 8) for token in tokens]


def decode(words: list[int], source: Listing) -> bytes:
    packed = bytearray()
    for i in range(0, len(words) - 1, 2):
        packed.extend(((words[i] << 36) | words[i + 1]).to_bytes(9, "big"))
    if len(words) % 2:
        packed.extend((words[-1] << 4).to_bytes(5, "big"))
    if hashlib.sha256(packed).hexdigest() != source.digest:
        raise ValueError(f"{source.name}: packed word digest differs")
    return bytes((word >> shift) & 127 for word in words for shift in (29, 22, 15, 8, 1))


def read_input(source: Listing, directory: Path) -> tuple[list[int], bytes]:
    """Cache only a complete authenticated download. A damaged cache fails closed."""
    path = directory / (source.name.lower() + ".txt")

    def authenticate(raw: bytes) -> tuple[list[int], bytes]:
        words = words_from_listing(raw, source)
        return words, decode(words, source)

    if path.exists():
        return authenticate(path.read_bytes())
    errors = []
    for url in source.urls:
        try:
            request = Request(url, headers={"User-Agent": "StanfordMailHistoryChecker/1.0"})
            with urlopen(request, timeout=35) as response:
                raw = response.read()
            verified = authenticate(raw)
        except (OSError, ValueError) as exc:
            errors.append(f"{url}: {exc}")
            continue
        with tempfile.NamedTemporaryFile(dir=directory, delete=False) as handle:
            temp = Path(handle.name)
            try:
                handle.write(raw)
                handle.close()
                os.replace(temp, path)
            finally:
                temp.unlink(missing_ok=True)
        return verified
    raise ValueError("could not retrieve the pinned listing\n" + "\n".join(errors))


def header_lines(text: bytes, offset: int) -> list[bytes]:
    page = text.rfind(b"\f", 0, offset)
    end = text.find(b"\r\n\r\n", page)
    if page < 0 or end <= offset:
        raise ValueError(f"offset {offset} lies outside a message header")
    return text[page:end].split(b"\r\n")


def field_at(text: bytes, record: Record) -> tuple[str, str, str, str]:
    offset = record.offset
    lines = header_lines(text, offset)
    start = offset - len(ID_PREFIX)
    line = text[start:text.index(b"\r\n", offset)]
    if (text[start - 2:start] != b"\r\n" or not line.startswith(ID_PREFIX)
            or not line.endswith(b">") or line not in lines):
        raise ValueError(f"no native Message-ID at offset {offset}")
    identifier = line[len(ID_PREFIX):-1].decode("ascii")
    local, at, host = identifier.partition("@")
    stamp = datetime.fromisoformat(record.stamp).strftime("%y%m%d%H%M%S")
    if not at or local != stamp + "." + record.serial or host != record.host:
        raise ValueError(f"identifier differs at offset {offset}")

    def unique(prefix: bytes) -> str:
        values = [item[len(prefix):].decode("ascii") for item in lines if item.startswith(prefix)]
        if len(values) != 1:
            raise ValueError(f"expected one {prefix!r} in header at {offset}")
        return values[0]

    author, address = parseaddr(unique(b"From: "))
    sender = unique(b"Date: ")
    relay = f"Received: from {record.gateway}.ARPA by SU-AI.ARPA with TCP; ".encode()
    receipt = unique(relay)
    machine = record.host.partition(".")[0]
    chaos = f"Received: from SCRC-{machine} by {record.gateway} via CHAOS with CHAOS-MAIL id ".encode()
    if unique(chaos) != record.transfer:
        raise ValueError(f"unexpected Chaosnet transfer at offset {offset}")
    expected_address = f"{record.mailbox}@{record.mail_host}"
    if (author, address, sender, receipt) != (record.author, expected_address, record.sender, record.receipt):
        raise ValueError(f"From, Date or Stanford receipt differs at offset {offset}")
    return author, identifier, sender, receipt


def rejected(function, *args) -> None:
    try:
        function(*args)
    except ValueError:
        return
    raise ValueError("a corruption control was accepted")


def controls(source: Listing, words: list[int], text: bytes, record: Record) -> None:
    offset = record.offset
    altered = words.copy()
    altered[offset // 5] ^= 1 << (29 - 7 * (offset % 5))
    rejected(decode, altered, source)
    rejected(decode, words[:-1], source)
    rejected(field_at, text[:offset] + bytes([text[offset] ^ 1]) + text[offset+1:], record)
    rejected(field_at, text, replace(record, offset=offset + 1))
    # Keep the true ID elsewhere in the *same* header, under the right label.
    # A search for the string or even for an unanchored field would accept it.
    start = offset - len(ID_PREFIX)
    line = text[start:text.index(b"\r\n", offset)]
    end = text.index(b"\r\n\r\n", offset)
    forged = text[:start] + b"References" + text[start+len(b"Message-ID"):end]
    rejected(field_at, forged + b"\r\n" + line + text[end:], record)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path, help="directory for clobor.txt and clvali.txt")
    parser.add_argument("--show-header", action="store_true",
                        help="also print the four original header lines quoted in the paper")
    args = parser.parse_args()
    args.cache.mkdir(parents=True, exist_ok=True)
    print("file\toffset\tauthor\tMessage-ID\tsender Date\tStanford TCP receipt")
    utc_receipts = []
    for source in (CLOBOR, CLVALI):
        words, text = read_input(source, args.cache)
        for record in source.records:
            author, identifier, sender, receipt = field_at(text, record)
            print(source.name, record.offset, author, identifier, sender, receipt, sep="\t")
            if args.show_header and source is CLOBOR and record.offset == 61435:
                print("Kerns's header, four original lines:")
                for line in header_lines(text, record.offset):
                    if line.startswith((b"Received: ", b"Date: ", ID_PREFIX)):
                        print(line.decode("ascii"))
            if source is CLOBOR and record.offset in (61435, 66540):
                received = parsedate_to_datetime(receipt)
                utc = received.astimezone(timezone.utc)
                local_days = (REGISTRATION.date() - received.date()).days
                eastern_days = (REGISTRATION.astimezone(EST).date() - received.astimezone(EST).date()).days
                utc_days = (REGISTRATION.date() - utc.date()).days
                if (local_days, eastern_days, utc_days) != (133, 133, 132):
                    raise ValueError(f"unexpected calendar intervals for {identifier}")
                utc_receipts.append(utc.isoformat())
        controls(source, words, text, source.records[1] if source is CLOBOR else source.records[0])
    if utc_receipts != ["1984-11-03T00:51:33+00:00", "1984-11-03T03:06:55+00:00"]:
        raise ValueError(f"unexpected UTC receipts {utc_receipts}")
    print("Both Stanford dates precede March 15 by 133 calendar days. Eastern dates give 133, UTC dates 132.")
    print("All ten corruption controls rejected.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as exc:
        sys.exit(f"check failed: {exc}")
