"""Read TGENO sample rows (default: the five in the fixed test) using validated HTTP ranges, or use a local .geno."""
import argparse
import csv
import hashlib
import re
import subprocess
import tempfile
from pathlib import Path

SAMPLES = ("cch130", "cch135", "cch146", "cch176", "cch131")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def get_block(source, start, size):
    if not source.startswith("https://"):
        path = Path(source)
        with path.open("rb") as stream:
            stream.seek(start)
            data = stream.read(size)
        total = path.stat().st_size
    else:
        with tempfile.NamedTemporaryFile() as headers:
            data = subprocess.check_output([
                "curl", "-fsSL", "--retry", "3", "--max-time", "90",
                "--range", f"{start}-{start+size-1}", "-D", headers.name, source])
            ranges = re.findall(rb"(?im)^Content-Range:\s*bytes (\d+)-(\d+)/(\d+)",
                                Path(headers.name).read_bytes())
        if not ranges:
            raise ValueError("server did not confirm a byte range")
        a, b, total = map(int, ranges[-1])
        if (a, b) != (start, start + size - 1):
            raise ValueError(f"incorrect response range {a}-{b}")
    if len(data) != size:
        raise ValueError("short TGENO block")
    return data, total


def main(args):
    header, total = get_block(args.geno, 0, 48)
    magic, nind, nsnp, *_ = header.rstrip(b"\x00").split()
    if magic != b"TGENO":
        raise ValueError("expected sample-major TGENO")
    nind, nsnp = int(nind), int(nsnp)
    stride = (nsnp + 3) // 4
    people = [s.split()[0] for s in args.ind.read_text().splitlines()]
    chrom = bytearray()
    with args.snp.open() as f:
        for line in f:
            c = line.split()[1]
            chrom.append(int(c) if c.isdigit() and 1 <= int(c) <= 22 else 0)
    if len(people) != nind or len(chrom) != nsnp or 48 + nind * stride != total:
        raise ValueError("metadata dimensions disagree with header or object length")
    totals = [chrom.count(c) for c in range(23)]
    audit = ["sample\tstart\tbytes\tsha256", f"header\t0\t48\t{sha(header)}"]
    with args.output.open("w") as out:
        w = csv.writer(out, delimiter="\t", lineterminator="\n")
        w.writerow(("sample", "chrom", "sites", "called", "code0", "code1", "code2"))
        for sample in args.samples.split(","):
            name = sample + ".SG"
            if people.count(name) != 1:
                raise ValueError(f"expected one AADR entry for {name}")
            start = 48 + people.index(name) * stride
            packed, fullsize = get_block(args.geno, start, stride)
            if fullsize != total:
                raise ValueError("object length changed between ranges")
            audit.append(f"{name}\t{start}\t{stride}\t{sha(packed)}")
            by_code = [[0] * 4 for _ in range(23)]
            for i, c in enumerate(chrom):
                code = (packed[i // 4] >> (6 - 2 * (i % 4))) & 3
                by_code[c][code] += 1
            for c in range(1, 23):
                v = by_code[c]
                if sum(v) != totals[c]:
                    raise ValueError("site accounting failure")
                w.writerow((sample, c, totals[c], sum(v[:3]), *v[:3]))
    args.audit.write_text("\n".join(audit) + "\n")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("geno")
    for k in ("ind", "snp", "output", "audit"):
        ap.add_argument(k, type=Path)
    ap.add_argument("--samples", default=",".join(SAMPLES), help="comma-separated AADR names without .SG")
    main(ap.parse_args())
