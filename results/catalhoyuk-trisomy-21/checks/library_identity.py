"""Compare the libraries of cch130 and cch158: shared sequencing clusters and allele discordance.

usage: python library_identity.py CCH130.bam CCH158.bam PANEL.snp OUT_DIRECTORY

Adapted, without numpy, from the independent analysis of cch158, which produced
data/library-discordance.tsv and data/library-clusters.tsv; it writes the same two tables.
Needs pysam. PANEL.snp is the AADR v66.p1 position file (patch.snp).

Reads: primary, mapped, not duplicate, secondary, supplementary or quality-failed, mapping
quality at least 30 (as everywhere in this bundle).

Clusters: for chromosome 21 reads, the read name without its merge label and mate suffix
(instrument, run, flow cell, lane, tile, x and y), counted once per library.

Discordance: at transversion positions of the panel (A/C, A/T, C/G, G/T; the first copy of a
duplicated position), every base a read shows that is one of the two panel alleles, with base
quality at least 30 and at least three bases from either read end (damage is concentrated at
the ends). The X chromosome is used outside the pseudoautosomal regions (positions
2,699,521 to 154,931,043) and outside the X-transposed region (88 to 94 Mb). Within one
individual every unordered pair of bases at a position is compared; between the two, every
pair of one base from each.
"""
import csv
import sys
from bisect import bisect_left
from collections import defaultdict
from pathlib import Path

import pysam

MASK = 0x4 | 0x100 | 0x200 | 0x400 | 0x800
TRANSVERSIONS = ({"A", "C"}, {"A", "T"}, {"C", "G"}, {"G", "T"})


def panel(path):
    positions, alleles = defaultdict(list), {}
    with open(path) as f:
        for line in f:
            _, c, _, p, a, b = line.split()
            pos = int(p) - 1
            if c == "23":
                if not (2699520 < pos + 1 < 154931044) or 88000000 <= pos + 1 <= 94000000:
                    continue
                c = "X"
            elif not 1 <= int(c) <= 22:
                continue
            if {a, b} not in TRANSVERSIONS:
                continue
            if (c, pos) not in alleles:
                positions[c].append(pos)
                alleles[c, pos] = a + b
    return {c: sorted(v) for c, v in positions.items()}, alleles


def scan(bam_path, positions, alleles):
    """Allele counts [first, second] per panel position, and the chromosome 21 cluster names."""
    calls = {c: [[0, 0] for _ in ps] for c, ps in positions.items()}
    clusters = set()
    with pysam.AlignmentFile(str(bam_path), "rb") as bam:
        names = bam.references
        for read in bam.fetch(until_eof=True):
            if read.flag & MASK or read.mapping_quality < 30:
                continue
            c = names[read.reference_id]
            if c not in positions:
                continue
            if c == "21":
                identity = read.query_name.split()[0].removesuffix("/1").removesuffix("/2")
                head, rest = identity.split(":", 1)
                clusters.add(head.rsplit("_", 1)[-1] + ":" + rest)
            start, end = read.reference_start, read.reference_end
            ps = positions[c]
            i = bisect_left(ps, start)
            if i == len(ps) or ps[i] >= end:
                continue
            bases, quals = read.query_sequence, read.query_qualities
            if quals is None:
                continue
            observed = {p: q for q, p in read.get_aligned_pairs(matches_only=True)
                        if 3 <= q < len(bases) - 3 and quals[q] >= 30}
            while i < len(ps) and ps[i] < end:
                p = ps[i]
                if p in observed:
                    allele = alleles[c, p].find(bases[observed[p]])
                    if allele >= 0:
                        calls[c][i][allele] += 1
                i += 1
    return calls, clusters


def compare(by, clusters, out):
    pair = ("cch158", "cch130")
    rows = []
    for name, chroms in (("autosomes_except_21", [str(c) for c in range(1, 23) if c != 21]),
                         ("chr21", ["21"]), ("nonPAR_X", ["X"])):
        a, b = ([x for c in chroms for x in by[s].get(c, [])] for s in pair)
        for s, x in zip(pair, (a, b)):
            n = [u + v for u, v in x]
            rows.append((name, "within_" + s, sum(k >= 2 for k in n), sum(k * (k - 1) // 2 for k in n),
                         sum(u * v for u, v in x)))
        rows.append((name, "between", sum(sum(u) > 0 and sum(v) > 0 for u, v in zip(a, b)),
                     sum(sum(u) * sum(v) for u, v in zip(a, b)),
                     sum(u[0] * v[1] + u[1] * v[0] for u, v in zip(a, b))))
    with open(out / "library-discordance.tsv", "w", newline="") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(("region", "comparison", "sites", "base_pairs", "discordant_pairs"))
        w.writerows(rows)
    with open(out / "library-clusters.tsv", "w", newline="") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(("cch158_unique_chr21", "cch130_unique_chr21", "shared_cluster_ids"))
        c158, c130 = clusters["cch158"], clusters["cch130"]
        w.writerow((len(c158), len(c130), len(c158 & c130)))


if __name__ == "__main__":
    if len(sys.argv) != 5:
        raise SystemExit(__doc__)
    bam130, bam158, snp, out = sys.argv[1:]
    positions, alleles = panel(snp)
    by, clusters = {}, {}
    for sample, path in (("cch130", bam130), ("cch158", bam158)):
        by[sample], clusters[sample] = scan(path, positions, alleles)
    Path(out).mkdir(parents=True, exist_ok=True)
    compare(by, clusters, Path(out))
