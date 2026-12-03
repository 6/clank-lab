"""Stratify the same MAPQ30 BAM records by molecule length and terminal deamination."""
import csv
import sys
from collections import Counter
from pathlib import Path

import py2bit
import pysam


def stratify(bam_path, ref_path):
    counts = Counter()
    reference = py2bit.open(str(ref_path))
    with pysam.AlignmentFile(bam_path, "rb") as bam:
        rid_chrom = {i: s.removeprefix("chr") for i, s in enumerate(bam.references)
                     if s.removeprefix("chr") in {str(c) for c in range(1, 23)}}
        if len(rid_chrom) != 22 or len(set(rid_chrom.values())) != 22:
            raise ValueError("expected 22 autosomes")
        previous = None
        for read in bam.fetch(until_eof=True):
            rid = read.reference_id
            if rid not in rid_chrom or read.flag & 0xF04 or read.mapping_quality < 30:
                continue
            chrom = rid_chrom[rid]
            if previous != rid:
                if reference.chroms("chr" + chrom) != bam.lengths[rid]:
                    raise ValueError("reference length differs from BAM")
                seq = reference.sequence("chr" + chrom).encode("ascii").upper()
                previous = rid
            span = read.query_length
            part = "chr21" if chrom == "21" else "other_autosomes"
            counts["all", part] += 1
            counts["length_lt60" if span < 60 else "length_ge60", part] += 1
            bases, qualities, cigar = read.query_sequence, read.query_qualities, read.cigartuples
            if not bases or qualities is None or not cigar:
                continue
            # SAM stores reverse reads in aligned orientation. A left C>T or
            # right G>A is the double-stranded library damage signature.
            left = (cigar[0][0] in (0, 7, 8) and qualities[0] >= 20 and
                    seq[read.reference_start] == ord("C") and bases[0] == "T")
            right = (cigar[-1][0] in (0, 7, 8) and qualities[-1] >= 20 and
                     seq[read.reference_end - 1] == ord("G") and bases[-1] == "A")
            if left or right:
                counts["terminal_CT_or_GA", part] += 1
    reference.close()
    w = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    w.writerow(("sample", "group", "chr21", "other_autosomes"))
    for group in ("all", "terminal_CT_or_GA", "length_lt60", "length_ge60"):
        w.writerow((Path(bam_path).stem, group, counts[group, "chr21"], counts[group, "other_autosomes"]))


if __name__ == "__main__":
    stratify(sys.argv[1], sys.argv[2])
